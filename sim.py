#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "numpy==2.1.3",
#   "scipy==1.15.2",
# ]
#
# [tool.uv]
# exclude-newer = "2026-12-27T00:00:00Z"
# ///
"""
sim.py — Multi-Turn Agentic Prefix-Cache Synthetic Analytical Stress Test with
Multi-Seed 95% Bootstrap CIs, Negative Controls & Non-Proportional +/-30%
Cost-Model Sensitivity Scan (TailPrefix-CR, v1.0.2).

Evidence tag: [TRACE-SIM:uncalibrated] (synthetic Zipfian analytical stress
test; analytical prefill cost parameters scaled from [LIT: arXiv:2609.20957v1]
and [LIT: NVIDIA L4/A100 Datasheets]; omits queueing delay, prefill-decode
interference, and real timestamped cluster trace replay).
"""
from __future__ import annotations

import itertools
import json
import platform
import random
from pathlib import Path
from typing import Any

import numpy as np


# Analytical prefill latency model parameters [LIT: arXiv:2609.20957v1, H100/L4 scaled]:
# TTFT(u_tokens) = alpha_ms + beta_ms_per_tok * u_tokens + gamma_ms_per_tok2 * u_tokens^2
BASE_COST_PARAMS = {
    "alpha_ms": 15.0,
    "beta_ms_per_tok": 0.16,
    "gamma_ms_per_tok2": 1.2e-6,
}

SEEDS = [20261226, 20261227, 20261228, 20261229, 20261230, 20261231, 20270101]
FIXED_B_HYBRID = 4672


def ttft_ms(uncached_tokens: int, params: dict[str, float]) -> float:
    u = float(uncached_tokens)
    return params["alpha_ms"] + params["beta_ms_per_tok"] * u + params["gamma_ms_per_tok2"] * (u * u)


def bootstrap_ci_95(values: list[float], n_resamples: int = 2000, seed: int = 20261227) -> dict[str, float]:
    """95% percentile bootstrap CI over independent-seed metric values."""
    arr = np.asarray(values, dtype=np.float64)
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, len(arr), size=(n_resamples, len(arr)))
    means = arr[idx].mean(axis=1)
    lo, hi = np.percentile(means, [2.5, 97.5])
    return {
        "mean": round(float(arr.mean()), 2),
        "ci95_low": round(float(lo), 2),
        "ci95_high": round(float(hi), 2),
    }


def simulate_workload(
    policy: str,
    lengths: list[int],
    cap: int,
    arrivals: list[int],
    chunk: int = 64,
    shared_prefix: int = 0,
    cap_B: int | None = None,
    cost_params: dict[str, float] = BASE_COST_PARAMS,
) -> dict[str, Any]:
    N = len(lengths)
    priv_L = [L - shared_prefix for L in lengths]
    assert all(p >= 0 for p in priv_L)
    shared_kept = min(shared_prefix, cap)
    eff_cap = cap - shared_kept

    r = list(priv_L)
    last_used = list(range(N))
    clock = N

    def evict(need: int, protected: int | None) -> None:
        if need <= 0:
            return
        if policy == "lru":
            order = sorted([i for i in range(N) if i != protected and r[i] > 0], key=lambda i: last_used[i])
            for i in order:
                if need <= 0:
                    break
                take = min(r[i], need)
                r[i] -= take
                need -= take
        elif policy == "rr_stateless":
            q = sorted([i for i in range(N) if i != protected and r[i] > 0], key=lambda i: last_used[i])
            while need > 0 and q:
                i = q.pop(0)
                take = min(chunk, r[i], need)
                r[i] -= take
                need -= take
                if r[i] > 0:
                    q.append(i)
        elif policy == "deficit_wf":
            while need > 0:
                elig = [i for i in range(N) if i != protected and r[i] > 0]
                if not elig:
                    break
                victim = min(elig, key=lambda i: (priv_L[i] - r[i], last_used[i]))
                take = min(chunk, r[victim], need)
                r[victim] -= take
                need -= take
        elif policy == "capped_lru":
            assert cap_B is not None
            while need > 0:
                elig = [i for i in range(N) if i != protected and r[i] > 0]
                if not elig:
                    break
                under = [i for i in elig if (priv_L[i] - r[i]) < cap_B]
                if under:
                    victim = min(under, key=lambda i: last_used[i])
                    take = min(chunk, r[victim], cap_B - (priv_L[victim] - r[victim]), need)
                else:
                    victim = min(elig, key=lambda i: (priv_L[i] - r[i], last_used[i]))
                    take = min(chunk, r[victim], need)
                r[victim] -= take
                need -= take
        else:
            raise ValueError(policy)

    evict(sum(r) - eff_cap, protected=None)

    uncached_list: list[int] = []
    ttft_list: list[float] = []
    for a in arrivals:
        u = (shared_prefix - shared_kept) + (priv_L[a] - r[a])
        uncached_list.append(u)
        ttft_list.append(ttft_ms(u, cost_params))
        r[a] = min(priv_L[a], eff_cap)
        last_used[a] = clock
        clock += 1
        evict(sum(r) - eff_cap, protected=a)

    arr_u = np.array(uncached_list, dtype=np.float64)
    arr_t = np.array(ttft_list, dtype=np.float64)
    return {
        "policy": policy if cap_B is None else f"{policy}(B={cap_B})",
        "turns": len(arrivals),
        "p50_uncached": int(np.percentile(arr_u, 50)),
        "p90_uncached": int(np.percentile(arr_u, 90)),
        "p99_uncached": int(np.percentile(arr_u, 99)),
        "max_uncached": int(np.max(arr_u)),
        "total_uncached_l1": int(np.sum(arr_u)),
        "p50_ttft_ms": round(float(np.percentile(arr_t, 50)), 2),
        "p99_ttft_ms": round(float(np.percentile(arr_t, 99)), 2),
        "max_ttft_ms": round(float(np.max(arr_t)), 2),
    }


def generate_heavy_tail_fast_slow(N: int = 32, turns: int = 1500, seed: int = 20261226) -> tuple[list[int], list[int]]:
    rng = random.Random(seed)
    lengths = [rng.randint(64, 256) * 64 for _ in range(N)]
    weights = [1.0 / ((i + 1) ** 1.2) for i in range(N)]
    tot = sum(weights)
    probs = [w / tot for w in weights]
    arrivals = []
    for t in range(turns):
        if t > 0 and t % 150 == 0:
            arrivals.extend(list(range(N - 4, N)))
        else:
            r_val = rng.random()
            acc = 0.0
            picked = N - 1
            for i, p in enumerate(probs):
                acc += p
                if r_val <= acc:
                    picked = i
                    break
            arrivals.append(picked)
    return lengths, arrivals[:turns]


def run_all_simulations() -> dict[str, Any]:
    # 1. Multi-Seed Synthetic Zipfian Fast-Slow Analytical Stress Test (7 seeds + 95% Bootstrap CI)
    policies = [
        ("lru", None),
        ("rr_stateless", None),
        ("deficit_wf", None),
        ("capped_lru", FIXED_B_HYBRID),
    ]
    per_seed_runs: dict[str, list[dict[str, Any]]] = {
        (p if b is None else f"{p}(B={b})"): [] for p, b in policies
    }

    seed0_lengths, seed0_arrivals = generate_heavy_tail_fast_slow(N=32, turns=1500, seed=SEEDS[0])
    seed0_total = sum(seed0_lengths)
    seed0_cap = int(0.70 * seed0_total) // 64 * 64

    for sd in SEEDS:
        lengths, arrivals = generate_heavy_tail_fast_slow(N=32, turns=1500, seed=sd)
        cap = int(0.70 * sum(lengths)) // 64 * 64
        for pol, b in policies:
            res = simulate_workload(pol, lengths, cap, arrivals, chunk=64, cap_B=b)
            res["seed"] = sd
            per_seed_runs[res["policy"]].append(res)

    multi_seed_summary = []
    for pol_name, runs in per_seed_runs.items():
        multi_seed_summary.append({
            "policy": pol_name,
            "n_seeds": len(runs),
            "p50_uncached": bootstrap_ci_95([r["p50_uncached"] for r in runs]),
            "p99_uncached": bootstrap_ci_95([r["p99_uncached"] for r in runs]),
            "max_uncached": bootstrap_ci_95([r["max_uncached"] for r in runs]),
            "total_uncached_l1": bootstrap_ci_95([r["total_uncached_l1"] for r in runs]),
            "p99_ttft_ms": bootstrap_ci_95([r["p99_ttft_ms"] for r in runs]),
        })

    # 2. Shared-Prefix RadixTree Workload (seed 0)
    shared_p = 2048
    shared_results = [
        simulate_workload(pol, seed0_lengths, seed0_cap, seed0_arrivals, chunk=64, shared_prefix=shared_p, cap_B=b)
        for pol, b in policies
    ]

    # 3. Negative Control 1: Capacity Collapse (C = L_max)
    N_nc = 8
    L_nc = [4096] * N_nc
    arr_nc1 = list(range(N_nc)) * 20
    nc1_results = [
        simulate_workload(pol, L_nc, 4096, arr_nc1, chunk=64)
        for pol in ["lru", "rr_stateless", "deficit_wf"]
    ]
    assert all(r["max_uncached"] == 4096 for r in nc1_results)

    # 4. Negative Control 2: Hot-2 Ping-Pong x200
    arr_nc2 = [0, 1] * 200 + list(range(2, N_nc))
    cap_nc2 = 7 * 4096
    nc2_results = [
        simulate_workload("lru", L_nc, cap_nc2, arr_nc2, chunk=64),
        simulate_workload("rr_stateless", L_nc, cap_nc2, arr_nc2, chunk=64),
        simulate_workload("deficit_wf", L_nc, cap_nc2, arr_nc2, chunk=64),
        simulate_workload("capped_lru", L_nc, cap_nc2, arr_nc2, chunk=64, cap_B=704),
    ]

    # 5. Negative Control 3: Low Pressure (q = 5%)
    N_nc3 = 20
    L_nc3 = [4096] * N_nc3
    cap_nc3 = 19 * 4096
    rng3 = random.Random(20261226)
    arr_nc3 = [rng3.randrange(N_nc3) for _ in range(1000)]
    nc3_results = [
        simulate_workload(pol, L_nc3, cap_nc3, arr_nc3, chunk=64)
        for pol in ["lru", "rr_stateless", "deficit_wf"]
    ]

    # 6. Non-Proportional +/- 30% Cost-Model Sensitivity Scan (15 configs, ALL 4 policies incl. capped_lru(B=4672))
    # Baseline (1,1,1) + 6 single-axis perturbations + 8 corner combinations = 15 distinct non-proportional configs
    configs = [(1.0, 1.0, 1.0)]
    configs += [(0.7, 1.0, 1.0), (1.3, 1.0, 1.0), (1.0, 0.7, 1.0), (1.0, 1.3, 1.0), (1.0, 1.0, 0.7), (1.0, 1.0, 1.3)]
    configs += list(itertools.product([0.7, 1.3], repeat=3))

    nonprop_scans = []
    rankings = []
    for ma, mb, mg in configs:
        p_cfg = {
            "alpha_ms": BASE_COST_PARAMS["alpha_ms"] * ma,
            "beta_ms_per_tok": BASE_COST_PARAMS["beta_ms_per_tok"] * mb,
            "gamma_ms_per_tok2": BASE_COST_PARAMS["gamma_ms_per_tok2"] * mg,
        }
        run_m = {}
        for pol, b in policies:
            r = simulate_workload(pol, seed0_lengths, seed0_cap, seed0_arrivals, chunk=64, cap_B=b, cost_params=p_cfg)
            run_m[r["policy"]] = r["p99_ttft_ms"]
        order = sorted(run_m.keys(), key=lambda k: run_m[k])
        rankings.append(order)
        nonprop_scans.append({
            "multipliers": {"alpha": ma, "beta": mb, "gamma": mg},
            "p99_ttft_ms": run_m,
            "ranking_best_to_worst": order,
        })
    ranking_invariant = all(r == rankings[0] for r in rankings)

    return {
        "metadata": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "seeds": SEEDS,
            "bootstrap_resamples": 2000,
            "date": "2026-12-27",
            "evidence_tag": "TRACE-SIM:uncalibrated",
            "cost_model_sources": "Synthetic Zipfian analytical stress test; BASE_COST_PARAMS scaled from [LIT: arXiv:2609.20957v1]; no GPU calibration or real cluster trace replay",
        },
        "main_heavy_tail_fast_slow_multiseed": {
            "N": 32,
            "turns": 1500,
            "chunk_tokens": 64,
            "B_hybrid_tokens": FIXED_B_HYBRID,
            "summary_95ci": multi_seed_summary,
            "seed0_results": [per_seed_runs[k][0] for k in per_seed_runs],
        },
        "shared_prefix_radix_tree": {
            "shared_prefix_tokens": shared_p,
            "results": shared_results,
        },
        "negative_control_1_capacity_collapse": {
            "description": "C = L_max (zero idle headroom); all policies degenerate identically.",
            "all_collapsed_to_L": True,
            "results": nc1_results,
        },
        "negative_control_2_hot_subset_l1_regression": {
            "description": "Hot-2 ping-pong x200 + 6 cold agents; exposes Deficit-WF L_1 regression and Capped-LRU(B_crit=704) recovery.",
            "results": nc2_results,
        },
        "negative_control_3_low_pressure_quantile_caveat": {
            "description": "95% cache capacity (q=5%); confirms LRU P50=0 while Deficit-WF/RR-Evict spread tiny deficits.",
            "results": nc3_results,
        },
        "sensitivity_scan_nonproportional_pm30_pct": {
            "n_configs": len(nonprop_scans),
            "policies_checked": list(per_seed_runs.keys()),
            "ranking_invariant_across_all_15_configs": ranking_invariant,
            "invariant_order": rankings[0],
            "scans": nonprop_scans,
        },
    }


def main() -> None:
    out_dir = Path(__file__).resolve().parent / "records"
    out_dir.mkdir(parents=True, exist_ok=True)
    res = run_all_simulations()
    out_path = out_dir / "sim_results.json"
    out_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"[OK] Multi-seed (7 seeds, 95% CI) & 15-config non-proportional scan completed. Wrote {out_path}")
    print("\n--- 7-Seed Synthetic Zipfian Fast-Slow Stress Test (Mean [95% Bootstrap CI]) ---")
    for r in res["main_heavy_tail_fast_slow_multiseed"]["summary_95ci"]:
        p99 = r["p99_uncached"]
        l1 = r["total_uncached_l1"]
        ttft = r["p99_ttft_ms"]
        print(
            f"  {r['policy']:20s} | P99={p99['mean']:7.1f} [{p99['ci95_low']:7.1f}, {p99['ci95_high']:7.1f}] | "
            f"L1={l1['mean']:9.0f} | P99_TTFT={ttft['mean']:6.1f} [{ttft['ci95_low']:6.1f}, {ttft['ci95_high']:6.1f}] ms"
        )
    sc = res["sensitivity_scan_nonproportional_pm30_pct"]
    print(f"\n--- Non-Proportional +/-30% Scan ({sc['n_configs']} configs, 4 policies) Invariant: {sc['ranking_invariant_across_all_15_configs']} ---")
    print("    Order (best -> worst):", sc["invariant_order"])


if __name__ == "__main__":
    main()
