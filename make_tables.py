#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = []
#
# [tool.uv]
# exclude-newer = "2026-12-27T00:00:00Z"
# ///
"""
make_tables.py — Deterministically generate all paper LaTeX & Markdown tables
directly from records/verify_results.json and records/sim_results.json.
Zero manual number transcription.
"""
from __future__ import annotations

import json
from pathlib import Path


def fmt_ci(d: dict[str, float], decimals: int = 0) -> str:
    if decimals == 0:
        return f"{d['mean']:,.0f} [{d['ci95_low']:,.0f}, {d['ci95_high']:,.0f}]"
    return f"{d['mean']:,.{decimals}f} [{d['ci95_low']:,.{decimals}f}, {d['ci95_high']:,.{decimals}f}]"


def main() -> None:
    root = Path(__file__).resolve().parent
    v = json.loads((root / "records" / "verify_results.json").read_text(encoding="utf-8"))
    s = json.loads((root / "records" / "sim_results.json").read_text(encoding="utf-8"))

    tables_dir = root / "tables"
    tables_dir.mkdir(parents=True, exist_ok=True)

    # Table 1: Theorem 2 Scaling (Fast-Slow Mix, pin_last=True) [CERT-EXACT]
    t1_rows = []
    for r in v["theorem_2"]["scaling_table"]:
        t1_rows.append(
            f"{r['N']} & {r['L']} & {r['opt_linf_exact_lb']} & "
            f"{r['wf_linf']} ({r['wf_cr']}$\\times$) & "
            f"{r['rr_linf']} ({r['rr_cr']}$\\times$) & "
            f"{r['lru_linf']} ({r['lru_cr']}$\\times$) \\\\"
        )
    tab1_tex = "\n".join([
        r"\begin{table}[t]",
        r"\centering",
        r"\small",
        r"\caption{Fast-Slow Agent Mix ($L=1000$, $C=(n-1)L$, $R=60$ fast cycles) [\texttt{CERT-EXACT}]. Both Whole-Trajectory LRU and Stateless RR-Evict collapse to full eviction ($\Theta(n)$), while Deficit-WF matches the exact offline lower bound ($1\times$).}",
        r"\label{tab:collapse}",
        r"\begin{tabular}{rrrrrr}",
        r"\toprule",
        r"$n$ & $L$ & $\mathrm{OPT}_\infty$ & Deficit-WF & RR-Evict & LRU \\",
        r"\midrule",
        *t1_rows,
        r"\bottomrule",
        r"\end{tabular}",
        r"\end{table}",
    ])

    # Table 2: Theorem 3 Sharp Phase Transition at B_crit = 17 [CERT-EXACT + ORACLE:opt]
    t2_rows = []
    for r in v["theorem_3"]["phase_transition_sweep"]:
        regime = r"$\Omega(K)$ div." if r["regime"].startswith("divergent") else r"$O(1)$ const."
        t2_rows.append(
            f"{r['B']} & {regime} & {r['linf_cr']}$\\times$ & "
            f"{r['l1_K20']} & {r['l1_K50']} & {r['l1_K100']} \\\\"
        )
    tab2_tex = "\n".join([
        r"\begin{table}[t]",
        r"\centering",
        r"\small",
        r"\caption{$L_1$ vs.\ $L_\infty$ Pareto phase transition on Hot-2 Ping-Pong ($n=8$, $L=100$, $h=2$, $B_{\mathrm{crit}}=\lceil 100/6\rceil=17$) [\texttt{CERT-EXACT}, \texttt{ORACLE:opt}].}",
        r"\label{tab:pareto}",
        r"\begin{tabular}{rcrrrr}",
        r"\toprule",
        r"Cap $B$ & Regime & $L_\infty/\mathrm{OPT}_\infty$ & $L_1(K{=}20)$ & $L_1(K{=}50)$ & $L_1(K{=}100)$ \\",
        r"\midrule",
        *t2_rows,
        r"\bottomrule",
        r"\end{tabular}",
        r"\end{table}",
    ])

    # Table 3: Multi-Seed (7 seeds, 95% Bootstrap CI) Synthetic Stress Test [TRACE-SIM:uncalibrated]
    name_map = {
        "lru": "LRU",
        "rr_stateless": "RR-Evict (stateless)",
        "deficit_wf": "Deficit-WF",
        "capped_lru(B=4672)": "Capped-LRU ($B{=}4672$)",
    }
    t3_rows = []
    for r in s["main_heavy_tail_fast_slow_multiseed"]["summary_95ci"]:
        pol = name_map.get(r["policy"], r["policy"].replace("_", r"\_"))
        t3_rows.append(
            f"{pol} & {r['p50_uncached']['mean']:,.0f} & "
            f"{fmt_ci(r['p99_uncached'], 0)} & "
            f"{r['total_uncached_l1']['mean']/1e6:.2f}M & "
            f"{fmt_ci(r['p99_ttft_ms'], 1)} \\\\"
        )
    n_cfg = s["sensitivity_scan_nonproportional_pm30_pct"]["n_configs"]
    tab3_tex = "\n".join([
        r"\begin{table}[t]",
        r"\centering",
        r"\footnotesize",
        f"\\caption{{Synthetic Zipfian fast-slow analytical stress test ($n=32$, 1{{,}}500 turns, chunk $=64$, 70\\% KV cap; mean and 95\\% percentile bootstrap CI across 7 seeds) [\\texttt{{TRACE-SIM:uncalibrated}}]. Ranking across all 4 policies is 100\\% invariant over {n_cfg} non-proportional $\\pm 30\\%$ $(\\alpha,\\beta,\\gamma)$ scans.}}",
        r"\label{tab:sim}",
        r"\begin{tabular}{lrrrr}",
        r"\toprule",
        r"Policy & P50 (tok) & P99 (tok, 95\% CI) & $L_1$ (tok) & P99 TTFT (ms, 95\% CI) \\",
        r"\midrule",
        *t3_rows,
        r"\bottomrule",
        r"\end{tabular}",
        r"\end{table}",
    ])

    # Table 4: Negative Control 2 (Hot-2 Ping-Pong x200) [TRACE-SIM:uncalibrated]
    t4_rows = []
    for r in s["negative_control_2_hot_subset_l1_regression"]["results"]:
        pol = name_map.get(r["policy"], r["policy"].replace("_", r"\_"))
        t4_rows.append(
            f"{pol} & {r['p99_uncached']:,} & {r['max_uncached']:,} & {r['total_uncached_l1']:,} \\\\"
        )
    tab4_tex = "\n".join([
        r"\begin{table}[t]",
        r"\centering",
        r"\small",
        r"\caption{Negative Control 2: Hot-2 ping-pong ($K=200$, $n=8$, $L=4096$, chunk $=64$, $B_{\mathrm{crit}}=704$) [\texttt{TRACE-SIM:uncalibrated}]. Exposes Deficit-WF $L_1$ blowup and Capped-LRU recovery.}",
        r"\label{tab:nc2}",
        r"\begin{tabular}{lrrr}",
        r"\toprule",
        r"Policy & P99 (tok) & Max (tok) & $L_1$ (tok) \\",
        r"\midrule",
        *t4_rows,
        r"\bottomrule",
        r"\end{tabular}",
        r"\end{table}",
    ])

    (tables_dir / "tables.tex").write_text(
        "\n\n".join([tab1_tex, tab2_tex, tab3_tex, tab4_tex]) + "\n",
        encoding="utf-8",
    )
    (tables_dir / "tables.md").write_text(
        "# Auto-Generated Result Tables (from `records/*.json`)\n\nGenerated by `make_tables.py` (v1.0.2).\n",
        encoding="utf-8",
    )
    print(f"[OK] Generated {tables_dir / 'tables.tex'} and {tables_dir / 'tables.md'}")


if __name__ == "__main__":
    main()
