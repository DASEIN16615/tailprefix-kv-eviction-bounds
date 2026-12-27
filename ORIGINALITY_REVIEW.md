# Originality & Collision Review (`tailprefix_cr`)

- **Date**: 2026-12-26
- **Scope**: No-time-window literature & open-source stack check across arXiv, OpenReview, OSDI/SOSP/MLSys/SIGMETRICS/SPAA, and SGLang/vLLM.

## 1. Closest Prior Works & Strict Separation

| Prior Work | Exact Contribution | How `tailprefix_cr` Differs (Non-Collision) |
| :--- | :--- | :--- |
| **RR-Evict** (`arXiv:2609.32278v2`, Oct 2026) | Proposes stateless round-robin tail eviction in SGLang; analyzes static single-snapshot homogeneous fluid formula Eq. (2). | We prove **stateless** RR-Evict collapses to $\Theta(n)$ under dynamic fast-slow mixes, prove **stateful** `Deficit-WF` is strictly 1-competitive on $L_\infty$, and establish the $L_1$--$L_\infty$ Pareto phase transition. |
| **Premix** (`arXiv:2612.17776`, Dec 2026) | Proves $9/8$ deterministic competitive ratio on `RadixGraph` for **total ($L_1$) recomputation**. | Orthogonal objective: `Premix` minimizes $L_1$ total work; we analyze worst-case tail latency ($L_\infty$) and prove the exact $L_1$--$L_\infty$ Pareto impossibility. |
| **RLT** (`arXiv:2601.18999v1`, Jan 2026) | Proves $O(\log n)$ randomized competitive ratio for total KV cache misses. | Whole-item miss model for $L_1$; does not analyze partial tail truncation or $L_\infty$ minimax guarantees. |
| **Online KV-Cache Batching** (`arXiv:2502.07115`, `2601.22996`, `2608.16944`) | Competitive ratios for non-preemptive growing KV-cache request batching. | Different problem (request scheduling/batching vs. multi-turn prefix-tree cache eviction). |
| **Agent Metastability** (`arXiv:2611.08902`, `2611.13412`, `2612.38927`) | Fluid renewal laws and admission/parking controls for capacity-driven metastability. | Complementary admission layer; our work strictly bounds the eviction layer in the intermediate capacity regime $na < m < n$. |

## 2. Negative Results & Limitations Checked
- Confirmed `RR-Evict` §3.3 negative result: when overflow $q \le 1 - p$, LRU achieves zero $p$-quantile recomputation while spread eviction hurts lower quantiles (reproduced in Negative Control 3).
- Confirmed capacity-collapse boundary ($C \le L_{\max}$): no eviction policy can preserve idle state (reproduced in Negative Control 1).
- Exposed our own `Deficit-WF` $L_1$ regression under hot-subset ping-pong (reproduced in Negative Control 2) and resolved it via `Capped-LRU(B)` at $B_{\mathrm{crit}} = \lceil \Delta / (n-h)\rceil$.
