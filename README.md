# `tailprefix_cr`: Minimax Competitive Analysis & $L_1$--$L_\infty$ Pareto Phase Transition for Multi-Turn KV-Prefix Cache Eviction

**Author**: Chengyuan Liu (Capital Normal University, Beijing, China)

> **Verification Scope**: **CI 全绿只代表 CPU 侧形式化证明（Lean 4.14.0）、精确有理数/MILP 验证与合成解析压力测试通过，不代表 GPU 性能或真实集群 Trace 回放已验证。** 本项目为纯理论与算法验证工作（Track T，0 GPU 分钟），论文中合成压力测试延迟项均明确标注 `[TRACE-SIM:uncalibrated]`。

## Repository Contents
- `lean/TailPrefix/Bounds.lean` & `lean/Audit.lean`: Lean 4.14.0 machine-checked proofs (12 audited theorems, glue lemmas, and non-vacuous witnesses; zero `sorry`, zero custom axioms).
- `verify.py`: PEP 723 exact rational + HiGHS MILP Offline Oracle verification (`records/verify_results.json`).
- `sim.py`: PEP 723 multi-seed (7 seeds, 95% bootstrap CI) synthetic analytical stress test with 3 negative controls and 15-config non-proportional $\pm 30\%$ sensitivity scan across all 4 policies (`records/sim_results.json`).
- `make_tables.py`: Auto-generates `tables/tables.tex` and `tables/tables.md` strictly from `records/*.json`.
- `paper.tex` / `paper.pdf`: Full manuscript (`fontenc` + `lmodern`, zero LaTeX warnings) with auto-generated tables.
- `VERIFICATION_AUDIT.md`, `ORIGINALITY_REVIEW.md`, `guide.zh.md`, `CHANGELOG.md`.

## Reproduce Everything (CPU Only)

```bash
# 1. Exact rational & MILP Oracle verification
python3 verify.py

# 2. Multi-seed synthetic stress test, negative controls & non-proportional scan
python3 sim.py

# 3. Regenerate paper tables strictly from records/*.json
python3 make_tables.py

# 4. Lean 4.14.0 kernel verification (zero warnings, standard axioms only)
cd lean
lake build -- -DwarningAsError=true
lake env lean -DwarningAsError=true Audit.lean
cd ..

# 5. Compile manuscript
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex

# 6. Verify checksums
sha256sum -c SHA256SUMS
```
