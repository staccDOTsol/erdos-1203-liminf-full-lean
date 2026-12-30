# Changelog

## 0.1.0 - 2026-12-29

- Initial standalone zero-import Lean 4 (`v4.37.1`) release of `Erdos1203LiminfFull.lean` (`1,469L`, `73,643B`, SHA-256 `faf954d62dca5d34f3c25ae6cbf4b95ee2e5967a31ddfded9485f01a2ac16c1b`).
- Closes the analytic-to-arithmetic bridge left separate in `Erdos1203Liminf.lean` by combining `LogExpModel` unimodality (`wM_ge_endpoint`, zero `15 < e^e < 16` bound needed), kernel-decidable `2 * atanh` certificates (`P6_uniform_analytic`, `P4_uniform_analytic`), and the smooth-pair dichotomy (`P6_liminf_bound_full`, `P4_bound_full`) inside one standalone file.
- `4/10` headline theorems depend on zero axioms; `6/10` depend strictly on `[propext, Classical.choice, Quot.sound]`.
- Verified with `lean -DautoImplicit=false` (`0` errors, `0` warnings).
