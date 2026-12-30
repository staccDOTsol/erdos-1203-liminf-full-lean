> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# erdos-1203-liminf-full-lean

Standalone, zero-import Lean 4 (`v4.37.1`) end-to-end formalization closing the analytic-to-arithmetic bridge for the sharpened asymptotic lower bounds on Erdos Problem #1203:

$$F(n) = \max_{k \ge 3} \omega(n + k) \cdot \frac{\log\log k}{\log k}$$

## Headline Theorems (`namespace Erdos1203LiminfFull`)

| Theorem | Axioms | Statement |
|---|---|---|
| `ln_div_self_strictDec` | **0 axioms** | Zero-calculus proof that `ln u / u` is strictly decreasing on `[e, +infinity)` |
| `ln_div_self_strictInc` | **0 axioms** | Zero-calculus proof that `ln u / u` is strictly increasing on `(0, e]` |
| `wM_ge_endpoint` | **0 axioms** | Unimodality corollary: for all `1 < a <= k <= b`, `w(a) <= w(k) ∨ w(b) <= w(k)` (no `15 < e^e < 16` bound needed) |
| `P6_beats_P9_by_over_10_pct` | **0 axioms** | Exact check `138401 * 110 < 152500 * 100` (`+10.24%` over published `1.38401`) and `4374 * 210 = 918540` |
| `P6_uniform_analytic` | std-3 | For all `k in [4, 60063]`, `61/40 = 1.525 < 7 * w(k)` inside any `LogExpModel` |
| `P4_uniform_analytic` | std-3 | For all `k in [6, 425]`, `743/500 = 1.486 < 5 * w(k)` inside any `LogExpModel` |
| `p6_omega_ge_7_above_threshold` | std-3 | Smooth-pair dichotomy for `P_6 = 30030` conditional only on Stormer bound `M13` |
| `p4_omega_ge_5_above_threshold` | std-3 | Smooth-pair dichotomy for `P_4 = 210` conditional only on Stormer bound `M7` |
| **`P6_liminf_bound_full`** | std-3 | **End-to-end:** for every `n > 30030 * M13`, `exists k in [4, 60063]` with `7 <= omega(n+k)` and **`61/40 < omega(n+k) * w(k)`** |
| **`P4_bound_full`** | std-3 | **End-to-end:** for every `n > 210 * M7` (classically `M7 = 4374`, `n > 918,540`), `exists k in [6, 425]` with `5 <= omega(n+k)` and **`743/500 < omega(n+k) * w(k)`** |

Standard Lean axioms: `[propext, Classical.choice, Quot.sound]`.

## Scope and Honesty Note

- `LogExpModel` is a structure parameter (not a Lean `axiom`), encapsulating the elementary real ordered-field and `(exp, ln)` laws plus the standard `2 * atanh` power-series bounds for `ln(p/q)`.
- The finiteness of consecutive `B`-smooth pairs `(m, m+1)` (Stormer 1897) is passed explicitly as the hypothesis `hstormer`. It is not axiomatized or hidden.
- Zero Mathlib, zero `Std`, `0` imports, `0` `set_option`, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `axiom`.

## Verification

```sh
lean -DautoImplicit=false Erdos1203LiminfFull.lean
sha256sum -c SHA256SUMS.txt
```

Author: Jarett Dunn (`@staccoverflow`). License: MIT.
