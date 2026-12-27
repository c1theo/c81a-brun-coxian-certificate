# Brun's Constant Upper Bound Certificate: $C_{81a} < 4151 / 2000 = 2.0755$

Exact rational certificate, mathematical proof (`PROOF.md`), and two algorithmically orthogonal zero-float pure Python 3 standard-library verifiers proving
$$
C_{81a} \le 2.075499391532 < \frac{4151}{2000} = 2.0755
$$
on the exact same external basis as `[Gu2026]`, `[Tir2026-81a]`, `[NW2026-81aU]`, `[Tir2026-81a-v2]`, and `[Col2026-81a]` (`[OAI26e]` Theorem 1.1 & Corollary 1.2, `[PT2018]` $C < 1.320324$ and $B(4 \cdot 10^{18}) \le 1.840518$, and Chaffin's corrected block counts on $[4 \cdot 10^{18}, 10^{19})$ giving $B_{\mathrm{rem}} \le 184158884967281558953693/10^{23}$ at $V = 43.399, h = 0.35$).

## Summary of Results

| Mode | Target | V1 (`fractions.Fraction`) | V2 (Pure-Int $2^{128}$) |
| --- | --- | --- | --- |
| **Record (`Cox3(1/8, 3, 7)`)** | **`4151/2000 = 2.0755`** | **`2.075499391532`** | **`2.075498594162`** |
| Prior control `[Col2026-81a]` (`Hypo(1, 5)`) | `415163/200000 = 2.075815` | `2.075590487202` | `2.075589841373` |
| Prior control `[Tir2026-81a-v2]` (`Exp(1)`) | `2076042/1000000 = 2.076042` | `2.075828239627` | `2.075827915656` |

## Key Mathematical Innovations

1. **Heavy-Tail 3-Exponential Coxian Survival Sieve Weight:** $W(x) = (2 e^{-x} + 25 e^{-3x} - 11 e^{-7x})/16$, satisfying $W(0) = 1$, $W'(0) = 0$, strict monotonicity $-W'(x) > 0$, $0 < W(x) \le 1$, and $0 \le U(x) \le 3 x W(x)$ by a one-line algebraic identity.
2. **One-Sided Parity-Split Nonnegative Abel Summation Weight-Sum Error Theorem:** Splits $E_W = E_W^+ - E_W^-$ by parity of $\omega(m)$ so every summand is strictly nonnegative (odd $\omega(m)$ via nonnegative $d$-factorization + Abel summation + Mean Value Theorem midpoint panel tightening; even $\omega(m) \ge 2$ via exact $\sum_{k \ge 2\text{ even}} e_k(u) \le \cosh(S) - 1$), retaining every slower decay rate $z^{-\alpha_{\mathrm{ev}}}, z^{-\alpha}$ explicitly inside the exact multi-exponent test function $F(v)$ for all $z \ge z_0$.
3. **Exact Separable Logarithmic Moments in $J_1, J_2, J_3$:** Evaluates $\log(d e) = 2\log z + \log x_1 + \log x_2$ directly via $\int_0^\infty t^p (\log t) e^{-\mu t}\,dt = \frac{p!}{\mu^{p+1}}(H_p - \gamma_E - \log\mu)$ and a 2-line strict-concavity total-variation proof, eliminating linear-tangent loss.
4. **Exact Coprime-to-210 4-Band $J_5$ Theorem:** Retains $(k, 210) = (r, 210) = 1$ in `[Gu2026, Eq. (24)]` across four disjoint $g$-bands with a panel-certified symmetric ceiling on $(a - 1/2)W + U/2$.
5. **Sign-Safe Concave $u_m^3$ Tangents ($x_0 < 2$) and Optimal $w_0$ Tangent:** Allows $x_{0,b} = 1.42, x_{0,r} = 1.10$ with exact monotonicity handling when $\alpha_0 < 0$, and optimizes $w_0 = 223/10$ in `[Gu2026, Eq. (15)]`.

## Independent Verification Commands

All verification commands run with pure Python 3 standard library and zero third-party dependencies (except the optional 110-digit `mpmath` cross-check):

```bash
python3 -B -O -I -S -W error verify_c81a_v2_v1.py
python3 -B -O -I -S -W error verify_c81a_v2_v2.py
python3 -B -O -I -S -W error audit_verifiers_ast.py
python3 -B -O -I -S -W error test_negative_controls.py
python3 -B -W error crosscheck_mpmath_100.py
```

## File Inventory

- `c81a_v2_certificate.json`: Exact rational witness and both unmodified prior-record positive controls.
- `verify_c81a_v2_v1.py`: Exact `fractions.Fraction` verifier (Machin $\pi$, `2^k`+atanh $\ln$, adaptive halving $\exp$, order-6 Euler-Maclaurin $\gamma_E$ at $M = 100$, $T = 6$ $\Gamma(1/3)$, `101/100` grid, `M_tail = 64`).
- `verify_c81a_v2_v2.py`: Independent pure-integer $2^{128}$ fixed-point verifier (`fractions` banned; Stormer $\pi$, 4x-sqrt $\ln(1+u)$, $2^6$-scaled $\exp$, order-4 Euler-Maclaurin $\gamma_E$ at $M = 160$, $T = 7$ $\Gamma(1/3)$, orthogonal `1009/1000` grid, `M_tail = 80`).
- `audit_verifiers_ast.py`: AST import whitelist, zero-shared-definition orthogonality, zero-float, zero-`/`, zero-`assert`, and LF/hygiene auditor.
- `test_negative_controls.py`: 34 hostile planted-error mutations rejected by both V1 and V2.
- `crosscheck_mpmath_100.py`: 110-digit `mpmath` primitive soundness and full 3-mode cross-check.
- `PROOF.md`, `LICENSE`, `CITATION.cff`, `SHA256SUMS.txt`.
