# Proof of the Upper Bound $C_{81a} < 4151 / 2000 = 2.0755$ for Brun's Constant

## 1. Main Theorem

Let $B_2 = C_{81a}$ denote Brun's constant, the sum of reciprocals of all twin prime pairs:
$$
C_{81a} = \sum_{\substack{p,\ p+2 \text{ both prime}}} \left(\frac{1}{p} + \frac{1}{p+2}\right),
$$
with both $(3, 5)$ and $(5, 7)$ counted once each.

**Theorem 1 (Heavy-Tail Coxian Survival Sieve and One-Sided Parity-Split Bound).**
On the exact same external basis as `[Gu2026]`, `[Tir2026-81a]`, `[NW2026-81aU]`, `[Tir2026-81a-v2]`, and `[Col2026-81a]` (the zero theorem of `[OAI26e]` Theorem 1.1 and Corollary 1.2 for $\zeta(s)$ and all primitive Dirichlet $L$-functions; the twin-prime constant upper bound $C < 1.320324$ and prefix $B(4 \cdot 10^{18}) \le 1.840518$ from `[PT2018]`; and Chaffin's corrected twin-prime block counts on $[4 \cdot 10^{18}, 10^{19})$ giving $B_{\mathrm{rem}} \le 184158884967281558953693 / 10^{23}$ at cutoff $V = 43.399$ and cubic ramp width $h = 0.35$),
$$
C_{81a} < \frac{4151}{2000} = 2.0755.
$$
Two algorithmically orthogonal zero-float, zero-`ast.Div`, zero-`assert` pure Python 3 standard-library verifiers certify:
- **V1 (Exact Rational `fractions.Fraction`):** $C_{81a} \le 2.075499391532 < 4151/2000$,
- **V2 (Pure-Integer $2^{128}$ Fixed-Point, `fractions` banned):** $C_{81a} \le 2.075498594162 < 4151/2000$.

This strictly improves `[Col2026-81a]` ($< 415163/200000 = 2.075815$, certified $2.075814702579$) by more than $3.15 \times 10^{-4}$, `[Tir2026-81a-v2]` ($< 2.076042$) by $> 5.42 \times 10^{-4}$, `[NW2026-81aU]` ($2.076091$) by $> 5.91 \times 10^{-4}$, and `[Gu2026]` ($2.076423$) by $> 9.23 \times 10^{-4}$. It is the first certified upper bound on Brun's constant below $2.0755$.

## 2. Five Structural Mathematical Improvements

### 2.1 Heavy-Tail 3-Exponential Coxian Survival Sieve Weight

In `[Col2026-81a]`, replacing `[Gu2026]`'s single exponential $e^{-x}$ with the two-stage hypoexponential survival weight $W_5(x) = (5 e^{-x} - e^{-5x})/4$ achieved flatness at the origin ($W'(0) = 0$) and improved the scale-invariant bulk figure of merit
$$
\mathrm{FOM}(W) := (2 I_1(W) - I_2(W)) - \frac{1}{4}\log Q_{\mathrm{bulk}}(W)
$$
from $1.17764$ to $1.20282$. Variational analysis of $\mathrm{FOM}(W)$ reveals that two-stage hypoexponential weights still decay too steeply at moderate-to-large $x$, inflating the derivative energy $U(x) = -x W'(x)$ inside $J_1$ and $J_3$. Introducing a heavier exponential tail alongside a flat origin produces a three-exponential Coxian survival weight:
$$
W(x) := c_1 e^{-x} + c_2 e^{-\lambda_2 x} - c_3 e^{-\lambda_3 x}, \qquad 1 < \lambda_2 < \lambda_3, \quad c_1, c_2, c_3 > 0,
$$
subject to $c_1 + c_2 - c_3 = 1$ and $c_1 + c_2 \lambda_2 - c_3 \lambda_3 = 0$. At our rational witness $(\lambda_1, \lambda_2, \lambda_3) = (1, 3, 7)$ with $c_1 = 1/8$, $c_2 = 25/16$, $c_3 = 11/16$:
$$
W(x) = \frac{2 e^{-x} + 25 e^{-3x} - 11 e^{-7x}}{16}.
$$
Four elementary algebraic properties hold unconditionally for all $x > 0$:
1. **Normalization and flatness at $0$:** $W(0) = (2 + 25 - 11)/16 = 1$ and $W'(0) = -(2 + 75 - 77)/16 = 0$.
2. **One-line strict monotonicity and positivity:**
   $$
   -W'(x) = \frac{2(e^{-x} - e^{-7x}) + 75(e^{-3x} - e^{-7x})}{16} > 0,
   $$
   hence $W(x)$ is strictly decreasing on $[0, \infty)$ with $0 < W(x) \le 1$, and $U(x) = -x W'(x) > 0$ on $(0, \infty)$.
3. **One-line ratio and exponential majorants:** Writing
   $$
   W(x) = \frac{2(e^{-x} - e^{-7x}) + 25(e^{-3x} - e^{-7x})}{16} + e^{-7x},
   $$
   comparing term-by-term with $-W'(x)$ immediately yields $-W'(x) < 3 W(x)$, hence $0 \le U(x) \le 3 x W(x)$ for all $x \ge 0$, and $W(x) \le (c_1 + c_2) e^{-x} = (27/16) e^{-x}$.
4. **Exact local matrix PSD and Gamma-pole nonpositivity:** Conjugating the local character matrix in `[Gu2026, Eq. (5)]` by $\operatorname{diag}(W(d/z))$ preserves positive semidefiniteness for every $N \ge 1$ and every $n$. By the Mean Value Theorem and $-W'(x) \le 3$, $W(1/z_0) \ge 1 - 3/z_0 > 0.9998 > 5/8 = 2\delta$, preserving Gamma-pole nonpositivity for all $N \ge 1$.

### 2.2 One-Sided Parity-Split Nonnegative Abel Summation Weight-Sum Error Theorem

Recall from `[Gu2026]` and `[Col2026-81a]` the exact Dirichlet convolution identity
$$
G_W(z) = b(\log z + A + I_W) + \sum_{\substack{k \ge 1 \\ (k, 210)=1}} g(k)\,E_W\!\left(\frac{k}{z}\right),
$$
where every $k$ with $g(k) \ne 0$ factors uniquely as $k = a m^2$ with $a, m \ge 1$ squarefree, $(a, m) = 1$, $(a m, 210) = 1$, and
$$
g(a m^2) = \frac{2^{\omega(a)}}{a\,\phi_2(a)} \cdot \frac{\mu(m)}{m\,\phi_2(m)}.
$$
Because $P_0$ requires only a **lower bound** on $G_W(z)$ and an **upper bound** on $G_{W^2}(z)$ for all $z \ge z_0$, we decompose $E_W(x) = E_W^+(x) - E_W^-(x)$ into its nonnegative positive and negative parts $E_W^\pm(x) := \max(\pm E_W(x), 0) \ge 0$ and split every $m > 1$ sum by the parity of $\omega(m)$:
- For the lower bound on $G_W(z)$ (`want_sign = -1`), we upper-bound $-\sum_k g(k) E_W(k/z)$:
  - $m = 1, a > 1$ has $g(a) > 0$, so $-g(a) E_W(a/z) \le g(a) E_W^-(a/z)$ (using $F_{m=1} = E_W^- \ge 0$);
  - $m > 1$ with odd $\omega(m)$ has $\mu(m) = -1$, so $-\mu(m) E_W(a m^2/z) \le E_W^+(a m^2/z)$ ($F_{\mathrm{odd}} = E_W^+ \ge 0$);
  - $m > 1$ with even $\omega(m) \ge 2$ has $\mu(m) = +1$, so $-\mu(m) E_W(a m^2/z) \le E_W^-(a m^2/z)$ ($F_{\mathrm{ev}} = E_W^- \ge 0$).
- For the upper bound on $G_{W^2}(z)$ (`want_sign = +1`), we upper-bound $+\sum_k g(k) E_{W^2}(k/z)$ with the exact mirror roles: $F_{m=1} = E_{W^2}^+ \ge 0$, $F_{\mathrm{odd}} = E_{W^2}^- \ge 0$, and $F_{\mathrm{ev}} = E_{W^2}^+ \ge 0$.

Every summand is now **pointwise nonnegative**, making all subsequent monotonicity steps unconditionally sound for all $z \ge z_0$:
1. **Nonnegative $d$-factorization and Abel summation on odd $\omega(m)$ ($a \in S_a = \{1\} \cup \{p \le P_a\}$):** Because $F_{\mathrm{odd}} \ge 0$, substituting $\frac{\mu^2(m)}{m\,\phi_2(m)} = \frac{\mu^2(m)}{m^2}\sum_{d \mid m}\frac{2^{\omega(d)}}{\phi_2(d)}$ and dropping odd-$\omega$, squarefree, and $(r, a d) = 1$ constraints gives
   $$
   \sum_{\substack{m > 1\text{ sqf},\, \mu(m) = -1 \\ (m, 210 a)=1}} \frac{F_{\mathrm{odd}}(a m^2 / z)}{m\,\phi_2(m)} \le \sum_{(d, 210)=1} \frac{\mu^2(d)\,2^{\omega(d)}}{d^2 \phi_2(d)} \sum_{(r, 210)=1} \frac{F_{\mathrm{odd}}(a d^2 r^2 / z)}{r^2}.
   $$
   With $g_{\mathrm{odd}}(t) := F_{\mathrm{odd}}(t^2)/t^2 \ge 0$ and $Y = \sqrt{z}/(\sqrt{a}\,d)$, exact Abel summation against $E_{210}(x) = N_{210}(x) - D x$ ($|E_{210}(x)| \le B_{\mathrm{dec}} = 53/35$, $E_{210}(0) = 0$) yields
   $$
   Y^{-2}\sum_{(r, 210)=1} g_{\mathrm{odd}}\!\left(\frac{r}{Y}\right) \le \frac{D}{Y}\int_0^\infty g_{\mathrm{odd}}(t)\,dt + \frac{B_{\mathrm{dec}}}{Y^2}\,\mathrm{TV}(g_{\mathrm{odd}}),
   $$
   paired on $d > P_d$ with $\min(A_1 + A_2, B_0) \le A_1 + \sqrt{A_2 B_0}$ using $B_0 = C_{1/4}^{\mathrm{odd}} \zeta_{210}(3/2) Y^{-1/2}$ (so every term decays as $z^{-1/2}$, $z^{-1}$, or $z^{-5/8}$, all $\ge 1/2$). Both verifiers certify $E_W(t^2) > 0$ strictly on $[t_{\mathrm{end}}, \infty)$ (hence $E_W^-(t^2) \equiv 0$ on $[t_{\mathrm{end}}, \infty)$), compute $E_W$ panels via the 8-divisor derivative identity
   $$
   x E'_0(x) = \sum_{j \mid 105} \frac{\mu(j)}{j}\,(j x) E'_2(j x), \qquad u E'_2(u) = \frac{1}{2}\!\left(1 - \frac{u}{\sinh u}\right),
   $$
   tightened on each panel $[a_l, a_r]$ by the Mean Value Theorem around $a_m = (a_l + a_r)/2$, and apply 1-Lipschitzness of $x \mapsto \max(\pm x, 0)$ (setting panel TV to $0$ wherever the certified panel enclosure excludes the active sign).
2. **Exact $\cosh(S) - 1$ bound on even $\omega(m) \ge 2$ ($a \in S_a$):** For any nonnegative prime weights $u_p = p^{-(1 - 2\alpha_{\mathrm{ev}})}/(p - 2)$ with certified upper sum $S_{\mathrm{hi}} \ge \sum_{p \ge 11} u_p$, every elementary symmetric sum satisfies $e_k(u) \le S_{\mathrm{hi}}^k / k!$, hence
   $$
   \sum_{\substack{m > 1\text{ sqf},\, \omega(m)\ge 2\text{ even} \\ (m, 210)=1}} \prod_{p \mid m} u_p = \sum_{k \ge 2\text{ even}} e_k(u) \le \sum_{k \ge 2\text{ even}} \frac{S_{\mathrm{hi}}^k}{k!} = \frac{e^{S_{\mathrm{hi}}} + e^{-S_{\mathrm{hi}}}}{2} - 1,
   $$
   contributing $C_{\mathrm{ev}} z^{-\alpha_{\mathrm{ev}}}$ with its exact decay exponent $\alpha_{\mathrm{ev}} \in (0, 1/2)$ retained explicitly for all $z \ge z_0$.
3. **Explicit multi-exponent tail and exact test function $F(v)$:** All $m > 1, a \notin S_a$ terms are bounded with exact parity weighting $(C_\alpha^{\mathrm{odd}} (\prod(1 + u_p) - 1) + \max(0, C_\alpha^{\mathrm{ev}} - C_\alpha^{\mathrm{odd}})(\cosh(S_\alpha) - 1)) S_{a,\mathrm{rem}} z^{-\alpha}$ and retained explicitly as $C_{\mathrm{tail}} z^{-\alpha}$ for all $z \ge z_0$. Setting $z(v) = z_0 e^{(v - V)/4}$, $r_h = 1/8$, $r_{e,1} = \alpha_{\mathrm{ev},1}/4$, $r_{e,2} = \alpha_{\mathrm{ev},2}/4$, $r_t = \alpha/4$, and noting that the Section 2 prime-divisibility tail satisfies $(n - 2)/z(v) \ge 10^{10} e^{(v - V)/2} \ge 100 + (v - V)$ so $2 c_{\mathrm{pos}}(1 + z(v)) e^{-(n - 2)/z(v)} \le 10^{-10} b e^{-(v - V)/8}$, convexity of $x \mapsto (1 - x)^{-2} - 1$ on $[0, u_{\mathrm{tot}}]$ certifies the explicit test function
   $$
   F(v) := \frac{1 + E(v)}{v\,(v + \eta_0)^2}, \qquad E(v) := \frac{V + \eta_0}{v + \eta_0}\left(\epsilon_h e^{-r_h(v - V)} + \epsilon_e e^{-r_{e,1}(v - V)} + \epsilon_t e^{-r_t(v - V)}\right),
   $$
   with $0 \le E(v) \le \epsilon_{\mathrm{tot}} = (1 - u_{\mathrm{tot}})^{-2} - 1$, $\rho(v) = F'(v)/F(v) \ge -1/V - 2/(V + \eta_0) - (1/(V + \eta_0) + 1/8)\epsilon_{\mathrm{tot}}$, and $\rho'(v) \le 1/V^2 + 2/(V + \eta_0)^2 + (2/(V + \eta_0)^2 + 1/(4(V + \eta_0)) + 1/64)\epsilon_{\mathrm{tot}}$. Both $P_0$ and $\mathcal{B}$ use this exact $F(v)$, with $P_0$ integrated via exact monotone decreasing panels on $[V, V + h]$ ($M_{\mathrm{ramp}} = 64$) and $[V + h, \infty)$ ($M_{\mathrm{tail}} = 64$ in V1; $M_{\mathrm{tail}} = 80$ in V2).

### 2.3 Exact Separable Logarithmic Moments in $J_1, J_2, J_3$

Instead of replacing $\log(d e) = 2\log z + \log x_1 + \log x_2$ ($x_1 = d/z, x_2 = e/z$) by the linear tangent $2\log(x_1/2) + 2(x_1 + x_2)/x_1 - 2$, we retain $\log x_1 + \log x_2$ directly:
$$
\log(d e) + c_{16} = u\left(\frac{1}{2} - q_{\mathrm{exact}} y\right) + \log x_1 + \log x_2, \qquad q_{\mathrm{exact}} = \frac{c}{2} - 2\log t - c_{16}.
$$
Every 1D basis product $\phi(t) = t^p e^{-\mu t}$ has exact closed-form logarithmic integral
$$
\int_0^\infty t^p (\log t) e^{-\mu t}\,dt = \frac{p!}{\mu^{p+1}}\big(H_p - \gamma_E - \log \mu\big),
$$
with $\gamma_E$ certified from scratch via independent Euler-Maclaurin expansions (order-6 at $M = 100$ in V1; order-4 at $M = 160$ in V2). For the 1D Abel discrepancy:
- For $p \ge 1$, the derivative of $\eta(t) = t^p (\log t) e^{-\mu t}$ is $t^{p-1} e^{-\mu t} h(t)$ with $h(t) = 1 + (p - \mu t)\log t$. Since $h''(t) = -p/t^2 - \mu/t < 0$ on $(0, \infty)$, $h$ is strictly concave and $\eta$ has exactly one negative minimum $m_-$ on $(0, 1)$ and one positive maximum $m_+$ on $(1, \infty)$. Using $-\log t \le \frac{2}{e} t^{-1/2}$ on $(0, 1)$ and $\log t \le t$ on $(1, \infty)$ gives the closed-form bound
  $$
  \mathrm{TV}(\eta) = 2|m_-| + 2 m_+ \le \frac{4}{e}\left(\frac{p - 1/2}{e \mu}\right)^{p - 1/2} + 2\left(\frac{p + 1}{e \mu}\right)^{p + 1}.
  $$
- For $p = 0$ ($f = g = W, r = 0$), splitting at $t = 1$: on $(0, 1]$, $(-\log t) W(t)^2$ is strictly decreasing from $+\infty$ to $0$, so Abel summation yields an upper error at most $(D + B_{\mathrm{dec}}\log z_0)/(D z_0)$; on $[1, \infty)$, each $(\log t) e^{-\mu t}$ has peak $\le 1/(e \mu)$ and $\mathrm{TV} \le 2/(e \mu)$.
- Whenever a certified upper bound $L_{\mathrm{hi}}[r] < 0$ multiplies the complementary moment, we rigorously multiply by the certified **lower** bound $M_{\mathrm{lo}} \ge 0$ (and by $M_{\mathrm{hi}}$ whenever $L_{\mathrm{hi}}[r] \ge 0$).

### 2.4 Exact Coprime-to-210 4-Band Prime-Sum $J_5$ Theorem

In `[Gu2026, Eq. (24)]`, writing $d = g k, e = g r$ with $g = (d, e)$, all three variables $g, k, r$ are squarefree and coprime to $210$. Retaining $(k, 210) = (r, 210) = 1$ yields, for every $s = g/z \le s_{\max}$ and every positive term $e^{-\lambda x}$ of $W$:
- For $i = 0$ ($u^{-2/3} e^{-\lambda u}$ strictly decreasing): splitting $k = 1$ and $k \ge 11$ with exact $E_{210}(10) = -9/7$ gives
  $$
  s\sum_{\substack{k \ge 1 \\ (k, 210)=1}} (s k)^{-2/3} e^{-\lambda s k} \le \frac{D\,\Gamma(1/3)}{\lambda^{1/3}} + \left(1 + \frac{14}{5}\cdot 10^{-2/3}\right) s_{\max}^{1/3}.
  $$
- For $i \ge 1$ ($u^{i - 2/3} e^{-\lambda u}$ unimodal with peak $P_{i, \lambda} = ((i - 2/3)/(e \lambda))^{i - 2/3}$): exact 1D layer-cake gives
  $$
  s\sum_{\substack{k \ge 1 \\ (k, 210)=1}} (s k)^{i - 2/3} e^{-\lambda s k} \le \frac{D\,\Gamma(i + 1/3)}{\lambda^{i + 1/3}} + J_0 s_{\max} P_{i, \lambda}.
  $$
Partitioning $(g, 210) = 1$ into four disjoint bands ($g = 1$; $11 \le g \le 100$ summed explicitly; $101 \le g \le 4000$ bounded via $s_{\max} = 4000/z_0$ capped by Gu's uniform bound; and $g > 4000$ bounded by the exact Abel tail $3 D \cdot 4000^{-1/3} + B_{\mathrm{dec}}\cdot 4000^{-4/3}$), together with the symmetric panel-certified ceiling $\sup_{x \ge 0}(a - \tfrac{1}{2})W(x) + \tfrac{1}{2} U(x)$ (since $W_1 W_2 \le (W_1 + W_2)/2$ for $W \in (0, 1]$), reduces $J_5$ by more than $4\times$ relative to `[Col2026-81a]` even for the higher-rate Coxian weight.

### 2.5 Sign-Safe Concave $u_m^3$ Tangents ($x_0 < 2$) and Optimal $\Re\psi(1/4 + i y / 2)$ Tangent $w_0$

1. Because $\frac{d^2}{ds^2}(u + 4\log(s/2))^3 = -\frac{12}{s^2} u_m(u_m - 8) < 0$ holds whenever $u_m \ge \ell_0 > 8$, any positive rational tangent point $x_0 > 0$ satisfying $U + 4\log(x_0/2) \ge 8$ and $1 + 3\alpha_0/U > 0$ is valid, including $x_{0,b} = 1.42 < 2$ and $x_{0,r} = 1.10 < 2$ ($\alpha_0 < 0$). When $\alpha_0 < 0$, $A_0(1/u) = 1 + \alpha_0/u$ increases with $u$, so both verifiers explicitly take $\sup_{u \ge U} A_0(1/u) = 1$ on $[U, \infty)$, $\sup_{u \in [U, U+h]} A_0(1/u) = 1 + \alpha_0/(U + h)$, and $\inf_{u \in [U, U+h]} A_0(1/u) = 1 + \alpha_0/U$, while $A_0(1/u)^2/u$ remains decreasing since $1 + 3\alpha_0/U > 0$.
2. Optimizing the concavity tangent point $w_0 > 25/16$ in `[Gu2026, Eq. (15)]` gives
   $$
   \Re\psi\!\left(\tfrac{1}{4} + \tfrac{i y}{2}\right) \le \frac{1}{2}\log w_0 + \frac{25/16 - w_0}{2 w_0} + \frac{4}{75} + \frac{y^2}{8 w_0},
   $$
   cutting $J_4$ in half at $w_0 = 223/10 = 22.3$.

## 3. Certified Numerical Breakdown

With $W(x) = (2 e^{-x} + 25 e^{-3x} - 11 e^{-7x})/16$, $t = 456/1000$, $a = 5665/10000$, $B_0 = 12/100$, $x_{0,b} = 142/100$, $x_{0,r} = 110/100$, and $w_0 = 223/10$:

| Component | V1 (Exact `Fraction`) | V2 (Pure-Int $2^{128}$) |
| --- | --- | --- |
| $B_{\mathrm{rem}}$ | `1.841588849673` | `1.841588849673` |
| $I_+(W)$ / $C_{1/2}^{(1)}, C_{\mathrm{ev}}^{(1)}, C_{\mathrm{tail}}^{(1)}$ | `0.33663930` / `0.8051, 0.00442, 0.02950` | `0.33628849` / `0.8015, 0.00442, 0.02947` |
| $I_-(W^2)$ / $C_{1/2}^{(2)}, C_{\mathrm{ev}}^{(2)}, C_{\mathrm{tail}}^{(2)}$ | `0.31162371` / `1.3634, 0.03210, 0.05931` | `0.31100345` / `1.3462, 0.03210, 0.05926` |
| Main term $P_0$ | `0.228972441480` | `0.228971666118` |
| First factor $\mathcal{A}$ | `0.00013987118587` | `0.00013987118587` |
| $J_1$ (bulk, exact log) | `0.00000025326004` | `0.00000025325788` |
| $J_2$ (shift, exact log) | `0.00000000818082` | `0.00000000818075` |
| $J_3$ (ramp, exact log) | `0.00000007105941` | `0.00000007105880` |
| $J_4$ (archimedean, $w_0=22.3$) | `0.00000000489434` | `0.00000000489429` |
| $J_5$ (coprime-210 4-band) | `0.00000000421685` | `0.00000000421668` |
| $J_6$ (conductor-1 pole) | `0.00000000032834` | `0.00000000032834` |
| Second factor $\mathcal{B}$ | `0.00000034193977` | `0.00000034193672` |
| Zero sum $8\delta F_0\sqrt{\mathcal{A}\mathcal{B}}$ | `0.004938100379` | `0.004938078372` |
| **Total certified upper bound** | **`2.075499391532`** | **`2.075498594162`** |
| **Certified rational target** | **`4151 / 2000 = 2.0755`** | **`4151 / 2000 = 2.0755`** |
| **Certified margin** | **`> 6.084e-7`** | **`> 1.4058e-6`** |

Both verifiers also replay two unmodified prior-record positive controls:
- **`[Col2026-81a]` (`Hypo(1, 5)`):** V1 certifies `2.075590487202 < 415163/200000 = 2.075815`; V2 certifies `2.075589841373 < 415163/200000`.
- **`[Tir2026-81a-v2]` (`Exp(1)`):** V1 certifies `2.075828239627 < 1038021/500000 = 2.076042`; V2 certifies `2.075827915656 < 2076042/1000000`.
