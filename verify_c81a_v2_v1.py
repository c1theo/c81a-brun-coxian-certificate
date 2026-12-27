#!/usr/bin/env python3
"""
Verifier V1 (Exact Rational Interval Arithmetic via fractions.Fraction)
for Brun's constant upper bound C_81a < 4151 / 2000 = 2.0755.

Zero floating-point literals, zero ast.Div ('/'), zero assert statements,
pure Python 3 standard library runnable under `python3 -B -O -I -S`.
"""
from __future__ import annotations

import json
import pathlib
import sys
import time
from fractions import Fraction as Q


def v1_require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def v1_q_div(a: Q, b: Q) -> Q:
    v1_require(b != 0, "division by zero")
    return Q(a.numerator * b.denominator, a.denominator * b.numerator)


def v1_q_abs(a: Q) -> Q:
    return -a if a < 0 else a


def v1_round_dn(x: Q, scale: int) -> Q:
    return Q((x.numerator * scale) // x.denominator, scale)


def v1_round_up(x: Q, scale: int) -> Q:
    return Q(-((-x.numerator * scale) // x.denominator), scale)


def v1_fmt_floor(x: Q, digits: int) -> str:
    if x < 0:
        return "-" + v1_fmt_ceil(-x, digits)
    p10 = 10 ** digits
    scaled = (x.numerator * p10) // x.denominator
    return f"{scaled // p10}.{scaled % p10:0{digits}d}"


def v1_fmt_ceil(x: Q, digits: int) -> str:
    if x < 0:
        return "-" + v1_fmt_floor(-x, digits)
    p10 = 10 ** digits
    scaled = (x.numerator * p10 + x.denominator - 1) // x.denominator
    return f"{scaled // p10}.{scaled % p10:0{digits}d}"


def v1_parse_rat(pair: object, name: str) -> Q:
    v1_require(isinstance(pair, list) and len(pair) == 2, f"{name} must be [num, den]")
    num, den = pair[0], pair[1]
    v1_require(
        type(num) is int and type(den) is int and den > 0,
        f"{name} must be [int, positive_int]",
    )
    return Q(num, den)


def v1_parse_rat_list(lst: object, name: str) -> list[Q]:
    v1_require(isinstance(lst, list) and len(lst) >= 1, f"{name} must be a non-empty list")
    return [v1_parse_rat(item, f"{name}[{i}]") for i, item in enumerate(lst)]


def v1_load_json_strict(path: pathlib.Path) -> dict:
    def reject_float(s: str) -> None:
        raise ValueError(f"float literal forbidden in JSON: {s}")

    def reject_const(s: str) -> None:
        raise ValueError(f"non-finite JSON constant forbidden: {s}")

    def reject_dups(pairs: list[tuple[str, object]]) -> dict:
        out: dict = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"duplicate JSON key: {k}")
            out[k] = v
        return out

    raw = path.read_text(encoding="utf-8")
    obj = json.loads(
        raw,
        parse_float=reject_float,
        parse_constant=reject_const,
        object_pairs_hook=reject_dups,
    )
    v1_require(isinstance(obj, dict), "top-level JSON must be an object")
    return obj


def v1_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def v1_isqrt_floor(n: int) -> int:
    v1_require(n >= 0, "isqrt_floor domain error")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def v1_isqrt_ceil(n: int) -> int:
    r = v1_isqrt_floor(n)
    return r if r * r == n else r + 1


def v1_iroot_floor(n: int, k: int) -> int:
    v1_require(n >= 0 and k >= 1, "iroot_floor domain error")
    if n < 2 or k == 1:
        return n
    if k == 2:
        return v1_isqrt_floor(n)
    lo = 1
    hi = 1 << ((n.bit_length() + k - 1) // k)
    while lo < hi:
        mid = (lo + hi + 1) >> 1
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def v1_root_iv(x: Q, k: int, scale: int = 10 ** 14) -> tuple[Q, Q]:
    v1_require(x > 0 and k >= 1, "root_iv domain error")
    sk = scale ** k
    nf = (x.numerator * sk) // x.denominator
    nc = (x.numerator * sk + x.denominator - 1) // x.denominator
    rl = v1_iroot_floor(nf, k)
    rh = v1_iroot_floor(nc, k)
    if rh ** k < nc:
        rh += 1
    lo = Q(rl, scale)
    hi = Q(rh, scale)
    v1_require(lo ** k <= x <= hi ** k, "root_iv soundness failure")
    return lo, hi


def v1_pow_rat_iv(x: Q, p: int, q: int, scale: int = 10 ** 12) -> tuple[Q, Q]:
    v1_require(x > 0 and q >= 1, "pow_rat_iv domain error")
    if p == 0:
        return Q(1, 1), Q(1, 1)
    if p < 0:
        lp, hp = v1_pow_rat_iv(x, -p, q, scale=scale)
        return v1_round_dn(v1_q_div(Q(1, 1), hp), scale), v1_round_up(v1_q_div(Q(1, 1), lp), scale)
    g = v1_gcd(p, q)
    p //= g
    q //= g
    if q == 1:
        val = x ** p
        return v1_round_dn(val, scale), v1_round_up(val, scale)
    return v1_root_iv(x ** p, q, scale=scale)


def v1_fact(n: int) -> int:
    acc = 1
    for i in range(2, n + 1):
        acc *= i
    return acc


def v1_comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def v1_log_iv(x: Q, terms: int = 18, scale: int = 10 ** 18) -> tuple[Q, Q]:
    """Rigorous rational enclosure [lo, hi] of ln(x) for x > 0 via 2^k scaling and atanh."""
    v1_require(x > 0, "log_iv requires x > 0")
    k = 0
    m = x
    two = Q(2, 1)
    one = Q(1, 1)
    while m >= two:
        m = v1_q_div(m, two)
        k += 1
    while m < one:
        m = m * two
        k -= 1
    work = scale * 100

    def atanh2_iv(u: Q) -> tuple[Q, Q]:
        w = v1_q_div(u - one, u + one)
        wl = v1_round_dn(w, work)
        wh = v1_round_up(w, work)

        def eval_bound(wb: Q, is_hi: bool) -> Q:
            v1_require(Q(0, 1) <= wb < one, "atanh domain error")
            wb2 = v1_round_up(wb * wb, work) if is_hi else v1_round_dn(wb * wb, work)
            wp = wb
            s_acc = Q(0, 1)
            for j in range(terms):
                t_j = v1_q_div(wp, Q(2 * j + 1, 1))
                s_acc = s_acc + (v1_round_up(t_j, work) if is_hi else v1_round_dn(t_j, work))
                wp = v1_round_up(wp * wb2, work) if is_hi else v1_round_dn(wp * wb2, work)
            if is_hi:
                rem = v1_q_div(wp, Q(2 * terms + 1, 1) * (one - wb2))
                return two * (s_acc + v1_round_up(rem, work))
            return two * s_acc

        return eval_bound(wl, False), eval_bound(wh, True)

    lm_lo, lm_hi = atanh2_iv(m)
    if k == 0:
        return v1_round_dn(lm_lo, scale), v1_round_up(lm_hi, scale)
    l2_lo, l2_hi = atanh2_iv(two)
    if k > 0:
        lo = lm_lo + Q(k, 1) * l2_lo
        hi = lm_hi + Q(k, 1) * l2_hi
    else:
        lo = lm_lo + Q(k, 1) * l2_hi
        hi = lm_hi + Q(k, 1) * l2_lo
    return v1_round_dn(lo, scale), v1_round_up(hi, scale)


def v1_exp_iv(x: Q, terms: int = 16, scale: int = 10 ** 18) -> tuple[Q, Q]:
    """Rigorous rational enclosure [lo, hi] of exp(x) via argument halving and Taylor series."""
    if x < 0:
        lp, hp = v1_exp_iv(-x, terms=terms, scale=scale)
        return v1_round_dn(v1_q_div(Q(1, 1), hp), scale), v1_round_up(v1_q_div(Q(1, 1), lp), scale)
    if x == 0:
        return Q(1, 1), Q(1, 1)
    halvings = 0
    y = x
    while y > Q(1, 2):
        y = v1_q_div(y, Q(2, 1))
        halvings += 1
    work = scale * 100
    yl = v1_round_dn(y, work)
    yh = v1_round_up(y, work)
    sl = Q(1, 1)
    sh = Q(1, 1)
    tpl = Q(1, 1)
    tph = Q(1, 1)
    for j in range(1, terms + 1):
        tpl = v1_round_dn(v1_q_div(tpl * yl, Q(j, 1)), work)
        tph = v1_round_up(v1_q_div(tph * yh, Q(j, 1)), work)
        sl = sl + tpl
        sh = sh + tph
    next_t = v1_round_up(v1_q_div(tph * yh, Q(terms + 1, 1)), work)
    lo = sl
    hi = sh + Q(2, 1) * next_t
    for _ in range(halvings):
        lo = v1_round_dn(lo * lo, work)
        hi = v1_round_up(hi * hi, work)
    return v1_round_dn(lo, scale), v1_round_up(hi, scale)


def v1_pi_iv(scale: int = 10 ** 18) -> tuple[Q, Q]:
    """Machin formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    def atan_inv_iv(m: int, n_terms: int) -> tuple[Q, Q]:
        m2 = m * m
        s = Q(0, 1)
        p = m
        for j in range(n_terms):
            term = Q(1, (2 * j + 1) * p)
            if j % 2 == 0:
                s = s + term
            else:
                s = s - term
            p *= m2
        nxt = Q(1, (2 * n_terms + 1) * p)
        if n_terms % 2 == 0:
            return s, s + nxt
        return s - nxt, s

    a5_lo, a5_hi = atan_inv_iv(5, 18)
    a239_lo, a239_hi = atan_inv_iv(239, 8)
    lo = Q(16, 1) * a5_lo - Q(4, 1) * a239_hi
    hi = Q(16, 1) * a5_hi - Q(4, 1) * a239_lo
    return v1_round_dn(lo, scale), v1_round_up(hi, scale)


def v1_euler_gamma_iv(M: int = 100, scale: int = 10 ** 14) -> tuple[Q, Q]:
    """
    Rigorous Euler-Maclaurin enclosure of Euler-Mascheroni constant gamma_E:
      gamma_E = H_M - ln(M) - 1/(2M) + 1/(12 M^2) - 1/(120 M^4) + R_6(M),
      with 0 < R_6(M) < 1/(252 M^6).
    """
    v1_require(M >= 20, "M too small for Euler-Maclaurin")
    hm = Q(0, 1)
    for k in range(1, M + 1):
        hm = hm + Q(1, k)
    ln_lo, ln_hi = v1_log_iv(Q(M, 1), terms=20, scale=10 ** 18)
    corr = -Q(1, 2 * M) + Q(1, 12 * M * M) - Q(1, 120 * (M ** 4))
    rem_hi = Q(1, 252 * (M ** 6))
    lo = hm - ln_hi + corr
    hi = hm - ln_lo + corr + rem_hi
    return v1_round_dn(lo, scale), v1_round_up(hi, scale)


def v1_e2_iv(s: Q, cache: dict[Q, tuple[Q, Q]] | None = None) -> tuple[Q, Q]:
    """Enclosure of E_2(s) = (1/2) * ln((s/2) * coth(s/2)) for s > 0."""
    if cache is not None and s in cache:
        return cache[s]
    v1_require(s > 0, "e2_iv requires s > 0")
    if s <= Q(1, 100):
        res = (Q(0, 1), v1_q_div(s * s, Q(24, 1)))
    elif s >= Q(40, 1):
        ln_lo, ln_hi = v1_log_iv(v1_q_div(s, Q(2, 1)), terms=14, scale=10 ** 14)
        res = (
            v1_round_dn(v1_q_div(ln_lo, Q(2, 1)), 10 ** 12),
            v1_round_up(v1_q_div(ln_hi + Q(1, 10 ** 15), Q(2, 1)), 10 ** 12),
        )
    else:
        es_lo, es_hi = v1_exp_iv(s, terms=14, scale=10 ** 14)
        coth_lo = Q(1, 1) + v1_q_div(Q(2, 1), es_hi - Q(1, 1))
        coth_hi = Q(1, 1) + v1_q_div(Q(2, 1), es_lo - Q(1, 1))
        half_s = v1_q_div(s, Q(2, 1))
        ln_lo = v1_log_iv(half_s * coth_lo, terms=14, scale=10 ** 14)[0]
        ln_hi = v1_log_iv(half_s * coth_hi, terms=14, scale=10 ** 14)[1]
        res = (v1_round_dn(v1_q_div(ln_lo, Q(2, 1)), 10 ** 12), v1_round_up(v1_q_div(ln_hi, Q(2, 1)), 10 ** 12))
    if cache is not None:
        cache[s] = res
    return res


def v1_ue2p_iv(s: Q, cache: dict[Q, tuple[Q, Q]] | None = None) -> tuple[Q, Q]:
    """
    Enclosure of u*E_2'(u) = (1/2) * (1 - u / sinh(u)) for u > 0 (strictly increasing on (0, inf)).
    Since sinh(u) = (e^u - e^(-u))/2 = u + u^3/6 + u^5/120 + ...,
      u^2/12 - 7*u^4/720 <= u*E_2'(u) <= u^2/12   for all u > 0.
    """
    if cache is not None and s in cache:
        return cache[s]
    v1_require(s > 0, "ue2p_iv requires s > 0")
    one = Q(1, 1)
    two = Q(2, 1)
    if s <= Q(1, 20):
        s2 = s * s
        s4 = s2 * s2
        lo = v1_q_div(s2, Q(12, 1)) - v1_q_div(Q(7, 1) * s4, Q(720, 1))
        hi = v1_q_div(s2, Q(12, 1))
        res = (v1_round_dn(lo, 10 ** 12), v1_round_up(hi, 10 ** 12))
    elif s >= Q(40, 1):
        es_lo = v1_exp_iv(s, terms=14, scale=10 ** 14)[0]
        # 2*s / (e^s - e^(-s)) <= 2*s / (e^s - 1)
        ratio_hi = v1_q_div(two * s, es_lo - one)
        res = (v1_round_dn(v1_q_div(one - ratio_hi, two), 10 ** 12), Q(1, 2))
    else:
        es_lo, es_hi = v1_exp_iv(s, terms=14, scale=10 ** 14)
        em_lo = v1_q_div(one, es_hi)
        em_hi = v1_q_div(one, es_lo)
        # sinh(s) = (e^s - e^(-s))/2 in [(es_lo - em_hi)/2, (es_hi - em_lo)/2]
        sh2_lo = es_lo - em_hi
        sh2_hi = es_hi - em_lo
        v1_require(sh2_lo > 0, "sinh(s) lower bound nonpositive")
        lo = v1_q_div(one - v1_q_div(two * s, sh2_lo), two)
        hi = v1_q_div(one - v1_q_div(two * s, sh2_hi), two)
        res = (v1_round_dn(lo, 10 ** 12), v1_round_up(hi, 10 ** 12))
    if cache is not None:
        cache[s] = res
    return res


def v1_mod210_discrepancy() -> tuple[Q, Q]:
    """Exact exhaustive verification over residues mod 210: B_dec = 53/35, J_0 = 106/35."""
    D = Q(8, 35)
    cnt = 0
    min_e = Q(0, 1)
    max_e = Q(0, 1)
    for r in range(1, 211):
        e_before = Q(cnt, 1) - D * Q(r, 1)
        if e_before < min_e:
            min_e = e_before
        if e_before > max_e:
            max_e = e_before
        if v1_gcd(r, 210) == 1:
            cnt += 1
        e_after = Q(cnt, 1) - D * Q(r, 1)
        if e_after < min_e:
            min_e = e_after
        if e_after > max_e:
            max_e = e_after
    v1_require(cnt == 48, "phi(210) must equal 48")
    B_dec = max(v1_q_abs(min_e), v1_q_abs(max_e))
    J_0 = max_e - min_e
    v1_require(B_dec == Q(53, 35) and J_0 == Q(106, 35), "unexpected mod-210 discrepancy")
    return B_dec, J_0


def v1_gamma_one_third_hi() -> Q:
    """Rigorous rational upper bound on Gamma(1/3) splitting at T = 6."""
    T = Q(6, 1)
    t13_lo, t13_hi = v1_root_iv(T, 3, scale=10 ** 12)
    s_hi = Q(0, 1)
    tp = Q(1, 1)
    fact = 1
    for k in range(31):
        if k > 0:
            tp = tp * T
            fact *= k
        coef = v1_q_div(tp, Q(fact, 1) * (Q(k, 1) + Q(1, 3)))
        if k % 2 == 0:
            s_hi = s_hi + coef * t13_hi
        else:
            s_hi = s_hi - coef * t13_lo
    em6_hi = v1_exp_iv(Q(-6, 1), terms=16)[1]
    tail_hi = v1_q_div(em6_hi, t13_lo * t13_lo)
    return v1_round_up(s_hi + tail_hi, 10 ** 10)


def v1_zeta_210_hi(p_num: int, p_den: int, N_sum: int = 100) -> Q:
    sig = Q(p_num, p_den)
    v1_require(sig > Q(1, 1), "zeta_210_hi requires s > 1")
    s_hi = Q(0, 1)
    for n in range(1, N_sum + 1):
        s_hi = s_hi + v1_pow_rat_iv(Q(n, 1), -p_num, p_den, scale=10 ** 10)[1]
    n_half = Q(2 * N_sum + 1, 2)
    tail_hi = v1_q_div(v1_pow_rat_iv(n_half, p_den - p_num, p_den, scale=10 ** 10)[1], sig - Q(1, 1))
    z_hi = v1_round_up(s_hi + tail_hi, 10 ** 10)
    prod210 = Q(1, 1)
    for pr in (2, 3, 5, 7):
        pr_lo = v1_pow_rat_iv(Q(pr, 1), -p_num, p_den, scale=10 ** 10)[0]
        prod210 = prod210 * (Q(1, 1) - pr_lo)
    return v1_round_up(z_hi * prod210, 10 ** 10)


def v1_e0_interval_on(al: Q, ar: Q, A_lo: Q, A_hi: Q, e2_cache: dict[Q, tuple[Q, Q]]) -> tuple[Q, Q]:
    """Rigorous signed interval [lo, hi] enclosing E_0(x) for ALL x in [al, ar]."""
    one = Q(1, 1)
    D = Q(8, 35)
    div105 = ((1, 1), (3, -1), (5, -1), (7, -1), (15, 1), (21, 1), (35, 1), (105, -1))
    q_bound = Q(5, 1) * ar * ar
    lo = -q_bound
    hi = q_bound

    if ar <= Q(4, 1):
        lo1 = Q(0, 1)
        hi1 = Q(0, 1)
        for j, mu in div105:
            jl_lo, _ = v1_e2_iv(Q(j, 1) * al, e2_cache)
            _, jr_hi = v1_e2_iv(Q(j, 1) * ar, e2_cache)
            if mu > 0:
                lo1 = lo1 + v1_q_div(jl_lo, Q(j, 1))
                hi1 = hi1 + v1_q_div(jr_hi, Q(j, 1))
            else:
                lo1 = lo1 - v1_q_div(jr_hi, Q(j, 1))
                hi1 = hi1 - v1_q_div(jl_lo, Q(j, 1))
        if lo1 > lo:
            lo = lo1
        if hi1 < hi:
            hi = hi1

    if al >= Q(1, 4):
        eal_hi = v1_exp_iv(-al, terms=12, scale=10 ** 12)[1]
        ear_lo = v1_exp_iv(-ar, terms=12, scale=10 ** 12)[0]
        ln_al_lo = v1_log_iv(al, terms=12, scale=10 ** 12)[0]
        ln_ar_hi = v1_log_iv(ar, terms=12, scale=10 ** 12)[1]
        r_lo = ear_lo + D * (ln_al_lo - A_hi)
        r_hi = eal_hi + D * (ln_ar_hi - A_lo)
        e11_hi = v1_exp_iv(Q(-11, 1) * al, terms=12, scale=10 ** 12)[1]
        e2_hi = v1_exp_iv(Q(-2, 1) * al, terms=12, scale=10 ** 12)[1]
        tail_hi = v1_q_div(e11_hi, Q(11, 1) * (one - e2_hi))
        lo2 = r_lo
        hi2 = r_hi + tail_hi
        if lo2 > lo:
            lo = lo2
        if hi2 < hi:
            hi = hi2

    v1_require(lo <= hi, "empty interval in v1_e0_interval_on")
    return v1_round_dn(lo, 10 ** 10), v1_round_up(hi, 10 ** 10)


def v1_xe0p_interval_on(al: Q, ar: Q, e_lo: Q, ue2p_cache: dict[Q, tuple[Q, Q]]) -> tuple[Q, Q]:
    """
    Rigorous signed interval [lo, hi] enclosing x*E_0'(x) = sum_{j|105} (mu(j)/j) * (j*x)*E_2'(j*x)
    for ALL x in [al, ar], where u*E_2'(u) = (1/2)*(1 - u/sinh(u)) is strictly increasing on (0, inf).
    """
    one = Q(1, 1)
    D = Q(8, 35)
    div105 = ((1, 1), (3, -1), (5, -1), (7, -1), (15, 1), (21, 1), (35, 1), (105, -1))
    # Since 0 <= u*E_2'(u) <= u^2/12 and sum_{j|105, mu=1} j = 72, sum_{j|105, mu=-1} j = 120:
    #   -10*x^2 <= x*E_0'(x) <= 6*x^2 for ALL x > 0!
    lo = Q(-10, 1) * ar * ar
    hi = Q(6, 1) * ar * ar

    # Method 1: monotonic u*E_2'(u) inclusion-exclusion over 8 divisors of 105 (zero linear cancellation!)
    if ar <= Q(4, 1):
        lo1 = Q(0, 1)
        hi1 = Q(0, 1)
        for j, mu in div105:
            jl_lo, _ = v1_ue2p_iv(Q(j, 1) * al, ue2p_cache)
            _, jr_hi = v1_ue2p_iv(Q(j, 1) * ar, ue2p_cache)
            if mu > 0:
                lo1 = lo1 + v1_q_div(jl_lo, Q(j, 1))
                hi1 = hi1 + v1_q_div(jr_hi, Q(j, 1))
            else:
                lo1 = lo1 - v1_q_div(jr_hi, Q(j, 1))
                hi1 = hi1 - v1_q_div(jl_lo, Q(j, 1))
        if lo1 > lo:
            lo = lo1
        if hi1 < hi:
            hi = hi1

    # Method 2: direct sum D - x*e^(-x) - tail (accurate for al >= 1/4)
    if al >= Q(1, 4):
        eal_lo, eal_hi = v1_exp_iv(-al, terms=12, scale=10 ** 12)
        ear_lo, ear_hi = v1_exp_iv(-ar, terms=12, scale=10 ** 12)
        v_l_lo = al * eal_lo
        v_l_hi = al * eal_hi
        v_r_lo = ar * ear_lo
        v_r_hi = ar * ear_hi
        xe_lo = min(v_l_lo, v_r_lo)
        xe_hi = max(v_l_hi, v_r_hi)
        if al < one < ar:
            inv_e_hi = v1_q_div(one, e_lo)
            if inv_e_hi > xe_hi:
                xe_hi = inv_e_hi
        e11_hi = v1_exp_iv(Q(-11, 1) * al, terms=12, scale=10 ** 12)[1]
        e2_hi = v1_exp_iv(Q(-2, 1) * al, terms=12, scale=10 ** 12)[1]
        tail_hi = v1_q_div(al * e11_hi, one - e2_hi)
        lo2 = D - xe_hi - tail_hi
        hi2 = D - xe_lo
        if lo2 > lo:
            lo = lo2
        if hi2 < hi:
            hi = hi2

    v1_require(lo <= hi, "empty interval in v1_xe0p_interval_on")
    return v1_round_dn(lo, 10 ** 10), v1_round_up(hi, 10 ** 10)


def v1_primes_in(lo: int, hi: int) -> list[int]:
    out: list[int] = []
    for n in range(lo, hi + 1):
        if n < 2:
            continue
        ok = True
        d = 2
        while d * d <= n:
            if n % d == 0:
                ok = False
                break
            d += 1
        if ok:
            out.append(n)
    return out


def v1_certify_onesided_weight_error(
    cs: list[Q],
    lams: list[Q],
    z_min: Q,
    A_lo: Q,
    A_hi: Q,
    I_const_lo: Q,
    I_const_hi: Q,
    b_lo: Q,
    B_dec: Q,
    e_lo: Q,
    want_sign: int,
    t0: Q,
    t_end: Q,
    step_fac: Q,
    P_lin: int,
    P_a: int,
    P_d: int,
    alpha_num: int,
    alpha_den: int,
    alpha_ev_num: int,
    alpha_ev_den: int,
    N_zeta: int,
    P0_euler: int,
    e2_cache: dict[Q, tuple[Q, Q]],
    ue2p_cache: dict[Q, tuple[Q, Q]],
) -> dict[str, Q]:
    """
    Certifies from scratch via One-Sided Parity-Split Nonnegative Abel Summation (Theorem 2B):
      want_sign = -1 (G_W lower bound, for ALL z >= z_min):
        G_W(z)/b - (log z + A + I_W) >= -(C_half*z^(-1/2) + C_ev*z^(-alpha_ev) + C_tail*z^(-alpha))
      want_sign = +1 (G_{W^2} upper bound, for ALL z >= z_min):
        G_{W^2}(z)/b - (log z + A + I_{W^2}) <= C_half*z^(-1/2) + C_ev*z^(-alpha_ev) + C_tail*z^(-alpha)
    Every term entering C_half decays at least as fast as z^(-1/2); every slower exponent
    (alpha_ev, alpha in (0, 1/2)) is retained explicitly with its exact decay rate for all z >= z_min.
    """
    one = Q(1, 1)
    two = Q(2, 1)
    D = Q(8, 35)
    alpha = Q(alpha_num, alpha_den)
    alpha_ev = Q(alpha_ev_num, alpha_ev_den)
    v1_require(want_sign in (-1, 1), "want_sign must be -1 or +1")
    v1_require(sum(cs, Q(0, 1)) == one, "sum(cs) must equal 1")
    v1_require(Q(1, 4) <= alpha < Q(1, 2), "alpha must lie in [1/4, 1/2)")
    v1_require(Q(1, 20) <= alpha_ev < Q(1, 2), "alpha_ev must lie in [1/20, 1/2)")
    for lam in lams:
        v1_require(lam >= one, "all lam_j must be >= 1")

    # Small-x quadratic bounds: |E_0(x)| <= 5*x^2 and |x*E_0'(x)| <= 10*x^2 for ALL x > 0
    c_quad = Q(5, 1) * sum((v1_q_abs(c) * l * l for c, l in zip(cs, lams)), Q(0, 1))
    c_quad_tv = Q(15, 1) * sum((v1_q_abs(c) * l * l for c, l in zip(cs, lams)), Q(0, 1))

    t_grid: list[Q] = [t0]
    while True:
        nxt = v1_round_up(t_grid[-1] * step_fac, 10 ** 4)
        if nxt >= t_end:
            t_grid.append(t_end)
            break
        t_grid.append(nxt)

    A_eff_lo = A_lo + I_const_lo
    A_eff_hi = A_hi + I_const_hi
    ln_tend_lo, ln_tend_hi = v1_log_iv(t_end, terms=16)
    v1_require(two * ln_tend_lo > one + A_eff_hi, "tail monotonicity condition failed")
    tend_sq = t_end * t_end
    tail_eps = Q(0, 1)
    for c, lam in zip(cs, lams):
        u_min = lam * tend_sq
        eu_hi = v1_exp_iv(-u_min, terms=16)[1]
        e11_hi = v1_exp_iv(Q(-11, 1) * u_min, terms=16)[1]
        e2_hi = v1_exp_iv(Q(-2, 1) * u_min, terms=16)[1]
        t_j = eu_hi + v1_q_div(e11_hi, Q(11, 1) * (one - e2_hi))
        tail_eps = tail_eps + v1_q_abs(c) * t_j
    tail_eps = v1_round_up(tail_eps, 10 ** 12)
    # Certify E_W(t^2) > 0 strictly for ALL t >= t_end (so E_W^-(t^2) == 0 on [t_end, inf))!
    v1_require(D * (two * ln_tend_lo - A_eff_hi) - tail_eps > 0, "tail positivity E_W(t^2) > 0 failed")

    # want_sign == -1 (LB): F_odd = E_W^+, F_ev = E_W^-, F_m1 = E_W^-
    # want_sign == +1 (UB): F_odd = E_W^-, F_ev = E_W^+, F_m1 = E_W^+
    odd_has_tail = want_sign == -1
    ev_has_tail = want_sign == 1
    m1_has_tail = want_sign == 1

    t0_sq = t0 * t0
    I_odd_mid = Q(0, 1)
    TV_odd_mid = Q(0, 1)
    C_34_m1 = c_quad * v1_pow_rat_iv(t0_sq, 5, 4, scale=10 ** 10)[1]
    C_14_odd = c_quad * v1_pow_rat_iv(t0_sq, 7, 4, scale=10 ** 10)[1]
    C_ev = c_quad * v1_pow_rat_iv(t0_sq, 2 * alpha_ev_den - alpha_ev_num, alpha_ev_den, scale=10 ** 10)[1]
    C_al_odd = c_quad * v1_pow_rat_iv(t0_sq, 2 * alpha_den - alpha_num, alpha_den, scale=10 ** 10)[1]
    C_al_ev = C_al_odd

    for i in range(len(t_grid) - 1):
        tl = t_grid[i]
        tr = t_grid[i + 1]
        dt = tr - tl
        al = tl * tl
        ar = tr * tr
        lo_w = Q(0, 1)
        hi_w = Q(0, 1)
        lo_xwp = Q(0, 1)
        hi_xwp = Q(0, 1)
        for c, lam in zip(cs, lams):
            el, eh = v1_e0_interval_on(lam * al, lam * ar, A_lo, A_hi, e2_cache)
            pl, ph = v1_xe0p_interval_on(lam * al, lam * ar, e_lo, ue2p_cache)
            if c >= 0:
                lo_w = lo_w + c * el
                hi_w = hi_w + c * eh
                lo_xwp = lo_xwp + c * pl
                hi_xwp = hi_xwp + c * ph
            else:
                lo_w = lo_w + c * eh
                hi_w = hi_w + c * el
                lo_xwp = lo_xwp + c * ph
                hi_xwp = hi_xwp + c * pl
        q_cap = c_quad * ar * ar
        if lo_w < -q_cap:
            lo_w = -q_cap
        if hi_w > q_cap:
            hi_w = q_cap
        # Mean Value Theorem midpoint tightening on [al, ar] using certified [lo_xwp, hi_xwp]:
        am = v1_q_div(al + ar, two)
        ha = v1_q_div(ar - al, two)
        wm_lo = Q(0, 1)
        wm_hi = Q(0, 1)
        for c, lam in zip(cs, lams):
            em_l, em_h = v1_e0_interval_on(lam * am, lam * am, A_lo, A_hi, e2_cache)
            if c >= 0:
                wm_lo = wm_lo + c * em_l
                wm_hi = wm_hi + c * em_h
            else:
                wm_lo = wm_lo + c * em_h
                wm_hi = wm_hi + c * em_l
        mvt_rad = v1_q_div(max(v1_q_abs(lo_xwp), v1_q_abs(hi_xwp)) * ha, al)
        if wm_lo - mvt_rad > lo_w:
            lo_w = wm_lo - mvt_rad
        if wm_hi + mvt_rad < hi_w:
            hi_w = wm_hi + mvt_rad
        v1_require(lo_w <= hi_w, "empty E_W interval")

        m_pos = v1_round_up(hi_w, 10 ** 10) if hi_w > 0 else Q(0, 1)
        m_neg = v1_round_up(-lo_w, 10 ** 10) if lo_w < 0 else Q(0, 1)
        if want_sign == -1:
            m_odd, m_ev, m_m1 = m_pos, m_neg, m_neg
            odd_active = hi_w > 0
        else:
            m_odd, m_ev, m_m1 = m_neg, m_pos, m_pos
            odd_active = lo_w < 0

        if m_odd > 0:
            I_odd_mid = I_odd_mid + v1_round_up(m_odd * v1_q_div(dt, tl * tr), 10 ** 12)
        if odd_active:
            diff_lo = lo_xwp - hi_w
            diff_hi = hi_xwp - lo_w
            fp_max = v1_q_div(two * max(v1_q_abs(diff_lo), v1_q_abs(diff_hi)), tl ** 3)
            TV_odd_mid = TV_odd_mid + v1_round_up(fp_max * dt, 10 ** 12)

        tl_12_lo = v1_root_iv(tl, 2, scale=10 ** 10)[0]
        if m_m1 > 0:
            c34_i = v1_q_div(m_m1, tl * tl_12_lo)
            if c34_i > C_34_m1:
                C_34_m1 = c34_i
        if m_odd > 0:
            c14_i = v1_q_div(m_odd, tl_12_lo)
            if c14_i > C_14_odd:
                C_14_odd = c14_i
        tl_2a_lo = v1_pow_rat_iv(tl, 2 * alpha_num, alpha_den, scale=10 ** 10)[0]
        if m_odd > 0:
            cao_i = v1_q_div(m_odd, tl_2a_lo)
            if cao_i > C_al_odd:
                C_al_odd = cao_i
        if m_ev > 0:
            cae_i = v1_q_div(m_ev, tl_2a_lo)
            if cae_i > C_al_ev:
                C_al_ev = cae_i
            tl_2ae_lo = v1_pow_rat_iv(tl, 2 * alpha_ev_num, alpha_ev_den, scale=10 ** 10)[0]
            cev_i = v1_q_div(m_ev, tl_2ae_lo)
            if cev_i > C_ev:
                C_ev = cev_i

    # [0, t0] and [t_end, inf) contributions for I_odd and TV_odd:
    I_odd_0 = v1_round_up(v1_q_div(c_quad * (t0 ** 3), Q(3, 1)), 10 ** 12)
    TV_odd_0 = v1_round_up(c_quad_tv * t0_sq, 10 ** 12)
    if odd_has_tail:
        I_odd_tail = v1_round_up(v1_q_div(D * (two * ln_tend_hi + two - A_eff_lo) + tail_eps, t_end), 10 ** 12)
        TV_odd_tail = v1_round_up(v1_q_div(D * (two * ln_tend_hi - A_eff_lo) + tail_eps, tend_sq), 10 ** 12)
    else:
        I_odd_tail = Q(0, 1)
        TV_odd_tail = Q(0, 1)
    I_odd_tot = v1_round_up(I_odd_0 + I_odd_mid + I_odd_tail, 10 ** 10)
    TV_odd_tot = v1_round_up(TV_odd_0 + TV_odd_mid + TV_odd_tail, 10 ** 10)

    def tail_sup(beta_num: int, beta_den: int) -> Q:
        beta = Q(beta_num, beta_den)
        exp_b_lo = v1_exp_iv(beta * A_eff_lo, terms=16)[0]
        tend_2b_lo = v1_pow_rat_iv(t_end, 2 * beta_num, beta_den, scale=10 ** 10)[0]
        return v1_q_div(D, beta * e_lo * exp_b_lo) + v1_q_div(tail_eps, tend_2b_lo)

    if m1_has_tail:
        C_34_m1 = max(C_34_m1, tail_sup(3, 4))
    if odd_has_tail:
        C_14_odd = max(C_14_odd, tail_sup(1, 4))
        C_al_odd = max(C_al_odd, tail_sup(alpha_num, alpha_den))
    if ev_has_tail:
        C_ev = max(C_ev, tail_sup(alpha_ev_num, alpha_ev_den))
        C_al_ev = max(C_al_ev, tail_sup(alpha_num, alpha_den))

    C_34_m1 = v1_round_up(C_34_m1, 10 ** 10)
    C_14_odd = v1_round_up(C_14_odd, 10 ** 10)
    C_ev = v1_round_up(C_ev, 10 ** 10)
    C_al_odd = v1_round_up(C_al_odd, 10 ** 10)
    C_al_ev = v1_round_up(C_al_ev, 10 ** 10)

    # Rigorous Euler products & lower-bound single-prime sums for even-omega >= 2:
    small_euler = v1_primes_in(11, P0_euler)

    def prod_upper(c_num: int, a_num: int, a_den: int) -> Q:
        sig_num = a_num + a_den
        sig_den = a_den
        z210_hi = v1_zeta_210_hi(sig_num, sig_den, N_sum=N_zeta)
        P_sig_hi = v1_log_iv(z210_hi, terms=16)[1]
        head_log_hi = Q(0, 1)
        head_p_lo = Q(0, 1)
        for pr in small_euler:
            pr_a_lo = v1_pow_rat_iv(Q(pr, 1), a_num, a_den, scale=10 ** 10)[0]
            term_hi = v1_q_div(Q(c_num, 1), pr_a_lo * Q(pr - 2, 1))
            head_log_hi = head_log_hi + v1_log_iv(one + term_hi, terms=12)[1]
            head_p_lo = head_p_lo + v1_pow_rat_iv(Q(pr, 1), -sig_num, sig_den, scale=10 ** 10)[0]
        tail_p_hi = max(Q(0, 1), P_sig_hi - head_p_lo)
        log_tot_hi = v1_round_up(head_log_hi + Q(c_num * P0_euler, P0_euler - 2) * tail_p_hi, 10 ** 10)
        return v1_round_up(v1_exp_iv(log_tot_hi, terms=16)[1], 10 ** 10)

    def sum_primes_hi(c_num: int, a_num: int, a_den: int) -> Q:
        sig_num = a_num + a_den
        sig_den = a_den
        z210_hi = v1_zeta_210_hi(sig_num, sig_den, N_sum=N_zeta)
        P_sig_hi = v1_log_iv(z210_hi, terms=16)[1]
        head_u_hi = Q(0, 1)
        head_p_lo = Q(0, 1)
        for pr in small_euler:
            pr_a_lo = v1_pow_rat_iv(Q(pr, 1), a_num, a_den, scale=10 ** 10)[0]
            head_u_hi = head_u_hi + v1_q_div(Q(c_num, 1), pr_a_lo * Q(pr - 2, 1))
            head_p_lo = head_p_lo + v1_pow_rat_iv(Q(pr, 1), -sig_num, sig_den, scale=10 ** 10)[0]
        tail_p_hi = max(Q(0, 1), P_sig_hi - head_p_lo)
        return v1_round_up(head_u_hi + Q(c_num * P0_euler, P0_euler - 2) * tail_p_hi, 10 ** 10)

    def cosh_minus_one_hi(s_hi: Q) -> Q:
        # Exact upper bound on sum_{k >= 2 even} e_k(u) <= cosh(S) - 1 = (exp(S) + exp(-S))/2 - 1
        ep_hi = v1_exp_iv(s_hi, terms=16)[1]
        em_hi = v1_exp_iv(-s_hi, terms=16)[1]
        return v1_round_up(v1_q_div(ep_hi + em_hi, two) - one, 10 ** 10)

    Sd_1 = prod_upper(2, 1, 1)
    Sd_34 = prod_upper(2, 3, 4)
    Sa_14 = prod_upper(2, 1, 4)
    Sm_al_full = prod_upper(1, alpha_den - 2 * alpha_num, alpha_den)
    S_al_hi = sum_primes_hi(1, alpha_den - 2 * alpha_num, alpha_den)
    S_ev_al = cosh_minus_one_hi(S_al_hi)
    S_ev_u_hi = sum_primes_hi(1, alpha_ev_den - 2 * alpha_ev_num, alpha_ev_den)
    S_ev = cosh_minus_one_hi(S_ev_u_hi)
    Sa_al_full = prod_upper(2, alpha_den - alpha_num, alpha_den)
    z32_210 = v1_zeta_210_hi(3, 2, N_sum=N_zeta)

    U_tv = v1_round_up(B_dec * TV_odd_tot, 10 ** 10)
    W_c = v1_round_up(C_14_odd * z32_210, 10 ** 10)
    UW_half = v1_root_iv(U_tv * W_c, 2, scale=10 ** 10)[1]

    # 1. m = 1 (all terms decay >= z^(-1/2))
    sp_lin = v1_primes_in(11, P_lin) if P_lin >= 11 else []
    sub_a14 = Q(0, 1)
    sum_lin_sp = Q(0, 1)
    for pr in sp_lin:
        pr_14_hi = v1_pow_rat_iv(Q(pr, 1), 1, 4, scale=10 ** 10)[1]
        sub_a14 = sub_a14 + v1_q_div(two, pr_14_hi * Q(pr - 2, 1))
        sum_lin_sp = sum_lin_sp + Q(pr, pr - 2)

    # 2. m > 1, a in S_a = {1} U {p <= P_a}: odd-omega Abel summation (nonnegative F_odd)
    sp_a = v1_primes_in(11, P_a) if P_a >= 11 else []
    sp_d = v1_primes_in(11, P_d) if P_d >= 11 else []

    sum_a_sqrt = one
    sum_a_1 = one
    sum_a_58 = one
    sum_a_ev = one
    sub_a_al = Q(0, 1)
    for pr in sp_a:
        pr_12_lo = v1_root_iv(Q(pr, 1), 2, scale=10 ** 10)[0]
        pr_38_lo = v1_pow_rat_iv(Q(pr, 1), 3, 8, scale=10 ** 10)[0]
        pr_1mae_lo = v1_pow_rat_iv(Q(pr, 1), alpha_ev_den - alpha_ev_num, alpha_ev_den, scale=10 ** 10)[0]
        pr_1ma_hi = v1_pow_rat_iv(Q(pr, 1), alpha_den - alpha_num, alpha_den, scale=10 ** 10)[1]
        sum_a_sqrt = sum_a_sqrt + v1_q_div(two, pr_12_lo * Q(pr - 2, 1))
        sum_a_1 = sum_a_1 + Q(2, pr - 2)
        sum_a_58 = sum_a_58 + v1_q_div(two, pr_38_lo * Q(pr - 2, 1))
        sum_a_ev = sum_a_ev + v1_q_div(two, pr_1mae_lo * Q(pr - 2, 1))
        sub_a_al = sub_a_al + v1_q_div(two, pr_1ma_hi * Q(pr - 2, 1))

    sub_d34 = Q(0, 1)
    sum_d_1 = Q(0, 1)
    for pr in sp_d:
        pr_34_hi = v1_pow_rat_iv(Q(pr, 1), 3, 4, scale=10 ** 10)[1]
        sub_d34 = sub_d34 + v1_q_div(two, pr_34_hi * Q(pr - 2, 1))
        sum_d_1 = sum_d_1 + Q(2, pr - 2)

    z12_lo = v1_root_iv(z_min, 2, scale=10 ** 10)[0]
    z14_lo = v1_root_iv(z_min, 4, scale=10 ** 10)[0]
    z18_lo = v1_root_iv(z_min, 8, scale=10 ** 10)[0]
    z32_lo = z_min * z12_lo

    t_a1 = v1_q_div(c_quad, z32_lo * b_lo)
    rem_a14 = max(Q(0, 1), Sa_14 - one - sub_a14)
    t_lin = v1_q_div(two * c_quad * sum_lin_sp, z32_lo * b_lo) + v1_q_div(C_34_m1 * rem_a14, z14_lo * b_lo)
    t_main = v1_q_div(D * I_odd_tot * Sd_1 * sum_a_sqrt, b_lo)
    t_dsp = v1_q_div(U_tv * sum_a_1 * (one + sum_d_1), z12_lo * b_lo)
    rem_d34 = max(Q(0, 1), Sd_34 - one - sub_d34)
    t_dtl = v1_q_div(UW_half * sum_a_58 * rem_d34, z18_lo * b_lo)
    C_half = v1_round_up(t_a1 + t_lin + t_main + t_dsp + t_dtl, 10 ** 8)

    # 3. m > 1, a in S_a, omega(m) >= 2 even: retained explicitly as C_ev_coef * z^(-alpha_ev)
    C_ev_coef = v1_round_up(v1_q_div(C_ev * S_ev * sum_a_ev, b_lo), 10 ** 8)

    # 4. m > 1, a not in S_a: retained explicitly as C_tail_coef * z^(-alpha)
    Sm_al = max(Q(0, 1), Sm_al_full - one)
    Sa_al = max(Q(0, 1), Sa_al_full - one - sub_a_al)
    C_tail_eff = C_al_odd * Sm_al + max(Q(0, 1), C_al_ev - C_al_odd) * S_ev_al
    C_tail_coef = v1_round_up(v1_q_div(C_tail_eff * Sa_al, b_lo), 10 ** 8)

    return {
        "I_odd": I_odd_tot,
        "TV_odd": TV_odd_tot,
        "C_half": C_half,
        "C_ev_coef": C_ev_coef,
        "C_tail_coef": C_tail_coef,
    }


def v1_certify_hm_c(cs: list[Q], lams: list[Q], ah: Q, panels: int, xmax: Q, e_lo: Q) -> Q:
    """
    Rigorous rational upper bound on sup_{x >= 0} (ah * W(x) + (1/2) * U(x)),
    where W(x) = sum_j c_j e^(-l_j x) and U(x) = sum_j c_j l_j x e^(-l_j x).
    Since 0 < W(x) <= 1, W(x1)*W(x2) <= (W(x1)+W(x2))/2 and U(x1)*W(x2) <= U(x1), so
      ah*W(x1)*W(x2) + (1/4)*(U(x1)*W(x2) + W(x1)*U(x2)) <= sup_{x>=0} (ah*W(x) + (1/2)*U(x)).
    """
    v1_require(panels >= 8 and xmax > Q(1, 1), "invalid hm_c grid params")
    one = Q(1, 1)
    two = Q(2, 1)
    hm_hi = Q(0, 1)
    for k in range(panels):
        xl = v1_q_div(xmax * Q(k, 1), Q(panels, 1))
        xr = v1_q_div(xmax * Q(k + 1, 1), Q(panels, 1))
        panel_hi = Q(0, 1)
        for cj, lj in zip(cs, lams):
            el_lo, el_hi = v1_exp_iv(-lj * xl, terms=14, scale=10 ** 12)
            er_lo, er_hi = v1_exp_iv(-lj * xr, terms=14, scale=10 ** 12)
            # W term: e^(-lj x) is strictly decreasing => in [er_lo, el_hi]
            # U term: x*e^(-lj x) peaks at 1/lj with value 1/(e*lj)
            vl_lo = xl * el_lo
            vl_hi = xl * el_hi
            vr_lo = xr * er_lo
            vr_hi = xr * er_hi
            u_lo = min(vl_lo, vr_lo)
            u_hi = max(vl_hi, vr_hi)
            pk_x = v1_q_div(one, lj)
            if xl < pk_x < xr:
                pk_hi = v1_q_div(one, e_lo * lj)
                if pk_hi > u_hi:
                    u_hi = pk_hi
            if cj >= 0:
                panel_hi = panel_hi + cj * (ah * el_hi + v1_q_div(lj * u_hi, two))
            else:
                panel_hi = panel_hi + cj * (ah * er_lo + v1_q_div(lj * u_lo, two))
        if panel_hi > hm_hi:
            hm_hi = panel_hi
    tail_hi = Q(0, 1)
    for cj, lj in zip(cs, lams):
        v1_require(lj * xmax >= one, "lj * xmax >= 1 required for tail monotonicity")
        if cj > 0:
            ex_hi = v1_exp_iv(-lj * xmax, terms=14, scale=10 ** 12)[1]
            tail_hi = tail_hi + cj * (ah + v1_q_div(lj * xmax, two)) * ex_hi
    if tail_hi > hm_hi:
        hm_hi = tail_hi
    return v1_round_up(hm_hi, 10 ** 10)


class V1Poly(dict):
    def __add__(self, other):
        res = V1Poly(self)
        for k, v in v1_as_poly(other).items():
            res[k] = res.get(k, Q(0, 1)) + v
        return res

    __radd__ = __add__

    def __neg__(self):
        return V1Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        res = V1Poly()
        for (i, j), v in self.items():
            for (k, l), w in v1_as_poly(other).items():
                idx = (i + k, j + l)
                res[idx] = res.get(idx, Q(0, 1)) + v * w
        return res

    __rmul__ = __mul__

    def scale_div(self, denom: Q):
        return self * v1_q_div(Q(1, 1), denom)

    def __pow__(self, n: int):
        res = v1_as_poly(Q(1, 1))
        for _ in range(n):
            res = res * self
        return res


def v1_as_poly(v) -> V1Poly:
    return v if isinstance(v, V1Poly) else V1Poly({(0, 0): Q(v)})


def v1_check_poly_nonneg_in_x(p: V1Poly, y_max: Q, name: str) -> None:
    by_x: dict[int, list[tuple[int, Q]]] = {}
    for (i, j), coef in p.items():
        if coef != 0:
            by_x.setdefault(i, []).append((j, coef))
    for i, terms in by_x.items():
        j_min = min(j for j, _ in terms)
        lo = Q(0, 1)
        for j, coef in terms:
            dj = j - j_min
            if dj == 0:
                lo = lo + coef
            elif coef < 0:
                lo = lo + coef * (y_max ** dj)
        v1_require(lo >= 0, f"polynomial {name} x^{i} not nonnegative on (0, y_max]")


def v1_verify_weight_monotonicity(cs: list[Q], lams: list[Q]) -> tuple[Q, Q]:
    """
    Algebraically verifies W(0)=1, 0 < W(x) <= 1, W'(x) < 0 on (0, inf), and returns (c_pos, lam_ratio)
    such that W(x) <= sum_{c_j>0} c_j e^(-lam_j x) <= c_pos * e^(-lam_min x) and U(x) <= lam_ratio * x * W(x).
    Supports:
      - K=1: Exp(1): c=[1], lam=[1]
      - K=2: Hypo(1, lam2): c=[lam2/(lam2-1), -1/(lam2-1)], lam=[1, lam2], lam2 > 1
      - K=3: Coxian3(c1, lam2, lam3): 1 = lam1 < lam2 < lam3, c1 > 0, c2 > 0, c3 < 0,
             c1 + c2 + c3 = 1, c1*lam1 + c2*lam2 + c3*lam3 = 0.
    """
    one = Q(1, 1)
    v1_require(len(cs) == len(lams) and len(cs) in (1, 2, 3), "weight must have K in {1, 2, 3} terms")
    v1_require(sum(cs, Q(0, 1)) == one, "sum(cs) must equal 1")
    v1_require(lams[0] == one, "lam_1 must equal 1")
    for i in range(len(lams) - 1):
        v1_require(lams[i] < lams[i + 1], "rates must be strictly increasing")
    K = len(cs)
    if K == 1:
        v1_require(cs[0] == one, "K=1 requires c1=1")
        return one, one
    if K == 2:
        lam2 = lams[1]
        v1_require(cs[0] > 0 and cs[1] < 0, "K=2 requires c1 > 0, c2 < 0")
        v1_require(cs[0] * lams[0] + cs[1] * lam2 >= 0, "K=2 requires W'(0) <= 0")
        # For Hypo2 with c1*1 + c2*lam2 = 0: -W'(x) = c1*(e^(-x) - e^(-lam2 x)) < W(x) => U(x) <= x*W(x)
        v1_require(cs[0] * lams[0] + cs[1] * lam2 == 0, "K=2 requires W'(0) == 0")
        return cs[0], one
    # K == 3:
    c1, c2, c3_signed = cs
    l1, l2, l3 = lams
    v1_require(c1 > 0 and c2 > 0 and c3_signed < 0, "K=3 Coxian requires c1 > 0, c2 > 0, c3 < 0")
    v1_require(c1 * l1 + c2 * l2 + c3_signed * l3 == 0, "K=3 Coxian requires W'(0) == 0")
    # Algebraic proof:
    #   -W'(x) = c1*(e^(-x) - e^(-l3 x)) + c2*l2*(e^(-l2 x) - e^(-l3 x)) > 0 for all x > 0.
    #   W(x)   = c1*(e^(-x) - e^(-l3 x)) + c2*(e^(-l2 x) - e^(-l3 x)) + e^(-l3 x) > 0,
    #   hence -W'(x) <= l2 * W(x) => U(x) <= l2 * x * W(x) for all x >= 0!
    return c1 + c2, l2


def v1_verify_certificate(
    cert: dict,
    mode: str = "record",
    overrides: dict | None = None,
) -> dict:
    one = Q(1, 1)
    two = Q(2, 1)

    ext = cert["external_inputs"]
    V = v1_parse_rat(ext["V"], "V")
    h = v1_parse_rat(ext["h"], "h")
    B_rem = v1_parse_rat(ext["B_rem_upper"], "B_rem_upper")
    C = v1_parse_rat(ext["C_twin_upper"], "C_twin_upper")
    W_wheel = ext["wheel_W"]
    v1_require(type(W_wheel) is int and W_wheel == 105, "wheel_W must be 105")
    v1_require(V == Q(43399, 1000) and h == Q(35, 100), "external (V, h) mismatch")
    v1_require(B_rem >= Q(184158884967281558953693, 10 ** 23), "B_rem_upper understated")
    v1_require(C >= Q(1320324, 10 ** 6), "C_twin_upper understated")

    params = cert["parameters"]
    if mode == "record":
        cs1 = v1_parse_rat_list(cert["sieve_weight"]["coefficients"], "coefficients")
        lams1 = v1_parse_rat_list(cert["sieve_weight"]["rates"], "rates")
        t = v1_parse_rat(params["t"], "t")
        a = v1_parse_rat(params["a"], "a")
        B0 = v1_parse_rat(params["B0"], "B0")
        x0_b = v1_parse_rat(params["x0_b"], "x0_b")
        x0_r = v1_parse_rat(params["x0_r"], "x0_r")
        w0 = v1_parse_rat(params["w0"], "w0")
        target_ub = v1_parse_rat(cert["target_upper_bound"], "target_upper_bound")
    elif mode in ("positive_control_col2026", "positive_control_tir2026_v2"):
        pc = cert[mode]
        cs1 = v1_parse_rat_list(pc["coefficients"], f"{mode}.coefficients")
        lams1 = v1_parse_rat_list(pc["rates"], f"{mode}.rates")
        t = v1_parse_rat(pc["t"], f"{mode}.t")
        a = v1_parse_rat(pc["a"], f"{mode}.a")
        B0 = v1_parse_rat(pc["B0"], f"{mode}.B0")
        x0_b = v1_parse_rat(pc["x0_b"], f"{mode}.x0_b")
        x0_r = v1_parse_rat(pc["x0_r"], f"{mode}.x0_r")
        w0 = v1_parse_rat(pc["w0"], f"{mode}.w0")
        target_ub = v1_parse_rat(pc["target_upper_bound"], f"{mode}.target_upper_bound")
    else:
        raise ValueError(f"unknown mode: {mode}")

    P_lin = params["P_lin"]
    P_a_w1 = params["P_a_w1"]
    P_a_w2 = params["P_a_w2"]
    P_d = params["P_d"]
    alpha_num = params["alpha_num"]
    alpha_den = params["alpha_den"]
    alpha_ev1_num = params["alpha_ev1_num"]
    alpha_ev1_den = params["alpha_ev1_den"]
    alpha_ev2_num = params["alpha_ev2_num"]
    alpha_ev2_den = params["alpha_ev2_den"]
    G_mid_max = params["G_mid_max"]
    G_band2_max = params["G_band2_max"]
    M_ramp = params["M_ramp"]
    M_tail = params["M_tail"]
    W_tail = v1_parse_rat(params["W_tail"], "W_tail")
    t0 = v1_parse_rat(params["t0"], "t0")
    t_end = v1_parse_rat(params["t_end"], "t_end")
    step_fac = Q(params["t_grid_num"], params["t_grid_den"])
    N_zeta = params["N_zeta"]
    P0_euler = params["P0_euler"]
    U_grid_panels = params["U_grid_panels"]
    U_grid_xmax = v1_parse_rat(params["U_grid_xmax"], "U_grid_xmax")

    c_half1_override: Q | None = None
    c_half2_override: Q | None = None
    if overrides:
        if "cs1" in overrides:
            cs1 = overrides["cs1"]
        if "lams1" in overrides:
            lams1 = overrides["lams1"]
        if "t" in overrides:
            t = overrides["t"]
        if "a" in overrides:
            a = overrides["a"]
        if "B0" in overrides:
            B0 = overrides["B0"]
        if "x0_b" in overrides:
            x0_b = overrides["x0_b"]
        if "x0_r" in overrides:
            x0_r = overrides["x0_r"]
        if "w0" in overrides:
            w0 = overrides["w0"]
        if "target_ub" in overrides:
            target_ub = overrides["target_ub"]
        if "c_half1_override" in overrides:
            c_half1_override = overrides["c_half1_override"]
        if "c_half2_override" in overrides:
            c_half2_override = overrides["c_half2_override"]

    for nm, iv in (
        ("P_lin", P_lin), ("P_a_w1", P_a_w1), ("P_a_w2", P_a_w2),
        ("P_d", P_d), ("alpha_num", alpha_num), ("alpha_den", alpha_den),
        ("alpha_ev1_num", alpha_ev1_num), ("alpha_ev1_den", alpha_ev1_den),
        ("alpha_ev2_num", alpha_ev2_num), ("alpha_ev2_den", alpha_ev2_den),
        ("G_mid_max", G_mid_max), ("G_band2_max", G_band2_max), ("M_ramp", M_ramp),
        ("M_tail", M_tail), ("N_zeta", N_zeta),
        ("P0_euler", P0_euler), ("U_grid_panels", U_grid_panels),
    ):
        v1_require(type(iv) is int, f"{nm} must be int")
    v1_require(0 <= P_lin <= 500 and 0 <= P_a_w1 <= 200 and 0 <= P_a_w2 <= 200 and 0 <= P_d <= 200, "split prime bound out of range")
    v1_require(11 <= G_mid_max < G_band2_max <= 10000, "G_mid_max/G_band2_max out of range")
    v1_require(1 <= M_ramp <= 512 and 8 <= M_tail <= 512 and W_tail >= Q(8, 1), "M_ramp/M_tail/W_tail out of range")
    v1_require(step_fac > one and t0 > 0 and t_end > t0, "invalid t-grid params")
    v1_require(Q(1, 20) <= t <= Q(2, 1), "t out of valid range [0.05, 2.0]")
    v1_require(Q(51, 100) <= a <= Q(99, 100), "a out of (0.5, 1)")
    v1_require(Q(2, 100) <= B0 <= Q(1, 1), "B0 out of valid range")
    v1_require(Q(3, 10) <= x0_b <= Q(20, 1) and Q(3, 10) <= x0_r <= Q(20, 1), "x0 tangent points out of range")
    v1_require(B0 < x0_r, "B0 < x0_r required for Pr monotonicity")
    v1_require(w0 > Q(25, 16), "w0 must exceed 25/16 for Eq. (15) log tangent")

    # 0. Verify sieve weight positivity, strict monotonicity, and W^2 expansion
    c_pos, lam_ratio = v1_verify_weight_monotonicity(cs1, lams1)

    # Combine duplicate rates in W^2 = (sum_i c_i e^(-lam_i x))^2
    w2_map: dict[Q, Q] = {}
    for ci, li in zip(cs1, lams1):
        for cj, lj in zip(cs1, lams1):
            ls = li + lj
            w2_map[ls] = w2_map.get(ls, Q(0, 1)) + ci * cj
    lams2 = sorted(k for k, v in w2_map.items() if v != 0)
    cs2 = [w2_map[k] for k in lams2]

    # Exact logarithmic shifts I_1(W) and I_2(W)
    I1_lo = Q(0, 1)
    I1_hi = Q(0, 1)
    for ci, li in zip(cs1, lams1):
        ll, lh = v1_log_iv(li)
        if ci >= 0:
            I1_lo = I1_lo - ci * lh
            I1_hi = I1_hi - ci * ll
        else:
            I1_lo = I1_lo - ci * ll
            I1_hi = I1_hi - ci * lh
    I2_lo = Q(0, 1)
    I2_hi = Q(0, 1)
    for ci, li in zip(cs2, lams2):
        ll, lh = v1_log_iv(li)
        if ci >= 0:
            I2_lo = I2_lo - ci * lh
            I2_hi = I2_hi - ci * ll
        else:
            I2_lo = I2_lo - ci * ll
            I2_hi = I2_hi - ci * lh

    D = Q(8, 35)
    delta = Q(5, 16)
    b_lo = v1_q_div(delta, C)
    F0 = Q(16, 1) * v1_q_div(C, delta) * v1_q_div(C, delta)

    # 1. Fundamental constants (all certified from scratch)
    B_dec, J0 = v1_mod210_discrepancy()
    gamma_lo, gamma_hi = v1_euler_gamma_iv(M=100)

    A_lo = Q(0, 1)
    A_hi = Q(0, 1)
    for pr in (2, 3, 5, 7):
        lp_lo, lp_hi = v1_log_iv(Q(pr, 1))
        A_lo = A_lo + v1_q_div(lp_lo, Q(pr - 1, 1))
        A_hi = A_hi + v1_q_div(lp_hi, Q(pr - 1, 1))

    lnt_lo, lnt_hi = v1_log_iv(t)
    ln3_lo, ln3_hi = v1_log_iv(Q(3, 1))
    ln105_lo, ln105_hi = v1_log_iv(Q(105, 1))
    pi_lo, pi_hi = v1_pi_iv()
    lnpi_lo = v1_log_iv(pi_lo)[0]
    e_lo = v1_exp_iv(one)[0]
    ev4_lo, ev4_hi = v1_exp_iv(v1_q_div(V, Q(4, 1)))

    z0_lo = v1_round_dn(t * ev4_lo, 10 ** 10)
    z0_hi = v1_round_up(t * ev4_hi, 10 ** 10)
    v1_require(z0_lo >= Q(4000, 1), "z0 >= 4000 required")

    # Gamma+pole sign condition W(1/z0) >= 2*delta = 5/8:
    # Since -W'(x) <= lam_ratio * W(x) <= lam_ratio, MVT gives W(1/z0) >= 1 - lam_ratio/z0_lo.
    v1_require(one - v1_q_div(lam_ratio, z0_lo) >= two * delta, "W(1/z0) >= 2*delta failed")

    # Prime-divisibility tail error < 10^(-10) * b * E_v:
    e3v4_lo = ev4_lo ** 3
    min_ratio = v1_q_div(e3v4_lo - two, t)
    v1_require(min_ratio >= Q(10 ** 10, 1), "Section 2 ratio (n-2)/z too small")
    em100_hi = v1_exp_iv(Q(-100, 1), terms=16)[1]
    extra_err = Q(1, 10 ** 10)
    v1_require(two * c_pos * (one + z0_hi) * em100_hi < extra_err * b_lo, "Section 2 tail bound failed")

    # 2. One-Sided Parity-Split Nonnegative Abel Summation weight-sum error theorem (Theorem 2B)
    e2_cache: dict[Q, tuple[Q, Q]] = {}
    ue2p_cache: dict[Q, tuple[Q, Q]] = {}
    ws1 = v1_certify_onesided_weight_error(
        cs1, lams1, z0_lo, A_lo, A_hi, I1_lo, I1_hi, b_lo, B_dec, e_lo, -1,
        t0, t_end, step_fac, P_lin, P_a_w1, P_d, alpha_num, alpha_den, alpha_ev1_num, alpha_ev1_den,
        N_zeta, P0_euler, e2_cache, ue2p_cache,
    )
    ws2 = v1_certify_onesided_weight_error(
        cs2, lams2, z0_lo, A_lo, A_hi, I2_lo, I2_hi, b_lo, B_dec, e_lo, 1,
        t0, t_end, step_fac, P_lin, P_a_w2, P_d, alpha_num, alpha_den, alpha_ev2_num, alpha_ev2_den,
        N_zeta, P0_euler, e2_cache, ue2p_cache,
    )
    C_half_1 = ws1["C_half"]
    C_half_2 = ws2["C_half"]
    if c_half1_override is not None:
        v1_require(c_half1_override >= C_half_1, "c_half1_override below certified C_half_1")
        C_half_1 = c_half1_override
    if c_half2_override is not None:
        v1_require(c_half2_override >= C_half_2, "c_half2_override below certified C_half_2")
        C_half_2 = c_half2_override

    z0_sqrt_lo = v1_root_iv(z0_lo, 2, scale=10 ** 12)[0]
    z0_a_lo = v1_pow_rat_iv(z0_lo, alpha_num, alpha_den, scale=10 ** 12)[0]
    z0_ae1_lo = v1_pow_rat_iv(z0_lo, alpha_ev1_num, alpha_ev1_den, scale=10 ** 12)[0]
    z0_ae2_lo = v1_pow_rat_iv(z0_lo, alpha_ev2_num, alpha_ev2_den, scale=10 ** 12)[0]

    e1_h = v1_round_up(v1_q_div(C_half_1, z0_sqrt_lo) + extra_err, 10 ** 12)
    e1_e = v1_round_up(v1_q_div(ws1["C_ev_coef"], z0_ae1_lo), 10 ** 12)
    e1_t = v1_round_up(v1_q_div(ws1["C_tail_coef"], z0_a_lo), 10 ** 12)

    e2_h = v1_round_up(v1_q_div(Q(4, 1) * C_half_2, z0_sqrt_lo), 10 ** 12)
    e2_e = v1_round_up(v1_q_div(Q(4, 1) * ws2["C_ev_coef"], z0_ae2_lo), 10 ** 12)
    e2_t = v1_round_up(v1_q_div(Q(4, 1) * ws2["C_tail_coef"], z0_a_lo), 10 ** 12)

    # 3. Exact rational eta0, dI0, c, U, and multi-exponent F(v) convexity envelope
    eta_lo_raw = Q(4, 1) * (A_lo + lnt_lo + I1_lo)
    eta2_hi_raw = Q(4, 1) * (A_hi + lnt_hi + I2_hi)
    eta0 = v1_round_dn(eta_lo_raw, 10 ** 12)
    dI0 = v1_round_dn(eta0 - eta2_hi_raw, 10 ** 12)
    v1_require(eta0 > 0 and dI0 > 0 and V + eta0 - dI0 > 0, "expected eta0 > 0, dI0 > 0, V+eta0-dI0 > 0")

    lo_c, hi_c = 0, 10 * 10 ** 6
    while lo_c < hi_c:
        mid = (lo_c + hi_c + 1) >> 1
        c_try = Q(mid, 10 ** 6)
        if V * (V + eta0) * (V + eta0) >= (V + c_try) ** 3:
            lo_c = mid
        else:
            hi_c = mid - 1
    c = Q(lo_c, 10 ** 6)
    q2 = two * eta0 - Q(3, 1) * c
    q1 = eta0 * eta0 - Q(3, 1) * c * c
    val_V = V * (V + eta0) * (V + eta0) - (V + c) ** 3
    der_V = two * q2 * V + q1
    v1_require(q2 > 0 and der_V > 0 and val_V >= 0, "cubic inequality v*(v+eta0)^2 >= (v+c)^3 failed")
    U = V + c

    u1_h = v1_round_up(v1_q_div(Q(4, 1) * e1_h, V + eta0), 10 ** 12)
    u1_e = v1_round_up(v1_q_div(Q(4, 1) * e1_e, V + eta0), 10 ** 12)
    u1_t = v1_round_up(v1_q_div(Q(4, 1) * e1_t, V + eta0), 10 ** 12)
    u1_tot = u1_h + u1_e + u1_t
    denom_eps = one - u1_tot
    v1_require(denom_eps > 0 and u1_tot > 0, "denom_eps nonpositive")
    eps_exact = v1_q_div(one, denom_eps * denom_eps) - one
    eps = v1_round_up(eps_exact, 10 ** 10)
    v1_require(v1_q_div(one, denom_eps * denom_eps) <= one + eps, "eps upper bound failed")
    kap1 = v1_round_up(v1_q_div(eps, u1_tot), 10 ** 12)
    eps_h = v1_round_up(kap1 * u1_h, 10 ** 12)
    eps_e = v1_round_up(kap1 * u1_e, 10 ** 12)
    eps_t = v1_round_up(kap1 * u1_t, 10 ** 12)
    r_h = Q(1, 8)
    r_e1 = Q(alpha_ev1_num, 4 * alpha_ev1_den)
    r_e2 = Q(alpha_ev2_num, 4 * alpha_ev2_den)
    r_t = Q(alpha_num, 4 * alpha_den)

    # 4. Main term P_0 using exact test function F(v) = (1 + E(v))/(v*(v + eta0)^2)
    #    with E(v) = ((V + eta0)/(v + eta0)) * (eps_h e^(-r_h s) + eps_e e^(-r_e1 s) + eps_t e^(-r_t s))
    L = V + h
    v1_require(Q(4, 1) * V + two * eta0 - Q(3, 1) * dI0 > 0, "g'(v) derivative check failed")
    v1_require(
        two * V * V + (two * eta0 - Q(3, 1) * dI0) * V + eta0 * (eta0 - dI0) > 0,
        "g(v) strict decrease on [V, L] failed",
    )
    v1_require(V + eta0 - dI0 > 0, "g(v) positivity failed")

    I_ramp_hi = Q(0, 1)
    for k in range(M_ramp):
        sk = Q(k, M_ramp)
        sk1 = Q(k + 1, M_ramp)
        vk = V + h * sk
        svk = h * sk
        gk = v1_q_div(vk + eta0 - dI0, vk * (vk + eta0) * (vk + eta0))
        g2k = v1_q_div(one, vk * (vk + eta0) * (vk + eta0))
        ant_k = sk ** 3 - v1_q_div(sk ** 4, two)
        ant_k1 = sk1 ** 3 - v1_q_div(sk1 ** 4, two)
        int_R_k = h * (ant_k1 - ant_k)
        eh_k = v1_exp_iv(-r_h * svk, terms=14, scale=10 ** 12)[1]
        ee1_k = v1_exp_iv(-r_e1 * svk, terms=14, scale=10 ** 12)[1]
        ee2_k = v1_exp_iv(-r_e2 * svk, terms=14, scale=10 ** 12)[1]
        et_k = v1_exp_iv(-r_t * svk, terms=14, scale=10 ** 12)[1]
        E_k = v1_q_div(V + eta0, vk + eta0) * (eps_h * eh_k + eps_e * ee1_k + eps_t * et_k)
        e2_k = e2_h * eh_k + e2_e * ee2_k + e2_t * et_k
        I_ramp_hi = I_ramp_hi + int_R_k * (gk * (one + E_k) + g2k * (one + E_k) * e2_k)
    I_ramp_hi = v1_round_up(I_ramp_hi, 10 ** 14)

    ln_ratio_lo, ln_ratio_hi = v1_log_iv(one + v1_q_div(eta0, L), terms=20)
    tail_coef = v1_q_div(eta0 - dI0, eta0 * eta0)
    ln_term = tail_coef * (ln_ratio_hi if tail_coef >= 0 else ln_ratio_lo)
    I_tail_hi = v1_round_up(ln_term + v1_q_div(dI0, eta0 * (L + eta0)), 10 ** 14)

    def v1_tail_exp_panel(rate: Q, is_g2: bool) -> Q:
        # Strict monotone upper bound on int_L^inf pref(v) * e^(-rate*(v - V)) dv
        acc = Q(0, 1)
        dv = v1_q_div(W_tail, Q(M_tail, 1))
        for k in range(M_tail):
            vk = L + dv * Q(k, 1)
            vk1 = L + dv * Q(k + 1, 1)
            if is_g2:
                pref = v1_q_div(one, vk * (vk + eta0) * (vk + eta0))
            else:
                pref = v1_q_div((V + eta0) * (vk + eta0 - dI0), vk * ((vk + eta0) ** 3))
            ek_hi = v1_exp_iv(-rate * (vk - V), terms=16, scale=10 ** 12)[1]
            ek1_lo = v1_exp_iv(-rate * (vk1 - V), terms=16, scale=10 ** 12)[0]
            v1_require(ek_hi >= ek1_lo, "exponential panel ordering failed")
            acc = acc + pref * v1_q_div(ek_hi - ek1_lo, rate)
        vend = L + W_tail
        if is_g2:
            pref_e = v1_q_div(one, vend * (vend + eta0) * (vend + eta0))
        else:
            pref_e = v1_q_div((V + eta0) * (vend + eta0 - dI0), vend * ((vend + eta0) ** 3))
        eend_hi = v1_exp_iv(-rate * (vend - V), terms=16, scale=10 ** 12)[1]
        acc = acc + pref_e * v1_q_div(eend_hi, rate)
        return v1_round_up(acc, 10 ** 14)

    I_tail_p1 = (
        eps_h * v1_tail_exp_panel(r_h, False)
        + eps_e * v1_tail_exp_panel(r_e1, False)
        + eps_t * v1_tail_exp_panel(r_t, False)
    )
    I_tail_p2 = (one + eps) * (
        e2_h * v1_tail_exp_panel(r_h, True)
        + e2_e * v1_tail_exp_panel(r_e2, True)
        + e2_t * v1_tail_exp_panel(r_t, True)
    )

    pole = Q(8, 1) * C * (I_ramp_hi + I_tail_hi + I_tail_p1 + I_tail_p2)

    # 5. First factor A
    M_val_lo = v1_round_dn(B0 * z0_lo, 10 ** 10)
    M_val_hi = v1_round_up(B0 * z0_hi, 10 ** 10)
    ln_M_lo = v1_log_iv(v1_q_div(M_val_lo, two * t))[0]
    ln_M_hi = v1_log_iv(v1_q_div(M_val_hi, two * t))[1]
    l0_lo = c + Q(4, 1) * ln_M_lo
    l0_hi = c + Q(4, 1) * ln_M_hi
    v1_require(l0_lo > Q(8, 1), "l0 > 8 required for concavity of u_m^3")

    z_psi = Q(1, 4) + v1_q_div(a, two)
    z3 = z_psi + Q(3, 1)
    psi_hi = (
        v1_log_iv(z3)[1]
        - v1_q_div(one, two * z3)
        - v1_q_div(one, z_psi)
        - v1_q_div(one, z_psi + one)
        - v1_q_div(one, z_psi + two)
    )
    c8_hi = v1_round_up(v1_q_div(ln105_hi, two) + v1_q_div(ln3_hi, Q(15, 1)), 10 ** 12)
    k0 = v1_q_div(c, two) - two * lnt_hi - c8_hi + lnpi_lo - psi_hi
    v1_require(k0 > 0 and l0_lo > Q(3, 1) * k0 and Q(1, 2) - v1_q_div(k0, l0_hi) > 0, "k0 range check failed")

    sig = Q(1, 2) + a
    diag_c = v1_q_div(v1_q_div(one, sig) + v1_q_div(one, sig - one), two)
    first = v1_q_div(
        D * D * (
            v1_q_div(one, Q(8, 1) * l0_lo)
            - v1_q_div(k0, Q(8, 1) * l0_hi * l0_hi)
            - v1_q_div(one - v1_q_div(two * k0, l0_lo), two * (l0_hi + Q(4, 1)) * (l0_hi + Q(4, 1)))
        )
        + (v1_q_div(two * B_dec * D, M_val_lo) + v1_q_div(B_dec * B_dec, M_val_lo * M_val_lo))
        * v1_q_div(Q(1, 2) - v1_q_div(k0, l0_hi), l0_lo * l0_lo)
        + (v1_q_div(D, two * M_val_lo) + v1_q_div(B_dec, M_val_lo * M_val_lo))
        * v1_q_div(diag_c, l0_lo ** 3),
        two * a,
    )

    # 6. Second factor B via Exact Separable 1D Moments, Exact Log-Moments, and Coprime-to-210 J5
    ah = a - Q(1, 2)
    rho_min = (
        -v1_q_div(one, V)
        - v1_q_div(two, V + eta0)
        - (v1_q_div(one, V + eta0) + Q(1, 8)) * eps
    )
    rho_prime_max = (
        v1_q_div(one, V * V)
        + v1_q_div(two, (V + eta0) * (V + eta0))
        + (v1_q_div(two, (V + eta0) * (V + eta0)) + v1_q_div(one, Q(4, 1) * (V + eta0)) + Q(1, 64)) * eps
    )
    alpha_rho = v1_q_div(U, V + eta0)
    v1_require(ah + rho_min > 0, "H >= 0 condition violated")
    v1_require(ah - v1_q_div(Q(3, 1) * alpha_rho, U) > 0, "bulk H - 3*alpha_rho*y > 0 violated")

    # Optimal Eq. (15) tangent at w0 > 25/16:
    #   Re psi(1/4 + i y / 2) <= (1/2) ln(w0) + (25/16 - w0)/(2 w0) + 4/75 + y^2/(8 w0)
    c_gamma = v1_q_div(one, Q(8, 1) * w0)
    ln_w0_hi = v1_log_iv(w0)[1]
    c_psi0_hi = v1_round_up(
        v1_q_div(ln_w0_hi, two) + v1_q_div(Q(25, 16) - w0, two * w0) + Q(4, 75),
        10 ** 12,
    )
    c16_hi = v1_round_up(c8_hi - lnpi_lo + c_psi0_hi, 10 ** 12)

    alpha0_b_lo, alpha0_b_hi = (Q(4, 1) * v for v in v1_log_iv(v1_q_div(x0_b, two)))
    alpha0_r_lo, alpha0_r_hi = (Q(4, 1) * v for v in v1_log_iv(v1_q_div(x0_r, two)))

    # Concavity of (u + 4 ln(s/2))^3 at s = x0_b, x0_r requires u + alpha0 >= 8 and 1 + 3*alpha0/U > 0:
    v1_require(U + alpha0_b_lo >= Q(8, 1) and U + alpha0_r_lo >= Q(8, 1), "concavity at x0 failed")
    v1_require(one + v1_q_div(alpha0_b_lo - Q(12, 1), U) > 0, "P x^2 nonnegativity failed")
    v1_require(one + v1_q_div(Q(3, 1) * alpha0_b_lo, U) > 0, "A0_b^2/u monotonicity failed")
    v1_require(one + v1_q_div(Q(3, 1) * alpha0_r_lo, U) > 0, "A0_r^2/u monotonicity failed")

    # Exact q_exact = c/2 - 2*ln(t) - c16 (need lower bound for -q_exact*y upper bound!)
    q_exact_lo = v1_round_dn(v1_q_div(c, two) - two * lnt_hi - c16_hi, 10 ** 12)
    v1_require(q_exact_lo > 0 and Q(1, 2) - v1_q_div(q_exact_lo, U) > 0, "q_exact range check failed")

    # Basis representation of W, U, S (pos part of x^2 W''), T (neg part of x^2 W'')
    basis: dict[str, list[tuple[int, Q, Q]]] = {
        "W": [(0, ci, li) for ci, li in zip(cs1, lams1)],
        "U": [(1, ci * li, li) for ci, li in zip(cs1, lams1)],
        "S": [(2, ci * li * li, li) for ci, li in zip(cs1, lams1) if ci > 0],
        "T": [(2, -ci * li * li, li) for ci, li in zip(cs1, lams1) if ci < 0],
    }

    disc_b = v1_q_div(B_dec, D * z0_lo)
    ln_z0_hi = v1_log_iv(z0_hi)[1]
    err_01 = v1_round_up(v1_q_div(D + B_dec * ln_z0_hi, D * z0_lo), 10 ** 14)

    H_harm: list[Q] = [Q(0, 1)]
    for p_k in range(1, 14):
        H_harm.append(H_harm[-1] + Q(1, p_k))

    # Precompute exact rational enclosures [M_lo, M_hi] and L_hi for all 1D moments
    M_hi: dict[tuple[str, str], list[Q]] = {}
    M_lo: dict[tuple[str, str], list[Q]] = {}
    L_hi: dict[tuple[str, str], list[Q]] = {}
    for f in ("W", "U", "S", "T"):
        for g in ("W", "U", "S", "T"):
            ahi: list[Q] = []
            alo: list[Q] = []
            alh: list[Q] = []
            for r in range(7):
                integ_lo = Q(0, 1)
                integ_hi = Q(0, 1)
                tv_hi = Q(0, 1)
                linteg_hi = Q(0, 1)
                ltv_hi = Q(0, 1)
                for df, cf, lf in basis[f]:
                    for dg, cg, lg in basis[g]:
                        p = r + df + dg
                        mu = lf + lg
                        coef = cf * cg
                        term_i = v1_q_div(coef * Q(v1_fact(p), 1), mu ** (p + 1))
                        integ_lo = integ_lo + term_i
                        integ_hi = integ_hi + term_i
                        if p == 0:
                            tv_k = one
                        else:
                            # TV(t^p e^(-mu t)) = 2 * (p / (e * mu))^p
                            tv_k = two * (v1_q_div(Q(p, 1), e_lo * mu) ** p)
                        tv_hi = tv_hi + v1_q_abs(coef) * tv_k

                        if f in ("W", "U") and g in ("W", "U"):
                            lmu_lo, lmu_hi = v1_log_iv(mu, terms=16, scale=10 ** 16)
                            # H_p - gamma - ln(mu) in [H_p - gamma_hi - lmu_hi, H_p - gamma_lo - lmu_lo]
                            fac_lo = H_harm[p] - gamma_hi - lmu_hi
                            fac_hi = H_harm[p] - gamma_lo - lmu_lo
                            if term_i >= 0:
                                linteg_hi = linteg_hi + term_i * fac_hi
                            else:
                                linteg_hi = linteg_hi + term_i * fac_lo
                            if p >= 1:
                                # Exact 2-line strictly concave TV(t^p ln(t) e^(-mu t)) = 2|m_-| + 2 m_+
                                # |m_-| <= (2/e) * ((p - 1/2)/(e*mu))^(p - 1/2), m_+ <= ((p+1)/(e*mu))^(p+1)
                                base_neg = v1_q_div(Q(2 * p - 1, 2), e_lo * mu)
                                pow_neg_hi = v1_pow_rat_iv(base_neg, 2 * p - 1, 2, scale=10 ** 12)[1]
                                m_neg_hi = v1_q_div(two, e_lo) * pow_neg_hi
                                m_pos_hi = v1_q_div(Q(p + 1, 1), e_lo * mu) ** (p + 1)
                                ltv_hi = ltv_hi + v1_q_abs(coef) * (two * m_neg_hi + two * m_pos_hi)

                ahi.append(v1_round_up(integ_hi + disc_b * tv_hi, 10 ** 14))
                lo_val = v1_round_dn(integ_lo - disc_b * tv_hi, 10 ** 14)
                alo.append(lo_val if lo_val > 0 else Q(0, 1))
                if f in ("W", "U") and g in ("W", "U"):
                    if r == 0 and f == "W" and g == "W":
                        # Split (0, 1] (monotone decreasing W(t)^2*(-ln t)) + [1, inf) (each e^(-mu t) ln(t) unimodal <= 1/(e*mu))
                        tv_1inf = Q(0, 1)
                        for _, cf, lf in basis["W"]:
                            for _, cg, lg in basis["W"]:
                                tv_1inf = tv_1inf + v1_q_abs(cf * cg) * v1_q_div(two, e_lo * (lf + lg))
                        alh.append(v1_round_up(linteg_hi + err_01 + disc_b * tv_1inf, 10 ** 14))
                    else:
                        alh.append(v1_round_up(linteg_hi + disc_b * ltv_hi, 10 ** 14))
            M_hi[(f, g)] = ahi
            M_lo[(f, g)] = alo
            if f in ("W", "U") and g in ("W", "U"):
                L_hi[(f, g)] = alh

    def sum2d(
        poly_x: dict[int, Q],
        terms_a: list[tuple[Q, str, str]],
        terms_b: list[tuple[Q, str, str]],
    ) -> Q:
        tot = Q(0, 1)
        for deg_k, ck in poly_x.items():
            if ck == 0:
                continue
            v1_require(ck >= 0, f"negative x^{deg_k} coefficient in sum2d")
            sub = Q(0, 1)
            for cA, fA, gA in terms_a:
                v1_require(cA >= 0, "negative coefficient in terms_a")
                for cB, fB, gB in terms_b:
                    v1_require(cB >= 0, "negative coefficient in terms_b")
                    m1 = M_hi[(fA, fB)]
                    m2 = M_hi[(gA, gB)]
                    sb = Q(0, 1)
                    for r in range(deg_k + 1):
                        sb = sb + Q(v1_comb(deg_k, r), 1) * m1[r] * m2[deg_k - r]
                    sub = sub + cA * cB * sb
            tot = tot + ck * sub
        return tot

    def sum2d_log(
        poly_x: dict[int, Q],
        terms_a: list[tuple[Q, str, str]],
        terms_b: list[tuple[Q, str, str]],
        scale_pos: Q = one,
        scale_neg: Q = one,
    ) -> Q:
        tot = Q(0, 1)
        for deg_k, ck in poly_x.items():
            if ck == 0:
                continue
            v1_require(ck >= 0, f"negative x^{deg_k} coefficient in sum2d_log")
            sub = Q(0, 1)
            for cA, fA, gA in terms_a:
                v1_require(cA >= 0, "negative coefficient in terms_a")
                for cB, fB, gB in terms_b:
                    v1_require(cB >= 0, "negative coefficient in terms_b")
                    m1h, m1l, l1h = M_hi[(fA, fB)], M_lo[(fA, fB)], L_hi[(fA, fB)]
                    m2h, m2l, l2h = M_hi[(gA, gB)], M_lo[(gA, gB)], L_hi[(gA, gB)]
                    sb = Q(0, 1)
                    for r in range(deg_k + 1):
                        cb = Q(v1_comb(deg_k, r), 1)
                        t1 = l1h[r] * (scale_pos * m2h[deg_k - r] if l1h[r] >= 0 else scale_neg * m2l[deg_k - r])
                        t2 = l2h[deg_k - r] * (scale_pos * m1h[r] if l2h[deg_k - r] >= 0 else scale_neg * m1l[r])
                        sb = sb + cb * (t1 + t2)
                    sub = sub + cA * cB * sb
            tot = tot + ck * sub
        return tot

    def collapse_y(p_xy: V1Poly) -> dict[int, Q]:
        out: dict[int, Q] = {}
        for (ix, jy), val in p_xy.items():
            v1_require(jy != 1, "non-integrable y^1 term")
            sc = one if jy == 0 else v1_q_div(one, Q(jy - 1, 1) * (U ** (jy - 1)))
            out[ix] = out.get(ix, Q(0, 1)) + val * sc
        return out

    xp = V1Poly({(1, 0): one})
    yp = V1Poly({(0, 1): one})

    A0_b = one + alpha0_b_hi * yp
    P = (xp ** 2) * (A0_b ** 2) * (one + (alpha0_b_hi - Q(12, 1)) * yp + v1_q_div(Q(12, 1), x0_b) * xp * yp)
    G_const = Q(1, 2) - q_exact_lo * yp
    ah_m3y = ah - (Q(3, 1) * alpha_rho) * yp

    v1_check_poly_nonneg_in_x(P, v1_q_div(one, U), "P")
    v1_check_poly_nonneg_in_x(G_const, v1_q_div(one, U), "G_const")
    v1_check_poly_nonneg_in_x(ah_m3y, v1_q_div(one, U), "ah_m3y")

    # J1 (bulk) with exact separable log(x1) + log(x2)
    PGc_y2 = (yp ** 2) * P * G_const
    Py3 = (yp ** 3) * P
    fac = D * D * (t ** 4) * ((one + eps) ** 2)
    t_WW = [(one, "W", "W")]
    t_UW = [(one, "U", "W"), (one, "W", "U")]

    bulk = fac * (
        sum2d(collapse_y(PGc_y2 * (ah_m3y ** 2)), t_WW, t_WW)
        + Q(1, 2) * sum2d(collapse_y(PGc_y2 * ah_m3y), t_WW, t_UW)
        + Q(1, 16) * sum2d(collapse_y(PGc_y2), t_UW, t_UW)
        + sum2d_log(collapse_y(Py3 * (ah_m3y ** 2)), t_WW, t_WW)
        + Q(1, 2) * sum2d_log(collapse_y(Py3 * ah_m3y), t_WW, t_UW)
        + Q(1, 16) * sum2d_log(collapse_y(Py3), t_UW, t_UW)
    )

    # J2 (shift) with exact sign-safe A0_b bounds on [U, inf) and exact log(x1)+log(x2)
    a0b_max_inf = (one + v1_q_div(alpha0_b_hi, U)) if alpha0_b_hi >= 0 else one
    a0b_u = one + v1_q_div(alpha0_b_hi, U)
    xpB = xp + B0
    xpB2 = xpB ** 2
    Pd = (
        (xpB2 - (xp ** 2)) * ((a0b_max_inf ** 3) + v1_q_div(Q(12, 1), x0_b) * (a0b_u ** 2) * xp.scale_div(U))
        + xpB2 * v1_q_div(Q(12, 1) * (a0b_u ** 2) * B0, x0_b * U)
    )
    v1_check_poly_nonneg_in_x(Pd, v1_q_div(one, U), "Pd")
    Pd_x = collapse_y(Pd)
    t_H0 = [(ah, "W", "W"), (Q(1, 4), "U", "W"), (Q(1, 4), "W", "U")]
    shift = fac * v1_q_div(Q(4, 1), U * U) * (
        Q(1, 2) * sum2d(Pd_x, t_H0, t_H0)
        + sum2d_log(Pd_x, t_H0, t_H0, scale_pos=v1_q_div(one, U), scale_neg=Q(0, 1))
    )

    # J3 (ramp) with exact sign-safe A0_r bounds on [U, U+h] and exact log(x1)+log(x2)
    a0r_max_ramp = (one + v1_q_div(alpha0_r_hi, U)) if alpha0_r_hi >= 0 else (one + v1_q_div(alpha0_r_hi, U + h))
    a0r_min_ramp = (one + v1_q_div(alpha0_r_lo, U + h)) if alpha0_r_lo >= 0 else (one + v1_q_div(alpha0_r_lo, U))
    a0r_u = one + v1_q_div(alpha0_r_hi, U)
    c_pr = (a0r_max_ramp ** 3) + v1_q_div(Q(12, 1) * (a0r_min_ramp ** 2) * (B0 - x0_r), x0_r * (U + h))
    v1_require(c_pr > 0, "Pr constant term nonpositive")
    Pr = xpB2 * (c_pr + v1_q_div(Q(12, 1), x0_r) * (a0r_u ** 2) * xp.scale_div(U))
    v1_check_poly_nonneg_in_x(Pr, v1_q_div(one, U), "Pr")
    Pr_x = collapse_y(Pr)
    r_shift = max(Q(0, 1), ah - v1_q_div(Q(3, 1) * alpha_rho, U + h))
    t_Hramp = [(v1_q_div(Q(6, 5), h) + r_shift, "W", "W"), (Q(1, 4), "U", "W"), (Q(1, 4), "W", "U")]
    ramp_q0 = Q(1, 2) - v1_q_div(q_exact_lo, U + h)
    v1_require(ramp_q0 > 0, "ramp_q0 nonpositive")
    ramp = fac * v1_q_div(one, U * U) * (
        ramp_q0 * sum2d(Pr_x, t_WW, t_Hramp)
        + sum2d_log(Pr_x, t_WW, t_Hramp, scale_pos=v1_q_div(one, U), scale_neg=v1_q_div(one, U + h))
    )

    # J4 (archimedean) with exact sign-safe Pmax on [U, inf)
    a0r_max_inf = (one + v1_q_div(alpha0_r_hi, U)) if alpha0_r_hi >= 0 else one
    Pmax = xpB2 * ((a0r_max_inf ** 3) + v1_q_div(Q(12, 1), x0_r) * (a0r_u ** 2) * xp.scale_div(U))
    v1_check_poly_nonneg_in_x(Pmax, v1_q_div(one, U), "Pmax")
    Pmax_x = collapse_y(Pmax)
    rp_c = max(v1_q_abs(a - one), v1_q_abs(a - one + two * rho_min))
    t_Rp = [(rp_c, "W", "W"), (Q(1, 2), "U", "W"), (Q(1, 2), "W", "U")]
    j0 = max(
        v1_q_abs(-Q(1, 2) * ah) + rho_prime_max,
        v1_q_abs((-Q(1, 2) + rho_min) * (ah + rho_min)) + rho_prime_max,
    )
    j1 = v1_q_div(
        max(v1_q_abs(Q(4, 1) * a - Q(5, 1)), v1_q_abs(Q(4, 1) * a - Q(5, 1) + Q(8, 1) * rho_min)),
        Q(16, 1),
    )
    t_Jmaj = [
        (j0, "W", "W"),
        (j1, "U", "W"),
        (j1, "W", "U"),
        (Q(1, 8), "U", "U"),
        (Q(1, 16), "S", "W"),
        (Q(1, 16), "T", "W"),
        (Q(1, 16), "W", "S"),
        (Q(1, 16), "W", "T"),
    ]
    arch = fac * c_gamma * (
        v1_q_div(Q(24, 1), (h ** 3) * (U ** 3)) * sum2d(Pmax_x, t_WW, t_WW)
        + Q(4, 1) * v1_q_div(Q(6, 5), h * (U ** 3)) * sum2d(Pmax_x, t_Rp, t_Rp)
        + v1_q_div(two, U * U) * sum2d(Pmax_x, t_Jmaj, t_Jmaj)
    )

    # J5 (prime terms) via Exact Coprime-to-210 4-Band g-Split Theorem:
    #   Band 1: g = 1 (weight 1, s <= 1/z0)
    #   Band 2: 11 <= g <= G_mid_max (exact sum, s <= G_mid_max/z0)
    #   Band 3: G_mid_max < g <= G_band2_max (weight <= z43_210 - 1 - sum_g_mid_lo, s <= G_band2_max/z0)
    #   Band 4: g > G_band2_max (exact Abel tail <= 3*D*G_band2_max^(-1/3) + B_dec*G_band2_max^(-4/3))
    b0_hi = v1_gamma_one_third_hi()
    z43_210_hi = v1_zeta_210_hi(4, 3, N_sum=N_zeta)
    sum_g_mid_lo = Q(0, 1)
    sum_g_mid_hi = Q(0, 1)
    for g_val in range(11, G_mid_max + 1):
        if v1_gcd(g_val, 210) == 1:
            gl, gh = v1_pow_rat_iv(Q(g_val, 1), -4, 3, scale=10 ** 10)
            sum_g_mid_lo = sum_g_mid_lo + gl
            sum_g_mid_hi = sum_g_mid_hi + gh
    # Exact lower bound on sum_{G_mid_max < g <= G_band2_max} g^(-4/3) is not needed if we use
    #   sum_{g > G_band2_max} g^(-4/3) <= 3*D*G_band2_max^(-1/3) + B_dec*G_band2_max^(-4/3),
    # and sum_{G_mid_max < g <= G_band2_max} g^(-4/3) <= z43_210_hi - 1 - sum_g_mid_lo!
    # Wait: even tighter, compute sum_g_b2_lo? Since Band 3 weight + Band 4 weight can simply be
    # split cleanly by exact Abel upper bound on Band 4 AND exact complement on Band 3:
    # For any S_3 <= S_4: w_3 * S_3 + w_4 * S_4 <= (W_rem - w_4)*S_3 + w_4*S_4 = W_rem*S_3 + w_4*(S_4 - S_3),
    # which is INCREASING in w_4! So plugging in UPPER bounds W_rem >= w_3+w_4 and w_4_hi >= w_4 is 100% SOUND!
    g2_m13_hi = v1_pow_rat_iv(Q(G_band2_max, 1), -1, 3, scale=10 ** 10)[1]
    g2_m43_hi = v1_q_div(g2_m13_hi, Q(G_band2_max, 1))
    w_rem_hi = max(Q(0, 1), z43_210_hi - one - sum_g_mid_lo)
    w_tail_hi = v1_round_up(Q(3, 1) * D * g2_m13_hi + B_dec * g2_m43_hi, 10 ** 10)
    if w_tail_hi > w_rem_hi:
        w_tail_hi = w_rem_hi

    ten_m23_hi = v1_pow_rat_iv(Q(10, 1), -2, 3, scale=10 ** 10)[1]
    c0_disc = one + Q(14, 5) * ten_m23_hi

    def gamma_shift_hi(i: int) -> Q:
        val = b0_hi
        for k_i in range(i):
            val = val * (Q(k_i, 1) + Q(1, 3))
        return val

    def b_gu_hi(i: int) -> Q:
        val = b0_hi
        if i:
            for k_i in range(i + 1):
                val = val * (Q(k_i, 1) + Q(1, 3))
        return val

    def S_i_bound(i: int, s_max: Q) -> Q:
        tot = Q(0, 1)
        s_13_hi = v1_root_iv(s_max, 3, scale=10 ** 10)[1]
        for cj, lj in zip(cs1, lams1):
            if cj <= 0:
                continue
            lj_pow_lo = v1_pow_rat_iv(lj, 3 * i + 1, 3, scale=10 ** 10)[0]
            if i == 0:
                term = v1_q_div(D * b0_hi, lj_pow_lo) + c0_disc * s_13_hi
            else:
                pk_base = v1_q_div(Q(3 * i - 2, 3), e_lo * lj)
                pk_hi = v1_pow_rat_iv(pk_base, 3 * i - 2, 3, scale=10 ** 10)[1]
                term = v1_q_div(D * gamma_shift_hi(i), lj_pow_lo) + J0 * s_max * pk_hi
            tot = tot + cj * term
        return v1_round_up(tot, 10 ** 10)

    def S_i_tail(i: int) -> Q:
        tot = Q(0, 1)
        for cj, lj in zip(cs1, lams1):
            if cj <= 0:
                continue
            lj_pow_lo = v1_pow_rat_iv(lj, 3 * i + 1, 3, scale=10 ** 10)[0]
            tot = tot + cj * v1_q_div(b_gu_hi(i), lj_pow_lo)
        return v1_round_up(tot, 10 ** 10)

    s1_max = v1_q_div(one, z0_lo)
    sm_max = v1_q_div(Q(G_mid_max, 1), z0_lo)
    sb2_max = v1_q_div(Q(G_band2_max, 1), z0_lo)
    S1_arr = [S_i_bound(i, s1_max) for i in range(6)]
    Sm_arr = [S_i_bound(i, sm_max) for i in range(6)]
    St_arr = [S_i_tail(i) for i in range(6)]
    # Cap Band 3 bound by St_arr elementwise so Sb2 <= St always holds!
    Sb2_arr = [min(S_i_bound(i, sb2_max), St_arr[i]) for i in range(6)]

    def m_fn_coprime(j: int) -> Q:
        s1 = Q(0, 1)
        sm = Q(0, 1)
        sb2 = Q(0, 1)
        st = Q(0, 1)
        for i in range(j + 1):
            cb = Q(v1_comb(j, i), 1)
            s1 = s1 + cb * S1_arr[i] * S1_arr[j - i]
            sm = sm + cb * Sm_arr[i] * Sm_arr[j - i]
            sb2 = sb2 + cb * Sb2_arr[i] * Sb2_arr[j - i]
            st = st + cb * St_arr[i] * St_arr[j - i]
        v1_require(st >= sb2, "expected st >= sb2 for 4-band split monotonicity")
        return s1 + sum_g_mid_hi * sm + (w_rem_hi - w_tail_hi) * sb2 + w_tail_hi * st

    hm_c = v1_certify_hm_c(cs1, lams1, ah, U_grid_panels, U_grid_xmax, e_lo)
    c22 = Q(1, 2) + v1_q_div(Q(7, 10), U)
    z0_m43 = v1_pow_rat_iv(z0_lo, -4, 3, scale=10 ** 12)[1]
    H_poly = ah + (xp * lam_ratio).scale_div(Q(4, 1))
    pm_poly = Pmax * (one + Q(3, 1) * H_poly)
    pm_val = sum((coef * m_fn_coprime(i) for (i, _), coef in pm_poly.items()), Q(0, 1))
    arith = v1_q_div(Q(4, 1) * c22 * hm_c * ((one + eps) ** 2) * (t ** 4) * z0_m43, U) * pm_val

    # J6 (conductor-1 pole term)
    c_pole_sum = sum((coef * c_pos * c_pos * Q(v1_fact(i), 1) for i, coef in Pmax_x.items()), Q(0, 1))
    C_pole = (Q(1, 2) + v1_q_div(one, z0_lo)) * c_pole_sum
    triv_c = v1_q_div(a * a - Q(1, 4), Q(4, 1))
    triv = v1_q_div(triv_c * ((one + eps) ** 2) * (t ** 4) * Q(4, 1) * C_pole, U * U * z0_lo)

    second = bulk + shift + ramp + arch + arith + triv
    rad = ((Q(8, 1) * delta * F0) ** 2) * first * second
    sq_scale = 10 ** 16
    rad_scaled_ceil = (rad.numerator * (sq_scale * sq_scale) + rad.denominator - 1) // rad.denominator
    zeros = Q(v1_isqrt_ceil(rad_scaled_ceil), sq_scale)
    v1_require(zeros * zeros >= rad, "isqrt_ceil soundness check failed")

    upper = B_rem + pole + zeros
    v1_require(
        upper < target_ub,
        f"upper bound {v1_fmt_ceil(upper, 10)} >= target {v1_fmt_floor(target_ub, 10)}",
    )

    return {
        "verifier": "V1_exact_fraction",
        "mode": mode,
        "gamma_E_lo": v1_fmt_floor(gamma_lo, 12),
        "gamma_E_hi": v1_fmt_ceil(gamma_hi, 12),
        "I1_lo": v1_fmt_floor(I1_lo, 12),
        "I2_lo": v1_fmt_floor(I2_lo, 12),
        "eta0": v1_fmt_floor(eta0, 12),
        "dI0": v1_fmt_floor(dI0, 12),
        "c": str(c),
        "U": v1_fmt_floor(U, 10),
        "z0_lo": v1_fmt_floor(z0_lo, 6),
        "I_odd_1": v1_fmt_ceil(ws1["I_odd"], 8),
        "TV_odd_1": v1_fmt_ceil(ws1["TV_odd"], 6),
        "C_half_1": v1_fmt_ceil(C_half_1, 8),
        "C_ev_1": v1_fmt_ceil(ws1["C_ev_coef"], 8),
        "C_tail_1": v1_fmt_ceil(ws1["C_tail_coef"], 8),
        "I_odd_2": v1_fmt_ceil(ws2["I_odd"], 8),
        "TV_odd_2": v1_fmt_ceil(ws2["TV_odd"], 6),
        "C_half_2": v1_fmt_ceil(C_half_2, 8),
        "C_ev_2": v1_fmt_ceil(ws2["C_ev_coef"], 8),
        "C_tail_2": v1_fmt_ceil(ws2["C_tail_coef"], 8),
        "hm_c_hi": v1_fmt_ceil(hm_c, 8),
        "eps": v1_fmt_ceil(eps, 10),
        "B_rem": v1_fmt_ceil(B_rem, 12),
        "pole_P0": v1_fmt_ceil(pole, 12),
        "first_A": v1_fmt_ceil(first, 14),
        "second_B": v1_fmt_ceil(second, 14),
        "J1_bulk": v1_fmt_ceil(bulk, 14),
        "J2_shift": v1_fmt_ceil(shift, 14),
        "J3_ramp": v1_fmt_ceil(ramp, 14),
        "J4_arch": v1_fmt_ceil(arch, 14),
        "J5_arith": v1_fmt_ceil(arith, 14),
        "J6_triv": v1_fmt_ceil(triv, 14),
        "zeros": v1_fmt_ceil(zeros, 12),
        "upper_bound_ceil_12d": v1_fmt_ceil(upper, 12),
        "target_upper_bound": f"{target_ub.numerator}/{target_ub.denominator}",
        "margin_floor_10d": v1_fmt_floor(target_ub - upper, 10),
    }


def main() -> int:
    t0 = time.monotonic()
    here = pathlib.Path(__file__).resolve().parent
    cert_path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else here.joinpath("c81a_v2_certificate.json")
    cert = v1_load_json_strict(cert_path)
    res_rec = v1_verify_certificate(cert, mode="record")
    res_col = v1_verify_certificate(cert, mode="positive_control_col2026")
    res_tir = v1_verify_certificate(cert, mode="positive_control_tir2026_v2")
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    out = {
        "status": "PASS",
        "elapsed_ms": elapsed_ms,
        "record": res_rec,
        "positive_control_col2026": res_col,
        "positive_control_tir2026_v2": res_tir,
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
