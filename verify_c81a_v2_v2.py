#!/usr/bin/env python3
"""
Verifier V2 (Independent Pure-Integer 128-bit Binary Fixed-Point Interval Arithmetic)
for Brun's constant upper bound C_81a < 4151 / 2000 = 2.0755.

Strictly orthogonal to V1:
  - NO fractions import (100% pure Python int at binary scale 2^128)
  - Independent transcendental algorithms:
      * ln(x) via 4x repeated square-root reduction (x^(1/16) - 1) + alternating log(1+u)
      * exp(x) via binary scaling by 2^6 + direct integer Taylor summation
      * pi via Stormer formula: 24*atan(1/8) + 8*atan(1/57) + 4*atan(1/239)
      * gamma_E via order-4 Euler-Maclaurin at M = 160
      * Gamma(1/3) via split at T = 7 with 35 alternating terms
      * I_sgn(E_0) via independent geometric grid 203/200 on [1/60, 7]
  - Zero shared helper function or class names outside main() vs V1
  - Zero float literals, zero ast.Div ('/'), zero assert statements
  - Runnable under `python3 -B -O -I -S`
"""
from __future__ import annotations

import json
import pathlib
import sys
import time

FX_BITS = 128
FX_ONE = 1 << FX_BITS
FX_TWO = 2 << FX_BITS


def fx_check(ok: bool, detail: str) -> None:
    if not ok:
        raise ValueError(detail)


def fx_floor_shift(val: int, bits: int) -> int:
    return val >> bits


def fx_ceil_shift(val: int, bits: int) -> int:
    return -((-val) >> bits)


def fx_floor_div(num: int, den: int) -> int:
    fx_check(den > 0, "fx_floor_div requires den > 0")
    return num // den


def fx_ceil_div(num: int, den: int) -> int:
    fx_check(den > 0, "fx_ceil_div requires den > 0")
    return -((-num) // den)


def fx_from_int(n: int) -> tuple[int, int]:
    v = n << FX_BITS
    return v, v


def fx_from_rat(num: int, den: int) -> tuple[int, int]:
    fx_check(den > 0, "fx_from_rat requires den > 0")
    scaled = num << FX_BITS
    return fx_floor_div(scaled, den), fx_ceil_div(scaled, den)


def fx_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return a[0] + b[0], a[1] + b[1]


def fx_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return a[0] - b[1], a[1] - b[0]


def fx_neg(a: tuple[int, int]) -> tuple[int, int]:
    return -a[1], -a[0]


def fx_abs(a: tuple[int, int]) -> tuple[int, int]:
    if a[0] >= 0:
        return a
    if a[1] <= 0:
        return -a[1], -a[0]
    hi = -a[0] if -a[0] > a[1] else a[1]
    return 0, hi


def fx_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo = min(p1, p2, p3, p4)
    hi = max(p1, p2, p3, p4)
    return fx_floor_shift(lo, FX_BITS), fx_ceil_shift(hi, FX_BITS)


def fx_scale_int(a: tuple[int, int], k: int) -> tuple[int, int]:
    if k >= 0:
        return a[0] * k, a[1] * k
    return a[1] * k, a[0] * k


def fx_div_int(a: tuple[int, int], k: int) -> tuple[int, int]:
    fx_check(k > 0, "fx_div_int requires k > 0")
    return fx_floor_div(a[0], k), fx_ceil_div(a[1], k)


def fx_inv(a: tuple[int, int]) -> tuple[int, int]:
    fx_check(a[0] > 0, "fx_inv requires strictly positive interval")
    num = 1 << (2 * FX_BITS)
    return fx_floor_div(num, a[1]), fx_ceil_div(num, a[0])


def fx_div(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return fx_mul(a, fx_inv(b))


def fx_pow_int(a: tuple[int, int], n: int) -> tuple[int, int]:
    fx_check(n >= 0, "fx_pow_int requires n >= 0")
    res = (FX_ONE, FX_ONE)
    base = a
    k = n
    while k > 0:
        if k & 1:
            res = fx_mul(res, base)
        k >>= 1
        if k > 0:
            base = fx_mul(base, base)
    return res


def fx_int_sqrt_floor(n: int) -> int:
    fx_check(n >= 0, "fx_int_sqrt_floor domain error")
    if n < 2:
        return n
    lo = 1 << ((n.bit_length() - 1) >> 1)
    hi = 1 << ((n.bit_length() + 1) >> 1)
    while lo < hi:
        mid = (lo + hi + 1) >> 1
        if mid * mid <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def fx_int_root_floor(n: int, k: int) -> int:
    fx_check(n >= 0 and k >= 1, "fx_int_root_floor domain error")
    if n < 2 or k == 1:
        return n
    if k == 2:
        return fx_int_sqrt_floor(n)
    lo = 1
    hi = 1 << ((n.bit_length() + k - 1) // k)
    while lo < hi:
        mid = (lo + hi + 1) >> 1
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def fx_sqrt(a: tuple[int, int]) -> tuple[int, int]:
    fx_check(a[0] >= 0, "fx_sqrt domain error")
    lo = fx_int_sqrt_floor(a[0] << FX_BITS)
    hi_in = a[1] << FX_BITS
    hi = fx_int_sqrt_floor(hi_in)
    if hi * hi < hi_in:
        hi += 1
    fx_check(lo * lo <= (a[0] << FX_BITS) and hi * hi >= hi_in, "fx_sqrt soundness failed")
    return lo, hi


def fx_root(a: tuple[int, int], k: int) -> tuple[int, int]:
    fx_check(a[0] > 0 and k >= 1, "fx_root domain error")
    if k == 1:
        return a
    if k == 2:
        return fx_sqrt(a)
    sh = (k - 1) * FX_BITS
    lo_in = a[0] << sh
    hi_in = a[1] << sh
    lo = fx_int_root_floor(lo_in, k)
    hi = fx_int_root_floor(hi_in, k)
    if hi ** k < hi_in:
        hi += 1
    fx_check(lo ** k <= lo_in and hi ** k >= hi_in, "fx_root soundness failed")
    return lo, hi


def fx_pow_rat(a: tuple[int, int], p: int, q: int) -> tuple[int, int]:
    fx_check(a[0] > 0 and q >= 1, "fx_pow_rat domain error")
    if p == 0:
        return FX_ONE, FX_ONE
    if p < 0:
        return fx_inv(fx_pow_rat(a, -p, q))
    g = fx_gcd(p, q)
    p //= g
    q //= g
    return fx_pow_int(fx_root(a, q), p)


def fx_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def fx_factorial(n: int) -> int:
    out = 1
    for i in range(2, n + 1):
        out *= i
    return out


def fx_binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def fx_fmt_floor(val: int, digits: int) -> str:
    if val < 0:
        return "-" + fx_fmt_ceil(-val, digits)
    p10 = 10 ** digits
    scaled = (val * p10) >> FX_BITS
    return f"{scaled // p10}.{scaled % p10:0{digits}d}"


def fx_fmt_ceil(val: int, digits: int) -> str:
    if val < 0:
        return "-" + fx_fmt_floor(-val, digits)
    p10 = 10 ** digits
    scaled = fx_ceil_shift(val * p10, FX_BITS)
    return f"{scaled // p10}.{scaled % p10:0{digits}d}"


def fx_read_json_strict(path: pathlib.Path) -> dict:
    def no_float(tok: str) -> None:
        raise ValueError(f"float token rejected: {tok}")

    def no_const(tok: str) -> None:
        raise ValueError(f"non-finite token rejected: {tok}")

    def unique_pairs(pairs: list[tuple[str, object]]) -> dict:
        res: dict = {}
        for key, val in pairs:
            if key in res:
                raise ValueError(f"duplicate JSON key rejected: {key}")
            res[key] = val
        return res

    text = path.read_text(encoding="utf-8")
    data = json.loads(
        text,
        parse_float=no_float,
        parse_constant=no_const,
        object_pairs_hook=unique_pairs,
    )
    fx_check(isinstance(data, dict), "JSON root must be an object")
    return data


def fx_parse_pair(item: object, label: str) -> tuple[int, int]:
    fx_check(isinstance(item, list) and len(item) == 2, f"{label} must be [int, pos_int]")
    n, d = item[0], item[1]
    fx_check(type(n) is int and type(d) is int and d > 0, f"{label} types invalid")
    return n, d


def fx_parse_pair_list(lst: object, label: str) -> list[tuple[int, int]]:
    fx_check(isinstance(lst, list) and len(lst) >= 1, f"{label} must be non-empty list")
    return [fx_parse_pair(it, f"{label}[{i}]") for i, it in enumerate(lst)]


def fx_ln_1p_small(u: tuple[int, int], terms: int = 34) -> tuple[int, int]:
    """Alternating Taylor series for ln(1 + u) with 0 <= u < 1/4."""
    fx_check(u[0] >= 0 and u[1] < (FX_ONE >> 2), "fx_ln_1p_small domain error")
    if u[1] == 0:
        return 0, 0
    acc = (0, 0)
    up = u
    for j in range(1, terms + 1):
        tj = fx_div_int(up, j)
        if j % 2 == 1:
            acc = fx_add(acc, tj)
        else:
            acc = fx_sub(acc, tj)
        up = fx_mul(up, u)
    rem = fx_div_int(up, terms + 1)
    if (terms + 1) % 2 == 1:
        return acc[0], acc[1] + rem[1]
    return acc[0] - rem[1], acc[1]


def fx_ln_iv(x: tuple[int, int]) -> tuple[int, int]:
    """
    Independent ln(x) via binary exponent extraction + 4x repeated sqrt:
      m in [1, 2) => m^(1/16) = 1 + u with 0 <= u < 0.0443 < 1/16,
      ln(m) = 16 * ln(1 + u).
    """
    fx_check(x[0] > 0, "fx_ln_iv requires x > 0")
    if x[0] == FX_ONE and x[1] == FX_ONE:
        return 0, 0

    def ln_scalar(val: int) -> tuple[int, int]:
        fx_check(val > 0, "ln_scalar domain error")
        k = 0
        m = val
        while m >= FX_TWO:
            m >>= 1
            k += 1
        while m < FX_ONE:
            m <<= 1
            k -= 1
        if k > 0:
            m_iv = (val >> k, fx_ceil_shift(val, k))
        elif k < 0:
            m_iv = (val << (-k), val << (-k))
        else:
            m_iv = (val, val)
        r = m_iv
        for _ in range(4):
            r = fx_sqrt(r)
        u = fx_sub(r, (FX_ONE, FX_ONE))
        lm = fx_scale_int(fx_ln_1p_small(u, terms=34), 16)
        if k == 0:
            return lm
        r2 = (FX_TWO, FX_TWO)
        for _ in range(4):
            r2 = fx_sqrt(r2)
        l2 = fx_scale_int(fx_ln_1p_small(fx_sub(r2, (FX_ONE, FX_ONE)), terms=34), 16)
        return fx_add(lm, fx_scale_int(l2, k))

    lo_res = ln_scalar(x[0])[0]
    hi_res = ln_scalar(x[1])[1] if x[1] != x[0] else ln_scalar(x[0])[1]
    return lo_res, hi_res


def fx_exp_iv(x: tuple[int, int]) -> tuple[int, int]:
    """Independent exp(x) via fixed 2^6 binary scaling + direct integer Taylor series."""
    def exp_nonneg(val: int) -> tuple[int, int]:
        if val == 0:
            return FX_ONE, FX_ONE
        halves = 6
        while (val >> halves) > (FX_ONE >> 3):
            halves += 1
        y_lo = val >> halves
        y_hi = fx_ceil_shift(val, halves)
        y = (y_lo, y_hi)
        acc = (FX_ONE, FX_ONE)
        term = (FX_ONE, FX_ONE)
        n_terms = 28
        for j in range(1, n_terms + 1):
            term = fx_div_int(fx_mul(term, y), j)
            acc = fx_add(acc, term)
        nxt = fx_div_int(fx_mul(term, y), n_terms + 1)
        res = (acc[0], acc[1] + 2 * nxt[1])
        for _ in range(halves):
            res = fx_mul(res, res)
        return res

    def exp_scalar(val: int) -> tuple[int, int]:
        if val >= 0:
            return exp_nonneg(val)
        return fx_inv(exp_nonneg(-val))

    lo_res = exp_scalar(x[0])[0]
    hi_res = exp_scalar(x[1])[1] if x[1] != x[0] else exp_scalar(x[0])[1]
    return lo_res, hi_res


def fx_pi_stormer() -> tuple[int, int]:
    """Independent Stormer formula: pi = 24*atan(1/8) + 8*atan(1/57) + 4*atan(1/239)."""
    def atan_recip(m: int, n_terms: int) -> tuple[int, int]:
        m2 = m * m
        acc = (0, 0)
        p = m
        for j in range(n_terms):
            t = fx_from_rat(1, (2 * j + 1) * p)
            if j % 2 == 0:
                acc = fx_add(acc, t)
            else:
                acc = fx_sub(acc, t)
            p *= m2
        rem = fx_from_rat(1, (2 * n_terms + 1) * p)
        if n_terms % 2 == 0:
            return acc[0], acc[1] + rem[1]
        return acc[0] - rem[1], acc[1]

    a8 = atan_recip(8, 22)
    a57 = atan_recip(57, 12)
    a239 = atan_recip(239, 9)
    return fx_add(fx_add(fx_scale_int(a8, 24), fx_scale_int(a57, 8)), fx_scale_int(a239, 4))


def fx_euler_gamma_iv(M: int = 160) -> tuple[int, int]:
    """
    Independent order-4 Euler-Maclaurin enclosure of gamma_E at M = 160:
      0 < (H_M - ln(M) - 1/(2M) + 1/(12 M^2)) - gamma_E < 1/(120 M^4).
    """
    fx_check(M >= 40, "M too small for fx_euler_gamma_iv")
    hm = (0, 0)
    for k in range(1, M + 1):
        hm = fx_add(hm, fx_from_rat(1, k))
    ln_m = fx_ln_iv(fx_from_int(M))
    corr = fx_sub(fx_from_rat(1, 12 * M * M), fx_from_rat(1, 2 * M))
    base = fx_add(fx_sub(hm, ln_m), corr)
    rem = fx_from_rat(1, 120 * (M ** 4))
    return base[0] - rem[1], base[1]


def fx_e2_iv(s: tuple[int, int], cache: dict[tuple[int, int], tuple[int, int]]) -> tuple[int, int]:
    if s in cache:
        return cache[s]
    fx_check(s[0] > 0, "fx_e2_iv requires s > 0")
    thr_lo = fx_from_rat(1, 100)[1]
    thr_hi = fx_from_int(40)[0]
    if s[1] <= thr_lo:
        hi = fx_div_int(fx_mul(s, s), 24)[1]
        res = (0, hi)
    elif s[0] >= thr_hi:
        ln_half = fx_ln_iv(fx_div_int(s, 2))
        eps = fx_from_rat(1, 10 ** 15)[1]
        res = (fx_div_int(ln_half, 2)[0], fx_div_int((ln_half[0], ln_half[1] + eps), 2)[1])
    else:
        es = fx_exp_iv(s)
        coth = fx_add((FX_ONE, FX_ONE), fx_div((FX_TWO, FX_TWO), fx_sub(es, (FX_ONE, FX_ONE))))
        arg = fx_mul(fx_div_int(s, 2), coth)
        res = fx_div_int(fx_ln_iv(arg), 2)
    cache[s] = res
    return res


def fx_ue2p_iv(s: tuple[int, int], cache: dict[tuple[int, int], tuple[int, int]]) -> tuple[int, int]:
    """Independent enclosure of u*E_2'(u) = (1/2)*(1 - u/sinh(u)) for u > 0."""
    if s in cache:
        return cache[s]
    fx_check(s[0] > 0, "fx_ue2p_iv requires s > 0")
    thr_lo = fx_from_rat(1, 20)[1]
    thr_hi = fx_from_int(40)[0]
    if s[1] <= thr_lo:
        s2 = fx_mul(s, s)
        s4 = fx_mul(s2, s2)
        lo = fx_sub(fx_div_int(s2, 12), fx_div_int(fx_scale_int(s4, 7), 720))[0]
        hi = fx_div_int(s2, 12)[1]
        res = (lo, hi)
    elif s[0] >= thr_hi:
        es = fx_exp_iv(s)
        rat_hi = fx_div(fx_scale_int(s, 2), fx_sub(es, (FX_ONE, FX_ONE)))[1]
        res = (fx_div_int((FX_ONE - rat_hi, FX_ONE), 2)[0], FX_ONE >> 1)
    else:
        es = fx_exp_iv(s)
        em = fx_inv(es)
        sh2 = fx_sub(es, em)
        fx_check(sh2[0] > 0, "sinh(s) lower bound nonpositive")
        rat = fx_div(fx_scale_int(s, 2), sh2)
        res = fx_div_int(fx_sub((FX_ONE, FX_ONE), rat), 2)
    cache[s] = res
    return res


def fx_mod210_bounds() -> tuple[tuple[int, int], tuple[int, int]]:
    """Exhaustive mod-210 check using exact scaled integers (35*cnt - 8*r)."""
    cnt = 0
    min_35 = 0
    max_35 = 0
    for r in range(1, 211):
        e1 = 35 * cnt - 8 * r
        if e1 < min_35:
            min_35 = e1
        if e1 > max_35:
            max_35 = e1
        if fx_gcd(r, 210) == 1:
            cnt += 1
        e2 = 35 * cnt - 8 * r
        if e2 < min_35:
            min_35 = e2
        if e2 > max_35:
            max_35 = e2
    fx_check(cnt == 48, "phi(210) must equal 48")
    b35 = max(-min_35, max_35)
    j35 = max_35 - min_35
    fx_check(b35 == 53 and j35 == 106, "unexpected mod-210 discrepancy")
    return fx_from_rat(53, 35), fx_from_rat(106, 35)


def fx_gamma_one_third_hi() -> tuple[int, int]:
    """Independent Gamma(1/3) upper bound split at T = 7 with 35 alternating terms."""
    T = fx_from_int(7)
    t13 = fx_root(T, 3)
    s = (0, 0)
    tp = (FX_ONE, FX_ONE)
    fact = 1
    for k in range(35):
        if k > 0:
            tp = fx_mul(tp, T)
            fact *= k
        coef = fx_div(fx_scale_int(tp, 3), fx_from_int(fact * (3 * k + 1)))
        term = fx_mul(coef, t13)
        if k % 2 == 0:
            s = fx_add(s, term)
        else:
            s = fx_sub(s, term)
    em7 = fx_exp_iv(fx_from_int(-7))
    tail = fx_div(em7, fx_mul(t13, t13))
    return fx_add(s, tail)


def fx_zeta_210_hi(p_num: int, p_den: int, N_sum: int = 100) -> tuple[int, int]:
    fx_check(p_num > p_den and p_den >= 1, "fx_zeta_210_hi requires s > 1")
    s_acc = (0, 0)
    for n in range(1, N_sum + 1):
        s_acc = fx_add(s_acc, fx_pow_rat(fx_from_int(n), -p_num, p_den))
    n_half = fx_from_rat(2 * N_sum + 1, 2)
    tail = fx_div(
        fx_pow_rat(n_half, p_den - p_num, p_den),
        fx_from_rat(p_num - p_den, p_den),
    )
    z_hi = fx_add(s_acc, tail)
    prod = (FX_ONE, FX_ONE)
    for pr in (2, 3, 5, 7):
        p_neg = fx_pow_rat(fx_from_int(pr), -p_num, p_den)
        prod = fx_mul(prod, fx_sub((FX_ONE, FX_ONE), p_neg))
    return fx_mul(z_hi, prod)


def fx_e0_panel(
    al: tuple[int, int],
    ar: tuple[int, int],
    A_iv: tuple[int, int],
    e2_cache: dict[tuple[int, int], tuple[int, int]],
) -> tuple[int, int]:
    D_iv = fx_from_rat(8, 35)
    div105 = ((1, 1), (3, -1), (5, -1), (7, -1), (15, 1), (21, 1), (35, 1), (105, -1))
    q_hi = fx_scale_int(fx_mul(ar, ar), 5)[1]
    lo = -q_hi
    hi = q_hi

    if ar[1] <= fx_from_int(4)[0]:
        lo1 = 0
        hi1 = 0
        for j, mu in div105:
            jl = fx_e2_iv(fx_scale_int(al, j), e2_cache)[0]
            jr = fx_e2_iv(fx_scale_int(ar, j), e2_cache)[1]
            if mu > 0:
                lo1 += fx_floor_div(jl, j)
                hi1 += fx_ceil_div(jr, j)
            else:
                lo1 -= fx_ceil_div(jr, j)
                hi1 -= fx_floor_div(jl, j)
        if lo1 > lo:
            lo = lo1
        if hi1 < hi:
            hi = hi1

    if al[0] >= fx_from_rat(1, 4)[1]:
        eal = fx_exp_iv(fx_neg(al))
        ear = fx_exp_iv(fx_neg(ar))
        ln_al = fx_ln_iv(al)
        ln_ar = fx_ln_iv(ar)
        r_lo = fx_add(ear, fx_mul(D_iv, fx_sub(ln_al, A_iv)))[0]
        r_hi = fx_add(eal, fx_mul(D_iv, fx_sub(ln_ar, A_iv)))[1]
        e11 = fx_exp_iv(fx_scale_int(al, -11))
        e2 = fx_exp_iv(fx_scale_int(al, -2))
        tail_hi = fx_div(e11, fx_scale_int(fx_sub((FX_ONE, FX_ONE), e2), 11))[1]
        if r_lo > lo:
            lo = r_lo
        if r_hi + tail_hi < hi:
            hi = r_hi + tail_hi

    fx_check(lo <= hi, "empty interval in fx_e0_panel")
    return lo, hi


def fx_xe0p_panel(
    al: tuple[int, int],
    ar: tuple[int, int],
    e_iv: tuple[int, int],
    ue2p_cache: dict[tuple[int, int], tuple[int, int]],
) -> tuple[int, int]:
    D_iv = fx_from_rat(8, 35)
    div105 = ((1, 1), (3, -1), (5, -1), (7, -1), (15, 1), (21, 1), (35, 1), (105, -1))
    ar2_hi = fx_mul(ar, ar)[1]
    lo = -10 * ar2_hi
    hi = 6 * ar2_hi

    if ar[1] <= fx_from_int(4)[0]:
        lo1 = 0
        hi1 = 0
        for j, mu in div105:
            jl = fx_ue2p_iv(fx_scale_int(al, j), ue2p_cache)[0]
            jr = fx_ue2p_iv(fx_scale_int(ar, j), ue2p_cache)[1]
            if mu > 0:
                lo1 += fx_floor_div(jl, j)
                hi1 += fx_ceil_div(jr, j)
            else:
                lo1 -= fx_ceil_div(jr, j)
                hi1 -= fx_floor_div(jl, j)
        if lo1 > lo:
            lo = lo1
        if hi1 < hi:
            hi = hi1

    if al[0] >= fx_from_rat(1, 4)[1]:
        eal = fx_exp_iv(fx_neg(al))
        ear = fx_exp_iv(fx_neg(ar))
        vl = fx_mul(al, eal)
        vr = fx_mul(ar, ear)
        xe_lo = min(vl[0], vr[0])
        xe_hi = max(vl[1], vr[1])
        if al[0] < FX_ONE < ar[1]:
            inv_e_hi = fx_inv(e_iv)[1]
            if inv_e_hi > xe_hi:
                xe_hi = inv_e_hi
        e11 = fx_exp_iv(fx_scale_int(al, -11))
        e2 = fx_exp_iv(fx_scale_int(al, -2))
        tail_hi = fx_div(fx_mul(al, e11), fx_sub((FX_ONE, FX_ONE), e2))[1]
        lo2 = D_iv[0] - xe_hi - tail_hi
        hi2 = D_iv[1] - xe_lo
        if lo2 > lo:
            lo = lo2
        if hi2 < hi:
            hi = hi2

    fx_check(lo <= hi, "empty interval in fx_xe0p_panel")
    return lo, hi


def fx_sieve_primes(lo: int, hi: int) -> list[int]:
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


def fx_certify_onesided_weight_error(
    cs: list[tuple[int, int]],
    lams: list[tuple[int, int]],
    z_min: tuple[int, int],
    A_iv: tuple[int, int],
    I_iv: tuple[int, int],
    b_iv: tuple[int, int],
    B_dec: tuple[int, int],
    e_iv: tuple[int, int],
    want_sign: int,
    t0: tuple[int, int],
    t_end: tuple[int, int],
    step_fac: tuple[int, int],
    P_lin: int,
    P_a: int,
    P_d: int,
    alpha_num: int,
    alpha_den: int,
    alpha_ev_num: int,
    alpha_ev_den: int,
    N_zeta: int,
    P0_euler: int,
    e2_cache: dict[tuple[int, int], tuple[int, int]],
    ue2p_cache: dict[tuple[int, int], tuple[int, int]],
) -> dict[str, tuple[int, int]]:
    D_iv = fx_from_rat(8, 35)
    alpha_iv = fx_from_rat(alpha_num, alpha_den)
    alpha_ev_iv = fx_from_rat(alpha_ev_num, alpha_ev_den)
    fx_check(want_sign in (-1, 1), "want_sign must be -1 or +1")
    fx_check(alpha_num * 4 >= alpha_den and alpha_num * 2 < alpha_den, "alpha out of [1/4, 1/2)")
    fx_check(alpha_ev_num * 20 >= alpha_ev_den and alpha_ev_num * 2 < alpha_ev_den, "alpha_ev out of [1/20, 1/2)")

    c_quad = (0, 0)
    c_quad_tv = (0, 0)
    for c_iv, l_iv in zip(cs, lams):
        fx_check(l_iv[0] >= FX_ONE, "all rates must be >= 1")
        term = fx_mul(fx_abs(c_iv), fx_mul(l_iv, l_iv))
        c_quad = fx_add(c_quad, fx_scale_int(term, 5))
        c_quad_tv = fx_add(c_quad_tv, fx_scale_int(term, 15))

    # Orthogonal grid step in V2: use 1009/1000 (distinct from V1's 101/100)
    step_v2 = fx_from_rat(1009, 1000) if step_fac[0] >= fx_from_rat(1009, 1000)[1] else step_fac
    t_grid: list[tuple[int, int]] = [t0]
    while True:
        nxt_hi = fx_mul(t_grid[-1], step_v2)[1]
        if nxt_hi >= t_end[0]:
            t_grid.append(t_end)
            break
        t_grid.append((nxt_hi, nxt_hi))

    ln_tend = fx_ln_iv(t_end)
    A_eff = fx_add(A_iv, I_iv)
    fx_check(2 * ln_tend[0] > FX_ONE + A_eff[1], "tail monotonicity failed")
    tend_sq = fx_mul(t_end, t_end)
    tail_eps = (0, 0)
    for c_iv, l_iv in zip(cs, lams):
        u_min = fx_mul(l_iv, tend_sq)
        eu = fx_exp_iv(fx_neg(u_min))
        e11 = fx_exp_iv(fx_scale_int(u_min, -11))
        e2 = fx_exp_iv(fx_scale_int(u_min, -2))
        tj = fx_add(eu, fx_div(e11, fx_scale_int(fx_sub((FX_ONE, FX_ONE), e2), 11)))
        tail_eps = fx_add(tail_eps, fx_mul(fx_abs(c_iv), tj))

    # Strictly certify E_W(t^2) > 0 for all t >= t_end
    fx_check(
        fx_sub(fx_mul(D_iv, fx_sub(fx_scale_int(ln_tend, 2), A_eff)), tail_eps)[0] > 0,
        "tail positivity E_W(t^2) > 0 failed",
    )

    odd_has_tail = want_sign == -1
    ev_has_tail = want_sign == 1
    m1_has_tail = want_sign == 1

    t0_sq = fx_mul(t0, t0)
    I_odd_mid = (0, 0)
    TV_odd_mid = (0, 0)
    C_34_m1_hi = fx_mul(c_quad, fx_pow_rat(t0_sq, 5, 4))[1]
    C_14_odd_hi = fx_mul(c_quad, fx_pow_rat(t0_sq, 7, 4))[1]
    C_ev_hi = fx_mul(c_quad, fx_pow_rat(t0_sq, 2 * alpha_ev_den - alpha_ev_num, alpha_ev_den))[1]
    C_al_odd_hi = fx_mul(c_quad, fx_pow_rat(t0_sq, 2 * alpha_den - alpha_num, alpha_den))[1]
    C_al_ev_hi = C_al_odd_hi

    for i in range(len(t_grid) - 1):
        tl = t_grid[i]
        tr = t_grid[i + 1]
        dt = fx_sub(tr, tl)
        al = fx_mul(tl, tl)
        ar = fx_mul(tr, tr)
        w_iv = (0, 0)
        xwp_iv = (0, 0)
        for c_iv, l_iv in zip(cs, lams):
            e_iv_p = fx_e0_panel(fx_mul(l_iv, al), fx_mul(l_iv, ar), A_iv, e2_cache)
            p_iv_p = fx_xe0p_panel(fx_mul(l_iv, al), fx_mul(l_iv, ar), e_iv, ue2p_cache)
            w_iv = fx_add(w_iv, fx_mul(c_iv, e_iv_p))
            xwp_iv = fx_add(xwp_iv, fx_mul(c_iv, p_iv_p))
        q_cap_hi = fx_mul(c_quad, fx_mul(ar, ar))[1]
        w_lo = max(w_iv[0], -q_cap_hi)
        w_hi = min(w_iv[1], q_cap_hi)
        # Mean Value Theorem midpoint tightening on [al, ar] using certified xwp_iv:
        am = fx_div_int(fx_add(al, ar), 2)
        ha = fx_div_int(fx_sub(ar, al), 2)
        wm_iv = (0, 0)
        for c_iv, l_iv in zip(cs, lams):
            em_p = fx_e0_panel(fx_mul(l_iv, am), fx_mul(l_iv, am), A_iv, e2_cache)
            wm_iv = fx_add(wm_iv, fx_mul(c_iv, em_p))
        mvt_rad_hi = fx_div(fx_mul(fx_abs(xwp_iv), ha), al)[1]
        if wm_iv[0] - mvt_rad_hi > w_lo:
            w_lo = wm_iv[0] - mvt_rad_hi
        if wm_iv[1] + mvt_rad_hi < w_hi:
            w_hi = wm_iv[1] + mvt_rad_hi
        fx_check(w_lo <= w_hi, "empty E_W interval")
        w_iv = (w_lo, w_hi)

        m_pos = w_hi if w_hi > 0 else 0
        m_neg = -w_lo if w_lo < 0 else 0
        if want_sign == -1:
            m_odd, m_ev, m_m1 = m_pos, m_neg, m_neg
            odd_active = w_hi > 0
        else:
            m_odd, m_ev, m_m1 = m_neg, m_pos, m_pos
            odd_active = w_lo < 0

        if m_odd > 0:
            I_odd_mid = fx_add(I_odd_mid, fx_mul((0, m_odd), fx_div(dt, fx_mul(tl, tr))))
        if odd_active:
            diff_iv = fx_sub(xwp_iv, w_iv)
            fp_hi = fx_div(fx_scale_int(fx_abs(diff_iv), 2), fx_pow_int(tl, 3))[1]
            TV_odd_mid = fx_add(TV_odd_mid, fx_mul((0, fp_hi), dt))

        tl_12 = fx_sqrt(tl)
        if m_m1 > 0:
            c34_i = fx_div((0, m_m1), fx_mul(tl, tl_12))[1]
            if c34_i > C_34_m1_hi:
                C_34_m1_hi = c34_i
        if m_odd > 0:
            c14_i = fx_div((0, m_odd), tl_12)[1]
            if c14_i > C_14_odd_hi:
                C_14_odd_hi = c14_i
        tl_2a = fx_pow_rat(tl, 2 * alpha_num, alpha_den)
        if m_odd > 0:
            cao_i = fx_div((0, m_odd), tl_2a)[1]
            if cao_i > C_al_odd_hi:
                C_al_odd_hi = cao_i
        if m_ev > 0:
            cae_i = fx_div((0, m_ev), tl_2a)[1]
            if cae_i > C_al_ev_hi:
                C_al_ev_hi = cae_i
            tl_2ae = fx_pow_rat(tl, 2 * alpha_ev_num, alpha_ev_den)
            cev_i = fx_div((0, m_ev), tl_2ae)[1]
            if cev_i > C_ev_hi:
                C_ev_hi = cev_i

    I_odd_0 = fx_div_int(fx_mul(c_quad, fx_pow_int(t0, 3)), 3)
    TV_odd_0 = fx_mul(c_quad_tv, t0_sq)
    if odd_has_tail:
        I_odd_tail = fx_div(
            fx_add(fx_mul(D_iv, fx_sub(fx_add(fx_scale_int(ln_tend, 2), (FX_TWO, FX_TWO)), A_eff)), tail_eps),
            t_end,
        )
        TV_odd_tail = fx_div(
            fx_add(fx_mul(D_iv, fx_sub(fx_scale_int(ln_tend, 2), A_eff)), tail_eps),
            tend_sq,
        )
    else:
        I_odd_tail = (0, 0)
        TV_odd_tail = (0, 0)
    I_odd_tot = (0, I_odd_0[1] + I_odd_mid[1] + I_odd_tail[1])
    TV_odd_tot = (0, TV_odd_0[1] + TV_odd_mid[1] + TV_odd_tail[1])

    def tail_sup_hi(beta_num: int, beta_den: int) -> int:
        b_rat = fx_from_rat(beta_num, beta_den)
        exp_b = fx_exp_iv(fx_mul(b_rat, A_eff))
        tend_2b = fx_pow_rat(t_end, 2 * beta_num, beta_den)
        return fx_add(
            fx_div(D_iv, fx_mul(fx_mul(b_rat, e_iv), exp_b)),
            fx_div(tail_eps, tend_2b),
        )[1]

    if m1_has_tail:
        ts = tail_sup_hi(3, 4)
        if ts > C_34_m1_hi:
            C_34_m1_hi = ts
    if odd_has_tail:
        ts1 = tail_sup_hi(1, 4)
        if ts1 > C_14_odd_hi:
            C_14_odd_hi = ts1
        tsa = tail_sup_hi(alpha_num, alpha_den)
        if tsa > C_al_odd_hi:
            C_al_odd_hi = tsa
    if ev_has_tail:
        tse = tail_sup_hi(alpha_ev_num, alpha_ev_den)
        if tse > C_ev_hi:
            C_ev_hi = tse
        tsa2 = tail_sup_hi(alpha_num, alpha_den)
        if tsa2 > C_al_ev_hi:
            C_al_ev_hi = tsa2

    C_34_m1 = (0, C_34_m1_hi)
    C_14_odd = (0, C_14_odd_hi)
    C_ev = (0, C_ev_hi)
    C_al_odd = (0, C_al_odd_hi)
    C_al_ev = (0, C_al_ev_hi)

    small_euler = fx_sieve_primes(11, P0_euler)

    def euler_upper(c_num: int, a_num: int, a_den: int) -> tuple[int, int]:
        sig_num = a_num + a_den
        sig_den = a_den
        z210 = fx_zeta_210_hi(sig_num, sig_den, N_sum=N_zeta)
        P_sig = fx_ln_iv(z210)
        head_log = (0, 0)
        head_p = (0, 0)
        for pr in small_euler:
            pr_a = fx_pow_rat(fx_from_int(pr), a_num, a_den)
            term = fx_div(fx_from_int(c_num), fx_scale_int(pr_a, pr - 2))
            head_log = fx_add(head_log, fx_ln_iv(fx_add((FX_ONE, FX_ONE), term)))
            head_p = fx_add(head_p, fx_pow_rat(fx_from_int(pr), -sig_num, sig_den))
        tail_p_hi = max(0, P_sig[1] - head_p[0])
        log_tot = fx_add(head_log, fx_mul(fx_from_rat(c_num * P0_euler, P0_euler - 2), (0, tail_p_hi)))
        return fx_exp_iv(log_tot)

    def prime_sum_upper(c_num: int, a_num: int, a_den: int) -> tuple[int, int]:
        sig_num = a_num + a_den
        sig_den = a_den
        z210 = fx_zeta_210_hi(sig_num, sig_den, N_sum=N_zeta)
        P_sig = fx_ln_iv(z210)
        head_u = (0, 0)
        head_p = (0, 0)
        for pr in small_euler:
            pr_a = fx_pow_rat(fx_from_int(pr), a_num, a_den)
            head_u = fx_add(head_u, fx_div(fx_from_int(c_num), fx_scale_int(pr_a, pr - 2)))
            head_p = fx_add(head_p, fx_pow_rat(fx_from_int(pr), -sig_num, sig_den))
        tail_p_hi = max(0, P_sig[1] - head_p[0])
        return fx_add(head_u, fx_mul(fx_from_rat(c_num * P0_euler, P0_euler - 2), (0, tail_p_hi)))

    def fx_cosh_m1_hi(s_iv: tuple[int, int]) -> int:
        s_hi_iv = (s_iv[1], s_iv[1])
        ep = fx_exp_iv(s_hi_iv)
        em = fx_exp_iv(fx_neg(s_hi_iv))
        return max(0, fx_sub(fx_div_int(fx_add(ep, em), 2), (FX_ONE, FX_ONE))[1])

    Sd_1 = euler_upper(2, 1, 1)
    Sd_34 = euler_upper(2, 3, 4)
    Sa_14 = euler_upper(2, 1, 4)
    Sm_al_full = euler_upper(1, alpha_den - 2 * alpha_num, alpha_den)
    S_ev_al_hi = fx_cosh_m1_hi(prime_sum_upper(1, alpha_den - 2 * alpha_num, alpha_den))
    S_ev_hi = fx_cosh_m1_hi(prime_sum_upper(1, alpha_ev_den - 2 * alpha_ev_num, alpha_ev_den))
    Sa_al_full = euler_upper(2, alpha_den - alpha_num, alpha_den)
    z32_210 = fx_zeta_210_hi(3, 2, N_sum=N_zeta)

    U_tv = fx_mul(B_dec, TV_odd_tot)
    W_c = fx_mul(C_14_odd, z32_210)
    UW_half = fx_sqrt(fx_mul(U_tv, W_c))

    sp_lin = fx_sieve_primes(11, P_lin) if P_lin >= 11 else []
    sub_a14_lo = 0
    sum_lin_sp = (0, 0)
    for pr in sp_lin:
        pr_14 = fx_pow_rat(fx_from_int(pr), 1, 4)
        sub_a14_lo += fx_div((FX_TWO, FX_TWO), fx_scale_int(pr_14, pr - 2))[0]
        sum_lin_sp = fx_add(sum_lin_sp, fx_from_rat(pr, pr - 2))

    sp_a = fx_sieve_primes(11, P_a) if P_a >= 11 else []
    sp_d = fx_sieve_primes(11, P_d) if P_d >= 11 else []

    sum_a_sqrt = (FX_ONE, FX_ONE)
    sum_a_1 = (FX_ONE, FX_ONE)
    sum_a_58 = (FX_ONE, FX_ONE)
    sum_a_ev = (FX_ONE, FX_ONE)
    sub_a_al_lo = 0
    for pr in sp_a:
        pr_12 = fx_sqrt(fx_from_int(pr))
        pr_38 = fx_pow_rat(fx_from_int(pr), 3, 8)
        pr_1mae = fx_pow_rat(fx_from_int(pr), alpha_ev_den - alpha_ev_num, alpha_ev_den)
        pr_1ma = fx_pow_rat(fx_from_int(pr), alpha_den - alpha_num, alpha_den)
        sum_a_sqrt = fx_add(sum_a_sqrt, fx_div((FX_TWO, FX_TWO), fx_scale_int(pr_12, pr - 2)))
        sum_a_1 = fx_add(sum_a_1, fx_from_rat(2, pr - 2))
        sum_a_58 = fx_add(sum_a_58, fx_div((FX_TWO, FX_TWO), fx_scale_int(pr_38, pr - 2)))
        sum_a_ev = fx_add(sum_a_ev, fx_div((FX_TWO, FX_TWO), fx_scale_int(pr_1mae, pr - 2)))
        sub_a_al_lo += fx_div((FX_TWO, FX_TWO), fx_scale_int(pr_1ma, pr - 2))[0]

    sub_d34_lo = 0
    sum_d_1 = (0, 0)
    for pr in sp_d:
        pr_34 = fx_pow_rat(fx_from_int(pr), 3, 4)
        sub_d34_lo += fx_div((FX_TWO, FX_TWO), fx_scale_int(pr_34, pr - 2))[0]
        sum_d_1 = fx_add(sum_d_1, fx_from_rat(2, pr - 2))

    z12 = fx_sqrt(z_min)
    z14 = fx_root(z_min, 4)
    z18 = fx_root(z_min, 8)
    z32 = fx_mul(z_min, z12)

    t_a1 = fx_div(c_quad, fx_mul(z32, b_iv))
    rem_a14_hi = max(0, Sa_14[1] - FX_ONE - sub_a14_lo)
    t_lin = fx_add(
        fx_div(fx_scale_int(fx_mul(c_quad, sum_lin_sp), 2), fx_mul(z32, b_iv)),
        fx_div(fx_mul(C_34_m1, (0, rem_a14_hi)), fx_mul(z14, b_iv)),
    )
    t_main = fx_div(fx_mul(fx_mul(D_iv, I_odd_tot), fx_mul(Sd_1, sum_a_sqrt)), b_iv)
    t_dsp = fx_div(fx_mul(U_tv, fx_mul(sum_a_1, fx_add((FX_ONE, FX_ONE), sum_d_1))), fx_mul(z12, b_iv))
    rem_d34_hi = max(0, Sd_34[1] - FX_ONE - sub_d34_lo)
    t_dtl = fx_div(fx_mul(UW_half, fx_mul(sum_a_58, (0, rem_d34_hi))), fx_mul(z18, b_iv))
    C_half = fx_add(fx_add(fx_add(t_a1, t_lin), fx_add(t_main, t_dsp)), t_dtl)

    C_ev_coef = fx_div(fx_mul(fx_mul(C_ev, (0, S_ev_hi)), sum_a_ev), b_iv)

    Sm_al_hi = max(0, Sm_al_full[1] - FX_ONE)
    Sa_al_hi = max(0, Sa_al_full[1] - FX_ONE - sub_a_al_lo)
    diff_c_hi = max(0, C_al_ev[1] - C_al_odd[1])
    C_tail_eff = fx_add(fx_mul(C_al_odd, (0, Sm_al_hi)), fx_mul((0, diff_c_hi), (0, S_ev_al_hi)))
    C_tail_coef = fx_div(fx_mul(C_tail_eff, (0, Sa_al_hi)), b_iv)

    return {
        "I_odd": I_odd_tot,
        "TV_odd": TV_odd_tot,
        "C_half": C_half,
        "C_ev_coef": C_ev_coef,
        "C_tail_coef": C_tail_coef,
    }


def fx_certify_hm_c(
    cs: list[tuple[int, int]],
    lams: list[tuple[int, int]],
    ah: tuple[int, int],
    panels: int,
    xmax: tuple[int, int],
    e_iv: tuple[int, int],
) -> tuple[int, int]:
    fx_check(panels >= 8 and xmax[0] > FX_ONE, "invalid hm_c grid params")
    hm_hi = 0
    for k in range(panels):
        xl = fx_div_int(fx_scale_int(xmax, k), panels)
        xr = fx_div_int(fx_scale_int(xmax, k + 1), panels)
        panel_hi = 0
        for cj, lj in zip(cs, lams):
            el = fx_exp_iv(fx_neg(fx_mul(lj, xl)))
            er = fx_exp_iv(fx_neg(fx_mul(lj, xr)))
            vl = fx_mul(xl, el)
            vr = fx_mul(xr, er)
            u_lo = min(vl[0], vr[0])
            u_hi = max(vl[1], vr[1])
            pk_x = fx_inv(lj)
            if xl[0] < pk_x[1] and pk_x[0] < xr[1]:
                pk_hi = fx_inv(fx_mul(e_iv, lj))[1]
                if pk_hi > u_hi:
                    u_hi = pk_hi
            if cj[0] >= 0:
                term_hi = fx_mul(cj, fx_add(fx_mul(ah, el), fx_div_int(fx_mul(lj, (0, u_hi)), 2)))[1]
            else:
                term_hi = fx_mul(cj, fx_add(fx_mul(ah, er), fx_div_int(fx_mul(lj, (u_lo, u_lo)), 2)))[1]
            panel_hi += term_hi
        if panel_hi > hm_hi:
            hm_hi = panel_hi
    tail_hi = 0
    for cj, lj in zip(cs, lams):
        fx_check(fx_mul(lj, xmax)[0] >= FX_ONE, "lj*xmax >= 1 required")
        if cj[1] > 0:
            ex = fx_exp_iv(fx_neg(fx_mul(lj, xmax)))
            term_hi = fx_mul(fx_mul(cj, fx_add(ah, fx_div_int(fx_mul(lj, xmax), 2))), ex)[1]
            tail_hi += term_hi
    if tail_hi > hm_hi:
        hm_hi = tail_hi
    return 0, hm_hi


# Pure-dict bivariate interval polynomials in (x, y)
def fx_poly_add(p: dict, q: dict) -> dict:
    out = dict(p)
    for k, v in q.items():
        out[k] = fx_add(out[k], v) if k in out else v
    return out


def fx_poly_sub(p: dict, q: dict) -> dict:
    out = dict(p)
    for k, v in q.items():
        nv = fx_neg(v)
        out[k] = fx_add(out[k], nv) if k in out else nv
    return out


def fx_poly_mul(p: dict, q: dict) -> dict:
    out: dict = {}
    for (i, j), v in p.items():
        for (k, l), w in q.items():
            idx = (i + k, j + l)
            prod = fx_mul(v, w)
            out[idx] = fx_add(out[idx], prod) if idx in out else prod
    return out


def fx_poly_scale(p: dict, s: tuple[int, int]) -> dict:
    return {k: fx_mul(v, s) for k, v in p.items()}


def fx_poly_nonneg_x(p: dict, y_max: tuple[int, int], label: str) -> None:
    by_x: dict[int, list[tuple[int, tuple[int, int]]]] = {}
    for (i, j), coef in p.items():
        if coef != (0, 0):
            by_x.setdefault(i, []).append((j, coef))
    for i, terms in by_x.items():
        j_min = min(j for j, _ in terms)
        lo = 0
        for j, coef in terms:
            dj = j - j_min
            if dj == 0:
                lo += coef[0]
            elif coef[0] < 0:
                lo += fx_mul((coef[0], coef[0]), fx_pow_int(y_max, dj))[0]
        fx_check(lo >= 0, f"poly {label} x^{i} not nonnegative on (0, y_max]")


def fx_verify_weight_exact(
    cs_rat: list[tuple[int, int]],
    lams_rat: list[tuple[int, int]],
) -> tuple[tuple[int, int], tuple[int, int]]:
    """Exact cross-multiplied integer verification of W(0)=1, W'(0)=0, W'(x)<0 on (0, inf)."""
    K = len(cs_rat)
    fx_check(K == len(lams_rat) and K in (1, 2, 3), "K must be in {1, 2, 3}")
    # Check sum(cs) == 1 using exact integer common denominator
    den_all = 1
    for _, d in cs_rat:
        den_all *= d
    sum_num = 0
    for n, d in cs_rat:
        sum_num += n * (den_all // d)
    fx_check(sum_num == den_all, "sum(cs) must equal 1")
    # Check lam_1 == 1 and strictly increasing rates
    fx_check(lams_rat[0][0] == lams_rat[0][1], "lam_1 must equal 1")
    for i in range(K - 1):
        fx_check(lams_rat[i][0] * lams_rat[i + 1][1] < lams_rat[i + 1][0] * lams_rat[i][1], "rates must strictly increase")
    if K == 1:
        fx_check(cs_rat[0][0] == cs_rat[0][1], "K=1 requires c1=1")
        return (FX_ONE, FX_ONE), (FX_ONE, FX_ONE)
    # Check W'(0) == 0: sum(c_i * lam_i) == 0 exactly in integers
    den_w = 1
    for (_, dc), (_, dl) in zip(cs_rat, lams_rat):
        den_w *= dc * dl
    deriv_num = 0
    for (nc, dc), (nl, dl) in zip(cs_rat, lams_rat):
        deriv_num += nc * nl * (den_w // (dc * dl))
    fx_check(deriv_num == 0, "K>=2 requires exact W'(0) == 0")
    if K == 2:
        fx_check(cs_rat[0][0] > 0 and cs_rat[1][0] < 0, "K=2 requires c1>0, c2<0")
        return fx_from_rat(cs_rat[0][0], cs_rat[0][1]), (FX_ONE, FX_ONE)
    fx_check(cs_rat[0][0] > 0 and cs_rat[1][0] > 0 and cs_rat[2][0] < 0, "K=3 Coxian sign check failed")
    c_pos = fx_add(fx_from_rat(cs_rat[0][0], cs_rat[0][1]), fx_from_rat(cs_rat[1][0], cs_rat[1][1]))
    lam_rat = fx_from_rat(lams_rat[1][0], lams_rat[1][1])
    return c_pos, lam_rat


def fx_verify_certificate(
    cert: dict,
    mode: str = "record",
    overrides: dict | None = None,
) -> dict:
    ext = cert["external_inputs"]
    V_n, V_d = fx_parse_pair(ext["V"], "V")
    h_n, h_d = fx_parse_pair(ext["h"], "h")
    Brem_n, Brem_d = fx_parse_pair(ext["B_rem_upper"], "B_rem_upper")
    C_n, C_d = fx_parse_pair(ext["C_twin_upper"], "C_twin_upper")
    W_wheel = ext["wheel_W"]
    fx_check(type(W_wheel) is int and W_wheel == 105, "wheel_W must be 105")
    fx_check(V_n * 1000 == 43399 * V_d and h_n * 100 == 35 * h_d, "external (V, h) mismatch")
    fx_check(Brem_n * (10 ** 23) >= 184158884967281558953693 * Brem_d, "B_rem_upper understated")
    fx_check(C_n * (10 ** 6) >= 1320324 * C_d, "C_twin_upper understated")

    V = fx_from_rat(V_n, V_d)
    h = fx_from_rat(h_n, h_d)
    B_rem = fx_from_rat(Brem_n, Brem_d)
    C = fx_from_rat(C_n, C_d)

    params = cert["parameters"]
    if mode == "record":
        cs1_rat = fx_parse_pair_list(cert["sieve_weight"]["coefficients"], "coefficients")
        lams1_rat = fx_parse_pair_list(cert["sieve_weight"]["rates"], "rates")
        t_pair = fx_parse_pair(params["t"], "t")
        a_pair = fx_parse_pair(params["a"], "a")
        B0_pair = fx_parse_pair(params["B0"], "B0")
        x0b_pair = fx_parse_pair(params["x0_b"], "x0_b")
        x0r_pair = fx_parse_pair(params["x0_r"], "x0_r")
        w0_pair = fx_parse_pair(params["w0"], "w0")
        tgt_pair = fx_parse_pair(cert["target_upper_bound"], "target_upper_bound")
    elif mode in ("positive_control_col2026", "positive_control_tir2026_v2"):
        pc = cert[mode]
        cs1_rat = fx_parse_pair_list(pc["coefficients"], f"{mode}.coefficients")
        lams1_rat = fx_parse_pair_list(pc["rates"], f"{mode}.rates")
        t_pair = fx_parse_pair(pc["t"], f"{mode}.t")
        a_pair = fx_parse_pair(pc["a"], f"{mode}.a")
        B0_pair = fx_parse_pair(pc["B0"], f"{mode}.B0")
        x0b_pair = fx_parse_pair(pc["x0_b"], f"{mode}.x0_b")
        x0r_pair = fx_parse_pair(pc["x0_r"], f"{mode}.x0_r")
        w0_pair = fx_parse_pair(pc["w0"], f"{mode}.w0")
        tgt_pair = fx_parse_pair(pc["target_upper_bound"], f"{mode}.target_upper_bound")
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
    W_tail_pair = fx_parse_pair(params["W_tail"], "W_tail")
    t0_pair = fx_parse_pair(params["t0"], "t0")
    tend_pair = fx_parse_pair(params["t_end"], "t_end")
    tg_num = params["t_grid_num"]
    tg_den = params["t_grid_den"]
    N_zeta = params["N_zeta"]
    P0_euler = params["P0_euler"]
    U_grid_panels = params["U_grid_panels"]
    U_xmax_pair = fx_parse_pair(params["U_grid_xmax"], "U_grid_xmax")

    c_half1_override = None
    c_half2_override = None
    if overrides:
        if "cs1_rat" in overrides:
            cs1_rat = overrides["cs1_rat"]
        if "lams1_rat" in overrides:
            lams1_rat = overrides["lams1_rat"]
        if "t_pair" in overrides:
            t_pair = overrides["t_pair"]
        if "a_pair" in overrides:
            a_pair = overrides["a_pair"]
        if "B0_pair" in overrides:
            B0_pair = overrides["B0_pair"]
        if "x0b_pair" in overrides:
            x0b_pair = overrides["x0b_pair"]
        if "x0r_pair" in overrides:
            x0r_pair = overrides["x0r_pair"]
        if "w0_pair" in overrides:
            w0_pair = overrides["w0_pair"]
        if "tgt_pair" in overrides:
            tgt_pair = overrides["tgt_pair"]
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
        ("M_tail", M_tail), ("tg_num", tg_num), ("tg_den", tg_den), ("N_zeta", N_zeta),
        ("P0_euler", P0_euler), ("U_grid_panels", U_grid_panels),
    ):
        fx_check(type(iv) is int, f"{nm} must be int")
    fx_check(0 <= P_lin <= 500 and 0 <= P_a_w1 <= 200 and 0 <= P_a_w2 <= 200 and 0 <= P_d <= 200, "split prime bound out of range")
    fx_check(11 <= G_mid_max < G_band2_max <= 10000, "G band bounds invalid")
    W_tail = fx_from_rat(*W_tail_pair)
    fx_check(1 <= M_ramp <= 512 and 8 <= M_tail <= 512 and W_tail[0] >= fx_from_int(8)[1] and tg_num > tg_den > 0, "grid/ramp/tail params invalid")

    t = fx_from_rat(*t_pair)
    a = fx_from_rat(*a_pair)
    B0 = fx_from_rat(*B0_pair)
    x0_b = fx_from_rat(*x0b_pair)
    x0_r = fx_from_rat(*x0r_pair)
    w0 = fx_from_rat(*w0_pair)
    target_ub = fx_from_rat(*tgt_pair)
    t0 = fx_from_rat(*t0_pair)
    t_end = fx_from_rat(*tend_pair)
    step_fac = fx_from_rat(tg_num, tg_den)
    U_xmax = fx_from_rat(*U_xmax_pair)

    fx_check(fx_from_rat(1, 20)[0] <= t[0] and t[1] <= FX_TWO, "t out of [0.05, 2.0]")
    fx_check(fx_from_rat(51, 100)[0] <= a[0] and a[1] <= fx_from_rat(99, 100)[1], "a out of (0.5, 1)")
    fx_check(fx_from_rat(2, 100)[0] <= B0[0] and B0[1] <= FX_ONE, "B0 out of range")
    fx_check(fx_from_rat(3, 10)[0] <= x0_b[0] and x0_b[1] <= fx_from_int(20)[1], "x0_b out of range")
    fx_check(fx_from_rat(3, 10)[0] <= x0_r[0] and x0_r[1] <= fx_from_int(20)[1], "x0_r out of range")
    fx_check(B0[1] < x0_r[0], "B0 < x0_r required")
    fx_check(w0[0] > fx_from_rat(25, 16)[1], "w0 > 25/16 required")

    # 0. Exact weight check & W^2 expansion in exact reduced integer fractions
    c_pos, lam_ratio = fx_verify_weight_exact(cs1_rat, lams1_rat)
    cs1 = [fx_from_rat(n, d) for n, d in cs1_rat]
    lams1 = [fx_from_rat(n, d) for n, d in lams1_rat]

    w2_exact: dict[tuple[int, int], tuple[int, int]] = {}
    for (nci, dci), (nli, dli) in zip(cs1_rat, lams1_rat):
        for (ncj, dcj), (nlj, dlj) in zip(cs1_rat, lams1_rat):
            ln_s = nli * dlj + nlj * dli
            ld_s = dli * dlj
            gl = fx_gcd(abs(ln_s), ld_s)
            lkey = (ln_s // gl, ld_s // gl)
            cn_s = nci * ncj
            cd_s = dci * dcj
            if lkey in w2_exact:
                on, od = w2_exact[lkey]
                nn = on * cd_s + cn_s * od
                nd = od * cd_s
                gc = fx_gcd(abs(nn), nd)
                w2_exact[lkey] = (nn // gc, nd // gc)
            else:
                gc = fx_gcd(abs(cn_s), cd_s)
                w2_exact[lkey] = (cn_s // gc, cd_s // gc)
    lams2_rat = sorted((k for k, v in w2_exact.items() if v[0] != 0), key=lambda p: p[0] * 1000000 // p[1])
    cs2_rat = [w2_exact[k] for k in lams2_rat]
    cs2 = [fx_from_rat(n, d) for n, d in cs2_rat]
    lams2 = [fx_from_rat(n, d) for n, d in lams2_rat]

    I1_iv = (0, 0)
    for c_iv, l_iv in zip(cs1, lams1):
        I1_iv = fx_sub(I1_iv, fx_mul(c_iv, fx_ln_iv(l_iv)))
    I2_iv = (0, 0)
    for c_iv, l_iv in zip(cs2, lams2):
        I2_iv = fx_sub(I2_iv, fx_mul(c_iv, fx_ln_iv(l_iv)))

    D = fx_from_rat(8, 35)
    delta = fx_from_rat(5, 16)
    b_iv = fx_div(delta, C)
    F0 = fx_scale_int(fx_pow_int(fx_div(C, delta), 2), 16)

    # 1. Fundamental constants
    B_dec, J0 = fx_mod210_bounds()
    gamma_iv = fx_euler_gamma_iv(M=160)

    A_iv = (0, 0)
    for pr in (2, 3, 5, 7):
        A_iv = fx_add(A_iv, fx_div_int(fx_ln_iv(fx_from_int(pr)), pr - 1))

    lnt = fx_ln_iv(t)
    ln3 = fx_ln_iv(fx_from_int(3))
    ln105 = fx_ln_iv(fx_from_int(105))
    pi_iv = fx_pi_stormer()
    lnpi = fx_ln_iv(pi_iv)
    e_iv = fx_exp_iv((FX_ONE, FX_ONE))
    ev4 = fx_exp_iv(fx_div_int(V, 4))

    z0 = fx_mul(t, ev4)
    z0_lo_iv = (z0[0], z0[0])
    fx_check(z0[0] >= fx_from_int(4000)[0], "z0 >= 4000 required")

    # Gamma+pole sign check: 1 - lam_ratio/z0 >= 5/8
    fx_check(fx_sub((FX_ONE, FX_ONE), fx_div(lam_ratio, z0_lo_iv))[0] >= fx_scale_int(delta, 2)[1], "W(1/z0) >= 2*delta failed")

    # Section 2 tail check
    e3v4 = fx_pow_int(ev4, 3)
    min_ratio = fx_div(fx_sub(e3v4, (FX_TWO, FX_TWO)), t)
    fx_check(min_ratio[0] >= fx_from_int(10 ** 10)[0], "Section 2 ratio too small")
    em100 = fx_exp_iv(fx_from_int(-100))
    extra_err = fx_from_rat(1, 10 ** 10)
    fx_check(
        fx_mul(fx_scale_int(c_pos, 2), fx_mul(fx_add((FX_ONE, FX_ONE), (z0[1], z0[1])), em100))[1]
        < fx_mul(extra_err, b_iv)[0],
        "Section 2 tail bound failed",
    )

    # 2. One-Sided Parity-Split Nonnegative Abel Summation weight-sum error theorem (Theorem 2B)
    e2_cache: dict[tuple[int, int], tuple[int, int]] = {}
    ue2p_cache: dict[tuple[int, int], tuple[int, int]] = {}
    ws1 = fx_certify_onesided_weight_error(
        cs1, lams1, z0_lo_iv, A_iv, I1_iv, b_iv, B_dec, e_iv, -1,
        t0, t_end, step_fac, P_lin, P_a_w1, P_d, alpha_num, alpha_den, alpha_ev1_num, alpha_ev1_den,
        N_zeta, P0_euler, e2_cache, ue2p_cache,
    )
    ws2 = fx_certify_onesided_weight_error(
        cs2, lams2, z0_lo_iv, A_iv, I2_iv, b_iv, B_dec, e_iv, 1,
        t0, t_end, step_fac, P_lin, P_a_w2, P_d, alpha_num, alpha_den, alpha_ev2_num, alpha_ev2_den,
        N_zeta, P0_euler, e2_cache, ue2p_cache,
    )
    C_half_1 = ws1["C_half"]
    C_half_2 = ws2["C_half"]
    if c_half1_override is not None:
        ov1 = fx_from_rat(*c_half1_override)
        fx_check(ov1[0] >= C_half_1[1], "c_half1_override below certified C_half_1")
        C_half_1 = ov1
    if c_half2_override is not None:
        ov2 = fx_from_rat(*c_half2_override)
        fx_check(ov2[0] >= C_half_2[1], "c_half2_override below certified C_half_2")
        C_half_2 = ov2

    z0_sqrt = fx_sqrt(z0_lo_iv)
    z0_a = fx_pow_rat(z0_lo_iv, alpha_num, alpha_den)
    z0_ae1 = fx_pow_rat(z0_lo_iv, alpha_ev1_num, alpha_ev1_den)
    z0_ae2 = fx_pow_rat(z0_lo_iv, alpha_ev2_num, alpha_ev2_den)

    e1_h = fx_add(fx_div(C_half_1, z0_sqrt), extra_err)
    e1_e = fx_div(ws1["C_ev_coef"], z0_ae1)
    e1_t = fx_div(ws1["C_tail_coef"], z0_a)

    e2_h = fx_div(fx_scale_int(C_half_2, 4), z0_sqrt)
    e2_e = fx_div(fx_scale_int(ws2["C_ev_coef"], 4), z0_ae2)
    e2_t = fx_div(fx_scale_int(ws2["C_tail_coef"], 4), z0_a)

    # 3. Exact eta0, dI0, c, U, and multi-exponent F(v) convexity envelope
    eta_raw = fx_scale_int(fx_add(fx_add(A_iv, lnt), I1_iv), 4)
    eta2_raw = fx_scale_int(fx_add(fx_add(A_iv, lnt), I2_iv), 4)
    eta0 = (eta_raw[0], eta_raw[0])
    dI0_val = eta_raw[0] - eta2_raw[1]
    dI0 = (dI0_val, dI0_val)
    fx_check(eta0[0] > 0 and dI0[0] > 0 and fx_sub(fx_add(V, eta0), dI0)[0] > 0, "eta0/dI0 positivity failed")

    lo_c, hi_c = 0, 10 * 10 ** 6
    while lo_c < hi_c:
        mid = (lo_c + hi_c + 1) >> 1
        c_try = fx_from_rat(mid, 10 ** 6)
        lhs = fx_mul(V, fx_pow_int(fx_add(V, eta0), 2))[0]
        rhs = fx_pow_int(fx_add(V, c_try), 3)[1]
        if lhs >= rhs:
            lo_c = mid
        else:
            hi_c = mid - 1
    c = fx_from_rat(lo_c, 10 ** 6)
    q2 = fx_sub(fx_scale_int(eta0, 2), fx_scale_int(c, 3))
    q1 = fx_sub(fx_pow_int(eta0, 2), fx_scale_int(fx_pow_int(c, 2), 3))
    val_V = fx_sub(fx_mul(V, fx_pow_int(fx_add(V, eta0), 2)), fx_pow_int(fx_add(V, c), 3))
    der_V = fx_add(fx_scale_int(fx_mul(q2, V), 2), q1)
    fx_check(q2[0] > 0 and der_V[0] > 0 and val_V[0] >= 0, "cubic inequality failed")
    U = fx_add(V, c)

    V_eta = fx_add(V, eta0)
    u1_h = (0, fx_div(fx_scale_int(e1_h, 4), V_eta)[1])
    u1_e = (0, fx_div(fx_scale_int(e1_e, 4), V_eta)[1])
    u1_t = (0, fx_div(fx_scale_int(e1_t, 4), V_eta)[1])
    u1_tot_val = u1_h[1] + u1_e[1] + u1_t[1]
    u1_tot = (u1_tot_val, u1_tot_val)
    denom_eps = fx_sub((FX_ONE, FX_ONE), u1_tot)
    fx_check(denom_eps[0] > 0 and u1_tot_val > 0, "denom_eps nonpositive")
    eps = fx_sub(fx_inv(fx_pow_int(denom_eps, 2)), (FX_ONE, FX_ONE))
    eps_hi_iv = (eps[1], eps[1])
    kap1 = fx_div(eps_hi_iv, u1_tot)
    eps_h = (0, fx_mul(kap1, u1_h)[1])
    eps_e = (0, fx_mul(kap1, u1_e)[1])
    eps_t = (0, fx_mul(kap1, u1_t)[1])
    r_h = fx_from_rat(1, 8)
    r_e1 = fx_from_rat(alpha_ev1_num, 4 * alpha_ev1_den)
    r_e2 = fx_from_rat(alpha_ev2_num, 4 * alpha_ev2_den)
    r_t = fx_from_rat(alpha_num, 4 * alpha_den)

    # 4. Main term P_0 using exact test function F(v) = (1 + E(v))/(v*(v + eta0)^2)
    L = fx_add(V, h)
    fx_check(fx_sub(fx_add(fx_scale_int(V, 4), fx_scale_int(eta0, 2)), fx_scale_int(dI0, 3))[0] > 0, "g'(v) check failed")
    g_quad = fx_add(
        fx_add(fx_scale_int(fx_pow_int(V, 2), 2), fx_mul(fx_sub(fx_scale_int(eta0, 2), fx_scale_int(dI0, 3)), V)),
        fx_mul(eta0, fx_sub(eta0, dI0)),
    )
    fx_check(g_quad[0] > 0, "g(v) decrease check failed")

    I_ramp = (0, 0)
    for k in range(M_ramp):
        sk = fx_from_rat(k, M_ramp)
        sk1 = fx_from_rat(k + 1, M_ramp)
        svk = fx_mul(h, sk)
        vk = fx_add(V, svk)
        v_eta = fx_add(vk, eta0)
        denom_g = fx_mul(vk, fx_pow_int(v_eta, 2))
        gk = fx_div(fx_sub(v_eta, dI0), denom_g)
        g2k = fx_inv(denom_g)
        ant_k = fx_sub(fx_pow_int(sk, 3), fx_div_int(fx_pow_int(sk, 4), 2))
        ant_k1 = fx_sub(fx_pow_int(sk1, 3), fx_div_int(fx_pow_int(sk1, 4), 2))
        int_R_k = fx_mul(h, fx_sub(ant_k1, ant_k))
        eh_k = (0, fx_exp_iv(fx_neg(fx_mul(r_h, svk)))[1])
        ee1_k = (0, fx_exp_iv(fx_neg(fx_mul(r_e1, svk)))[1])
        ee2_k = (0, fx_exp_iv(fx_neg(fx_mul(r_e2, svk)))[1])
        et_k = (0, fx_exp_iv(fx_neg(fx_mul(r_t, svk)))[1])
        E_k = fx_mul(
            fx_div(V_eta, v_eta),
            fx_add(fx_add(fx_mul(eps_h, eh_k), fx_mul(eps_e, ee1_k)), fx_mul(eps_t, et_k)),
        )
        e2_k = fx_add(fx_add(fx_mul(e2_h, eh_k), fx_mul(e2_e, ee2_k)), fx_mul(e2_t, et_k))
        one_p_E = fx_add((FX_ONE, FX_ONE), E_k)
        I_ramp = fx_add(I_ramp, fx_mul(int_R_k, fx_add(fx_mul(gk, one_p_E), fx_mul(fx_mul(g2k, one_p_E), e2_k))))

    ln_ratio = fx_ln_iv(fx_add((FX_ONE, FX_ONE), fx_div(eta0, L)))
    tail_coef = fx_div(fx_sub(eta0, dI0), fx_pow_int(eta0, 2))
    I_tail = fx_add(fx_mul(tail_coef, ln_ratio), fx_div(dI0, fx_mul(eta0, fx_add(L, eta0))))

    M_tail_v2 = M_tail + 16  # orthogonal panel count vs V1

    def fx_tail_exp_panel(rate: tuple[int, int], is_g2: bool) -> tuple[int, int]:
        acc = (0, 0)
        dv = fx_div_int(W_tail, M_tail_v2)
        for k in range(M_tail_v2):
            vk = fx_add(L, fx_scale_int(dv, k))
            vk1 = fx_add(L, fx_scale_int(dv, k + 1))
            v_eta = fx_add(vk, eta0)
            if is_g2:
                pref = fx_inv(fx_mul(vk, fx_pow_int(v_eta, 2)))
            else:
                pref = fx_div(fx_mul(V_eta, fx_sub(v_eta, dI0)), fx_mul(vk, fx_pow_int(v_eta, 3)))
            ek = fx_exp_iv(fx_neg(fx_mul(rate, fx_sub(vk, V))))
            ek1 = fx_exp_iv(fx_neg(fx_mul(rate, fx_sub(vk1, V))))
            diff_e = max(0, ek[1] - ek1[0])
            acc = fx_add(acc, fx_mul(pref, fx_div((0, diff_e), rate)))
        vend = fx_add(L, W_tail)
        ve_eta = fx_add(vend, eta0)
        if is_g2:
            pref_e = fx_inv(fx_mul(vend, fx_pow_int(ve_eta, 2)))
        else:
            pref_e = fx_div(fx_mul(V_eta, fx_sub(ve_eta, dI0)), fx_mul(vend, fx_pow_int(ve_eta, 3)))
        eend = fx_exp_iv(fx_neg(fx_mul(rate, fx_sub(vend, V))))
        return fx_add(acc, fx_mul(pref_e, fx_div((0, eend[1]), rate)))

    I_tail_p1 = fx_add(
        fx_add(fx_mul(eps_h, fx_tail_exp_panel(r_h, False)), fx_mul(eps_e, fx_tail_exp_panel(r_e1, False))),
        fx_mul(eps_t, fx_tail_exp_panel(r_t, False)),
    )
    I_tail_p2 = fx_mul(
        fx_add((FX_ONE, FX_ONE), eps_hi_iv),
        fx_add(
            fx_add(fx_mul(e2_h, fx_tail_exp_panel(r_h, True)), fx_mul(e2_e, fx_tail_exp_panel(r_e2, True))),
            fx_mul(e2_t, fx_tail_exp_panel(r_t, True)),
        ),
    )

    pole = fx_mul(
        fx_scale_int(C, 8),
        fx_add(fx_add(I_ramp, I_tail), fx_add(I_tail_p1, I_tail_p2)),
    )

    # 5. First factor A
    M_val = fx_mul(B0, z0)
    ln_M = fx_ln_iv(fx_div(M_val, fx_scale_int(t, 2)))
    l0 = fx_add(c, fx_scale_int(ln_M, 4))
    fx_check(l0[0] > fx_from_int(8)[1], "l0 > 8 required")

    z_psi = fx_add(fx_from_rat(1, 4), fx_div_int(a, 2))
    z3 = fx_add(z_psi, fx_from_int(3))
    psi_iv = fx_sub(
        fx_sub(
            fx_sub(fx_sub(fx_ln_iv(z3), fx_inv(fx_scale_int(z3, 2))), fx_inv(z_psi)),
            fx_inv(fx_add(z_psi, (FX_ONE, FX_ONE))),
        ),
        fx_inv(fx_add(z_psi, (FX_TWO, FX_TWO))),
    )
    c8 = fx_add(fx_div_int(ln105, 2), fx_div_int(ln3, 15))
    k0 = fx_sub(fx_add(fx_sub(fx_sub(fx_div_int(c, 2), fx_scale_int(lnt, 2)), c8), lnpi), psi_iv)
    k0_lo_iv = (k0[0], k0[0])
    fx_check(k0[0] > 0 and l0[0] > 3 * k0[1], "k0 range failed")
    fx_check(fx_sub(fx_from_rat(1, 2), fx_div(k0_lo_iv, (l0[1], l0[1])))[0] > 0, "1/2 - k0/l0 failed")

    sig = fx_add(fx_from_rat(1, 2), a)
    diag_c = fx_div_int(fx_add(fx_inv(sig), fx_inv(fx_sub(sig, (FX_ONE, FX_ONE)))), 2)
    l0_lo_iv = (l0[0], l0[0])
    l0_hi_iv = (l0[1], l0[1])
    M_lo_iv = (M_val[0], M_val[0])
    term_A1 = fx_mul(
        fx_pow_int(D, 2),
        fx_sub(
            fx_sub(
                fx_inv(fx_scale_int(l0_lo_iv, 8)),
                fx_div(k0_lo_iv, fx_scale_int(fx_pow_int(l0_hi_iv, 2), 8)),
            ),
            fx_div(
                fx_sub((FX_ONE, FX_ONE), fx_div(fx_scale_int(k0_lo_iv, 2), l0_lo_iv)),
                fx_scale_int(fx_pow_int(fx_add(l0_hi_iv, fx_from_int(4)), 2), 2),
            ),
        ),
    )
    term_A2 = fx_mul(
        fx_add(fx_div(fx_scale_int(fx_mul(B_dec, D), 2), M_lo_iv), fx_div(fx_pow_int(B_dec, 2), fx_pow_int(M_lo_iv, 2))),
        fx_div(fx_sub(fx_from_rat(1, 2), fx_div(k0_lo_iv, l0_hi_iv)), fx_pow_int(l0_lo_iv, 2)),
    )
    term_A3 = fx_mul(
        fx_add(fx_div(D, fx_scale_int(M_lo_iv, 2)), fx_div(B_dec, fx_pow_int(M_lo_iv, 2))),
        fx_div(diag_c, fx_pow_int(l0_lo_iv, 3)),
    )
    first = fx_div(fx_add(fx_add(term_A1, term_A2), term_A3), fx_scale_int(a, 2))

    # 6. Second factor B
    ah = fx_sub(a, fx_from_rat(1, 2))
    rho_min = fx_neg(
        fx_add(
            fx_add(fx_inv(V), fx_div((FX_TWO, FX_TWO), V_eta)),
            fx_mul(fx_add(fx_inv(V_eta), fx_from_rat(1, 8)), eps_hi_iv),
        )
    )
    rho_prime_max = fx_add(
        fx_add(fx_inv(fx_pow_int(V, 2)), fx_div((FX_TWO, FX_TWO), fx_pow_int(V_eta, 2))),
        fx_mul(
            fx_add(
                fx_add(fx_div((FX_TWO, FX_TWO), fx_pow_int(V_eta, 2)), fx_inv(fx_scale_int(V_eta, 4))),
                fx_from_rat(1, 64),
            ),
            eps_hi_iv,
        ),
    )
    alpha_rho = fx_div(U, fx_add(V, eta0))
    fx_check(fx_add(ah, rho_min)[0] > 0, "H >= 0 violated")
    fx_check(fx_sub(ah, fx_div(fx_scale_int(alpha_rho, 3), U))[0] > 0, "bulk H - 3*alpha_rho*y violated")

    c_gamma = fx_inv(fx_scale_int(w0, 8))
    ln_w0 = fx_ln_iv(w0)
    c_psi0 = fx_add(
        fx_add(fx_div_int(ln_w0, 2), fx_div(fx_sub(fx_from_rat(25, 16), w0), fx_scale_int(w0, 2))),
        fx_from_rat(4, 75),
    )
    c16 = fx_add(fx_sub(c8, lnpi), c_psi0)

    alpha0_b = fx_scale_int(fx_ln_iv(fx_div_int(x0_b, 2)), 4)
    alpha0_r = fx_scale_int(fx_ln_iv(fx_div_int(x0_r, 2)), 4)
    fx_check(fx_add(U, alpha0_b)[0] >= fx_from_int(8)[1] and fx_add(U, alpha0_r)[0] >= fx_from_int(8)[1], "concavity at x0 failed")
    fx_check(fx_add((FX_ONE, FX_ONE), fx_div(fx_sub(alpha0_b, fx_from_int(12)), U))[0] > 0, "P x^2 nonnegativity failed")
    fx_check(fx_add((FX_ONE, FX_ONE), fx_div(fx_scale_int(alpha0_b, 3), U))[0] > 0, "A0_b monotonicity failed")
    fx_check(fx_add((FX_ONE, FX_ONE), fx_div(fx_scale_int(alpha0_r, 3), U))[0] > 0, "A0_r monotonicity failed")

    q_exact = fx_sub(fx_sub(fx_div_int(c, 2), fx_scale_int(lnt, 2)), c16)
    q_exact_lo_iv = (q_exact[0], q_exact[0])
    fx_check(q_exact[0] > 0 and fx_sub(fx_from_rat(1, 2), fx_div(q_exact_lo_iv, U))[0] > 0, "q_exact range check failed")

    # Basis for W, U, S, T
    basis: dict[str, list[tuple[int, tuple[int, int], tuple[int, int]]]] = {
        "W": [(0, ci, li) for ci, li in zip(cs1, lams1)],
        "U": [(1, fx_mul(ci, li), li) for ci, li in zip(cs1, lams1)],
        "S": [(2, fx_mul(ci, fx_mul(li, li)), li) for ci, li in zip(cs1, lams1) if ci[0] > 0],
        "T": [(2, fx_mul(fx_neg(ci), fx_mul(li, li)), li) for ci, li in zip(cs1, lams1) if ci[1] < 0],
    }

    disc_b = fx_div(B_dec, fx_mul(D, z0_lo_iv))
    ln_z0 = fx_ln_iv(z0)
    err_01 = fx_div(fx_add(D, fx_mul(B_dec, (0, ln_z0[1]))), fx_mul(D, z0_lo_iv))

    H_harm: list[tuple[int, int]] = [(0, 0)]
    for pk in range(1, 14):
        H_harm.append(fx_add(H_harm[-1], fx_from_rat(1, pk)))

    M_hi: dict[tuple[str, str], list[tuple[int, int]]] = {}
    M_lo: dict[tuple[str, str], list[tuple[int, int]]] = {}
    L_hi: dict[tuple[str, str], list[tuple[int, int]]] = {}
    for f in ("W", "U", "S", "T"):
        for g in ("W", "U", "S", "T"):
            ahi: list[tuple[int, int]] = []
            alo: list[tuple[int, int]] = []
            alh: list[tuple[int, int]] = []
            for r in range(7):
                integ = (0, 0)
                tv_hi = 0
                linteg = (0, 0)
                ltv_hi = 0
                for df, cf, lf in basis[f]:
                    for dg, cg, lg in basis[g]:
                        p = r + df + dg
                        mu = fx_add(lf, lg)
                        coef = fx_mul(cf, cg)
                        term_i = fx_div(fx_scale_int(coef, fx_factorial(p)), fx_pow_int(mu, p + 1))
                        integ = fx_add(integ, term_i)
                        if p == 0:
                            tv_k = (FX_ONE, FX_ONE)
                        else:
                            tv_k = fx_scale_int(fx_pow_int(fx_div(fx_from_int(p), fx_mul(e_iv, mu)), p), 2)
                        tv_hi += fx_mul(fx_abs(coef), tv_k)[1]

                        if f in ("W", "U") and g in ("W", "U"):
                            fac_ln = fx_sub(fx_sub(H_harm[p], gamma_iv), fx_ln_iv(mu))
                            linteg = fx_add(linteg, fx_mul(term_i, fac_ln))
                            if p >= 1:
                                base_neg = fx_div(fx_from_rat(2 * p - 1, 2), fx_mul(e_iv, mu))
                                pow_neg = fx_pow_rat(base_neg, 2 * p - 1, 2)
                                m_neg = fx_mul(fx_div((FX_TWO, FX_TWO), e_iv), pow_neg)
                                m_pos = fx_pow_int(fx_div(fx_from_int(p + 1), fx_mul(e_iv, mu)), p + 1)
                                ltv_hi += fx_mul(fx_abs(coef), fx_scale_int(fx_add(m_neg, m_pos), 2))[1]
                dtv = fx_mul(disc_b, (0, tv_hi))[1]
                ahi.append((0, integ[1] + dtv))
                lo_v = integ[0] - dtv
                alo.append((lo_v if lo_v > 0 else 0, lo_v if lo_v > 0 else 0))
                if f in ("W", "U") and g in ("W", "U"):
                    if r == 0 and f == "W" and g == "W":
                        tv_1inf_hi = 0
                        for _, cf, lf in basis["W"]:
                            for _, cg, lg in basis["W"]:
                                tv_1inf_hi += fx_mul(
                                    fx_abs(fx_mul(cf, cg)),
                                    fx_div((FX_TWO, FX_TWO), fx_mul(e_iv, fx_add(lf, lg))),
                                )[1]
                        lh_v = linteg[1] + err_01[1] + fx_mul(disc_b, (0, tv_1inf_hi))[1]
                        alh.append((lh_v, lh_v))
                    else:
                        lh_v = linteg[1] + fx_mul(disc_b, (0, ltv_hi))[1]
                        alh.append((lh_v, lh_v))
            M_hi[(f, g)] = ahi
            M_lo[(f, g)] = alo
            if f in ("W", "U") and g in ("W", "U"):
                L_hi[(f, g)] = alh

    def sum2d(
        poly_x: dict[int, tuple[int, int]],
        ta: list[tuple[tuple[int, int], str, str]],
        tb: list[tuple[tuple[int, int], str, str]],
    ) -> tuple[int, int]:
        tot = (0, 0)
        for deg_k, ck in poly_x.items():
            if ck == (0, 0):
                continue
            fx_check(ck[0] >= 0, f"negative x^{deg_k} coeff in sum2d")
            sub = (0, 0)
            for cA, fA, gA in ta:
                fx_check(cA[0] >= 0, "negative coeff in ta")
                for cB, fB, gB in tb:
                    fx_check(cB[0] >= 0, "negative coeff in tb")
                    m1 = M_hi[(fA, fB)]
                    m2 = M_hi[(gA, gB)]
                    sb = (0, 0)
                    for r in range(deg_k + 1):
                        sb = fx_add(sb, fx_scale_int(fx_mul(m1[r], m2[deg_k - r]), fx_binom(deg_k, r)))
                    sub = fx_add(sub, fx_mul(fx_mul(cA, cB), sb))
            tot = fx_add(tot, fx_mul(ck, sub))
        return tot

    def sum2d_log(
        poly_x: dict[int, tuple[int, int]],
        ta: list[tuple[tuple[int, int], str, str]],
        tb: list[tuple[tuple[int, int], str, str]],
        scale_pos: tuple[int, int] = (FX_ONE, FX_ONE),
        scale_neg: tuple[int, int] = (FX_ONE, FX_ONE),
    ) -> tuple[int, int]:
        tot = (0, 0)
        for deg_k, ck in poly_x.items():
            if ck == (0, 0):
                continue
            fx_check(ck[0] >= 0, f"negative x^{deg_k} coeff in sum2d_log")
            sub = (0, 0)
            for cA, fA, gA in ta:
                fx_check(cA[0] >= 0, "negative coeff in ta")
                for cB, fB, gB in tb:
                    fx_check(cB[0] >= 0, "negative coeff in tb")
                    m1h, m1l, l1h = M_hi[(fA, fB)], M_lo[(fA, fB)], L_hi[(fA, fB)]
                    m2h, m2l, l2h = M_hi[(gA, gB)], M_lo[(gA, gB)], L_hi[(gA, gB)]
                    sb = (0, 0)
                    for r in range(deg_k + 1):
                        cb = fx_binom(deg_k, r)
                        if l1h[r][1] >= 0:
                            t1 = fx_mul(l1h[r], fx_mul(scale_pos, m2h[deg_k - r]))
                        else:
                            t1 = fx_mul(l1h[r], fx_mul(scale_neg, m2l[deg_k - r]))
                        if l2h[deg_k - r][1] >= 0:
                            t2 = fx_mul(l2h[deg_k - r], fx_mul(scale_pos, m1h[r]))
                        else:
                            t2 = fx_mul(l2h[deg_k - r], fx_mul(scale_neg, m1l[r]))
                        sb = fx_add(sb, fx_scale_int(fx_add(t1, t2), cb))
                    sub = fx_add(sub, fx_mul(fx_mul(cA, cB), sb))
            tot = fx_add(tot, fx_mul(ck, sub))
        return tot

    def collapse_y(p_xy: dict) -> dict[int, tuple[int, int]]:
        out: dict[int, tuple[int, int]] = {}
        for (ix, jy), val in p_xy.items():
            fx_check(jy != 1, "non-integrable y^1 term")
            sc = (FX_ONE, FX_ONE) if jy == 0 else fx_inv(fx_scale_int(fx_pow_int(U, jy - 1), jy - 1))
            term = fx_mul(val, sc)
            out[ix] = fx_add(out[ix], term) if ix in out else term
        return out

    one_p = {(0, 0): (FX_ONE, FX_ONE)}
    xp = {(1, 0): (FX_ONE, FX_ONE)}
    yp = {(0, 1): (FX_ONE, FX_ONE)}
    xp2 = fx_poly_mul(xp, xp)
    yp2 = fx_poly_mul(yp, yp)
    yp3 = fx_poly_mul(yp2, yp)
    y_max = fx_inv(U)

    a0b_hi_iv = (alpha0_b[1], alpha0_b[1])
    A0_b = fx_poly_add(one_p, fx_poly_scale(yp, a0b_hi_iv))
    P = fx_poly_mul(
        fx_poly_mul(xp2, fx_poly_mul(A0_b, A0_b)),
        fx_poly_add(
            fx_poly_add(one_p, fx_poly_scale(yp, fx_sub(a0b_hi_iv, fx_from_int(12)))),
            fx_poly_scale(fx_poly_mul(xp, yp), fx_div(fx_from_int(12), x0_b)),
        ),
    )
    G_const = fx_poly_sub(fx_poly_scale(one_p, fx_from_rat(1, 2)), fx_poly_scale(yp, q_exact_lo_iv))
    ah_m3y = fx_poly_sub(fx_poly_scale(one_p, ah), fx_poly_scale(yp, fx_scale_int(alpha_rho, 3)))

    fx_poly_nonneg_x(P, y_max, "P")
    fx_poly_nonneg_x(G_const, y_max, "G_const")
    fx_poly_nonneg_x(ah_m3y, y_max, "ah_m3y")

    PGc_y2 = fx_poly_mul(yp2, fx_poly_mul(P, G_const))
    Py3 = fx_poly_mul(yp3, P)
    fac = fx_mul(fx_mul(fx_pow_int(D, 2), fx_pow_int(t, 4)), fx_pow_int(fx_add((FX_ONE, FX_ONE), eps_hi_iv), 2))
    t_WW = [((FX_ONE, FX_ONE), "W", "W")]
    t_UW = [((FX_ONE, FX_ONE), "U", "W"), ((FX_ONE, FX_ONE), "W", "U")]

    ah_m3y_sq = fx_poly_mul(ah_m3y, ah_m3y)
    bulk = fx_mul(
        fac,
        fx_add(
            fx_add(
                fx_add(
                    sum2d(collapse_y(fx_poly_mul(PGc_y2, ah_m3y_sq)), t_WW, t_WW),
                    fx_div_int(sum2d(collapse_y(fx_poly_mul(PGc_y2, ah_m3y)), t_WW, t_UW), 2),
                ),
                fx_div_int(sum2d(collapse_y(PGc_y2), t_UW, t_UW), 16),
            ),
            fx_add(
                fx_add(
                    sum2d_log(collapse_y(fx_poly_mul(Py3, ah_m3y_sq)), t_WW, t_WW),
                    fx_div_int(sum2d_log(collapse_y(fx_poly_mul(Py3, ah_m3y)), t_WW, t_UW), 2),
                ),
                fx_div_int(sum2d_log(collapse_y(Py3), t_UW, t_UW), 16),
            ),
        ),
    )

    # J2 (shift)
    a0b_u = fx_add((FX_ONE, FX_ONE), fx_div(a0b_hi_iv, U))
    a0b_max_inf = a0b_u if alpha0_b[1] >= 0 else (FX_ONE, FX_ONE)
    xpB = fx_poly_add(xp, fx_poly_scale(one_p, B0))
    xpB2 = fx_poly_mul(xpB, xpB)
    Pd = fx_poly_add(
        fx_poly_mul(
            fx_poly_sub(xpB2, xp2),
            fx_poly_add(
                fx_poly_scale(one_p, fx_pow_int(a0b_max_inf, 3)),
                fx_poly_scale(xp, fx_div(fx_scale_int(fx_pow_int(a0b_u, 2), 12), fx_mul(x0_b, U))),
            ),
        ),
        fx_poly_scale(xpB2, fx_div(fx_scale_int(fx_mul(fx_pow_int(a0b_u, 2), B0), 12), fx_mul(x0_b, U))),
    )
    fx_poly_nonneg_x(Pd, y_max, "Pd")
    Pd_x = collapse_y(Pd)
    t_H0 = [(ah, "W", "W"), (fx_from_rat(1, 4), "U", "W"), (fx_from_rat(1, 4), "W", "U")]
    shift = fx_mul(
        fx_mul(fac, fx_div(fx_from_int(4), fx_pow_int(U, 2))),
        fx_add(
            fx_div_int(sum2d(Pd_x, t_H0, t_H0), 2),
            sum2d_log(Pd_x, t_H0, t_H0, scale_pos=fx_inv(U), scale_neg=(0, 0)),
        ),
    )

    # J3 (ramp)
    a0r_hi_iv = (alpha0_r[1], alpha0_r[1])
    a0r_lo_iv = (alpha0_r[0], alpha0_r[0])
    Uh = fx_add(U, h)
    a0r_u = fx_add((FX_ONE, FX_ONE), fx_div(a0r_hi_iv, U))
    a0r_max_ramp = a0r_u if alpha0_r[1] >= 0 else fx_add((FX_ONE, FX_ONE), fx_div(a0r_hi_iv, Uh))
    a0r_min_ramp = fx_add((FX_ONE, FX_ONE), fx_div(a0r_lo_iv, Uh)) if alpha0_r[0] >= 0 else fx_add((FX_ONE, FX_ONE), fx_div(a0r_lo_iv, U))
    c_pr = fx_add(
        fx_pow_int(a0r_max_ramp, 3),
        fx_div(fx_scale_int(fx_mul(fx_pow_int(a0r_min_ramp, 2), fx_sub(B0, x0_r)), 12), fx_mul(x0_r, Uh)),
    )
    fx_check(c_pr[0] > 0, "Pr constant term nonpositive")
    Pr = fx_poly_mul(
        xpB2,
        fx_poly_add(
            fx_poly_scale(one_p, c_pr),
            fx_poly_scale(xp, fx_div(fx_scale_int(fx_pow_int(a0r_u, 2), 12), fx_mul(x0_r, U))),
        ),
    )
    fx_poly_nonneg_x(Pr, y_max, "Pr")
    Pr_x = collapse_y(Pr)
    r_sh_raw = fx_sub(ah, fx_div(fx_scale_int(alpha_rho, 3), Uh))
    r_shift = (max(0, r_sh_raw[0]), max(0, r_sh_raw[1]))
    t_Hramp = [
        (fx_add(fx_div(fx_from_rat(6, 5), h), r_shift), "W", "W"),
        (fx_from_rat(1, 4), "U", "W"),
        (fx_from_rat(1, 4), "W", "U"),
    ]
    ramp_q0 = fx_sub(fx_from_rat(1, 2), fx_div(q_exact_lo_iv, Uh))
    fx_check(ramp_q0[0] > 0, "ramp_q0 nonpositive")
    ramp = fx_mul(
        fx_div(fac, fx_pow_int(U, 2)),
        fx_add(
            fx_mul(ramp_q0, sum2d(Pr_x, t_WW, t_Hramp)),
            sum2d_log(Pr_x, t_WW, t_Hramp, scale_pos=fx_inv(U), scale_neg=fx_inv(Uh)),
        ),
    )

    # J4 (archimedean)
    a0r_max_inf = a0r_u if alpha0_r[1] >= 0 else (FX_ONE, FX_ONE)
    Pmax = fx_poly_mul(
        xpB2,
        fx_poly_add(
            fx_poly_scale(one_p, fx_pow_int(a0r_max_inf, 3)),
            fx_poly_scale(xp, fx_div(fx_scale_int(fx_pow_int(a0r_u, 2), 12), fx_mul(x0_r, U))),
        ),
    )
    fx_poly_nonneg_x(Pmax, y_max, "Pmax")
    Pmax_x = collapse_y(Pmax)
    rp_c1 = fx_abs(fx_sub(a, (FX_ONE, FX_ONE)))[1]
    rp_c2 = fx_abs(fx_add(fx_sub(a, (FX_ONE, FX_ONE)), fx_scale_int(rho_min, 2)))[1]
    rp_c = (0, max(rp_c1, rp_c2))
    t_Rp = [(rp_c, "W", "W"), (fx_from_rat(1, 2), "U", "W"), (fx_from_rat(1, 2), "W", "U")]
    j0_1 = fx_add(fx_abs(fx_mul(fx_from_rat(-1, 2), ah)), rho_prime_max)[1]
    j0_2 = fx_add(fx_abs(fx_mul(fx_add(fx_from_rat(-1, 2), rho_min), fx_add(ah, rho_min))), rho_prime_max)[1]
    j0 = (0, max(j0_1, j0_2))
    j1_1 = fx_abs(fx_sub(fx_scale_int(a, 4), fx_from_int(5)))[1]
    j1_2 = fx_abs(fx_add(fx_sub(fx_scale_int(a, 4), fx_from_int(5)), fx_scale_int(rho_min, 8)))[1]
    j1 = fx_div_int((0, max(j1_1, j1_2)), 16)
    q16 = fx_from_rat(1, 16)
    t_Jmaj = [
        (j0, "W", "W"), (j1, "U", "W"), (j1, "W", "U"), (fx_from_rat(1, 8), "U", "U"),
        (q16, "S", "W"), (q16, "T", "W"), (q16, "W", "S"), (q16, "W", "T"),
    ]
    arch = fx_mul(
        fx_mul(fac, c_gamma),
        fx_add(
            fx_add(
                fx_mul(fx_div(fx_from_int(24), fx_mul(fx_pow_int(h, 3), fx_pow_int(U, 3))), sum2d(Pmax_x, t_WW, t_WW)),
                fx_mul(fx_div(fx_from_rat(24, 5), fx_mul(h, fx_pow_int(U, 3))), sum2d(Pmax_x, t_Rp, t_Rp)),
            ),
            fx_mul(fx_div((FX_TWO, FX_TWO), fx_pow_int(U, 2)), sum2d(Pmax_x, t_Jmaj, t_Jmaj)),
        ),
    )

    # J5 (prime terms) via Exact Coprime-to-210 4-Band g-Split Theorem
    b0_iv = fx_gamma_one_third_hi()
    z43_210 = fx_zeta_210_hi(4, 3, N_sum=N_zeta)
    sum_g_mid = (0, 0)
    for g_val in range(11, G_mid_max + 1):
        if fx_gcd(g_val, 210) == 1:
            sum_g_mid = fx_add(sum_g_mid, fx_pow_rat(fx_from_int(g_val), -4, 3))
    g2_m13 = fx_pow_rat(fx_from_int(G_band2_max), -1, 3)
    g2_m43 = fx_div_int(g2_m13, G_band2_max)
    w_rem_hi = max(0, z43_210[1] - FX_ONE - sum_g_mid[0])
    w_tail_hi = min(w_rem_hi, fx_add(fx_scale_int(fx_mul(D, g2_m13), 3), fx_mul(B_dec, g2_m43))[1])

    c0_disc = fx_add((FX_ONE, FX_ONE), fx_mul(fx_from_rat(14, 5), fx_pow_rat(fx_from_int(10), -2, 3)))

    def gamma_shift_iv(i: int) -> tuple[int, int]:
        val = b0_iv
        for ki in range(i):
            val = fx_mul(val, fx_from_rat(3 * ki + 1, 3))
        return val

    def b_gu_iv(i: int) -> tuple[int, int]:
        val = b0_iv
        if i:
            for ki in range(i + 1):
                val = fx_mul(val, fx_from_rat(3 * ki + 1, 3))
        return val

    def S_i_bound(i: int, s_max: tuple[int, int]) -> tuple[int, int]:
        tot = (0, 0)
        s_13 = fx_root(s_max, 3)
        for cj, lj in zip(cs1, lams1):
            if cj[1] <= 0:
                continue
            lj_pow = fx_pow_rat(lj, 3 * i + 1, 3)
            if i == 0:
                term = fx_add(fx_div(fx_mul(D, b0_iv), lj_pow), fx_mul(c0_disc, s_13))
            else:
                pk_base = fx_div(fx_from_rat(3 * i - 2, 3), fx_mul(e_iv, lj))
                pk = fx_pow_rat(pk_base, 3 * i - 2, 3)
                term = fx_add(fx_div(fx_mul(D, gamma_shift_iv(i)), lj_pow), fx_mul(fx_mul(J0, s_max), pk))
            tot = fx_add(tot, fx_mul(cj, term))
        return 0, tot[1]

    def S_i_tail(i: int) -> tuple[int, int]:
        tot = (0, 0)
        for cj, lj in zip(cs1, lams1):
            if cj[1] <= 0:
                continue
            lj_pow = fx_pow_rat(lj, 3 * i + 1, 3)
            tot = fx_add(tot, fx_mul(cj, fx_div(b_gu_iv(i), lj_pow)))
        return 0, tot[1]

    s1_max = fx_inv(z0_lo_iv)
    sm_max = fx_div(fx_from_int(G_mid_max), z0_lo_iv)
    sb2_max = fx_div(fx_from_int(G_band2_max), z0_lo_iv)
    S1_arr = [S_i_bound(i, s1_max) for i in range(6)]
    Sm_arr = [S_i_bound(i, sm_max) for i in range(6)]
    St_arr = [S_i_tail(i) for i in range(6)]
    Sb2_arr = [(0, min(S_i_bound(i, sb2_max)[1], St_arr[i][1])) for i in range(6)]

    def m_fn_coprime(j: int) -> tuple[int, int]:
        s1 = (0, 0)
        sm = (0, 0)
        sb2 = (0, 0)
        st = (0, 0)
        for i in range(j + 1):
            cb = fx_binom(j, i)
            s1 = fx_add(s1, fx_scale_int(fx_mul(S1_arr[i], S1_arr[j - i]), cb))
            sm = fx_add(sm, fx_scale_int(fx_mul(Sm_arr[i], Sm_arr[j - i]), cb))
            sb2 = fx_add(sb2, fx_scale_int(fx_mul(Sb2_arr[i], Sb2_arr[j - i]), cb))
            st = fx_add(st, fx_scale_int(fx_mul(St_arr[i], St_arr[j - i]), cb))
        fx_check(st[1] >= sb2[1], "expected st >= sb2")
        return fx_add(
            fx_add(s1, fx_mul((0, sum_g_mid[1]), sm)),
            fx_add(fx_mul((0, w_rem_hi - w_tail_hi), sb2), fx_mul((0, w_tail_hi), st)),
        )

    hm_c = fx_certify_hm_c(cs1, lams1, ah, U_grid_panels, U_xmax, e_iv)
    c22 = fx_add(fx_from_rat(1, 2), fx_div(fx_from_rat(7, 10), U))
    z0_m43 = fx_pow_rat(z0_lo_iv, -4, 3)
    H_poly = fx_poly_add(fx_poly_scale(one_p, ah), fx_poly_scale(xp, fx_div_int(lam_ratio, 4)))
    pm_poly = fx_poly_mul(Pmax, fx_poly_add(one_p, fx_poly_scale(H_poly, fx_from_int(3))))
    pm_val = (0, 0)
    for (ix, _), coef in pm_poly.items():
        pm_val = fx_add(pm_val, fx_mul(coef, m_fn_coprime(ix)))
    arith = fx_mul(
        fx_div(
            fx_mul(
                fx_mul(fx_scale_int(c22, 4), hm_c),
                fx_mul(fx_mul(fx_pow_int(fx_add((FX_ONE, FX_ONE), eps_hi_iv), 2), fx_pow_int(t, 4)), z0_m43),
            ),
            U,
        ),
        pm_val,
    )

    # J6 (conductor-1 pole term)
    c_pole_sum = (0, 0)
    c_pos_sq = fx_pow_int(c_pos, 2)
    for ix, coef in Pmax_x.items():
        c_pole_sum = fx_add(c_pole_sum, fx_scale_int(fx_mul(coef, c_pos_sq), fx_factorial(ix)))
    C_pole = fx_mul(fx_add(fx_from_rat(1, 2), fx_inv(z0_lo_iv)), c_pole_sum)
    triv_c = fx_div_int(fx_sub(fx_pow_int(a, 2), fx_from_rat(1, 4)), 4)
    triv = fx_div(
        fx_scale_int(
            fx_mul(fx_mul(triv_c, fx_pow_int(fx_add((FX_ONE, FX_ONE), eps_hi_iv), 2)), fx_mul(fx_pow_int(t, 4), C_pole)),
            4,
        ),
        fx_mul(fx_pow_int(U, 2), z0_lo_iv),
    )

    second = fx_add(fx_add(fx_add(bulk, shift), fx_add(ramp, arch)), fx_add(arith, triv))
    fx_check(first[1] > 0 and second[1] > 0, "first and second upper bounds must be positive")
    pref = fx_scale_int(fx_mul(delta, F0), 8)
    zeros = fx_mul(pref, fx_sqrt(fx_mul((0, first[1]), (0, second[1]))))
    upper = fx_add(fx_add(B_rem, pole), zeros)

    fx_check(
        upper[1] < target_ub[0],
        f"upper bound {fx_fmt_ceil(upper[1], 10)} >= target {fx_fmt_floor(target_ub[0], 10)}",
    )
    margin_lo = target_ub[0] - upper[1]

    return {
        "verifier": "V2_pure_int_2p128",
        "mode": mode,
        "gamma_E_lo": fx_fmt_floor(gamma_iv[0], 12),
        "gamma_E_hi": fx_fmt_ceil(gamma_iv[1], 12),
        "I1_lo": fx_fmt_floor(I1_iv[0], 12),
        "I2_lo": fx_fmt_floor(I2_iv[0], 12),
        "eta0": fx_fmt_floor(eta0[0], 12),
        "dI0": fx_fmt_floor(dI0[0], 12),
        "c": f"{lo_c}/1000000",
        "U": fx_fmt_floor(U[0], 10),
        "z0_lo": fx_fmt_floor(z0[0], 6),
        "I_odd_1": fx_fmt_ceil(ws1["I_odd"][1], 8),
        "TV_odd_1": fx_fmt_ceil(ws1["TV_odd"][1], 6),
        "C_half_1": fx_fmt_ceil(C_half_1[1], 8),
        "C_ev_1": fx_fmt_ceil(ws1["C_ev_coef"][1], 8),
        "C_tail_1": fx_fmt_ceil(ws1["C_tail_coef"][1], 8),
        "I_odd_2": fx_fmt_ceil(ws2["I_odd"][1], 8),
        "TV_odd_2": fx_fmt_ceil(ws2["TV_odd"][1], 6),
        "C_half_2": fx_fmt_ceil(C_half_2[1], 8),
        "C_ev_2": fx_fmt_ceil(ws2["C_ev_coef"][1], 8),
        "C_tail_2": fx_fmt_ceil(ws2["C_tail_coef"][1], 8),
        "hm_c_hi": fx_fmt_ceil(hm_c[1], 8),
        "eps": fx_fmt_ceil(eps[1], 10),
        "B_rem": fx_fmt_ceil(B_rem[1], 12),
        "pole_P0": fx_fmt_ceil(pole[1], 12),
        "first_A": fx_fmt_ceil(first[1], 14),
        "second_B": fx_fmt_ceil(second[1], 14),
        "J1_bulk": fx_fmt_ceil(bulk[1], 14),
        "J2_shift": fx_fmt_ceil(shift[1], 14),
        "J3_ramp": fx_fmt_ceil(ramp[1], 14),
        "J4_arch": fx_fmt_ceil(arch[1], 14),
        "J5_arith": fx_fmt_ceil(arith[1], 14),
        "J6_triv": fx_fmt_ceil(triv[1], 14),
        "zeros": fx_fmt_ceil(zeros[1], 12),
        "upper_bound_ceil_12d": fx_fmt_ceil(upper[1], 12),
        "target_upper_bound": f"{tgt_pair[0]}/{tgt_pair[1]}",
        "margin_floor_10d": fx_fmt_floor(margin_lo, 10),
    }


def main() -> int:
    t0 = time.monotonic()
    here = pathlib.Path(__file__).resolve().parent
    cert_path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else here.joinpath("c81a_v2_certificate.json")
    cert = fx_read_json_strict(cert_path)
    res_rec = fx_verify_certificate(cert, mode="record")
    res_col = fx_verify_certificate(cert, mode="positive_control_col2026")
    res_tir = fx_verify_certificate(cert, mode="positive_control_tir2026_v2")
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
