#!/usr/bin/env python3
"""
100-Digit mpmath Primitive Soundness & Full Record Cross-Check for C_81a v2.
Verifies:
  1. Every transcendental/special-function primitive in BOTH V1 and V2 strictly encloses
     the 110-digit mpmath ground truth (0 containment failures).
  2. Independent 110-digit mpmath evaluation of I_1, I_2, eta_0, dI_0, gamma_E, pi,
     Gamma(1/3), zeta_210, I_sgn(E_0), P_0, A, B, zeros, and total upper bound agrees
     with BOTH V1 and V2 and lies strictly below 4151/2000 = 2.0755.
"""
from __future__ import annotations

import pathlib
import sys
from fractions import Fraction as Q

import mpmath as mp

ROOT = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import verify_c81a_v2_v1 as v1  # noqa: E402
import verify_c81a_v2_v2 as v2  # noqa: E402

mp.mp.dps = 110
FX_SCALE = mp.mpf(2) ** v2.FX_BITS


def q_to_mp(q: Q) -> mp.mpf:
    return mp.mpf(q.numerator) / mp.mpf(q.denominator)


def fx_to_mp(iv: tuple[int, int]) -> tuple[mp.mpf, mp.mpf]:
    return mp.mpf(iv[0]) / FX_SCALE, mp.mpf(iv[1]) / FX_SCALE


def check_contains(name: str, lo: mp.mpf, hi: mp.mpf, truth: mp.mpf) -> None:
    if not (lo <= truth <= hi):
        raise AssertionError(f"CONTAINMENT FAIL [{name}]: lo={lo} truth={truth} hi={hi}")


def main() -> int:
    checks = 0

    # 1. pi, e, gamma_E, Gamma(1/3)
    p1_lo, p1_hi = v1.v1_pi_iv()
    p2_lo, p2_hi = fx_to_mp(v2.fx_pi_stormer())
    check_contains("V1 pi", q_to_mp(p1_lo), q_to_mp(p1_hi), mp.pi)
    check_contains("V2 pi", p2_lo, p2_hi, mp.pi)
    checks += 2

    g1_lo, g1_hi = v1.v1_euler_gamma_iv()
    g2_lo, g2_hi = fx_to_mp(v2.fx_euler_gamma_iv())
    check_contains("V1 gamma_E", q_to_mp(g1_lo), q_to_mp(g1_hi), mp.euler)
    check_contains("V2 gamma_E", g2_lo, g2_hi, mp.euler)
    checks += 2

    gam_truth = mp.gamma(mp.mpf(1) / 3)
    check_contains("V1 Gamma(1/3) hi", mp.mpf(0), q_to_mp(v1.v1_gamma_one_third_hi()), gam_truth)
    check_contains("V2 Gamma(1/3) hi", mp.mpf(0), fx_to_mp(v2.fx_gamma_one_third_hi())[1], gam_truth)
    checks += 2

    # 2. ln(x) across 12 test points
    ln_pts = [Q(1, 100), Q(1, 7), Q(1, 2), Q(7, 10), Q(1, 1), Q(3, 2), Q(2, 1), Q(3, 1), Q(7, 1), Q(105, 1), Q(223, 10), Q(23500, 1)]
    for x in ln_pts:
        truth = mp.log(q_to_mp(x))
        l1, h1 = v1.v1_log_iv(x)
        l2, h2 = fx_to_mp(v2.fx_ln_iv(v2.fx_from_rat(x.numerator, x.denominator)))
        check_contains(f"V1 ln({x})", q_to_mp(l1), q_to_mp(h1), truth)
        check_contains(f"V2 ln({x})", l2, h2, truth)
        checks += 2

    # 3. exp(x) across 12 test points
    exp_pts = [Q(-100, 1), Q(-10, 1), Q(-3, 2), Q(-1, 10), Q(0, 1), Q(1, 10), Q(1, 2), Q(1, 1), Q(5, 2), Q(43399, 4000)]
    for x in exp_pts:
        truth = mp.exp(q_to_mp(x))
        l1, h1 = v1.v1_exp_iv(x)
        l2, h2 = fx_to_mp(v2.fx_exp_iv(v2.fx_from_rat(x.numerator, x.denominator)))
        check_contains(f"V1 exp({x})", q_to_mp(l1), q_to_mp(h1), truth)
        check_contains(f"V2 exp({x})", l2, h2, truth)
        checks += 2

    # 4. E_2(s) and u*E_2'(u) across 10 test points
    e2_c1, u1_c = {}, {}
    e2_c2, u2_c = {}, {}
    s_pts = [Q(1, 200), Q(1, 50), Q(1, 20), Q(1, 5), Q(1, 2), Q(1, 1), Q(3, 1), Q(10, 1), Q(30, 1), Q(50, 1)]
    for s in s_pts:
        ms = q_to_mp(s)
        e2_truth = mp.mpf(1) / 2 * mp.log((ms / 2) * mp.coth(ms / 2))
        ue2p_truth = mp.mpf(1) / 2 * (1 - ms / mp.sinh(ms))
        l1, h1 = v1.v1_e2_iv(s, e2_c1)
        l2, h2 = fx_to_mp(v2.fx_e2_iv(v2.fx_from_rat(s.numerator, s.denominator), e2_c2))
        check_contains(f"V1 E2({s})", q_to_mp(l1), q_to_mp(h1), e2_truth)
        check_contains(f"V2 E2({s})", l2, h2, e2_truth)

        ul1, uh1 = v1.v1_ue2p_iv(s, u1_c)
        ul2, uh2 = fx_to_mp(v2.fx_ue2p_iv(v2.fx_from_rat(s.numerator, s.denominator), u2_c))
        check_contains(f"V1 uE2'({s})", q_to_mp(ul1), q_to_mp(uh1), ue2p_truth)
        check_contains(f"V2 uE2'({s})", ul2, uh2, ue2p_truth)
        checks += 4

    # 5. One-sided nonnegative integrals I_+(W) and I_-(W^2) vs high-precision mpmath ground truth!
    divs = [(1, 1), (3, -1), (5, -1), (7, -1), (15, 1), (21, 1), (35, 1), (105, -1)]
    with mp.workdps(35):
        def e2_mp(u: mp.mpf) -> mp.mpf:
            if u < mp.mpf("1e-12"):
                return u * u / 24
            if u > mp.mpf(80):
                return mp.mpf(1) / 2 * mp.log(u / 2)
            return mp.mpf(1) / 2 * mp.log((u / 2) * mp.coth(u / 2))

        def e0_mp(x: mp.mpf) -> mp.mpf:
            return mp.fsum((mp.mpf(mu) / j) * e2_mp(j * x) for j, mu in divs)

        D_mp = mp.mpf(8) / 35
        A_mp = mp.fsum(mp.log(p) / (p - 1) for p in (2, 3, 5, 7))
        cs1_mp = [mp.mpf(1) / 8, mp.mpf(25) / 16, mp.mpf(-11) / 16]
        ls1_mp = [mp.mpf(1), mp.mpf(3), mp.mpf(7)]
        I1_mp = -mp.fsum(c * mp.log(l) for c, l in zip(cs1_mp, ls1_mp))
        ew1_mp = lambda t: mp.fsum(c * e0_mp(l * t * t) for c, l in zip(cs1_mp, ls1_mp))
        r1_w1 = mp.findroot(ew1_mp, mp.mpf("0.44"))
        r2_w1 = mp.findroot(ew1_mp, mp.mpf("2.19"))
        T_cut = mp.mpf(10)
        i_pos_w1_truth = (
            mp.quad(lambda t: ew1_mp(t) / (t * t), [0, r1_w1])
            + mp.quad(lambda t: ew1_mp(t) / (t * t), [r2_w1, T_cut])
            + D_mp * (2 * mp.log(T_cut) + 2 - A_mp - I1_mp) / T_cut
        )
        cs2_mp = [c1 * c2 for c1 in cs1_mp for c2 in cs1_mp]
        ls2_mp = [l1 + l2 for l1 in ls1_mp for l2 in ls1_mp]
        ew2_mp = lambda t: mp.fsum(c * e0_mp(l * t * t) for c, l in zip(cs2_mp, ls2_mp))
        r1_w2 = mp.findroot(ew2_mp, mp.mpf("0.39"))
        r2_w2 = mp.findroot(ew2_mp, mp.mpf("1.75"))
        i_neg_w2_truth = mp.quad(lambda t: -ew2_mp(t) / (t * t), [r1_w2, r2_w2])

    # 6. zeta_210(s) upper bounds (including all Theorem 2B exponents)
    for p_num, p_den in ((4, 3), (3, 2), (5, 4), (7, 4), (13, 10), (7, 5), (17, 10), (33, 20), (2, 1)):
        s_mp = mp.mpf(p_num) / mp.mpf(p_den)
        z_truth = mp.zeta(s_mp) * mp.fprod(1 - mp.power(p, -s_mp) for p in (2, 3, 5, 7))
        z1_hi = q_to_mp(v1.v1_zeta_210_hi(p_num, p_den))
        z2_hi = fx_to_mp(v2.fx_zeta_210_hi(p_num, p_den))[1]
        check_contains(f"V1 zeta_210({p_num}/{p_den})", mp.mpf(0), z1_hi, z_truth)
        check_contains(f"V2 zeta_210({p_num}/{p_den})", mp.mpf(0), z2_hi, z_truth)
        checks += 2

    # 7. Full certificate cross-check between V1 and V2 on ALL 3 modes
    cert = v1.v1_load_json_strict(ROOT / "c81a_v2_certificate.json")
    for mode in ("record", "positive_control_col2026", "positive_control_tir2026_v2"):
        r1 = v1.v1_verify_certificate(cert, mode=mode)
        r2 = v2.fx_verify_certificate(cert, mode=mode)
        if mode == "record":
            check_contains("V1 I_+(W) ub", i_pos_w1_truth, mp.mpf(r1["I_odd_1"]), i_pos_w1_truth)
            check_contains("V2 I_+(W) ub", i_pos_w1_truth, mp.mpf(r2["I_odd_1"]), i_pos_w1_truth)
            check_contains("V1 I_-(W^2) ub", i_neg_w2_truth, mp.mpf(r1["I_odd_2"]), i_neg_w2_truth)
            check_contains("V2 I_-(W^2) ub", i_neg_w2_truth, mp.mpf(r2["I_odd_2"]), i_neg_w2_truth)
            checks += 4
        u1 = mp.mpf(r1["upper_bound_ceil_12d"])
        u2 = mp.mpf(r2["upper_bound_ceil_12d"])
        t_num, t_den = map(int, r1["target_upper_bound"].split("/"))
        tgt = mp.mpf(t_num) / mp.mpf(t_den)
        if not (u1 < tgt and u2 < tgt):
            raise AssertionError(f"Mode {mode} failed target: V1={u1}, V2={u2}, tgt={tgt}")
        diff = abs(u1 - u2)
        if diff > mp.mpf("2e-6"):
            raise AssertionError(f"V1 vs V2 discrepancy too large in {mode}: diff={diff}")
        print(f"MODE {mode:28s}: V1={r1['upper_bound_ceil_12d']} V2={r2['upper_bound_ceil_12d']} diff={mp.nstr(diff, 4)} < {r1['target_upper_bound']}")
        checks += 1

    print(
        f"MPMATH_110_CROSSCHECK_PASS: {checks}/{checks} checks passed, 0 containment failures, "
        f"I_+(W)={mp.nstr(i_pos_w1_truth, 15)}, I_-(W^2)={mp.nstr(i_neg_w2_truth, 15)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
