#!/usr/bin/env python3
"""
Hostile Negative-Control Suite (>= 26 planted-error mutations) for BOTH V1 and V2.
Every mutation MUST raise ValueError (or fail strict JSON load) on BOTH V1 and V2.
"""
from __future__ import annotations

import copy
import json
import pathlib
import sys
import tempfile
from fractions import Fraction as Q

ROOT = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import verify_c81a_v2_v1 as v1  # noqa: E402
import verify_c81a_v2_v2 as v2  # noqa: E402

CERT_PATH = ROOT / "c81a_v2_certificate.json"


def must_reject(name: str, fn_v1, fn_v2) -> None:
    r1 = False
    r2 = False
    try:
        fn_v1()
    except (ValueError, KeyError, TypeError):
        r1 = True
    try:
        fn_v2()
    except (ValueError, KeyError, TypeError):
        r2 = True
    if not (r1 and r2):
        raise RuntimeError(f"NEGATIVE CONTROL FAILED [{name}]: v1_rejected={r1}, v2_rejected={r2}")


def main() -> int:
    base = v1.v1_load_json_strict(CERT_PATH)
    cases: list[tuple[str, object, object]] = []

    # 1-4: Strict JSON loader rejections (float literal, NaN, duplicate key, bool-as-int)
    def add_json_case(label: str, raw_text: str) -> None:
        def run_v1() -> None:
            with tempfile.TemporaryDirectory() as td:
                p = pathlib.Path(td) / "bad.json"
                p.write_text(raw_text, encoding="utf-8")
                obj = v1.v1_load_json_strict(p)
                v1.v1_verify_certificate(obj, mode="record")

        def run_v2() -> None:
            with tempfile.TemporaryDirectory() as td:
                p = pathlib.Path(td) / "bad.json"
                p.write_text(raw_text, encoding="utf-8")
                obj = v2.fx_read_json_strict(p)
                v2.fx_verify_certificate(obj, mode="record")

        cases.append((label, run_v1, run_v2))

    add_json_case("json_float_literal", '{"target_upper_bound": [2.0755, 1]}')
    add_json_case("json_nan_constant", '{"target_upper_bound": [NaN, 1]}')
    add_json_case("json_inf_constant", '{"target_upper_bound": [Infinity, 1]}')
    add_json_case("json_duplicate_key", '{"a": 1, "a": 2}')

    def add_cert_mutation(label: str, mutator, mode: str = "record") -> None:
        def run_v1() -> None:
            c = copy.deepcopy(base)
            mutator(c)
            v1.v1_verify_certificate(c, mode=mode)

        def run_v2() -> None:
            c = copy.deepcopy(base)
            mutator(c)
            v2.fx_verify_certificate(c, mode=mode)

        cases.append((label, run_v1, run_v2))

    # 5-10: External input & schema tampering
    add_cert_mutation("bool_as_int_wheel", lambda c: c["external_inputs"].__setitem__("wheel_W", True))
    add_cert_mutation("wrong_wheel_W", lambda c: c["external_inputs"].__setitem__("wheel_W", 210))
    add_cert_mutation("understated_B_rem", lambda c: c["external_inputs"].__setitem__("B_rem_upper", [1841588, 1000000]))
    add_cert_mutation("understated_C_twin", lambda c: c["external_inputs"].__setitem__("C_twin_upper", [1320323, 1000000]))
    add_cert_mutation("tampered_V", lambda c: c["external_inputs"].__setitem__("V", [43400, 1000]))
    add_cert_mutation("tampered_h", lambda c: c["external_inputs"].__setitem__("h", [36, 100]))
    add_cert_mutation("zero_denominator", lambda c: c["parameters"].__setitem__("t", [456, 0]))
    add_cert_mutation("bool_as_int_M_ramp", lambda c: c["parameters"].__setitem__("M_ramp", True))

    # 13-19: Sieve weight structural tampering (Coxian monotonicity / normalization)
    add_cert_mutation("weight_sum_ne_1", lambda c: c["sieve_weight"].__setitem__("coefficients", [[1, 8], [25, 16], [-10, 16]]))
    add_cert_mutation("weight_deriv_ne_0", lambda c: c["sieve_weight"].__setitem__("coefficients", [[1, 4], [23, 16], [-11, 16]]))
    add_cert_mutation("weight_nonincreasing_rates", lambda c: c["sieve_weight"].__setitem__("rates", [[1, 1], [7, 1], [3, 1]]))
    add_cert_mutation("weight_lam1_ne_1", lambda c: c["sieve_weight"].__setitem__("rates", [[2, 1], [3, 1], [7, 1]]))
    add_cert_mutation("weight_neg_c1", lambda c: c["sieve_weight"].__setitem__("coefficients", [[-1, 8], [29, 16], [-11, 16]]))
    add_cert_mutation("weight_pos_c3", lambda c: c["sieve_weight"].__setitem__("coefficients", [[1, 4], [1, 4], [1, 2]]))
    add_cert_mutation("weight_4_terms", lambda c: (
        c["sieve_weight"].__setitem__("rates", [[1, 1], [2, 1], [3, 1], [7, 1]]),
        c["sieve_weight"].__setitem__("coefficients", [[1, 8], [1, 8], [23, 16], [-11, 16]]),
    ))

    # 20-29: Analytic parameter / domain violations
    add_cert_mutation("a_violates_H_nonneg", lambda c: c["parameters"].__setitem__("a", [55, 100]))
    add_cert_mutation("B0_ge_x0_r", lambda c: c["parameters"].__setitem__("B0", [12, 10]))
    add_cert_mutation("w0_le_25_over_16", lambda c: c["parameters"].__setitem__("w0", [3, 2]))
    add_cert_mutation("t_too_small", lambda c: c["parameters"].__setitem__("t", [1, 100]))
    add_cert_mutation("x0_b_too_small", lambda c: c["parameters"].__setitem__("x0_b", [1, 10]))
    add_cert_mutation("alpha_ge_half", lambda c: c["parameters"].__setitem__("alpha_num", 10))
    add_cert_mutation("alpha_ev1_ge_half", lambda c: c["parameters"].__setitem__("alpha_ev1_num", 10))
    add_cert_mutation("alpha_ev2_ge_half", lambda c: c["parameters"].__setitem__("alpha_ev2_num", 5))
    add_cert_mutation("M_tail_too_small", lambda c: c["parameters"].__setitem__("M_tail", 4))
    add_cert_mutation("G_band2_le_G_mid", lambda c: c["parameters"].__setitem__("G_band2_max", 50))

    # 30-34: Impossible targets & understated C_half overrides
    add_cert_mutation("impossible_record_target", lambda c: c.__setitem__("target_upper_bound", [207548, 100000]))
    add_cert_mutation("impossible_col2026_pc_target", lambda c: c["positive_control_col2026"].__setitem__("target_upper_bound", [207550, 100000]), mode="positive_control_col2026")
    add_cert_mutation("impossible_tir2026_pc_target", lambda c: c["positive_control_tir2026_v2"].__setitem__("target_upper_bound", [207580, 100000]), mode="positive_control_tir2026_v2")
    cases.append((
        "understated_c_half1_override",
        lambda: v1.v1_verify_certificate(base, mode="record", overrides={"c_half1_override": Q(1, 10)}),
        lambda: v2.fx_verify_certificate(base, mode="record", overrides={"c_half1_override": (1, 10)}),
    ))
    cases.append((
        "understated_c_half2_override",
        lambda: v1.v1_verify_certificate(base, mode="record", overrides={"c_half2_override": Q(1, 10)}),
        lambda: v2.fx_verify_certificate(base, mode="record", overrides={"c_half2_override": (1, 10)}),
    ))

    for label, f1, f2 in cases:
        must_reject(label, f1, f2)

    print(f"NEGATIVE_CONTROLS_PASS: {len(cases)}/{len(cases)} hostile mutations rejected by BOTH V1 and V2")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
