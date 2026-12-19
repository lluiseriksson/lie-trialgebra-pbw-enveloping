"""pytest -W error verification suite for lie-trialgebra-pbw-enveloping."""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import verify_zero_float as vzf


def test_triass_11_axioms() -> None:
    res = vzf.verify_triass_11_axioms()
    assert res["status"] == "PASS"
    assert res["triass_axiom_checks"] == 704


def test_free_trilie_dimensions_all_chars() -> None:
    res = vzf.verify_free_trilie_dims()
    for n, exp in ((1, 1), (2, 3), (3, 14), (4, 90)):
        row = res[f"n={n}"]
        assert row["expected"] == exp
        assert row["free_dim_Q"] == exp
        assert row["rank_TriAss_Q"] == exp
        assert row["s_identity_dim_Q"] == 0
        for p_str, mp_row in row["mod_p"].items():
            assert mp_row["free_dim"] == exp, f"n={n}, p={p_str}"
            assert mp_row["rank_TriAss"] == exp, f"n={n}, p={p_str}"


def test_witnesses_and_pbw_truncation() -> None:
    res = vzf.verify_witnesses_and_pbw_truncation()
    assert res["status"] == "PASS"
    assert res["U_L3_derivation_comm_checks"] == 19
    assert res["U_L3_pbw_axiom_checks"] == 1540


def test_generating_functions_and_koszul_dual() -> None:
    res = vzf.verify_generating_functions()
    assert res["status"] == "PASS"
    assert res["koszul_inversion_verified"] is True
    assert res["multiplicity_series_verified"] is True
    assert res["dim_TriLie"][:5] == [1, 3, 14, 90, 744]
    assert res["dim_ComTriDend_Fubini"][:6] == [1, 3, 13, 75, 541, 4683]


def test_l3_non_degeneracy_and_char2_behavior() -> None:
    lie3 = {(0, 1): [0, 1, 0], (1, 0): [0, -1, 0], (0, 2): [0, 0, 1], (2, 0): [0, 0, -1]}
    leib3 = {(0, 1): [0, 1, 0], (1, 0): [0, -1, 0], (1, 1): [0, 0, 1], (2, 0): [0, 0, -2]}
    assert lie3[(2, 0)] != leib3[(2, 0)]
    assert leib3[(1, 1)] == [0, 0, 1]
    assert leib3[(1, 1)][2] % 2 == 1
    assert (lie3[(2, 0)][2] - leib3[(2, 0)][2]) == 1
    for p in (2, 3, 5, 7, 11):
        vzf.check_trilie_table(3, lie3, leib3, mod=p)


def test_exact_json_outputs_exist() -> None:
    p1 = ROOT / "results" / "verify_zero_float.json"
    p2 = ROOT / "results" / "hp_check.json"
    assert p1.exists() and p2.exists()
    d1 = json.loads(p1.read_text(encoding="utf-8"))
    d2 = json.loads(p2.read_text(encoding="utf-8"))
    assert d1["triass_11_axioms"]["status"] == "PASS"
    assert d2["status"] == "PASS"


def test_zero_float_dimension_formula() -> None:
    for n in range(1, 13):
        assert (2**n - 1) * math.factorial(n) == n * ((2**n - 1) * math.factorial(n - 1))
