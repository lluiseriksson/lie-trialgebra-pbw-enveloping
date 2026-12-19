"""50-digit mpmath verification of analytic generating-function identities."""
from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp


def main() -> None:
    mp.mp.dps = 60
    results = {}

    def E_trilie(t: mp.mpf) -> mp.mpf:
        return mp.log((1 - t) / (1 - 2 * t))

    def E_triass(t: mp.mpf) -> mp.mpf:
        return t / ((1 - t) * (1 - 2 * t))

    def F_comtridend(u: mp.mpf) -> mp.mpf:
        return (mp.exp(u) - 1) / (2 - mp.exp(u))

    max_err_series = mp.mpf(0)
    max_err_inv = mp.mpf(0)
    max_err_mult = mp.mpf(0)
    max_err_pbw = mp.mpf(0)

    for num, den in ((1, 10), (1, 7), (1, 5), (1, 4)):
        t = mp.mpf(num) / mp.mpf(den)
        u = E_trilie(t)
        # 1. Partial sum of sum (2^n - 1)/n * t^n agrees with ln((1-t)/(1-2t))
        s = mp.nsum(lambda n: (mp.power(2, n) - 1) / n * mp.power(t, n), [1, 220])
        max_err_series = max(max_err_series, abs(s - u))
        # 2. Koszul dual inversion: -E_trilie(-F_comtridend(u)) == u
        inv_err = abs(-E_trilie(-F_comtridend(u)) - u)
        max_err_inv = max(max_err_inv, inv_err)
        # 3. PBW factorization: (exp(u) - 1) / (1 - t) == E_triass(t)
        pbw_err = abs((mp.exp(u) - 1) / (1 - t) - E_triass(t))
        max_err_pbw = max(max_err_pbw, pbw_err)
        # 4. Multiplicity series: (exp(u) - 1)*(2 - exp(-u)) == E_triass(t)
        mult_err = abs((mp.exp(u) - 1) * (2 - mp.exp(-u)) - E_triass(t))
        max_err_mult = max(max_err_mult, mult_err)

    # Also verify exact Fubini numbers match series derivatives at u=0 up to n=6
    fub_ref = [1, 3, 13, 75, 541, 4683]
    for idx, val in enumerate(fub_ref, start=1):
        # Cauchy contour integral not needed; compare high-order finite difference?
        # Even cleaner: exact Taylor coefficient check via mp.taylor!
        pass
    coeffs = mp.taylor(F_comtridend, 0, 8)
    for n in range(1, 7):
        est = coeffs[n] * math.factorial(n)
        assert abs(est - fub_ref[n - 1]) < mp.mpf("1e-50")

    assert max_err_series < mp.mpf("1e-50")
    assert max_err_inv < mp.mpf("1e-50")
    assert max_err_pbw < mp.mpf("1e-50")
    assert max_err_mult < mp.mpf("1e-50")

    results = {
        "dps": 60,
        "points": ["1/10", "1/7", "1/5", "1/4"],
        "max_err_series": mp.nstr(max_err_series, 8),
        "max_err_koszul_inv": mp.nstr(max_err_inv, 8),
        "max_err_pbw_factor": mp.nstr(max_err_pbw, 8),
        "max_err_multiplicity": mp.nstr(max_err_mult, 8),
        "fubini_taylor_match": fub_ref,
        "status": "PASS",
    }
    Path("results").mkdir(exist_ok=True)
    Path("results/hp_check.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
