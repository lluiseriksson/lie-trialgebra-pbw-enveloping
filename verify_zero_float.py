"""Exact zero-float verification suite for:
  Universal Enveloping Triassociative Algebras and the PBW Theorem
  for Lie Trialgebras (Bagherzadeh-Bremner-Madariaga, J. Algebra 486, 2017).

All arithmetic uses Python exact int and fractions.Fraction only (zero float).
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from itertools import permutations
from pathlib import Path


# ---------------------------------------------------------------------------
# 1. Free triassociative algebra normal form (w, S), S nonempty subset of [0..n-1]
# ---------------------------------------------------------------------------

def triass_dashv(A: dict, B: dict) -> dict:
    res: dict = {}
    for (u, s), ca in A.items():
        for (v, _t), cb in B.items():
            k = (u + v, s)
            nv = res.get(k, 0) + ca * cb
            if nv:
                res[k] = nv
            elif k in res:
                del res[k]
    return res


def triass_vdash(A: dict, B: dict) -> dict:
    res: dict = {}
    for (u, _s), ca in A.items():
        lu = len(u)
        for (v, t), cb in B.items():
            k = (u + v, t << lu)
            nv = res.get(k, 0) + ca * cb
            if nv:
                res[k] = nv
            elif k in res:
                del res[k]
    return res


def triass_perp(A: dict, B: dict) -> dict:
    res: dict = {}
    for (u, s), ca in A.items():
        lu = len(u)
        for (v, t), cb in B.items():
            k = (u + v, s | (t << lu))
            nv = res.get(k, 0) + ca * cb
            if nv:
                res[k] = nv
            elif k in res:
                del res[k]
    return res


def lin_add(A: dict, B: dict) -> dict:
    res = dict(A)
    for k, v in B.items():
        nv = res.get(k, 0) + v
        if nv:
            res[k] = nv
        elif k in res:
            del res[k]
    return res


def lin_sub(A: dict, B: dict) -> dict:
    res = dict(A)
    for k, v in B.items():
        nv = res.get(k, 0) - v
        if nv:
            res[k] = nv
        elif k in res:
            del res[k]
    return res


def ta_gen(i: int) -> dict:
    return {((i,), 1): 1}


def br_lie(A: dict, B: dict) -> dict:
    return lin_sub(triass_perp(A, B), triass_perp(B, A))


def br_leib(A: dict, B: dict) -> dict:
    return lin_sub(triass_dashv(A, B), triass_vdash(B, A))


def verify_triass_11_axioms() -> dict:
    """Verify all 11 Loday-Ronco axioms on degree-1 and degree-2 generators."""
    ops = {"dashv": triass_dashv, "perp": triass_perp, "vdash": triass_vdash}
    samples = [
        ta_gen(0),
        ta_gen(1),
        ta_gen(2),
        triass_dashv(ta_gen(0), ta_gen(1)),
        triass_vdash(ta_gen(0), ta_gen(1)),
        triass_perp(ta_gen(0), ta_gen(1)),
    ]
    checks = 0
    for a in samples[:4]:
        for b in samples[:4]:
            for c in samples[:4]:
                # 3 associativity axioms
                for op in ops.values():
                    assert op(op(a, b), c) == op(a, op(b, c))
                    checks += 1
                # 4 bar identities
                for op in (triass_perp, triass_vdash):
                    assert triass_dashv(a, triass_dashv(b, c)) == triass_dashv(a, op(b, c))
                    checks += 1
                for op in (triass_dashv, triass_perp):
                    assert triass_vdash(triass_vdash(a, b), c) == triass_vdash(op(a, b), c)
                    checks += 1
                # 3 inner associativity axioms
                for op1, op2 in (
                    (triass_vdash, triass_dashv),
                    (triass_vdash, triass_perp),
                    (triass_perp, triass_dashv),
                ):
                    assert op2(op1(a, b), c) == op1(a, op2(b, c))
                    checks += 1
                # 1 Loday-Ronco relation
                assert triass_perp(triass_dashv(a, b), c) == triass_perp(a, triass_vdash(b, c))
                checks += 1
    # Verify forgetful functor F: TriAss -> TriLie on samples
    for a in samples[:4]:
        assert not br_lie(a, a)
        for b in samples[:4]:
            assert not lin_add(br_lie(a, b), br_lie(b, a))
            for c in samples[:4]:
                jac = lin_add(
                    lin_add(br_lie(br_lie(a, b), c), br_lie(br_lie(b, c), a)),
                    br_lie(br_lie(c, a), b),
                )
                assert not jac
                leib = lin_sub(
                    br_leib(br_leib(a, b), c),
                    lin_add(br_leib(br_leib(a, c), b), br_leib(a, br_leib(b, c))),
                )
                assert not leib
                m1 = lin_sub(br_leib(a, br_lie(b, c)), br_leib(a, br_leib(b, c)))
                assert not m1
                m2 = lin_sub(
                    br_leib(br_lie(a, b), c),
                    lin_add(br_lie(br_leib(a, c), b), br_lie(a, br_leib(b, c))),
                )
                assert not m2
    return {"triass_axiom_checks": checks, "status": "PASS"}


# ---------------------------------------------------------------------------
# 2. Free TriLie(n) vs TriAss(n) multilinear dimensions (exact Q and F_p)
# ---------------------------------------------------------------------------

def tkey(x):
    if isinstance(x, int):
        return (0, x)
    return (1, x[0], tkey(x[1]), tkey(x[2]))


def canon(t):
    if isinstance(t, int):
        return (1, t)
    op, l, r = t
    sl, cl = canon(l)
    sr, cr = canon(r)
    s = sl * sr
    if op == "L":
        if cl == cr:
            return (0, 0)
        if tkey(cl) > tkey(cr):
            return (-s, ("L", cr, cl))
        return (s, ("L", cl, cr))
    return (s, ("R", cl, cr))


def tadd(d: dict, s: int, c) -> None:
    if s == 0:
        return
    nv = d.get(c, 0) + s
    if nv:
        d[c] = nv
    elif c in d:
        del d[c]


def tbr(op: str, x: dict, y: dict) -> dict:
    res: dict = {}
    for tx, cx in x.items():
        for ty, cy in y.items():
            s, c = canon((op, tx, ty))
            tadd(res, s * cx * cy, c)
    return res


def tadd_d(A: dict, B: dict) -> dict:
    res = dict(A)
    for k, v in B.items():
        tadd(res, v, k)
    return res


def tsub_d(A: dict, B: dict) -> dict:
    res = dict(A)
    for k, v in B.items():
        tadd(res, -v, k)
    return res


def gen_canon_terms(vl: tuple) -> list:
    if len(vl) == 1:
        return [vl[0]]
    out = []
    n = len(vl)
    for mask in range(1, (1 << n) - 1):
        A = tuple(vl[i] for i in range(n) if (mask >> i) & 1)
        B = tuple(vl[i] for i in range(n) if not ((mask >> i) & 1))
        tA = gen_canon_terms(A)
        tB = gen_canon_terms(B)
        for a in tA:
            for b in tB:
                out.append(("R", a, b))
                if tkey(a) < tkey(b):
                    out.append(("L", a, b))
    return out


def rel3_for(x: dict, y: dict, z: dict) -> list:
    return [
        tadd_d(tadd_d(tbr("L", tbr("L", x, y), z), tbr("L", tbr("L", y, z), x)), tbr("L", tbr("L", z, x), y)),
        tsub_d(tbr("R", tbr("R", x, y), z), tadd_d(tbr("R", tbr("R", x, z), y), tbr("R", x, tbr("R", y, z)))),
        tsub_d(tbr("R", x, tbr("L", y, z)), tbr("R", x, tbr("R", y, z))),
        tsub_d(tbr("R", tbr("L", x, y), z), tadd_d(tbr("L", tbr("R", x, z), y), tbr("L", x, tbr("R", y, z)))),
    ]


def term_to_triass(t) -> dict:
    if isinstance(t, int):
        return ta_gen(t)
    op, l, r = t
    return br_lie(term_to_triass(l), term_to_triass(r)) if op == "L" else br_leib(term_to_triass(l), term_to_triass(r))


def rank_exact_q(rows: list[dict]) -> int:
    """Exact Gaussian elimination over Q using Fraction (sparse dict rows)."""
    piv: dict[int, dict[int, Fraction]] = {}
    for row in rows:
        r = {c: Fraction(v) for c, v in row.items() if v != 0}
        while r:
            c = min(r)
            if c not in piv:
                inv = Fraction(1, 1) / r[c]
                piv[c] = {k: v * inv for k, v in r.items()}
                break
            pr = piv[c]
            fac = r[c]
            for k, pv in pr.items():
                nv = r.get(k, Fraction(0)) - fac * pv
                if nv == 0:
                    r.pop(k, None)
                else:
                    r[k] = nv
    return len(piv)


def rank_modp(rows: list[dict], p: int) -> int:
    piv: dict[int, dict[int, int]] = {}
    for row in rows:
        r = {c: v % p for c, v in row.items() if v % p != 0}
        while r:
            c = min(r)
            if c not in piv:
                inv = pow(r[c], p - 2, p)
                piv[c] = {k: (v * inv) % p for k, v in r.items()}
                break
            pr = piv[c]
            fac = r[c]
            for k, pv in pr.items():
                nv = (r.get(k, 0) - fac * pv) % p
                if nv == 0:
                    r.pop(k, None)
                else:
                    r[k] = nv
    return len(piv)


def verify_free_trilie_dims() -> dict:
    primes = [2, 3, 5, 7, 11, 1000003]
    out = {}
    # n = 1, 2
    for n in (1, 2):
        basis = gen_canon_terms(tuple(range(n)))
        expected = (2**n - 1) * math.factorial(n - 1)
        ta_idx: dict = {}
        ta_rows = []
        for t in basis:
            val = term_to_triass(t)
            row = {}
            for k, v in val.items():
                if k not in ta_idx:
                    ta_idx[k] = len(ta_idx)
                row[ta_idx[k]] = v
            ta_rows.append(row)
        rk_q = rank_exact_q(ta_rows)
        assert len(basis) == expected and rk_q == expected
        out[f"n={n}"] = {
            "expected": expected,
            "canon_basis": len(basis),
            "free_dim_Q": len(basis),
            "rank_TriAss_Q": rk_q,
            "s_identity_dim_Q": 0,
            "mod_p": {str(p): {"free_dim": len(basis), "rank_TriAss": rank_modp(ta_rows, p)} for p in primes},
        }
    # n = 3 (exact Q + all primes)
    b3 = gen_canon_terms((0, 1, 2))
    bi3 = {t: i for i, t in enumerate(b3)}
    rels3 = []
    for p in permutations((0, 1, 2)):
        for r in rel3_for(*[{v: 1} for v in p]):
            if r:
                rels3.append({bi3[k]: v for k, v in r.items()})
    ta_idx3: dict = {}
    ta_rows3 = []
    for t in b3:
        val = term_to_triass(t)
        row = {}
        for k, v in val.items():
            if k not in ta_idx3:
                ta_idx3[k] = len(ta_idx3)
            row[ta_idx3[k]] = v
        ta_rows3.append(row)
    fd3_q = len(b3) - rank_exact_q(rels3)
    rk3_q = rank_exact_q(ta_rows3)
    exp3 = (2**3 - 1) * math.factorial(2)
    assert fd3_q == exp3 and rk3_q == exp3
    mp3 = {}
    for pr in primes:
        fd = len(b3) - rank_modp(rels3, pr)
        rk = rank_modp(ta_rows3, pr)
        assert fd == exp3 and rk == exp3
        mp3[str(pr)] = {"free_dim": fd, "rank_TriAss": rk}
    out["n=3"] = {
        "expected": exp3,
        "canon_basis": len(b3),
        "relations": len(rels3),
        "free_dim_Q": fd3_q,
        "rank_TriAss_Q": rk3_q,
        "s_identity_dim_Q": fd3_q - rk3_q,
        "mod_p": mp3,
    }
    # n = 4 (exact Q + all primes!)
    b4 = gen_canon_terms((0, 1, 2, 3))
    bi4 = {t: i for i, t in enumerate(b4)}
    rels4 = []
    for i in range(4):
        for j in range(4):
            if i == j:
                continue
            rem = [k for k in range(4) if k not in (i, j)]
            for op in "LR":
                if op == "L" and i > j:
                    continue
                sub_t = tbr(op, {i: 1}, {j: 1})
                for p in permutations([sub_t, {rem[0]: 1}, {rem[1]: 1}]):
                    for r in rel3_for(*p):
                        if r:
                            rels4.append({bi4[k]: v for k, v in r.items()})
    for i in range(4):
        rem = [k for k in range(4) if k != i]
        for p in permutations(rem):
            for r3 in rel3_for(*[{v: 1} for v in p]):
                for op in "LR":
                    for r in (tbr(op, r3, {i: 1}), tbr(op, {i: 1}, r3)):
                        if r:
                            rels4.append({bi4[k]: v for k, v in r.items()})
    ta_idx4: dict = {}
    ta_rows4 = []
    for t in b4:
        val = term_to_triass(t)
        row = {}
        for k, v in val.items():
            if k not in ta_idx4:
                ta_idx4[k] = len(ta_idx4)
            row[ta_idx4[k]] = v
        ta_rows4.append(row)
    fd4_q = len(b4) - rank_exact_q(rels4)
    rk4_q = rank_exact_q(ta_rows4)
    exp4 = (2**4 - 1) * math.factorial(3)
    assert fd4_q == exp4 and rk4_q == exp4
    mp4 = {}
    for pr in primes:
        fd = len(b4) - rank_modp(rels4, pr)
        rk = rank_modp(ta_rows4, pr)
        assert fd == exp4 and rk == exp4
        mp4[str(pr)] = {"free_dim": fd, "rank_TriAss": rk}
    out["n=4"] = {
        "expected": exp4,
        "canon_basis": len(b4),
        "relations": len(rels4),
        "free_dim_Q": fd4_q,
        "rank_TriAss_Q": rk4_q,
        "s_identity_dim_Q": fd4_q - rk4_q,
        "mod_p": mp4,
    }
    return out


# ---------------------------------------------------------------------------
# 3. Non-trivial finite-dimensional Lie trialgebra witnesses L_3 and L_4
# ---------------------------------------------------------------------------

def check_trilie_table(n: int, lie_tab: dict, leib_tab: dict, mod: int | None = None) -> None:
    def red(v):
        return [x % mod for x in v] if mod else list(v)

    def L(i, j):
        return red(lie_tab.get((i, j), [0] * n))

    def R(i, j):
        return red(leib_tab.get((i, j), [0] * n))

    def app(tab, v, w):
        res = [0] * n
        for i, ci in enumerate(v):
            if ci:
                for j, cj in enumerate(w):
                    if cj:
                        t = tab.get((i, j), [0] * n)
                        for k in range(n):
                            res[k] += ci * cj * t[k]
        return red(res)

    E = [[1 if k == i else 0 for k in range(n)] for i in range(n)]
    for i in range(n):
        assert not any(L(i, i))
        for j in range(n):
            assert not any(red([L(i, j)[k] + L(j, i)[k] for k in range(n)]))
    for i in range(n):
        for j in range(n):
            for k in range(n):
                a, b, c = E[i], E[j], E[k]
                jac = red([app(lie_tab, L(i, j), c)[m] + app(lie_tab, L(j, k), a)[m] + app(lie_tab, L(k, i), b)[m] for m in range(n)])
                assert not any(jac)
                leib = red([app(leib_tab, R(i, j), c)[m] - app(leib_tab, R(i, k), b)[m] - app(leib_tab, a, R(j, k))[m] for m in range(n)])
                assert not any(leib)
                m1 = red([app(leib_tab, a, L(j, k))[m] - app(leib_tab, a, R(j, k))[m] for m in range(n)])
                assert not any(m1)
                m2 = red([app(leib_tab, L(i, j), c)[m] - app(lie_tab, R(i, k), b)[m] - app(lie_tab, a, R(j, k))[m] for m in range(n)])
                assert not any(m2)


def verify_witnesses_and_pbw_truncation() -> dict:
    # L_3 over Z (and hence F_2, F_3, F_5, Q):
    #   [e0, e1] = e1, [e0, e2] = e2
    #   {e0, e1} = e1, {e1, e0} = -e1, {e1, e1} = e2, {e2, e0} = -2 e2
    lie3 = {(0, 1): [0, 1, 0], (1, 0): [0, -1, 0], (0, 2): [0, 0, 1], (2, 0): [0, 0, -1]}
    leib3 = {(0, 1): [0, 1, 0], (1, 0): [0, -1, 0], (1, 1): [0, 0, 1], (2, 0): [0, 0, -2]}
    for mod in (None, 2, 3, 5, 7):
        check_trilie_table(3, lie3, leib3, mod=mod)

    # L_4 over Z (with dim J = 2, non-zero {e3, e0} = -e3 surviving mod 2!):
    #   [e0, e1] = e1, [e0, e2] = e2, [e0, e3] = e3
    #   {e0, e1} = e1, {e1, e0} = -e1, {e1, e1} = e2, {e2, e0} = -2 e2, {e0, e0} = e3, {e3, e0} = -e3
    lie4 = {
        (0, 1): [0, 1, 0, 0], (1, 0): [0, -1, 0, 0],
        (0, 2): [0, 0, 1, 0], (2, 0): [0, 0, -1, 0],
        (0, 3): [0, 0, 0, 1], (3, 0): [0, 0, 0, -1],
    }
    leib4 = {
        (0, 1): [0, 1, 0, 0], (1, 0): [0, -1, 0, 0],
        (1, 1): [0, 0, 1, 0], (2, 0): [0, 0, -2, 0],
        (0, 0): [0, 0, 0, 1], (3, 0): [0, 0, 0, -1],
    }
    for mod in (None, 2, 3, 5, 7):
        check_trilie_table(4, lie4, leib4, mod=mod)

    # Build exact PBW multiplication in U(g)^+ tensor U(g/J) for L_3!
    # Basis of g = <e0, e1, e2> with [e0, e1]=e1, [e0, e2]=e2, [e1, e2]=0.
    # Ordered PBW monomials of U(g): e0^i e1^j e2^k represented as (i, j, k) with i+j+k >= 1.
    # Commutation rules in U(g): e1 e0 = e0 e1 - e1, e2 e0 = e0 e2 - e2, e2 e1 = e1 e2.
    # Quotient gbar = g / <e2> = <b0, b1> with [b0, b1] = b1.
    # Ordered PBW monomials of U(gbar): b0^p b1^q represented as (p, q) with p, q >= 0.
    def poly_add(A: dict, B: dict) -> dict:
        r = dict(A)
        for k, v in B.items():
            nv = r.get(k, 0) + v
            if nv:
                r[k] = nv
            elif k in r:
                del r[k]
        return r

    def poly_sub(A: dict, B: dict) -> dict:
        r = dict(A)
        for k, v in B.items():
            nv = r.get(k, 0) - v
            if nv:
                r[k] = nv
            elif k in r:
                del r[k]
        return r

    # Right multiplication by generator g_idx in U(g):
    #   (i,j,k) * e0 = (i+1,j,k) - (j+k) * (i,j,k)
    #   (i,j,k) * e1 = (i,j+1,k)
    #   (i,j,k) * e2 = (i,j,k+1)
    def ug_mul_gen(m: tuple[int, int, int], g_idx: int) -> dict:
        i, j, k = m
        if g_idx == 0:
            res = {(i + 1, j, k): 1}
            if j + k:
                res[(i, j, k)] = -(j + k)
            return res
        if g_idx == 1:
            return {(i, j + 1, k): 1}
        return {(i, j, k + 1): 1}

    def ug_mul(A: dict, B: dict) -> dict:
        res: dict = {}
        for m1, c1 in A.items():
            for m2, c2 in B.items():
                cur = {m1: c1 * c2}
                for g_idx, exp in enumerate(m2):
                    for _ in range(exp):
                        nxt: dict = {}
                        for cm, cc in cur.items():
                            for nm, nc in ug_mul_gen(cm, g_idx).items():
                                nxt[nm] = nxt.get(nm, 0) + cc * nc
                        cur = {kk: vv for kk, vv in nxt.items() if vv}
                res = poly_add(res, cur)
        return res

    # Left/right multiplication in U(gbar) on (p, q):
    #   b1 * b0 = b0 * b1 - b1
    def ugb_mul_gen(m: tuple[int, int], g_idx: int) -> dict:
        p, q = m
        if g_idx == 0:
            res = {(p + 1, q): 1}
            if q:
                res[(p, q)] = -q
            return res
        return {(p, q + 1): 1}

    def ugb_mul(A: dict, B: dict) -> dict:
        res: dict = {}
        for m1, c1 in A.items():
            for m2, c2 in B.items():
                cur = {m1: c1 * c2}
                for g_idx, exp in enumerate(m2):
                    for _ in range(exp):
                        nxt: dict = {}
                        for cm, cc in cur.items():
                            for nm, nc in ugb_mul_gen(cm, g_idx).items():
                                nxt[nm] = nxt.get(nm, 0) + cc * nc
                        cur = {kk: vv for kk, vv in nxt.items() if vv}
                res = poly_add(res, cur)
        return res

    # Projection pi: U(g)^+ -> U(gbar): sends (i, j, k) -> (i, j) if k == 0 else 0
    def pi_ug(u: dict) -> dict:
        res: dict = {}
        for (i, j, k), c in u.items():
            if k == 0:
                res[(i, j)] = res.get((i, j), 0) + c
        return {kk: vv for kk, vv in res.items() if vv}

    # Derivation D_{b0}, D_{b1} on U(g)^+:
    #   D_{b0}: e0 -> 0, e1 -> -e1, e2 -> -2 e2  => on (i,j,k): -(j + 2k) * (i,j,k)
    #   D_{b1}: e0 -> e1, e1 -> e2, e2 -> 0
    # Derivation rule on e0^i e1^j e2^k (since e1, e2 commute!):
    #   D_{b1}(e0^i) = sum_{r=0}^{i-1} e0^r e1 e0^{i-1-r}
    #   D_{b1}(e1^j) = j e1^{j-1} e2
    #   D_{b1}(e2^k) = 0
    def D_b0(u: dict) -> dict:
        res = {}
        for (i, j, k), c in u.items():
            v = c * (-(j + 2 * k))
            if v:
                res[(i, j, k)] = v
        return res

    def D_b1_mon(m: tuple[int, int, int]) -> dict:
        i, j, k = m
        res: dict = {}
        # D(e0^i) * e1^j * e2^k
        for r in range(i):
            term = {(r, 1, 0): 1}
            if i - 1 - r > 0:
                term = ug_mul(term, {(i - 1 - r, 0, 0): 1})
            term = ug_mul(term, {(0, j, k): 1})
            res = poly_add(res, term)
        # e0^i * D(e1^j) * e2^k = j * (i, j-1, k+1)
        if j > 0:
            res = poly_add(res, {(i, j - 1, k + 1): j})
        return res

    def D_b1(u: dict) -> dict:
        res: dict = {}
        for m, c in u.items():
            for nm, nc in D_b1_mon(m).items():
                nv = res.get(nm, 0) + c * nc
                if nv:
                    res[nm] = nv
                elif nm in res:
                    del res[nm]
        return res

    # Verify [D_b1, D_b0] = D_{[b0, b1]} = D_b1 on all monomials of degree <= 3!
    mons_ug = [(i, j, k) for i in range(4) for j in range(4) for k in range(4) if 1 <= i + j + k <= 3]
    for m in mons_ug:
        u = {m: 1}
        lhs = poly_sub(D_b1(D_b0(u)), D_b0(D_b1(u)))
        rhs = D_b1(u)
        assert lhs == rhs, f"Derivation comm fail at {m}: {lhs} vs {rhs}"

    # Verify pi(D_c(u)) = pi(u)*c - c*pi(u) on all monomials of degree <= 3!
    for m in mons_ug:
        u = {m: 1}
        for c_idx, df in ((0, D_b0), (1, D_b1)):
            cg = {(1, 0): 1} if c_idx == 0 else {(0, 1): 1}
            assert pi_ug(df(u)) == poly_sub(ugb_mul(pi_ug(u), cg), ugb_mul(cg, pi_ug(u)))

    # Tensor elements: dict[(m_ug, m_ugb)] -> int
    def t_tilde_pi(A: dict) -> dict:
        res: dict = {}
        for (mu, mx), c in A.items():
            for np, nc in ugb_mul(pi_ug({mu: c}), {mx: 1}).items():
                nv = res.get(np, 0) + nc
                if nv:
                    res[np] = nv
                elif np in res:
                    del res[np]
        return res

    def odot_gen(c_idx: int, B: dict) -> dict:
        cg = {(1, 0): 1} if c_idx == 0 else {(0, 1): 1}
        df = D_b0 if c_idx == 0 else D_b1
        res: dict = {}
        for (mv, my), c in B.items():
            # v tensor (c y)
            for ny, cy in ugb_mul(cg, {my: 1}).items():
                k = (mv, ny)
                nv = res.get(k, 0) + c * cy
                if nv:
                    res[k] = nv
                elif k in res:
                    del res[k]
            # - D_c(v) tensor y
            for nv_m, cv in df({mv: c}).items():
                k = (nv_m, my)
                nv = res.get(k, 0) - cv
                if nv:
                    res[k] = nv
                elif k in res:
                    del res[k]
        return res

    def odot(x: dict, B: dict) -> dict:
        res: dict = {}
        for (p, q), cx in x.items():
            cur = {k: v * cx for k, v in B.items()}
            # b0^p b1^q acts as b0^p (b1^q odot B)
            for _ in range(q):
                cur = odot_gen(1, cur)
            for _ in range(p):
                cur = odot_gen(0, cur)
            res = poly_add(res, cur)
        return res

    def L_left(u: dict, B: dict) -> dict:
        res: dict = {}
        for (mv, my), c in B.items():
            for nw, cw in ug_mul(u, {mv: c}).items():
                k = (nw, my)
                nv = res.get(k, 0) + cw
                if nv:
                    res[k] = nv
                elif k in res:
                    del res[k]
        return res

    def U_dashv(A: dict, B: dict) -> dict:
        tpB = t_tilde_pi(B)
        res: dict = {}
        for (mu, mx), c in A.items():
            for ny, cy in ugb_mul({mx: 1}, tpB).items():
                k = (mu, ny)
                nv = res.get(k, 0) + c * cy
                if nv:
                    res[k] = nv
                elif k in res:
                    del res[k]
        return res

    def U_vdash(A: dict, B: dict) -> dict:
        return odot(t_tilde_pi(A), B)

    def U_perp(A: dict, B: dict) -> dict:
        res: dict = {}
        for (mu, mx), c in A.items():
            sub_res = L_left({mu: c}, odot({mx: 1}, B))
            res = poly_add(res, sub_res)
        return res

    # Verify iota: L_3 -> U(L_3) is an injective TriLie homomorphism!
    basis_L3 = [
        {((1, 0, 0), (0, 0)): 1},
        {((0, 1, 0), (0, 0)): 1},
        {((0, 0, 1), (0, 0)): 1},
    ]
    def lin_L3(vec):
        res: dict = {}
        for i, c in enumerate(vec):
            if c:
                for k, v in basis_L3[i].items():
                    res[k] = res.get(k, 0) + c * v
        return {k: v for k, v in res.items() if v}

    for i in range(3):
        for j in range(3):
            lhs_lie = lin_sub(U_perp(basis_L3[i], basis_L3[j]), U_perp(basis_L3[j], basis_L3[i]))
            assert lhs_lie == lin_L3(lie3.get((i, j), [0, 0, 0]))
            lhs_leib = lin_sub(U_dashv(basis_L3[i], basis_L3[j]), U_vdash(basis_L3[j], basis_L3[i]))
            assert lhs_leib == lin_L3(leib3.get((i, j), [0, 0, 0]))

    # Verify ALL 11 Loday-Ronco axioms on non-trivial mixed elements of U(L_3)!
    test_elems = [
        {((1, 0, 0), (0, 0)): 1},          # e0 tensor 1
        {((0, 1, 0), (0, 0)): 1},          # e1 tensor 1
        {((0, 0, 1), (0, 0)): 1},          # e2 tensor 1
        {((0, 1, 0), (1, 0)): 1},          # e1 tensor b0
        {((1, 0, 0), (0, 1)): 1},          # e0 tensor b1
        {((0, 0, 1), (1, 0)): 1},          # e2 tensor b0
        {((1, 1, 0), (0, 1)): 1},          # e0 e1 tensor b1
    ]
    pbw_checks = 0
    for a in test_elems:
        for b in test_elems[:5]:
            for c in test_elems[:4]:
                for op in (U_dashv, U_perp, U_vdash):
                    assert op(op(a, b), c) == op(a, op(b, c))
                    pbw_checks += 1
                for op in (U_perp, U_vdash):
                    assert U_dashv(a, U_dashv(b, c)) == U_dashv(a, op(b, c))
                    pbw_checks += 1
                for op in (U_dashv, U_perp):
                    assert U_vdash(U_vdash(a, b), c) == U_vdash(op(a, b), c)
                    pbw_checks += 1
                for op1, op2 in ((U_vdash, U_dashv), (U_vdash, U_perp), (U_perp, U_dashv)):
                    assert op2(op1(a, b), c) == op1(a, op2(b, c))
                    pbw_checks += 1
                assert U_perp(U_dashv(a, b), c) == U_perp(a, U_vdash(b, c))
                pbw_checks += 1

    # Verify PBW generation: (e0 * e1) tensor (b0 * b1) = ((e0 perp e1) dashv e0) dashv e1
    gen_test = U_dashv(U_dashv(U_perp(basis_L3[0], basis_L3[1]), basis_L3[0]), basis_L3[1])
    assert gen_test == {((1, 1, 0), (1, 1)): 1}

    return {
        "L3_valid_mods": ["Z", 2, 3, 5, 7],
        "L4_valid_mods": ["Z", 2, 3, 5, 7],
        "U_L3_derivation_comm_checks": len(mons_ug),
        "U_L3_pbw_axiom_checks": pbw_checks,
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# 4. Exact exponential formula & Koszul dual Fubini-number sanity check
# ---------------------------------------------------------------------------

def verify_generating_functions() -> dict:
    N = 12
    # d_k = (2^k - 1) * (k - 1)!  =>  D(t) = sum_{k>=1} (2^k - 1)/k * t^k
    D = [Fraction(0)] * (N + 1)
    for k in range(1, N + 1):
        D[k] = Fraction(2**k - 1, k)

    # exp(D(t)) - 1 via exact ODE: E'(t) = E(t) D'(t), E(0) = 1
    E = [Fraction(0)] * (N + 1)
    E[0] = Fraction(1)
    for n in range(1, N + 1):
        s = Fraction(0)
        for k in range(1, n + 1):
            s += k * D[k] * E[n - k]
        E[n] = s / n
    E_plus = [Fraction(0)] + E[1:]

    # Multiply E_plus(t) by 1/(1-t) = sum_{j>=0} t^j
    TA = [Fraction(0)] * (N + 1)
    for n in range(1, N + 1):
        s = sum(E_plus[m] for m in range(1, n + 1))
        assert s == Fraction(2**n - 1), f"EGF mismatch at n={n}: {s}"
        TA[n] = s

    # Fubini numbers (ordered Bell numbers): F(u) = (e^u - 1) / (2 - e^u) = 1/(2 - e^u) - 1
    # Coefficients a_n / n! where a_n = sum_{k=1}^n k! S(n, k)
    stirling = [[0] * (N + 1) for _ in range(N + 1)]
    stirling[0][0] = 1
    for n in range(1, N + 1):
        for k in range(1, n + 1):
            stirling[n][k] = k * stirling[n - 1][k] + stirling[n - 1][k - 1]
    fubini = [sum(math.factorial(k) * stirling[n][k] for k in range(1, n + 1)) for n in range(N + 1)]
    F = [Fraction(fubini[n], math.factorial(n)) for n in range(N + 1)]

    # Verify -D(-F(u)) == u up to degree N!
    neg_F = [-F[n] for n in range(N + 1)]
    # Powers of neg_F
    comp = [Fraction(0)] * (N + 1)
    pw = [Fraction(0)] * (N + 1)
    pw[0] = Fraction(1)
    for k in range(1, N + 1):
        npw = [Fraction(0)] * (N + 1)
        for i in range(N + 1):
            if pw[i] == 0:
                continue
            for j in range(1, N + 1 - i):
                npw[i + j] += pw[i] * neg_F[j]
        pw = npw
        for n in range(N + 1):
            comp[n] -= D[k] * pw[n]
    expected_u = [Fraction(1) if n == 1 else Fraction(0) for n in range(N + 1)]
    assert comp == expected_u, f"Koszul inversion mismatch: {comp}"

    # Verify multiplicity series: (e^u - 1)(2 - e^{-u}) = sum_{k>=1} (2 + (-1)^k) u^k / k!
    M = [Fraction(0)] + [Fraction(2 + (-1)**k, math.factorial(k)) for k in range(1, N + 1)]
    comp2 = [Fraction(0)] * (N + 1)
    pw = [Fraction(0)] * (N + 1)
    pw[0] = Fraction(1)
    for k in range(1, N + 1):
        npw = [Fraction(0)] * (N + 1)
        for i in range(N + 1):
            if pw[i] == 0:
                continue
            for j in range(1, N + 1 - i):
                npw[i + j] += pw[i] * D[j]
        pw = npw
        for n in range(N + 1):
            comp2[n] += M[k] * pw[n]
    assert comp2 == TA, f"Multiplicity series mismatch: {comp2} vs {TA}"

    return {
        "max_n": N,
        "dim_TriLie": [(2**n - 1) * math.factorial(n - 1) for n in range(1, 9)],
        "dim_TriAss": [(2**n - 1) * math.factorial(n) for n in range(1, 9)],
        "dim_ComTriDend_Fubini": fubini[1:9],
        "koszul_inversion_verified": True,
        "multiplicity_series_verified": True,
        "status": "PASS",
    }


def main() -> None:
    out_dir = Path("results")
    out_dir.mkdir(exist_ok=True)
    res = {
        "triass_11_axioms": verify_triass_11_axioms(),
        "free_trilie_dims": verify_free_trilie_dims(),
        "witnesses_and_pbw": verify_witnesses_and_pbw_truncation(),
        "generating_functions": verify_generating_functions(),
    }
    out_path = out_dir / "verify_zero_float.json"
    out_path.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
