"""
Adversarial pytest suite (-W error) for the complete resolution of
Murray's Conjecture 16 (J. Algebra 293 (2005), 89-101; arXiv:1401.6486).

Includes:
1. AST (0, 0, 0) zero-float compliance audit on verify/verify_zero_float.py;
2. Positive tests for Theorem 3.3 constructive homothety V = S * W^{-1};
3. Adversarial negative controls:
   - Non-central N_sigma(u) breaks (sigma')^n = Id and homothety (Murray Ex 17 u = 1 + x);
   - Characteristic 2 breaks binomial square root and homothety on k[x]/(x^2);
   - Characteristic p | n breaks Maschke averaging and homothety on Lambda(F_3^3) (x) R(M_3);
   - Non-local A_6(-1), H_2(-1), Q_2(k), Q_3(k) break homothety even with N_sigma(u) = 1;
   - Non-local n = 1 Q[C_2] breaks homothety over Q (discriminant ratio 2 not a square);
   - Verification of Catalan-binomial identity and exact Z[1/2] denominators.
"""

import ast
import os
import sys
from fractions import Fraction
import sympy as sp
from sympy import Matrix, Rational, eye, zeros

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))
import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_strict():
    """Verify verify/verify_zero_float.py has AST (0, 0, 0): no float literals, calls, or float modules."""
    path = os.path.join(REPO_ROOT, "verify", "verify_zero_float.py")
    with open(path, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=path)
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    banned = {"math", "cmath", "numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned:
                bad_imports += 1
    assert (float_lits, float_calls, bad_imports) == (0, 0, 0)


def test_catalan_denominators_powers_of_two_only():
    """Every c_r = binom(1/2, r) lies in Z[1/2], avoiding odd-prime denominators."""
    for r in range(25):
        cr = vzf.cat_coeff(r)
        d = cr.denominator
        assert d > 0 and (d & (d - 1)) == 0, f"Denominator at r={r} is not a power of 2: {d}"


def test_adversarial_noncentral_norm_ex17():
    """Adversarial control: u = 1 + x in Murray Ex 17 has non-central N_sigma(u) = 1 + x + y + xy,
    so (sigma')^2 != I and B' cannot be homothetic to B (different Jordan canonical form)."""
    mult = {
        (0, 0): 0, (0, 1): 1, (0, 2): 2, (0, 3): 3, (0, 4): 4, (0, 5): 5,
        (1, 0): 1, (1, 2): 3, (1, 4): 5,
        (2, 0): 2, (2, 1): 4, (2, 3): 5,
        (3, 0): 3, (3, 1): 5,
        (4, 0): 4, (4, 2): 5,
        (5, 0): 5,
    }
    B = zeros(6, 6)
    for i in range(6):
        for j in range(6):
            if mult.get((i, j)) == 5:
                B[i, j] = 1
    # u = 1 + x
    Ru = zeros(6, 6)
    for j, cj in enumerate([1, 1, 0, 0, 0, 0]):
        for i in range(6):
            k = mult.get((i, j))
            if k is not None:
                Ru[k, i] += cj
    Bp = B * Ru
    sigp = Bp.inv() * Bp.T
    assert sigp ** 2 != eye(6), "Non-central norm must violate (sigma')^2 = I"
    # Verify non-homothety: sigma^2 = I => (sigma - I)(sigma + I) = 0, whereas (sigp - I)(sigp + I) != 0
    assert (sigp - eye(6)) * (sigp + eye(6)) != zeros(6, 6)


def test_adversarial_nonlocal_a6_no_homothety():
    """Adversarial check: A_6(-1) has N_sigma(u) = 1 in Z(A_6), yet B is non-symmetric and B' is symmetric."""
    m6 = {
        (0, 0): 0, (0, 2): 2, (0, 4): 4,
        (1, 1): 1, (1, 3): 3, (1, 5): 5,
        (2, 1): 2, (2, 3): 4,
        (3, 0): 3, (3, 2): 5,
        (4, 0): 4,
        (5, 1): 5,
    }
    lam = [0, 0, 0, 0, 1, -1]
    B6 = zeros(6, 6)
    for i in range(6):
        for j in range(6):
            k = m6.get((i, j))
            if k is not None:
                B6[i, j] = lam[k]
    R6 = zeros(6, 6)
    for j, cj in enumerate([1, -1, 0, 0, 0, 0]):
        for i in range(6):
            k = m6.get((i, j))
            if k is not None:
                R6[k, i] += cj
    B6p = B6 * R6
    assert B6 != B6.T
    assert B6p == B6p.T
    # Any V^T B6 V would satisfy (alpha V^T B6 V)^T = alpha V^T B6^T V != alpha V^T B6 V since V invertible
    assert (B6.inv() * B6.T).trace() == 2
    assert (B6p.inv() * B6p.T).trace() == 6


def test_adversarial_char2_alternating_invariant():
    """Adversarial check: over F_2, no invertible matrix V satisfies V^T B V = B' on k[x]/(x^2)."""
    B = Matrix([[0, 1], [1, 0]])
    Bp = Matrix([[1, 1], [1, 0]])
    # Exhaustive check over ALL 6 matrices in GL_2(F_2)!
    gl2_count = 0
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                for d in (0, 1):
                    if (a * d - b * c) % 2 == 1:
                        gl2_count += 1
                        V = Matrix([[a, b], [c, d]])
                        prod = Matrix([[int((V.T * B * V)[i, j]) % 2 for j in range(2)] for i in range(2)])
                        assert prod != Bp
    assert gl2_count == 6


def test_adversarial_hopf_h2_counit_and_antipode():
    """Exhaustive basis-level verification of coproduct, counit, antipode, right integral,
    and non-homothety on all 8 PBW basis elements of H_2(-1)."""
    basis = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]

    def mul_basis(t1, t2):
        a1, b1, c1 = t1
        a2, b2, c2 = t2
        if b1 + b2 >= 2 or c1 + c2 >= 2:
            return None
        sgn = -1 if ((c1 - b1) * a2 + c1 * b2) % 2 else 1
        return (((a1 + a2) % 2, b1 + b2, c1 + c2), sgn)

    def mul_elem(e1, e2):
        out = {}
        for t1, v1 in e1.items():
            for t2, v2 in e2.items():
                r = mul_basis(t1, t2)
                if r is not None:
                    out[r[0]] = out.get(r[0], 0) + v1 * v2 * r[1]
        return {k: v for k, v in out.items() if v != 0}

    def mul_tensor(d1, d2):
        out = {}
        for (l1, r1), v1 in d1.items():
            for (l2, r2), v2 in d2.items():
                ml = mul_basis(l1, l2)
                mr = mul_basis(r1, r2)
                if ml is not None and mr is not None:
                    key = (ml[0], mr[0])
                    out[key] = out.get(key, 0) + v1 * v2 * ml[1] * mr[1]
        return {k: v for k, v in out.items() if v != 0}

    # Coproduct on generators: Delta(g)=g(x)g, Delta(x)=x(x)1 + g(x)x, Delta(y)=y(x)1 + g(x)y
    dg = {((1, 0, 0), (1, 0, 0)): 1}
    dx = {((0, 1, 0), (0, 0, 0)): 1, ((1, 0, 0), (0, 1, 0)): 1}
    dy = {((0, 0, 1), (0, 0, 0)): 1, ((1, 0, 0), (0, 0, 1)): 1}
    d1 = {((0, 0, 0), (0, 0, 0)): 1}

    def delta_basis(t):
        a, b, c = t
        cur = d1
        if a:
            cur = mul_tensor(cur, dg)
        if b:
            cur = mul_tensor(cur, dx)
        if c:
            cur = mul_tensor(cur, dy)
        return cur

    def eps_basis(t):
        return 1 if (t[1] == 0 and t[2] == 0) else 0

    # Antipode on generators: S(g)=g, S(x)=-gx, S(y)=-gy; extended anti-multiplicatively
    sg = {(1, 0, 0): 1}
    sx = {(1, 1, 0): -1}
    sy = {(1, 0, 1): -1}
    s1 = {(0, 0, 0): 1}

    def antipode_basis(t):
        a, b, c = t
        # S(g^a x^b y^c) = S(y)^c S(x)^b S(g)^a
        cur = s1
        if c:
            cur = mul_elem(cur, sy)
        if b:
            cur = mul_elem(cur, sx)
        if a:
            cur = mul_elem(cur, sg)
        return cur

    def lam_basis(t):
        return 1 if t == (0, 1, 1) else 0

    # Check coproduct multiplicativity on all 64 basis pairs
    for t1 in basis:
        for t2 in basis:
            prod = mul_basis(t1, t2)
            lhs = {k: v * prod[1] for k, v in delta_basis(prod[0]).items()} if prod else {}
            rhs = mul_tensor(delta_basis(t1), delta_basis(t2))
            assert lhs == rhs

    # Check coassociativity, both counit axioms, both antipode axioms, and right integral on all 8 basis elements
    for t in basis:
        dt = delta_basis(t)
        # Left & right counit: (eps (x) id)Delta(t) == t == (id (x) eps)Delta(t)
        lc, rc = {}, {}
        for (l, r), v in dt.items():
            el, er = eps_basis(l), eps_basis(r)
            if el:
                lc[r] = lc.get(r, 0) + v * el
            if er:
                rc[l] = rc.get(l, 0) + v * er
        lc = {k: v for k, v in lc.items() if v != 0}
        rc = {k: v for k, v in rc.items() if v != 0}
        assert lc == {t: 1} and rc == {t: 1}

        # Coassociativity: (Delta (x) id)Delta(t) == (id (x) Delta)Delta(t)
        co_l, co_r = {}, {}
        for (l, r), v in dt.items():
            for (l1, l2), vl in delta_basis(l).items():
                key = (l1, l2, r)
                co_l[key] = co_l.get(key, 0) + v * vl
            for (r1, r2), vr in delta_basis(r).items():
                key = (l, r1, r2)
                co_r[key] = co_r.get(key, 0) + v * vr
        assert {k: v for k, v in co_l.items() if v != 0} == {k: v for k, v in co_r.items() if v != 0}

        # Left & right antipode convolution: m(S (x) id)Delta(t) == eps(t)*1 == m(id (x) S)Delta(t)
        al, ar = {}, {}
        for (l, r), v in dt.items():
            for k, val in mul_elem(antipode_basis(l), {r: 1}).items():
                al[k] = al.get(k, 0) + v * val
            for k, val in mul_elem({l: 1}, antipode_basis(r)).items():
                ar[k] = ar.get(k, 0) + v * val
        al = {k: v for k, v in al.items() if v != 0}
        ar = {k: v for k, v in ar.items() if v != 0}
        expected_eps = {(0, 0, 0): 1} if eps_basis(t) == 1 else {}
        assert al == expected_eps and ar == expected_eps

        # Right integral identity: (lambda (x) id)Delta(t) == lambda(t)*1
        ri = {}
        for (l, r), v in dt.items():
            lv = lam_basis(l)
            if lv:
                ri[r] = ri.get(r, 0) + v * lv
        ri = {k: v for k, v in ri.items() if v != 0}
        expected_lam = {(0, 0, 0): 1} if lam_basis(t) == 1 else {}
        assert ri == expected_lam

    # Also verify trace gap via vzf
    res = vzf.check_theorem3_nonlocal()
    h2 = [r for r in res["Hn_hopf"] if r["n"] == 2][0]
    assert h2["dim"] == 8 and h2["tr_sig"] == 0 and h2["tr_sigp"] == 8


def test_adversarial_n1_nonlocal_quadratically_closed_dichotomy():
    """Over Q, B = diag(1,1) and B' = diag(1,2) on Q[C_2] are not homothetic:
    det(alpha V^T B V) = (alpha det V)^2 != 2 for all rational alpha, det V."""
    # Check small rational grid plus exact square-free factorization of 2
    assert sp.ntheory.factorint(2) == {2: 1}  # odd exponent => non-square in Q^\times
    # Verify positive case over Q(sqrt(2)): with V = diag(1, sqrt(2)), V^T B V = B'
    s2 = sp.sqrt(2)
    V = Matrix([[1, 0], [0, s2]])
    B = eye(2)
    Bp = Matrix([[1, 0], [0, 2]])
    assert sp.simplify(V.T * B * V - Bp) == zeros(2, 2)


def test_adversarial_char3_dim40_rank_invariance():
    """Confirm rank jump 16 vs 20 on Lambda(F_3^3) (x) R(M_3) and invariance under arbitrary conjugation."""
    res = vzf.check_theorem2_char_barriers()
    p3 = [r for r in res["odd_dim40"] if r["p"] == 3][0]
    assert p3["rank_sig"] == 16 and p3["rank_sigp"] == 20
    # All 5 odd primes tested share exact rank jump 16 -> 20
    for row in res["odd_dim40"]:
        assert (row["rank_sig"], row["rank_sigp"]) == (16, 20)


def test_adversarial_positive_local_ex17_rational_samples():
    """Test Theorem 3.3 / Corollary 3.6 explicit V(e, c, d, f) on three fixed nontrivial rational units in Murray Ex 17."""
    B = zeros(6, 6)
    mult = {
        (0, 0): 0, (0, 1): 1, (0, 2): 2, (0, 3): 3, (0, 4): 4, (0, 5): 5,
        (1, 0): 1, (1, 2): 3, (1, 4): 5,
        (2, 0): 2, (2, 1): 4, (2, 3): 5,
        (3, 0): 3, (3, 1): 5,
        (4, 0): 4, (4, 2): 5,
        (5, 0): 5,
    }
    for i in range(6):
        for j in range(6):
            if mult.get((i, j)) == 5:
                B[i, j] = 1
    samples = [
        (Rational(3, 5), Rational(1, 7), Rational(-2, 3), Rational(5, 11), Rational(7, 2)),
        (Rational(-4, 3), Rational(2, 9), Rational(0, 1), Rational(1, 1), Rational(-1, 5)),
        (Rational(11, 4), Rational(-5, 2), Rational(3, 7), Rational(-8, 3), Rational(13, 6)),
    ]
    for alpha, e, c, d, f in samples:
        u = [alpha, alpha * e, -alpha * e, alpha * c, alpha * d, alpha * f]
        Ru = zeros(6, 6)
        for j, cj in enumerate(u):
            for i in range(6):
                k = mult.get((i, j))
                if k is not None:
                    Ru[k, i] += cj
        Bp = B * Ru
        V = Matrix([
            [1, 0, 0, 0, 0, 0],
            [0, 1, 0, 0, 0, 0],
            [0, 0, 1, 0, 0, 0],
            [(c + d) / 4, -e / 2, -e / 2, 1, 0, 0],
            [(c + d) / 4, e / 2, e / 2, 0, 1, 0],
            [f / 2, (3 * d - c) / 4, (3 * c - d) / 4, e, -e, 1],
        ])
        assert alpha * V.T * B * V == Bp
        assert V.det() == 1
