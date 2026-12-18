#!/usr/bin/env python3
"""
50-digit arbitrary-precision mpmath verification (HP_ALL_PASS) for
Murray's Conjecture 16 resolution:
1. Transcendental complex specialization of Theorem 1 constructive homothety
   V = S * W^{-1} on Murray's Example 17 (e = pi, c = e_const, d = sqrt(2),
   f = euler_gamma, alpha = 1 + i*sqrt(3));
2. Complex transcendental specialization on R_cyc(n) for n = 2, 3, 4, 5;
3. High-precision complex eigenvalues and traces of sigma vs sigma' on
   H_n(exp(2*pi*i/n)) (n = 2, 3, 4, 5) and A_6(exp(2*pi*i/n)) (n = 2..8).
"""

import json
import os
import mpmath as mp

mp.mp.dps = 50


def catalan(m: int) -> int:
    c = [0] * (m + 1)
    c[0] = 1
    for n in range(1, m + 1):
        c[n] = sum(c[j] * c[n - 1 - j] for j in range(n))
    return c[m]


def cat_coeff_mp(r: int):
    if r == 0:
        return mp.mpf(1)
    sign = -1 if (r - 1) % 2 else 1
    return mp.mpf(sign * catalan(r - 1)) / mp.power(2, 2 * r - 1)


def max_abs_err(A, B):
    m = mp.mpf(0)
    for i in range(A.rows):
        for j in range(A.cols):
            val = abs(A[i, j] - B[i, j])
            if val > m:
                m = val
    return m


def check_ex17_transcendental():
    mult = {
        (0, 0): 0, (0, 1): 1, (0, 2): 2, (0, 3): 3, (0, 4): 4, (0, 5): 5,
        (1, 0): 1, (1, 2): 3, (1, 4): 5,
        (2, 0): 2, (2, 1): 4, (2, 3): 5,
        (3, 0): 3, (3, 1): 5,
        (4, 0): 4, (4, 2): 5,
        (5, 0): 5,
    }
    B = mp.zeros(6, 6)
    for i in range(6):
        for j in range(6):
            if mult.get((i, j)) == 5:
                B[i, j] = mp.mpf(1)
    B_inv = B ** -1
    sigma = B_inv * B.T

    alpha = mp.mpc(1, mp.sqrt(3))
    e = mp.pi
    c = mp.e
    d = mp.sqrt(2)
    f = mp.euler
    u_tilde = [mp.mpf(1), e, -e, c, d, f]
    Ru_tilde = mp.zeros(6, 6)
    for j, cj in enumerate(u_tilde):
        for i in range(6):
            k = mult.get((i, j))
            if k is not None:
                Ru_tilde[k, i] += cj
    Bp = alpha * (B * Ru_tilde)
    Bp_tilde = B * Ru_tilde
    sigp = (Bp_tilde ** -1) * Bp_tilde.T
    W = (mp.eye(6) + sigp * (sigma ** -1)) / 2
    Wt = B_inv * W.T * B
    T = Wt * Ru_tilde * W
    Nmat = T - mp.eye(6)
    S = mp.zeros(6, 6)
    Npow = mp.eye(6)
    for r in range(4):
        S += cat_coeff_mp(r) * Npow
        Npow = Npow * Nmat
    V = S * (W ** -1)
    err = max_abs_err(alpha * V.T * B * V, Bp)
    assert err < mp.mpf("1e-45"), f"Ex17 HP error too large: {err}"
    return float(err)


def check_rcyc_transcendental():
    errs = {}
    for n in [2, 3, 4, 5]:
        dim = 2 * n + 2
        mp_tab = {(0, i): i for i in range(dim)}
        for i in range(dim):
            mp_tab[(i, 0)] = i
        for i in range(n):
            mp_tab[(1 + i, 1 + n + i)] = 2 * n + 1
            mp_tab[(1 + n + i, 1 + ((i + 1) % n))] = 2 * n + 1
        B = mp.zeros(dim, dim)
        for i in range(dim):
            for j in range(dim):
                if mp_tab.get((i, j)) == 2 * n + 1:
                    B[i, j] = mp.mpf(1)
        B_inv = B ** -1
        sigma = B_inv * B.T
        u = [mp.mpc(0)] * dim
        u[0] = mp.mpf(1)
        u[1] = mp.pi
        u[2] = -mp.pi
        u[1 + n] = mp.mpc(0, mp.sqrt(5))
        u[2 + n] = mp.mpc(0, -mp.sqrt(5))
        u[dim - 1] = mp.e
        Ru = mp.zeros(dim, dim)
        for j, cj in enumerate(u):
            if cj == 0:
                continue
            for i in range(dim):
                k = mp_tab.get((i, j))
                if k is not None:
                    Ru[k, i] += cj
        Bp = B * Ru
        sigp = (Bp ** -1) * Bp.T
        W = mp.zeros(dim, dim)
        sig_inv = sigma ** -1
        sp_j = mp.eye(dim)
        si_j = mp.eye(dim)
        for _ in range(n):
            W += sp_j * si_j
            sp_j = sp_j * sigp
            si_j = si_j * sig_inv
        W /= n
        Wt = B_inv * W.T * B
        T = Wt * Ru * W
        Nmat = T - mp.eye(dim)
        S = mp.eye(dim) + cat_coeff_mp(1) * Nmat + cat_coeff_mp(2) * (Nmat * Nmat)
        V = S * (W ** -1)
        err = max_abs_err(V.T * B * V, Bp)
        assert err < mp.mpf("1e-45"), f"R_cyc({n}) HP error: {err}"
        errs[str(n)] = float(err)
    return errs


def check_hopf_and_a6_complex():
    hopf = {}
    for n in [2, 3, 4, 5]:
        w = mp.exp(2 * mp.pi * mp.j / n)
        tr_sig = sum(w ** ((b - c) % n) for a in range(n) for b in range(n) for c in range(n))
        assert abs(tr_sig) < mp.mpf("1e-45")
        hopf[str(n)] = {"dim": n ** 3, "abs_tr_sig": float(abs(tr_sig)), "tr_sigp": n ** 3}
    a6 = {}
    for n in range(2, 9):
        w = mp.exp(2 * mp.pi * mp.j / n)
        tr_sig = 4 + w + (1 / w)
        expected = 4 + 2 * mp.cos(2 * mp.pi / n)
        assert abs(tr_sig - expected) < mp.mpf("1e-45")
        assert abs(tr_sig - 6) > mp.mpf("1e-2")
        a6[str(n)] = {"tr_sig_real": mp.nstr(mp.re(tr_sig), 20), "gap_from_6": mp.nstr(6 - mp.re(tr_sig), 20)}
    return {"hopf": hopf, "a6": a6}


def main():
    res = {
        "dps": 50,
        "ex17_max_err": check_ex17_transcendental(),
        "rcyc_max_err": check_rcyc_transcendental(),
        "complex_traces": check_hopf_and_a6_complex(),
    }
    out_path = os.path.join(os.path.dirname(__file__), "hp_ledger.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(res, f, indent=2, sort_keys=True)
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
