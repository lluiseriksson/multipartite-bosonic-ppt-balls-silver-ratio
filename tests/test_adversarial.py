#!/usr/bin/env python3
"""Layer 3: Adversarial Pytest Suite for Discovery Cycle #33."""
from __future__ import annotations

import math
import re
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path

import numpy as np
import pytest
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent


def sym_basis(d: int, k: int):
    return list(combinations_with_replacement(range(d), k))


def multinom_count(tup) -> int:
    c = Counter(tup)
    res = math.factorial(len(tup))
    for v in c.values():
        res //= math.factorial(v)
    return res


def sym_embedding(d: int, k: int, r: int):
    bA, bB, bK = sym_basis(d, r), sym_basis(d, k - r), sym_basis(d, k)
    idxK = {t: i for i, t in enumerate(bK)}
    V = np.zeros((len(bA) * len(bB), len(bK)), dtype=np.float64)
    cA = [multinom_count(t) for t in bA]
    cB = [multinom_count(t) for t in bB]
    cK = [multinom_count(t) for t in bK]
    for i, tA in enumerate(bA):
        for j, tB in enumerate(bB):
            m = idxK[tuple(sorted(tA + tB))]
            V[i * len(bB) + j, m] = math.sqrt((cA[i] * cB[j]) / cK[m])
    assert np.allclose(V.T @ V, np.eye(len(bK)), atol=1e-12)
    return V, bA, bB, bK


def build_D_op(d: int, p: int, q: int) -> np.ndarray:
    bA, bB = sym_basis(d, p), sym_basis(d, q)
    bA1, bB1 = sym_basis(d, p - 1), sym_basis(d, q - 1)
    idxA1 = {t: i for i, t in enumerate(bA1)}
    idxB1 = {t: i for i, t in enumerate(bB1)}
    D = np.zeros((len(bA1) * len(bB1), len(bA) * len(bB)), dtype=np.float64)
    for i, tA in enumerate(bA):
        cA = Counter(tA)
        for j, tB in enumerate(bB):
            cB = Counter(tB)
            for mode in range(d):
                if cA[mode] > 0 and cB[mode] > 0:
                    lA = list(tA); lA.remove(mode)
                    lB = list(tB); lB.remove(mode)
                    D[idxA1[tuple(lA)] * len(bB1) + idxB1[tuple(lB)], i * len(bB) + j] += math.sqrt(cA[mode] * cB[mode])
    return D


def weyl_dim(d: int, p: int, q: int) -> int:
    return ((p + q + d - 1) * math.comb(p + d - 2, d - 2) * math.comb(q + d - 2, d - 2)) // (d - 1)


def eval_J_XS(V: np.ndarray, DA: int, DB: int, DK: int, Z: np.ndarray):
    Z = Z / np.linalg.norm(Z)
    V_t = V.reshape(DA, DB, DK)
    T1 = np.tensordot(V_t, np.conj(Z), axes=([0], [0])).transpose(1, 0, 2)
    XS = np.einsum("pij,qji->pq", T1, np.conj(T1), optimize=True)
    tr = float(np.real(np.trace(XS)))
    n2 = float(np.real(np.sum(np.abs(XS) ** 2)))
    return (n2 / (tr * tr) if tr > 1e-14 else 0.0), XS, tr


def solve_condensate_quartic(k: int, d: int):
    a4 = 2 * d * (d - 1)
    a3 = -2 * d * (d * k - d - 2 * k + 1)
    a1 = -k * (k - 1) * (d * k - 2 * k + 2)
    a0 = -(k ** 2) * ((k - 1) ** 2)
    roots = [r.real for r in np.roots([a4, a3, 0, a1, a0]) if abs(r.imag) < 1e-10 and r.real < 0]
    assert len(roots) == 1
    w = roots[0]
    T = (d * (d - 1) * w * w + 2 * (d - 1) * (k - 1) * w + k * (k - 1)) / (k * (k - 1))
    N2 = (2 * d * (d - 1) * (w ** 4) + 4 * (d - 1) * ((k - 1) ** 2) * (w ** 2) + (k ** 2) * ((k - 1) ** 2)) / ((k ** 2) * ((k - 1) ** 2))
    return w, N2 / (T * T), T, N2


@pytest.mark.parametrize("d,k,r", [
    (2, 3, 1), (2, 4, 2), (2, 6, 3),
    (3, 2, 1), (3, 3, 1), (3, 4, 1), (3, 4, 2), (3, 5, 2),
    (4, 2, 1), (4, 3, 1), (4, 4, 2),
])
def test_su11_operator_identity_and_pascal_pieri_spectrum(d: int, k: int, r: int):
    V, bA, bB, _ = sym_embedding(d, k, r)
    DA, DB = len(bA), len(bB)
    P = V @ V.T
    P_TA = P.reshape(DA, DB, DA, DB).transpose(2, 1, 0, 3).reshape(DA * DB, DA * DB)
    B = math.comb(k, r)
    # 1) Exact su(1,1) identity C(k,r) P_TA == sum_{m=0}^r (m!)^{-2} (D^dag)^m D^m
    S = np.eye(DA * DB)
    Dm = np.eye(DA * DB)
    for m in range(1, r + 1):
        step = build_D_op(d, r - m + 1, k - r - m + 1)
        Dm = step @ Dm
        S = S + (1.0 / (math.factorial(m) ** 2)) * (Dm.T @ Dm)
    assert np.allclose(B * P_TA, S, atol=1e-12)
    # 2) Exact Pascal-Pieri spectrum with Weyl multiplicities
    eigs = np.sort(np.linalg.eigvalsh(P_TA))
    expected = []
    for j in range(r + 1):
        expected.extend([math.comb(k + d - 1, j) / B] * weyl_dim(d, k - r - j, r - j))
    assert np.allclose(eigs, np.sort(np.array(expected)), atol=1e-12)


@pytest.mark.parametrize("d,k,r", [(4, 4, 2), (5, 4, 2), (5, 5, 2)])
def test_exact_kerD_r_particle_condensate_matrix(d: int, k: int, r: int):
    V, bA, bB, bK = sym_embedding(d, k, r)
    DA, DB, DK = len(bA), len(bB), len(bK)
    idxA = {t: i for i, t in enumerate(bA)}
    idxB = {t: i for i, t in enumerate(bB)}
    Zmat = np.zeros((DA, DB), dtype=np.float64)
    for m in range(r + 1):
        cm = ((-1) ** m) * math.sqrt(math.comb(r, m) * math.comb(k - r, m) / math.comb(d - 1, m))
        scale = cm / math.sqrt(math.comb(d - 1, m))
        for subset in combinations(range(1, d), m):
            tA = tuple(sorted((0,) * (r - m) + subset))
            tB = tuple(sorted((0,) * (k - r - m) + subset))
            Zmat[idxA[tA], idxB[tB]] += scale
    Z_exp = sum(math.comb(r, m) * math.comb(k - r, m) / math.comb(d - 1, m) for m in range(r + 1))
    assert abs(float(np.sum(Zmat * Zmat)) - Z_exp) < 1e-12
    # Verify D |psi> == 0 identically!
    D_op = build_D_op(d, r, k - r)
    assert np.linalg.norm(D_op @ Zmat.reshape(DA * DB)) < 1e-12
    J_val, XS, tr = eval_J_XS(V, DA, DB, DK, Zmat)
    B = math.comb(k, r)
    assert abs(tr - 1.0 / B) < 1e-12
    assert abs(float(np.real(XS[0, 0])) - 1.0 / Z_exp) < 1e-12
    assert J_val >= (B / Z_exp) ** 2 - 1e-12


@pytest.mark.parametrize("k,d", [(2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (4, 5)])
def test_condensate_fock_diagonal_spectrum_and_npt_ray(k: int, d: int):
    V, bA, bB, bK = sym_embedding(d, k, 1)
    DA, DB, DK = len(bA), len(bB), len(bK)
    idxB = {t: i for i, t in enumerate(bB)}
    w, J_ref, _, _ = solve_condensate_quartic(k, d)
    u = w / math.sqrt(k - 1)
    Zmat = np.zeros((DA, DB), dtype=np.float64)
    Zmat[0, idxB[(0,) * (k - 1)]] = 1.0
    for i in range(1, d):
        Zmat[i, idxB[tuple(sorted((0,) * (k - 2) + (i,)))]] = u
    J_val, XS, tr = eval_J_XS(V, DA, DB, DK, Zmat)
    assert abs(J_val - J_ref) < 1e-11
    # Verify X_S is strictly diagonal in the Fock basis!
    off_diag = XS - np.diag(np.diag(XS))
    assert np.max(np.abs(off_diag)) < 1e-13
    # Verify boundary state rho_* > 0 and perturbed ray is strictly NPT
    X0 = XS - (tr / DK) * np.eye(DK)
    kappa = (tr / DK) / float(np.sum(np.abs(X0) ** 2))
    rho_star = (1.0 / DK) * np.eye(DK) - kappa * X0
    assert np.linalg.eigvalsh(rho_star)[0] > 1e-6
    rho_eps = (1.0 / DK) * np.eye(DK) - 1.05 * kappa * X0
    assert np.linalg.eigvalsh(rho_eps)[0] > 0.0
    psi = (Zmat / np.linalg.norm(Zmat)).reshape(DA * DB)
    rho_full = V @ rho_eps @ V.T
    rho_TA = rho_full.reshape(DA, DB, DA, DB).transpose(2, 1, 0, 3).reshape(DA * DB, DA * DB)
    assert float(psi @ rho_TA @ psi) < -1e-6


@pytest.mark.parametrize("k,d", [(3, 3), (3, 4), (4, 3)])
def test_unconstrained_complex_bfgs_matches_phase_diagram(k: int, d: int):
    V, bA, bB, bK = sym_embedding(d, k, 1)
    DA, DB, DK = len(bA), len(bB), len(bK)
    _, Jc, _, _ = solve_condensate_quartic(k, d)
    J_expected = max(0.5 * (k * k + 1), Jc)
    rng = np.random.default_rng(330 + 10 * k + d)
    best = 0.0
    for _ in range(8):
        x0 = rng.normal(size=2 * DA * DB)
        res = minimize(
            lambda x: -eval_J_XS(V, DA, DB, DK, (x[:DA * DB] + 1j * x[DA * DB:]).reshape(DA, DB))[0],
            x0, method="BFGS", options={"gtol": 1e-8, "maxiter": 250},
        )
        best = max(best, -res.fun)
    assert abs(best - J_expected) < 1e-6


def test_table1_and_table2_exact_decimals():
    tab1 = [
        (2, 2, 3, -1.000000, 3.000000, 3.0, 0.174078, 0.204124, 1.1726),
        (2, 3, 6, -0.442493, 3.053622, 3.0, 0.085126, 0.098091, 1.1523),
        (2, 4, 10, -0.299379, 3.219257, 3.0, 0.050637, 0.056621, 1.1182),
        (2, 5, 15, -0.228326, 3.342531, 3.0, 0.033615, 0.036834, 1.0958),
        (3, 2, 4, -1.732051, 4.665064, 5.0, 0.084515, 0.114708, 1.3572),
        (3, 3, 10, -0.857551, 5.233058, 5.0, 0.033520, 0.044138, 1.3168),
        (3, 4, 20, -0.588302, 5.797982, 5.0, 0.016713, 0.020855, 1.2478),
        (3, 5, 35, -0.450932, 6.229707, 5.0, 0.009539, 0.011474, 1.2028),
        (4, 2, 5, -2.449490, 5.823429, 8.5, 0.050315, 0.069421, 1.3797),
        (4, 3, 15, -1.255678, 7.032628, 8.5, 0.016701, 0.022957, 1.3745),
        (4, 4, 35, -0.868211, 8.144306, 8.5, 0.007149, 0.009816, 1.3731),
        (4, 5, 70, -0.667892, 9.033157, 8.5, 0.003573, 0.004757, 1.3313),
        (4, 6, 126, -0.543975, 9.747895, 8.5, 0.001985, 0.002543, 1.2814),
        (5, 6, 252, -0.719865, 12.766368, 13.0, 0.000794, 0.001101, 1.3869),
        (5, 7, 462, -0.608457, 13.760254, 13.0, 0.000433, 0.000584, 1.3479),
    ]
    for k, d, DK, w_p, Jc_p, Jcat_p, Rlb_p, Rub_p, rat_p in tab1:
        assert math.comb(k + d - 1, d - 1) == DK
        w, Jc, _, _ = solve_condensate_quartic(k, d)
        Jcat = 3.0 if k == 2 else 0.5 * (k * k + 1)
        Rlb = 1.0 / (DK * math.sqrt(k * k - 1.0 / DK))
        Rub = 1.0 / (DK * math.sqrt(max(Jcat, Jc) - 1.0 / DK))
        assert abs(round(w, 6) - w_p) < 1e-12
        assert abs(round(Jc, 6) - Jc_p) < 1e-12
        assert Jcat == Jcat_p
        assert abs(round(Rlb, 6) - Rlb_p) < 1e-12
        assert abs(round(Rub, 6) - Rub_p) < 1e-12
        assert abs(round(Rub / Rlb, 4) - rat_p) < 1e-12

    tab2 = [
        (2, 3.0, 2.7010, 3, -0.442493, 3.05362),
        (3, 5.0, 2.6404, 3, -0.857551, 5.23306),
        (4, 8.5, 4.3736, 5, -0.667892, 9.03316),
        (5, 13.0, 6.2206, 7, -0.608457, 13.76025),
        (6, 18.5, 8.1985, 9, -0.579363, 19.38079),
        (7, 25.0, 10.2717, 11, -0.562206, 25.89197),
        (8, 32.5, 12.4134, 13, -0.550950, 33.29318),
        (9, 41.0, 14.6056, 15, -0.543030, 41.58417),
        (10, 50.5, 16.8357, 17, -0.537172, 50.76476),
        (11, 61.0, 19.0948, 20, -0.505662, 62.53378),
        (12, 72.5, 21.3768, 22, -0.504779, 73.63874),
        (13, 85.0, 23.6768, 24, -0.504088, 85.63339),
        (14, 98.5, 25.9916, 26, -0.503539, 98.51758),
    ]
    for k, Jcat_p, dcs_p, dc_p, w_p, Jdc_p in tab2:
        Jcat = 3.0 if k == 2 else 0.5 * (k * k + 1)
        assert Jcat == Jcat_p
        lo, hi = 2.0001, 3.0 * k + 5.0
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if solve_condensate_quartic(k, mid)[1] > Jcat:
                hi = mid
            else:
                lo = mid
        dc_star = 0.5 * (lo + hi)
        assert abs(round(dc_star, 4) - dcs_p) < 1e-12
        assert math.ceil(dc_star) == dc_p
        w_at, J_at, _, _ = solve_condensate_quartic(k, dc_p)
        assert abs(round(w_at, 6) - w_p) < 1e-12
        assert abs(round(J_at, 5) - Jdc_p) < 1e-12


def test_lean_source_integrity():
    lean_src = (ROOT / "lean" / "MultipartiteBosonicPPTBalls.lean").read_text(encoding="utf-8")
    assert not re.search(r"\bsorry\b", lean_src)
    assert "axiom " not in lean_src
    assert len(re.findall(r"^theorem t\d+_", lean_src, flags=re.M)) == 36
    assert len(re.findall(r"^#print axioms MultipartiteBosonicPPT\.t\d+_", lean_src, flags=re.M)) == 36
