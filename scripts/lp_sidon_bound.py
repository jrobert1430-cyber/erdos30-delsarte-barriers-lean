#!/usr/bin/env python3
"""Paradigm 1 — Delsarte-type LP for Sidon sets in [1,N], versus the single-window bound.

Unknowns: the difference-count function R(d) = #{(a,b) in A^2 : a - b = d}, d = 1..N-1.
For a Sidon set A ⊆ [1,N] with |A| = k, every one of these linear constraints holds:

  (box)   0 <= R(d) <= 1                       (Sidon: each nonzero difference at most once)
  (mass)  sum_{d>=1} R(d) = k(k-1)/2           (every unordered pair has one difference)
  (PD)    k + 2 sum_d R(d) cos(d θ) >= 0  ∀θ   (= |sum_{a∈A} e^{i a θ}|^2 >= 0)

(PD) together with supp R ⊆ (-N, N) is, by Fejér–Riesz / Carathéodory–Toeplitz, the full
dual cone of the N×N PSD Toeplitz matrices, so this LP implies EVERY weighted-window
(second-moment) inequality at once, including all signed weights and all positive
combinations of windows (e.g. `window_ineq` for every m simultaneously; see `check_window`).

k_LP(N) := sup{k : LP feasible}.  It is an upper bound for h(N) (LP is a relaxation).
We compare it with the real single-window bound w(N) = min_m (largest root of
k^2 m = (N+m-1)(k+m-1)) and the integer bound W(N) from Phase 1.

(PD) is semi-infinite; we use exact cutting planes (dense FFT grid + local refinement).
A finite set of cuts is a *relaxation*, so "infeasible on the cut set" is a rigorous
infeasibility proof of the full LP (up to floating-point LP tolerance), while "feasible" is
certified by checking the PD polynomial on a grid of 64N points plus local refinement.

Usage: .venv/bin/python scripts/lp_sidon_bound.py [N ...]
Writes data/lp_sidon_bound.csv and data/lp_primal_N<N>.txt (primal witness at k_LP).
"""
import math
import sys
import numpy as np
from scipy.optimize import linprog, minimize_scalar


def window_real(N):
    """w(N) = min over integer m>=1 of the largest real root k of k^2 m = (N+m-1)(k+m-1)."""
    best = (float("inf"), None)
    c = N ** 0.75
    for m in range(1, max(4 * int(c) + 10, 20)):
        L = N + m - 1
        # m k^2 - L k - L(m-1) = 0
        k = (L + math.sqrt(L * L + 4 * m * L * (m - 1))) / (2 * m)
        if k < best[0]:
            best = (k, m)
    return best


def window_int(N):
    best = None
    c = N ** 0.75
    for m in range(1, max(4 * int(c) + 10, 20)):
        L = N + m - 1
        k = int((L + math.sqrt(L * L + 4 * m * L * (m - 1))) / (2 * m)) + 2
        while k * k * m > L * (k + m - 1):
            k -= 1
        if best is None or k < best[0]:
            best = (k, m)
    return best


def pd_poly(R, k, thetas):
    d = np.arange(1, len(R) + 1)
    return k + 2.0 * np.cos(np.outer(thetas, d)) @ R


def pd_min(R, k, grid_mult=64, nref=8):
    """Approximate global min of P(θ) = k + 2 Σ R_d cos(dθ) over [0, π]; returns list of
    (value, θ) for the nref most negative local minima (after local refinement)."""
    N1 = len(R)
    L = max(2048, grid_mult * (N1 + 1))
    coeffs = np.zeros(L)
    coeffs[1:N1 + 1] = R
    vals = k + 2.0 * np.real(np.fft.fft(coeffs))
    th = 2 * np.pi * np.arange(L) / L
    half = L // 2 + 1
    v = vals[:half]
    # local minima on the grid
    idx = [i for i in range(half) if v[i] <= v[i - 1 if i > 0 else 1] and v[i] <= v[i + 1 if i < half - 1 else half - 2]]
    idx = sorted(idx, key=lambda i: v[i])[:nref]
    out = []
    h = 2 * np.pi / L
    for i in idx:
        a, b = max(0.0, th[i] - h), min(np.pi, th[i] + h)
        res = minimize_scalar(lambda t: float(pd_poly(R, k, np.array([t]))[0]), bounds=(a, b), method="bounded",
                              options={"xatol": 1e-12})
        out.append((float(res.fun), float(res.x)))
    out.sort()
    return out


def lp_feasible(N, k, cuts=None, tol=1e-7, max_iter=400, verbose=False):
    """Cutting-plane LP. Returns (feasible, R, cuts, duals) where duals are the cut multipliers
    of the last LP (meaningful when infeasible: they form the PD dual certificate)."""
    n = N - 1
    M = k * (k - 1) / 2.0
    if M > n:  # mass cannot fit even ignoring PD
        return False, None, cuts or [], None
    if cuts is None:
        cuts = list(np.linspace(0, np.pi, 4 * N + 1)[1:])
    d = np.arange(1, n + 1)
    for it in range(max_iter):
        th = np.array(cuts)
        # variables x = (R_1..R_n, t); maximize t  <=>  minimize -t
        c = np.zeros(n + 1); c[-1] = -1.0
        A_ub = np.hstack([-2.0 * np.cos(np.outer(th, d)), np.ones((len(th), 1))])
        b_ub = np.full(len(th), float(k))
        A_eq = np.zeros((1, n + 1)); A_eq[0, :n] = 1.0
        b_eq = [M]
        bounds = [(0, 1)] * n + [(None, 1.0)]
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        if res.status != 0:
            return False, None, cuts, None
        t = -res.fun
        R = res.x[:n]
        duals = -res.ineqlin.marginals  # >= 0
        if t < -tol:
            return False, R, cuts, (th, duals, res)
        mins = pd_min(R, k)
        worst = mins[0][0]
        if verbose:
            print(f"  it {it}: t={t:.3e} worst PD={worst:.3e} cuts={len(cuts)}")
        if worst >= -tol:
            return True, R, cuts, (th, duals, res)
        for val, tt in mins:
            if val < -tol:
                cuts.append(tt)
    return None, R, cuts, None


def k_lp(N, lo=None, hi=None, iters=30, verbose=False):
    if lo is None:
        lo = math.sqrt(N) - 1
    if hi is None:
        hi = window_real(N)[0] + 1.0
    cuts = None
    bestR = None
    for _ in range(iters):
        mid = (lo + hi) / 2
        feas, R, cuts, _ = lp_feasible(N, mid, cuts=cuts)
        if feas:
            lo, bestR = mid, R
        else:
            hi = mid
        if hi - lo < 1e-6:
            break
    return lo, hi, bestR, cuts


def check_window(R, k, N):
    """Max violation of the R-form window inequality  k m + 2Σ_{d<m}(m-d)R(d) >= k^2 m^2/(N+m-1)."""
    worst = (float("inf"), None)
    cs = np.concatenate([[0.0], np.cumsum(R)])
    dR = np.concatenate([[0.0], np.cumsum(np.arange(1, len(R) + 1) * R)])
    for m in range(1, 4 * N):
        mm = min(m - 1, len(R))
        lhs = k * m + 2 * (m * cs[mm] - dR[mm])
        rhs = k * k * m * m / (N + m - 1)
        if lhs - rhs < worst[0]:
            worst = (lhs - rhs, m)
    return worst


if __name__ == "__main__":
    Ns = [int(a) for a in sys.argv[1:]] or [50, 100, 200, 300, 500, 800, 1200, 2000]
    rows = []
    print(f"{'N':>6} {'sqrtN+N^1/4':>12} {'w(N) real':>10} {'W(N) int':>8} {'k_LP':>10} {'k_LP-w':>8} {'(k_LP-sqrtN)/N^1/4':>18} minWinSlack")
    for N in Ns:
        w, wm = window_real(N)
        W, Wm = window_int(N)
        lo, hi, R, cuts = k_lp(N)
        ws = check_window(R, lo, N) if R is not None else (float('nan'), None)
        c = (lo - math.sqrt(N)) / N ** 0.25
        print(f"{N:>6} {math.sqrt(N)+N**0.25:>12.4f} {w:>10.4f} {W:>8d} {lo:>10.4f} {lo-w:>8.4f} {c:>18.4f} {ws[0]:.3e}@m={ws[1]}", flush=True)
        rows.append((N, math.sqrt(N) + N ** 0.25, w, wm, W, lo, hi, c, len(cuts)))
        with open(f"data/lp_primal_N{N}.txt", "w") as f:
            f.write(f"# Delsarte-LP primal witness at k = {lo:.8f} (N={N}); columns d R(d)\n")
            for i, r in enumerate(R):
                f.write(f"{i+1} {r:.10f}\n")
    with open("data/lp_sidon_bound.csv", "a") as f:
        for r in rows:
            f.write(",".join(str(x) for x in r) + "\n")
