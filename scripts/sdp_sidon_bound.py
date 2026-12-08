#!/usr/bin/env python3
"""Paradigm 1b — Shor / Lasserre level-1 SDP relaxation for Sidon sets in [1,N].

Variables x ∈ [0,1]^N (indicator of A) and Y ∈ S^N (Y_ij ≈ x_i x_j), with k = |A| fixed:
  [[1, x^T], [x, Y]] ⪰ 0,  diag(Y) = x,  Y >= 0,  Y_ij <= x_i,
  Σ_i x_i = k,  Σ_j Y_ij = k x_i  (lift of Σ_j x_j = k),
  Σ_i Y_{i,i+d} <= 1 for every d >= 1   (Sidon),
  reflection symmetry x_i = x_{N+1-i}, Y_ij = Y_{N+1-i,N+1-j} (WLOG by symmetrisation).
This relaxation implies every PSD-kernel second-moment inequality (Toeplitz or not), so it
is at least as strong as the Delsarte LP (scripts/lp_sidon_bound.py) and all weighted windows.
k_SDP(N) = sup{k : feasible}; bisection on k.  Compare with exact h(N) (data/h_values.txt).
Usage: .venv/bin/python scripts/sdp_sidon_bound.py N1 N2 ...
"""
import math
import sys
import numpy as np
import cvxpy as cp


def feasible(N, k, solver="CLARABEL"):
    Z = cp.Variable((N + 1, N + 1), symmetric=True)
    x = Z[0, 1:]
    Y = Z[1:, 1:]
    cons = [Z >> 0, Z[0, 0] == 1, cp.diag(Y) == x, Y >= 0, cp.sum(x) == k]
    cons += [Y[i, :] <= x[i] for i in range(N)]
    cons += [cp.sum(Y, axis=1) == k * x]
    for d in range(1, N):
        cons.append(sum(Y[i, i + d] for i in range(N - d)) <= 1)
    # reflection symmetry
    J = np.fliplr(np.eye(N))
    cons += [x == J @ x, Y == J @ Y @ J]
    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=solver)
    except Exception:
        prob.solve(solver="SCS", eps=1e-7, max_iters=200000)
    return prob.status in ("optimal", "optimal_inaccurate"), prob.status


def k_sdp(N, lo, hi, tol=1e-3):
    while hi - lo > tol:
        mid = (lo + hi) / 2
        ok, st = feasible(N, mid)
        if ok:
            lo = mid
        else:
            hi = mid
    return lo, hi


def h_table():
    t = {}
    try:
        for line in open("data/h_values.txt"):
            p = line.split()
            t[int(p[0])] = int(p[1])
    except FileNotFoundError:
        pass
    return t


if __name__ == "__main__":
    sys.path.insert(0, "scripts")
    from lp_sidon_bound import window_real, k_lp
    H = h_table()
    Ns = [int(a) for a in sys.argv[1:]] or [10, 15, 20, 30, 40]
    print(f"{'N':>4} {'h(N)':>5} {'k_SDP':>8} {'k_LP':>8} {'w(N)':>8} {'sqrtN+N^1/4':>11}")
    for N in Ns:
        w = window_real(N)[0]
        klp = k_lp(N)[0]
        lo, hi = k_sdp(N, max(1.0, H.get(N, 1) - 0.5), klp + 0.05)
        print(f"{N:>4} {H.get(N, '?'):>5} {lo:>8.3f} {klp:>8.3f} {w:>8.3f} {math.sqrt(N)+N**0.25:>11.3f}", flush=True)
