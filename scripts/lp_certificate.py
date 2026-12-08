#!/usr/bin/env python3
"""Paradigm 1c — exact integer Delsarte certificates via rational rotations.

Goal: an exact, kernel-checkable proof that no Sidon set A ⊆ [1,N] has |A| = k, in cases
where the single-window inequality (and, by Erdos30/WeightedWindow.lean, every weighted
window) cannot exclude k.

Certificate data: Pythagorean triples (p_j, q_j, r_j) (p^2+q^2=r^2, w_j = p_j + i q_j), positive
integers m_j, an integer τ.  Define the integer sequences
    T_j(d) = r_j^(2N-d) * Re(w_j^d)      (d = 0..N-1)
    G(d)   = Σ_j m_j T_j(d).
T_j(|a-b|) = Re(u_j(a) conj u_j(b)) with u_j(a) = r_j^(N-a) w_j^a, so Σ_{a,b∈A} G(|a-b|) =
Σ_j m_j |Σ_a u_j(a)|^2 >= 0  (positive definiteness).  For a Sidon set the off-diagonal part
is 2 Σ_{d∈D(A)} G(d) with D(A) ⊆ [1,N-1] the set of k(k-1)/2 distinct positive differences, so
    0 <= k G(0) + 2 τ k(k-1)/2 + 2 Σ_{d=1}^{N-1} max(G(d) - τ, 0).
The certificate is valid iff the right-hand side is NEGATIVE.

Usage: .venv/bin/python scripts/lp_certificate.py N k [rmax]
Prints the certificate and writes data/cert_N<N>_k<k>.txt (Lean-ready lists).
"""
import math
import sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog


def triples(rmax):
    out = []
    for v in range(1, 200):
        for u in range(1, v):
            if math.gcd(u, v) != 1 or (u - v) % 2 == 0:
                continue
            p, q, r = v * v - u * u, 2 * u * v, u * u + v * v
            if r > rmax:
                continue
            for (pp, qq) in ((p, q), (q, p), (-p, q), (-q, p)):
                out.append((pp, qq, r))
    # dedupe by angle
    seen = {}
    for t in out:
        th = math.atan2(t[1], t[0])
        if 0 < th < math.pi:
            seen.setdefault(round(th, 12), t)
    return sorted(seen.values(), key=lambda t: math.atan2(t[1], t[0]))


def triples_near(N, k, vmax=400, width=0.03):
    """Pythagorean angles near the optimal dual frequencies of the cutting-plane LP."""
    from lp_sidon_bound import lp_feasible, k_lp
    lo, hi, R, cuts = k_lp(N)
    feas, R, cuts, info = lp_feasible(N, float(k), cuts=cuts)
    if feas or info is None:
        return []
    th, du, _ = info
    targets = [th[i] for i in range(len(th)) if du[i] > 1e-7]
    out = {}
    for t0 in targets:
        tt = math.tan(t0 / 2)
        for v in range(1, vmax + 1):
            for u in range(max(1, int((tt - 0.05) * v)), int((tt + 0.05) * v) + 2):
                if math.gcd(u, v) != 1:
                    continue
                p, q, r = v * v - u * u, 2 * u * v, u * u + v * v
                if (u + v) % 2 == 0:
                    p, q, r = p // 2, q // 2, r // 2
                th_ = math.atan2(q, p)
                if 0 < th_ < math.pi and abs(th_ - t0) < width:
                    out.setdefault(round(th_, 12), (p, q, r))
    return sorted(out.values(), key=lambda t: t[2])


def re_pows(p, q, n):
    """Re((p+iq)^d) for d=0..n-1, exact ints."""
    a, b = 1, 0
    out = []
    for _ in range(n):
        out.append(a)
        a, b = a * p - b * q, a * q + b * p
    return out


def search(N, k, rmax=200, tr=None):
    M = k * (k - 1) // 2
    if tr is None:
        tr = triples(rmax)
    J = len(tr)
    # normalized cos values c_j(d) = Re(w^d)/r^d (float for the LP)
    C = np.array([[math.cos(d * math.atan2(q, p)) for d in range(N)] for (p, q, r) in tr])  # J x N
    # variables: mu_j (J), tau, s_d (N-1)
    nv = J + 1 + (N - 1)
    c = np.zeros(nv)
    c[:J] = k * C[:, 0]
    c[J] = 2 * M
    c[J + 1:] = 2.0
    # s_d >= G(d) - tau  <=>  Σ mu_j C_j(d) - tau - s_d <= 0
    A = np.zeros((N - 1, nv))
    A[:, :J] = C[:, 1:].T
    A[:, J] = -1.0
    A[:, J + 1:] = -np.eye(N - 1)
    b = np.zeros(N - 1)
    Aeq = np.zeros((1, nv)); Aeq[0, :J] = 1.0
    bounds = [(0, None)] * J + [(None, None)] + [(0, None)] * (N - 1)
    res = linprog(c, A_ub=A, b_ub=b, A_eq=Aeq, b_eq=[1.0], bounds=bounds, method="highs")
    return res, tr


def exact_check(N, k, tr, mus, tau):
    """Integer certificate: G(d) = Σ m_j r_j^(2N-d) Re(w_j^d). Returns (value, G list, m list)."""
    M = k * (k - 1) // 2
    G = [0] * N
    for (p, q, r), m in zip(tr, mus):
        P = re_pows(p, q, N)
        for d in range(N):
            G[d] += m * r ** (2 * N - d) * P[d]
    val = k * G[0] + 2 * tau * M + 2 * sum(max(G[d] - tau, 0) for d in range(1, N))
    return val, G


if __name__ == "__main__":
    N, k = int(sys.argv[1]), int(sys.argv[2])
    rmax = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    sys.path.insert(0, "scripts")
    res, tr = search(N, k, rmax)
    if res.fun >= 0:
        for vmax in (100, 200, 400, 800):
            trn = triples_near(N, k, vmax=vmax)
            if not trn:
                break
            res, tr = search(N, k, tr=trn)
            print(f"  near-dual frequency set vmax={vmax}: {len(trn)} candidates, LP value {res.fun:.6f}")
            if res.fun < 0:
                break
    # greedy pruning: drop frequencies (smallest weight first, then largest r) while LP stays < 0
    if res.fun < 0:
        cur = [tr[j] for j in range(len(tr)) if res.x[j] > 1e-9]
        improved = True
        while improved and len(cur) > 1:
            improved = False
            r2, _ = search(N, k, tr=cur)
            order = sorted(range(len(cur)), key=lambda j: (r2.x[j], -cur[j][2]))
            for j in order:
                trial = cur[:j] + cur[j + 1:]
                r3, _ = search(N, k, tr=trial)
                if r3.fun < -1e-3:
                    cur = trial
                    improved = True
                    break
        res, tr = search(N, k, tr=cur)
    J = len(tr)
    print(f"N={N} k={k}: {J} candidate rational frequencies, LP value (normalized) = {res.fun:.6f}")
    if res.fun >= 0:
        print("no certificate in this frequency set")
        sys.exit(1)
    mu = res.x[:J]
    tau_f = res.x[J]
    sel = [j for j in range(J) if mu[j] > 1e-9]
    print("support:", [(tr[j], round(mu[j], 6)) for j in sel])
    # rationalize: choose integer m_j ~ K mu_j / r_j^(2N), τ ~ K τ_f
    trs = [tr[j] for j in sel]
    best = None
    for logK in range(6, 400, 2):
        K = 10 ** logK
        ms = [max(1, int(round(K * mu[j] * 10 ** 0))) for j in sel]
        # mu_j weights normalized cos ⇒ integer weight on T_j must be divided by r^(2N)
        # use common scale S = Π r_j^(2N): m_j = K mu_j S / r_j^(2N)
        S = 1
        for (p, q, r) in trs:
            S = S * r ** (2 * N) // math.gcd(S, r ** (2 * N))
        ms = [max(1, int(round(K * mu[j])) * (S // tr[j][2] ** (2 * N))) for j in sel]
        tau = int(math.floor(K * tau_f)) * S
        val, G = exact_check(N, k, trs, ms, tau)
        if val < 0:
            # try nearby tau for safety: exact optimum tau is one of the G(d) values
            cand = sorted(set(G[1:]))
            M = k * (k - 1) // 2
            def V(t):
                return k * G[0] + 2 * t * M + 2 * sum(max(g - t, 0) for g in G[1:])
            tbest = min(cand, key=V)
            if V(tbest) < val:
                tau, val = tbest, V(tbest)
            best = (logK, ms, tau, val, G)
            break
    if best is None:
        print("rationalization failed")
        sys.exit(1)
    logK, ms, tau, val, G = best
    print(f"exact integer certificate found (K=10^{logK}); value = {val} (< 0)")
    print(f"digits of G(0): {len(str(G[0]))}")
    with open(f"data/cert_N{N}_k{k}.txt", "w") as f:
        f.write(f"# Delsarte certificate N={N} k={k}: triples (p,q,r), multipliers m, tau; value={val}\n")
        f.write(f"triples = {trs}\n")
        f.write(f"mults = {ms}\n")
        f.write(f"tau = {tau}\n")
        f.write(f"value = {val}\n")
    print(f"triples = {trs}\nmults = {ms}\ntau = {tau}")
