#!/usr/bin/env python3
"""Scan W(N) - (sqrt N + N^(1/4)) where W(N) = min_m max{k : k^2 m <= (N+m-1)(k+m-1)}.
Exhaustive for N <= 20000, then stride-997 sample up to 2e6 (m searched in [N^(3/4)/3, 3 N^(3/4)]).
Reproduces the PROOF_LOG Cycle-1 figure max ~ 0.4894 at N = 1867442."""
import math
def kmax(N,m):
    # largest k with k^2 m <= (N+m-1)(k+m-1): solve quadratic
    L=N+m-1
    k=int((L+math.sqrt(L*L+4*m*L*(m-1)))/(2*m))+2
    while k*k*m>L*(k+m-1): k-=1
    return k
def W(N):
    c=N**0.75; best=None
    for m in range(max(1,int(c/3)),int(3*c)+3):
        k=kmax(N,m)
        if best is None or k<best[0]: best=(k,m)
    return best
worst=-9;arg=None
import sys
for N in list(range(1,20001))+list(range(20001,2000000,997)):
    k,m=W(N); d=k-(math.sqrt(N)+N**0.25)
    if d>worst: worst,arg=d,(N,k,m)
    if N in (10,100,1000,10**4): print(N,k,m,round(d,3),flush=True)
print("max W-(sqrtN+N^1/4)",worst,arg)
