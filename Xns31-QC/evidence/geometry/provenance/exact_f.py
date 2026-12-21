#!/usr/bin/env python
"""exact_f.py -- EXACT proof that f(x,y) = 0 holds on X_ns^+(31), for the unipatch equation N31/unipatch/Xns31_p13_unipatch_f.m.
x = A/B, y = Qd/(den*G^2)  (A, B, G linear forms, Qd a quadratic form in the canonical coordinates).
Phi := B^34 (den G^2)^16 f(A/B, Qd/(den G^2)) is a polynomial of degree 66 in h_1..h_28, i.e. a holomorphic section of K^66 (degree 66*54 = 3564).
It is Q-rational, so it has the same order at the 15 conjugate cusps; if Phi/q^66 = O(q^238) (15*238 = 3570 > 3564) then Phi = 0."""
import sys, re, json, time; sys.path.insert(0, 'review'); sys.path.insert(0, 'nets')
from exactlib import Exact, S
from flint import fmpz_poly
import netlib as N
t0 = time.time(); T = 240; NEED = 238; X = Exact(T)
rr = json.load(open('unipatch/rred_CM-20.json')); cvec = [0, 0, 0, 2, 2, 1, 0]; den = int(rr['den'])
Lp, LPp = N.load('unipatch/pencil16_1.magma'); A_ = Lp[0]; B_ = [b - 2 * a for a, b in zip(Lp[0], LPp[0])]
assert rr['G'][0] == rr['G'][1]; G_ = rr['G'][0]
qv = [sum(c * int(b[k]) for c, b in zip(cvec, rr['basis'])) for k in range(81)]
src = open('unipatch/Xns31_p13_unipatch_f.m').read(); body = src[src.index('f:=') + 3:src.rindex(';')]
C = {}
for part in re.findall(r'\(((?:\(-?\d+\)\*x\^\d+\+?)+)\)\*y\^(\d+)', body):
    j = int(part[1])
    for c, i in re.findall(r'\((-?\d+)\)\*x\^(\d+)', part[0]): C[(int(i), j)] = int(c)
assert len(C) == body.count('*x^') and max(j for _, j in C) == 16 and all(i <= 34 - 2 * j for i, j in C), 'parse'
print('f: %d terms, max |coeff| %d bits' % (len(C), max(abs(c) for c in C.values()).bit_length()))
A = X.lin(A_); B = X.lin(B_); G = X.lin(G_); D = X.mul(G, G); Qd = X.quad(qv, rr['mons'])
print('orders (after the shift) of A, B, G at the cusp: %s %s %s  [%.1f s]' % (X.qorder(A), X.qorder(B), X.qorder(G), time.time() - t0), flush=True)
def phi(C):
    Ap = X.powers(A, 34); Bp = X.powers(B, 34); Qp = X.powers(Qd, 16); Dp = X.powers(D, 16)
    print('powers done, max bits %d  [%.1f s]' % (max(X.bits(Ap[34]), X.bits(Bp[34]), X.bits(Qp[16]), X.bits(Dp[16])), time.time() - t0), flush=True)
    Si = [X.mul(Ap[i], Bp[34 - i]) for i in range(35)]
    out = fmpz_poly([0])
    for j in range(17):
        Pj = fmpz_poly([0])
        for i in range(35):
            c = C.get((i, j), 0)
            if c: Pj += Si[i] * c
        out += X.mul(X.mul(Pj, Qp[j]), Dp[16 - j]) * den ** (16 - j)
    return out, Si, Qp, Dp
Phi, Si, Qp, Dp = phi(C)
o = X.qorder(Phi, NEED); print('Phi/q^66 : first non-vanishing q-coefficient below q^%d: %s   (max coefficient bits %d)  [%.1f s]' % (NEED, o, X.bits(Phi), time.time() - t0))
assert o is None
print('EXACT: Phi/q^66 = O(q^%d), 15*%d = %d > 3564 = deg K^66  ==>  f(x,y) = 0 on X_ns^+(31)   PROVED' % (NEED, NEED, 15 * NEED))
# negative control: change one coefficient by 1
(i, j) = (3, 5); Phi2 = Phi + X.mul(X.mul(Si[i], Qp[j]), Dp[16 - j]) * den ** (16 - j)
print('negative control (coefficient of x^%d y^%d increased by 1): order %s (a number = detected)' % (i, j, X.qorder(Phi2, NEED)))
