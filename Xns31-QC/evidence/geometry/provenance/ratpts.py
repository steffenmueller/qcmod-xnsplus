#!/usr/bin/env python
"""ratpts.py -- the 8 rational CM points of X_ns^+(31) in the unipatch chart (x,y); exact; f(x,y) = 0 checked; residue disks mod 13."""
import sys, re, json; sys.path.insert(0, 'nets'); from fractions import Fraction as Fr
import netlib as N
rr = json.load(open('unipatch/rred_CM-20.json')); cvec = [0, 0, 0, 2, 2, 1, 0]; den = int(rr['den']); mons = rr['mons']
Lp, LPp = N.load('unipatch/pencil16_1.magma'); G_ = rr['G'][0]
qv = [sum(c * int(b[k]) for c, b in zip(cvec, rr['basis'])) for k in range(81)]
src = open('unipatch/Xns31_p13_unipatch_f.m').read(); body = src[src.index('f:=') + 3:src.rindex(';')]; C = {}
for part in re.findall(r'\(((?:\(-?\d+\)\*x\^\d+\+?)+)\)\*y\^(\d+)', body):
    for c, i in re.findall(r'\((-?\d+)\)\*x\^(\d+)', part[0]): C[(int(i), int(part[1]))] = int(c)
dot = lambda a, v: sum(x * y for x, y in zip(a, v))
pts = re.findall(r'<\s*(-\d+)\s*,\s*\[([^\]]*)\]\s*>', open('../canonical/cm/Xns31_rational_points.m').read()); out = []
for D, v in pts:
    v = [int(t) for t in v.split(',')]
    j = next(j for j in range(len(Lp)) if dot(Lp[j], v) or dot(LPp[j], v)); a = dot(Lp[j], v); b = dot(LPp[j], v) - 2 * dot(Lp[j], v)
    x16 = 'inf' if a == 0 else Fr(dot(LPp[j], v), a)
    if b == 0: print('D=%s: x = infinity' % D); continue
    x = Fr(a, b); g = dot(G_, v); qd = sum(c * v[m[0]] * v[m[1]] for c, m in zip(qv, mons))
    if g == 0: print('D=%s: G vanishes (x16=%s)' % (D, x16)); out.append((D, x16, x, None)); continue
    y = Fr(qd, den * g * g); val = sum(c * x ** i * y ** j for (i, j), c in C.items()); assert val == 0, D
    v13 = lambda t: (t.numerator * pow(t.denominator, -1, 13)) % 13 if t.denominator % 13 else 'non-integral'
    out.append((D, x16, x, y)); print('D=%-5s x16=%-7s x=%-9s y=%-28s  f(x,y)=0 exactly;  (x,y) mod 13 = (%s, %s)' % (D, x16, x, y, v13(x), v13(y)))
res = {(int(x.numerator * pow(x.denominator, -1, 13) % 13), int(y.numerator * pow(y.denominator, -1, 13) % 13)) for _, _, x, y in out if y is not None}
print('distinct residue disks among them:', len(res), 'of', len(out))
json.dump([[D, str(x16), str(x), str(y)] for D, x16, x, y in out], open('review/ratpts.json', 'w'))
