"""exactlib.py -- EXACT arithmetic with q-expansions of the canonical basis h_1..h_28 of X_ns^+(31) (coefficients in Z[zeta_31]^+).
A series is an fmpz_poly in one variable packing sum_n sum_k a[n][k] q^n z^k  (z = zeta, z-degree < 31, slot width S) -- no reduction modulo any prime.
All series are SHIFTED: a weight-2 form h (q-order >= 1) is stored as h/q.  Zero test: an element of Z[z]/(z^31-1) is 0 in Z[zeta] iff its 31 coefficients are equal."""
import json, numpy as np
from flint import fmpz_poly, fmpz
S = 64; P = 31
class Exact:
    def __init__(s, T, forms='../canonical/Xns31_forms.json'):
        s.T = T; d = json.load(open(forms)); assert d['precision'] >= T + 1 and d['p'] == 31
        s.h = []
        for q in d['qexp']:
            assert not any(q[0])
            A = np.zeros((T, S), dtype=object)
            for n in range(T):
                c = q[n + 1]
                for k in range(15):
                    if c[k]: A[n, k + 1] += int(c[k]); A[n, P - k - 1] += int(c[k])     # eta_{k+1} = z^{k+1} + z^{-(k+1)}
            s.h.append(fmpz_poly([int(x) for x in A.reshape(-1)]))
        s.one = fmpz_poly([1])
    def fold(s, p):
        c = p.coeffs(); n = s.T * S
        c = c[:n] + [fmpz(0)] * (n - len(c)); A = np.array(c, dtype=object).reshape(s.T, S)
        Z = np.zeros((s.T, S), dtype=object); Z[:, :P] = A[:, :P]; Z[:, :P - 1] += A[:, P:2 * P - 1]
        assert not A[:, 2 * P - 1:].any()
        return fmpz_poly([int(x) for x in Z.reshape(-1)])
    def mul(s, a, b): return s.fold(a.mul_low(b, s.T * S))
    def lin(s, v):
        out = fmpz_poly([0])
        for c, h in zip(v, s.h):
            if c: out += h * int(c)
        return out
    def quad(s, q, mons):           # sum_k q_k h_a h_b , grouped by a
        by = {}
        for c, (a, b) in zip(q, mons):
            if c: by.setdefault(a, {}); by[a][b] = by[a].get(b, 0) + int(c)
        out = fmpz_poly([0])
        for a, row in by.items():
            v = [0] * 28
            for b, c in row.items(): v[b] = c
            out += s.mul(s.h[a], s.lin(v))
        return out
    def powers(s, a, n):
        out = [s.one]
        for _ in range(n): out.append(s.mul(out[-1], a))
        return out
    def qorder(s, p, upto=None):
        """smallest n < upto with nonzero q^n coefficient in Z[zeta]; None if all vanish"""
        upto = upto or s.T; c = p.coeffs(); c = c + [fmpz(0)] * (s.T * S - len(c))
        for n in range(upto):
            row = c[n * S:n * S + P]
            if any(x != row[0] for x in row): return n
        return None
    def bits(s, p): return max((abs(int(x)).bit_length() for x in p.coeffs()), default=0)
