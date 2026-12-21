"""Small exact polynomial tools; no CAS, network, eval, or floating point.

Only the restricted arithmetic syntax in selected geometric Magma assignments
is parsed. This is not a Magma interpreter and cannot execute their code.
"""
import ast
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
import re
import sys

sys.setrecursionlimit(12000)


def rational(value):
    if isinstance(value, dict) and set(value) == {'numerator', 'denominator'}:
        if not all(isinstance(value[k], str) for k in value):
            raise ValueError('rational components must be integer strings')
        n, d = value['numerator'], value['denominator']
        if not re.fullmatch(r'-?\d+', n) or not re.fullmatch(r'\d+', d):
            raise ValueError('invalid exact rational')
        f = Fraction(int(n), int(d))
        if encode(f) != value:
            raise ValueError('rational must be reduced with positive denominator')
        return f
    if isinstance(value, str) and re.fullmatch(r'-?\d+', value):
        return Fraction(int(value))
    raise ValueError('use integer strings or reduced numerator/denominator strings')


def encode(f):
    if isinstance(f, (float, bool)):
        raise ValueError('inexact or boolean coordinate')
    f = Fraction(f)
    return {'numerator': str(f.numerator), 'denominator': str(f.denominator)}


def primitive_point(v):
    v = list(map(Fraction, v))
    if not any(v):
        raise ValueError('zero projective vector')
    d = lcm(*(a.denominator for a in v))
    z = [int(a*d) for a in v]
    g = reduce(gcd, z)
    z = [a//g for a in z]
    if next(a for a in z if a) < 0:
        z = [-a for a in z]
    return z


class Poly:
    def __init__(self, terms, n):
        self.n = n
        self.t = {tuple(e): Fraction(c) for e, c in terms.items() if c}

    @classmethod
    def scalar(cls, c, n):
        return cls({(0,)*n: c}, n)

    @classmethod
    def var(cls, i, n):
        return cls({tuple(int(j == i) for j in range(n)): 1}, n)

    def coerce(self, a):
        return a if isinstance(a, Poly) else Poly.scalar(a, self.n)

    def __add__(self, a):
        a = self.coerce(a)
        t = self.t.copy()
        for e, c in a.t.items():
            t[e] = t.get(e, 0)+c
        return Poly(t, self.n)

    __radd__ = __add__

    def __neg__(self):
        return Poly({e: -c for e, c in self.t.items()}, self.n)

    def __sub__(self, a):
        return self + -self.coerce(a)

    def __rsub__(self, a):
        return -self + a

    def __mul__(self, a):
        a = self.coerce(a)
        t = {}
        for e, c in self.t.items():
            for f, d in a.t.items():
                k = tuple(x+y for x, y in zip(e, f))
                t[k] = t.get(k, 0)+c*d
        return Poly(t, self.n)

    __rmul__ = __mul__

    def __truediv__(self, a):
        a = self.coerce(a)
        if any(any(e) for e in a.t):
            raise ValueError('nonconstant polynomial denominator')
        return self * (1/a.t.get((0,)*self.n, 0))

    def __pow__(self, k):
        if isinstance(k, Poly):
            k = k.t.get((0,)*k.n, 0)
        if int(k) != k or k < 0:
            raise ValueError('nonnegative integer exponent required')
        k = int(k)
        z, b = Poly.scalar(1, self.n), self
        while k:
            if k & 1:
                z = z*b
            k //= 2
            if k:
                b = b*b
        return z

    def evaluate(self, v, p=None):
        if p:
            return sum((c.numerator*pow(c.denominator, -1, p)
                        * reduce(lambda a, b: a*b % p,
                                 (pow(int(a), e, p) for a, e in zip(v, ex)), 1))
                       for ex, c in self.t.items()) % p
        # Integer projective membership is particularly common and needs no
        # Fraction conversions or exponentiation of the zero-exponent factors.
        return sum(c*reduce(lambda a, b: a*b,
                            (a**e for a, e in zip(v, ex) if e), 1)
                   for ex, c in self.t.items())

    def derivative(self, i):
        t = {}
        for e, c in self.t.items():
            if e[i]:
                f = list(e); f[i] -= 1
                t[tuple(f)] = c*e[i]
        return Poly(t, self.n)

    def substitute(self, v):
        return sum((c*reduce(lambda a, b: a*b,
                             (a**k for a, k in zip(v, e)), Poly.scalar(1, v[0].n))
                    for e, c in self.t.items()), Poly.scalar(0, v[0].n))

    def homogeneous(self, degree=None):
        degree = degree if degree is not None else max(map(sum, self.t), default=0)
        return Poly({e+(degree-sum(e),): c for e, c in self.t.items()}, self.n+1)

    def serial(self):
        return {'variables': self.n, 'terms': [
            {'exponents': list(e), 'coefficient': encode(c)} for e, c in sorted(self.t.items())]}

    @classmethod
    def from_serial(cls, data):
        return cls({tuple(t['exponents']): rational(t['coefficient']) for t in data['terms']}, data['variables'])


def expression(text, values):
    """Restricted expression evaluation in an explicitly supplied exact ring."""
    tree = ast.parse(text.strip().replace('^', '**'), mode='eval')
    def rec(n):
        if isinstance(n, ast.Constant) and type(n.value) is int:
            return Fraction(n.value)
        if isinstance(n, ast.Name) and n.id in values:
            return values[n.id]
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.USub, ast.UAdd)):
            a = rec(n.operand)
            return -a if isinstance(n.op, ast.USub) else a
        if isinstance(n, ast.BinOp):
            a, b = rec(n.left), rec(n.right)
            if isinstance(n.op, ast.Add): return a+b
            if isinstance(n.op, ast.Sub): return a-b
            if isinstance(n.op, ast.Mult): return a*b
            if isinstance(n.op, ast.Div): return a/b
            if isinstance(n.op, ast.Pow): return a**int(b)
        raise ValueError('unsupported geometric expression: '+ast.dump(n)[:150])
    return rec(tree.body)


def polynomial(text, names):
    n = len(names)
    # Accumulate expanded sums once instead of repeatedly copying an ever
    # growing coefficient dictionary for the large canonical quadric tables.
    tree = ast.parse(text.strip().replace('^', '**'), mode='eval').body
    pieces = []
    def split(node, sign=1):
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub)):
            split(node.left, sign)
            split(node.right, sign*(-1 if isinstance(node.op, ast.Sub) else 1))
        else:
            pieces.append((node, sign))
    split(tree)
    values = {s: Poly.var(i, n) for i, s in enumerate(names)}
    terms = {}
    for node, sign in pieces:
        value = expression(ast.unparse(node), values)
        value = value if isinstance(value, Poly) else Poly.scalar(value, n)
        for e,c in value.t.items():
            terms[e] = terms.get(e,0)+sign*c
    value = Poly(terms,n)
    return value if isinstance(value, Poly) else Poly.scalar(value, n)


def assignment(text, name):
    text = re.sub(r'//[^\n]*', '', text)
    return re.search(r'\b'+re.escape(name)+r'\s*:=\s*(.*?);', text, re.S).group(1).strip()


def cubic_discriminant(q):
    cs = [Poly({(e[0],): c for e, c in q.t.items() if e[1] == i}, 1) for i in range(4)]
    d, c, b, a = cs
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d


def matrix_inverse(a):
    n = len(a)
    b = [list(map(Fraction, row))+[Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(a)]
    for j in range(n):
        i = next(i for i in range(j, n) if b[i][j])
        b[i], b[j] = b[j], b[i]
        d = b[j][j]; b[j] = [x/d for x in b[j]]
        for i in range(n):
            if i != j and b[i][j]:
                d = b[i][j]; b[i] = [x-d*y for x, y in zip(b[i], b[j])]
    return [r[n:] for r in b]


def matvec(a, v):
    return [sum(x*y for x, y in zip(r, v)) for r in a]


def projective_points(p, n=3):
    """All normalized Fp projective vectors, first nonzero entry equal to one."""
    from itertools import product
    for i in range(n):
        for v in product(range(p), repeat=n-i-1):
            yield (0,)*i+(1,)+v


def reduce_projective(v, p):
    z = primitive_point(v)
    z = [a % p for a in z]
    a = next(a for a in z if a)
    return tuple(x*pow(a, -1, p) % p for x in z)
