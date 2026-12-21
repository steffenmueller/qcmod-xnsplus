"""Exact quartic geometry helpers for the N=13 menu previews."""
from exact_geometry import *

def trim(a):
    while a and a[-1] == 0:a.pop()
    return a

def gcd_poly(a,b,p):
    a,b=trim([x%p for x in a]),trim([x%p for x in b])
    while b:
        r=a[:]
        while len(r)>=len(b) and r:
            c=r[-1]*pow(b[-1],-1,p)%p;k=len(r)-len(b)
            for j,x in enumerate(b):r[j+k]=(r[j+k]-c*x)%p
            trim(r)
        a,b=b,r
    return [x*pow(a[-1],-1,p)%p for x in a] if a else []

def uni(f,p):
    a=[0]*(max((e[0] for e in f.t),default=0)+1)
    for e,c in f.t.items():a[e[0]]=c.numerator*pow(c.denominator,-1,p)%p
    return trim(a)

def smooth_certificate(F,disc,p):
    delta=uni(disc,p)
    assert len(delta)-1 == max(e[0] for e in disc.t)
    assert len(gcd_poly(delta,[(i*a)%p for i,a in enumerate(delta)][1:],p))==1
    t=Poly.var(0,1);one=Poly.scalar(1,1);zero=Poly.scalar(0,1)
    top=uni(F.substitute([one,t,zero]),p)
    common=top
    for i in range(3):common=gcd_poly(common,uni(F.derivative(i).substitute([one,t,zero]),p),p)
    assert len(common)==1
    assert F.evaluate([0,1,0],p)!=0 or any(F.derivative(i).evaluate([0,1,0],p) for i in range(3))
    return {'status':'certified','method':'monic cubic with squarefree finite discriminant; projective infinity gradient gcd equals 1, including [0:1:0]',
            'finite_discriminant_mod_p':list(map(str,delta)), 'infinity_gradient_gcd':['1'],
            'claim':'Geometrically smooth proper quartic over F_p, hence already its normalization.',
            'scope':'Smoothness proved over algebraic closure, not just at enumerated F_p points.'}

def multiply_mod(a,b,p):
    c={}
    for e,x in a.items():
        for f,y in b.items():
            k=tuple(i+j for i,j in zip(e,f));c[k]=(c.get(k,0)+x*y)%p
    return {k:x for k,x in c.items() if x}

def hasse_witt(F,p):
    a={e:c.numerator*pow(c.denominator,-1,p)%p for e,c in F.t.items()}
    b={(0,0,0):1};k=p-1
    while k:
        if k&1:b=multiply_mod(b,a,p)
        k//=2
        if k:a=multiply_mod(a,a,p)
    interior=[(2,1,1),(1,2,1),(1,1,2)]
    M=[[b.get(tuple(p*x-y for x,y in zip(u,v)),0) for v in interior] for u in interior]
    A=[r[:] for r in M];rank=0
    for j in range(3):
        piv=next((i for i in range(rank,3) if A[i][j]),None)
        if piv is None:continue
        A[piv],A[rank]=A[rank],A[piv];z=pow(A[rank][j],-1,p);A[rank]=[x*z%p for x in A[rank]]
        for i in range(3):
            if i!=rank:
                z=A[i][j];A[i]=[(x-z*y)%p for x,y in zip(A[i],A[rank])]
        rank+=1
    return {'status':'certified','ordinary':rank==3,'hasse_witt_rank':rank,
            'matrix':[[str(x) for x in r] for r in M],
            'definition':'M_uv=coefficient of X^(p*u-v) in F^(p-1), positive exponent triples u,v summing to 4; transpose convention does not affect rank.',
            'basis_exponents':list(map(list,interior)),
            'claim':'Jacobian ordinary iff this Cartier/Hasse–Witt matrix has full rank.',
            'unit_root_splitting_available':rank==3,'splitting_matrix_stored':False}

def identifier(p,v):return f'nsplus13:p{p}:anchor-'+','.join(map(str,v))

def image(v,Hinv,p):
    z=[sum((c.numerator*pow(c.denominator,-1,p)%p)*a for c,a in zip(r,v))%p for r in Hinv]
    d=next(x for x in z if x);return tuple(x*pow(d,-1,p)%p for x in z)

def classify(q,v,p):
    if v[2]==0:return 'infinity',None
    x,y=(v[i]*pow(v[2],-1,p)%p for i in [0,1])
    return ('good_affine' if q.evaluate([x],p) else 'finite_bad_boundary'),[str(x),str(y)]
