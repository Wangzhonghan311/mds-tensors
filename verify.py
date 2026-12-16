"""Exact small-box checks and a separate floating quadrature. Python 3, stdlib."""
from itertools import product, permutations
from math import comb, erfc, exp, pi, sqrt
from random import Random
from fractions import Fraction

# 4-site ternary code, coordinates of each word as forms on F_3^2.
M = ((1,0),(0,1),(1,1),(1,2))
words = {tuple((a*x+b*y)%3 for x,y in M) for a,b in product(range(3),repeat=2)}
dual = {v for v in product(range(3),repeat=4) if all(sum(i*j for i,j in zip(v,w))%3==0 for w in words)}
assert words == dual and len(words)==9
dim=range(4)
tiles=list(product(range(2),repeat=4))
def up(o,i):
    return tuple(z+int(j==i) for j,z in enumerate(o))
checks=sorted({up(o,i) for o in tiles for i in dim})
ports={(up(o,i),i):o for o in tiles for i in dim}
external=[(y,i) for y in checks for i in dim if (y,i) not in ports]
assert (len(tiles),len(checks),len(ports),len(external))==(16,47,64,124)

def rank(rows,n):
    # Sparse elimination of congruences in F_3.
    pivots={}
    for raw in rows:
        row={k:v%3 for k,v in raw.items() if v%3}
        while row:
            col=min(row)
            if col not in pivots:
                v=row[col]
                pivots[col]={k:(v*c)%3 for k,c in row.items()}
                break
            v=row[col]
            for k,c in pivots[col].items():
                w=(row.get(k,0)-v*c)%3
                if not w: row.pop(k,None)
                else: row[k]=w
    assert len(pivots)<=n
    return len(pivots)

T={o:2*k for k,o in enumerate(tiles)}
P={y:2*(k+len(tiles)) for k,y in enumerate(checks)}
n=2*(len(tiles)+len(checks))
def rows_for(scales):
    # Each internal port imposes one equality, with independent affine relabeling.
    # Additive shifts alter only RHS. Every permutation on F_3 is affine.
    rows=[]
    for ((y,i),o),s in zip(ports.items(),scales):
        a,b=M[i]
        rows.append({T[o]:s*a,T[o]+1:s*b,P[y]:-a,P[y]+1:-b})
    return rows
def boundary(order):
    return [{P[y]:M[i][0],P[y]+1:M[i][1]} for y,i in external if i in order[2:]]
rng=Random(1217)
for trial in range(17):
    scales=[1 if trial==0 else rng.choice((1,2)) for _ in ports]
    rows=rows_for(scales)
    for perm in permutations(dim):
        ext=boundary(perm)
        assert len(ext)==62 and len(rows)+len(ext)==n
        assert rank(rows+ext,n)==n
assert rank(rows+ext[:-1]+[ext[0]],n)==125
print("F3: tiles 16, checks 47, internal 64, external 124, inputs 62")
print("full rank 126/126 in 24 orders x (1 identity + 16 seeded twists) = 408/408; duplicate-input control rank 125")

# Contract two tensors along TWO q=2 internal legs. External dimension 2 each.
A=[(1,2,0,-1),(3,4,-1,1)]
B=[(2,0,1,3),(-1,2,2,-1)]
def norm2(A):return sum(x*x for a in A for x in a)
ops=list(product(range(2),(-1,1),(-1,1)))
def contract(f,g):
    return [[sum(a[2*i+j]*f[i+1]*g[j+1]*b[2*(i^f[0])+(j^g[0])]
            for i,j in product(range(2),repeat=2)) for b in B] for a in A]
avg=Fraction(sum(norm2(contract(f,g)) for f,g in product(ops,repeat=2)),len(ops)**2)
expected=Fraction(norm2(A)*norm2(B),4)
assert avg==expected
plain=Fraction(sum(norm2(contract(f,g)) for f,g in product([o for o in ops if o[1:]==(1,1)],repeat=2)),4)
assert plain!=avg
print("signed second moment 64/64 enumerated, mean =",avg,"formula =",expected,"unsigned control =",plain)

# Upper-half sum via a beta integral in normal coordinates, Simpson, [-10,10].
def w(m,n):
    h=10/n
    r=m//2
    def f(i):
        z=i*h
        v=erfc(z/sqrt(2))/2
        return exp(-z*z)*(4*v*(1-v))**(r-1)
    invbeta=r*comb(2*r,r)/2**(2*r-1)
    return m/sqrt(pi)*invbeta*h/3*sum((1 if i in (0,n) else 2 if i%2==0 else 4)*f(i) for i in range(n+1))
print("m  W_m   upper   ratio_lo   ratio_hi")
for m in (2,4,6,8,16,32,64,128,512):
    a=w(m,8192)
    upper=sqrt(comb(m,2))
    assert abs(w(m,4096)-a)<1e-9
    assert (m==2 and abs(a-1)<1e-12) or a<upper
    print(m,*(f"{v:.9f}"for v in (a,upper,a/(m-1),upper/(m-1))))
