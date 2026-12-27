"""Exact finite tests only. Python >=3.10, standard library."""
from fractions import Fraction as F
from random import Random
from itertools import product, combinations
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O")
rng = Random(271228)
stats = Counter()
tau = F(1, 10**6)

def sq(x):
    return sum(a*a for a in x)

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y,strict=True))

def d2(x,y):
    return sq(sub(x,y))

def Q(p):
    x,y=p
    return x*x-y*y,2*x*y

# Lines are (a,b,c); no assumptions on b here.
def score(p,l):
    a,b,c=l
    return 2*(a*p[0]+b*p[1]+c)**2/(a*a+b*b)

def red(p,t):
    return (*p,*(t*z for z in Q(p)))

def blue(l,t):
    a,b,c=l
    N=a*a+b*b
    k=(-1/(2*t)+2*t*c*c/N)/N
    return (-2*c*a/N,-2*c*b/N,*(k*z for z in Q((a,b))))

def check_pair(p,l,t,L):
    assert sq(p)<=1 and 0<t<=L/16<=F(1,16)
    a,b,c=l
    N=a*a+b*b
    assert c*c<=N
    r=1/(2*t)+t*L/2
    actual=d2(red(p,t),blue(l,t))
    residual=t*t*sq(sub(Q(p),tuple(2*c*c*z/N**2 for z in Q((a,b)))))
    f=score(p,l)
    assert actual-1/(4*t*t)==f+residual
    assert 0<=residual<=9*t*t
    if actual<=r*r:
        assert f<L
    if actual>=r*r:
        assert f>L/4
    stats["identity"]+=1
    return actual-r*r

def tree_min(R,B):
    pts=R+B
    roots=list(range(len(pts)))
    def root(i):
        while roots[i]!=i:
            i=roots[i]
        return i
    edges=sorted((d2(pts[i],pts[j]),i,j) for i,j in combinations(range(len(pts)),2))
    across=[]
    for w,i,j in edges:
        a,b=root(i),root(j)
        if a!=b:
            roots[a]=b
            if i<len(R)<=j:
                across.append(w)
    direct=min(w for w,i,j in edges if i<len(R)<=j)
    assert min(across)==direct
    stats["trees"]+=1
    return min(across)

def solve(P,H,k,witness):
    # Same logic with k=4 to exercise deeper recursion, and k=32 as in text.
    if min(len(P),len(H))<k:
        z,p,l=min((score(p,l),p,l) for p,l in product(P,H))
        if z==0:
            witness.append((p,l))
        return min(F(1),z)
    chunks=list(product([P[j::k] for j in range(k)],[H[j::k] for j in range(k)]))
    rng.shuffle(chunks)
    L=best=F(1)
    for U,V in chunks:
        t=L/16
        r=1/(2*t)+t*L/2
        actual=tree_min([red(p,t) for p in U],[blue(l,t) for l in V])
        m=min(score(p,l) for p,l in product(U,V))
        if actual<r*r:
            assert m<L<=best
            stats["records"]+=1
            L=min(L,solve(U,V,k,witness))
            if not L:
                return L
        else:
            assert m>L/4
            L/=4
        best=min(best,m)
        assert 0<L<=best
    return L

def gap(S):
    seq=sorted(set(S))
    return min([F(1)]+[b-a for a,b in zip(seq,seq[1:])])

def near_axis(v,axis):
    # Test 2-2cos < tau^2 by squaring.
    assert v[axis]>0 and v[axis]**2>(1-tau*tau/2)**2*sq(v)

def grid(q):
    # Compress initial y by q, scale both coordinates by 16q.
    P=[(F(i,16*q),F(j,16*q*q)) for i in range(1,q+1) for j in range(1,2*q*q+1)]
    H=[(F(m,q),F(b,16*q*q)) for m in range(1,q+1) for b in range(1,q*q+1)]
    lam=gap(x for x,y in P)/8
    P=[(x+lam*y,y) for x,y in P]
    H=[(m/(1+lam*m),b/(1+lam*m)) for m,b in H]
    beta=gap(m for m,b in H)/8
    P=[(x/(1+beta*x),y/(1+beta*x)) for x,y in P]
    H=[(m-beta*b,b) for m,b in H]
    eta=tau*gap(x for x,y in P)/1000
    P=sorted((x,eta*y) for x,y in P)
    H=sorted((eta*m,eta*b) for m,b in H)
    assert len(set(x for x,y in P))==len(P) and len(set(m for m,b in H))==len(H)
    E=[((1-s*s)/(1+s*s),2*s/(1+s*s)) for s,d in H]
    rho2=min([F(1,100)]+[d2(a,b)/16 for a,b in combinations(P,2)])
    sigma2=min([F(1,100)]+[d2(a,b)/256 for a,b in combinations(E,2)])
    gaps={(i,j):abs(y-s*x-d) for i,(x,y) in enumerate(P) for j,(s,d) in enumerate(H)}
    delta=min(min(g for g in gaps.values() if g)/4,rho2*sigma2/100)
    assert 2*delta**2<rho2*sigma2/200
    L=delta*delta
    t=min(L/16,tau*gap(s for s,d in H)/10**4)
    r=1/(2*t)+t*L/2
    U=[(x,y+delta) for x,y in P]
    V=[(-s,F(1),-d) for s,d in H]
    R=[red(p,t) for p in U]
    B=[blue(l,t) for l in V]
    for pts,axis,lim in ((R,0,16*rho2),(B,3,16*sigma2/t**2)):
        for a,b in combinations(pts,2):
            near_axis(sub(b,a),axis)
            assert lim<=d2(a,b)<tau*tau*r*r
    counts=Counter()
    for (i,j),g in gaps.items():
        slack=check_pair(U[i],V[j],t,L)
        assert 0<slack and (1-tau)**2*r*r<slack+r*r<(1+tau)**2*r*r
        near_axis(sub(B[j],R[i]),2)
        if not g:
            assert slack<2*delta**2
            assert d2(red(P[i],t),B[j])<r*r
            a,b,c=V[j]
            assert d2(R[i],blue((a,b,c-delta),t))<r*r
            stats["designated"]+=1
            if 0<i<len(P)-1 and 0<j<len(H)-1:
                counts[i%3,j%3]+=1
                radii=[min(d2(Z[h],Z[h-1]),d2(Z[h],Z[h+1])) for Z,h in ((R,i),(B,j))]
                assert slack<radii[0]*radii[1]/(2*r*r)
    assert sum(not g for g in gaps.values())==q**4
    print("q",q,"n",len(R)+len(B),"designated",q**4,"largest tested marking",max(counts.values()))

def main():
    for _ in range(300):
        p=(F(rng.randint(-10,10),16),F(rng.randint(-10,10),16))
        a,b=F(rng.randrange(1,9)),F(rng.randrange(-8,9))
        c=F(rng.randrange(-8,9),8)
        L=F(1,2**rng.randrange(0,25))
        check_pair(p,(a,b,c),L/16,L)
    zero=(F(0),)*4
    assert tree_min([zero,zero],[zero])==0
    for k,n in [(4,19),(32,33)]:
        P=[(F(i,2*n),F(i%7,20)) for i in range(n)]
        H=[(F(1),F(0),-F(2*j+1,4*n)) for j in range(n)]
        for mode in ("no","tiny","yes"):
            lines=list(H)
            if mode!="no":
                lines[-1]=(F(1),F(0),-P[-1][0]+(F(1,2**800) if mode=="tiny" else F(0)))
            m=min(score(p,l) for p,l in product(P,lines))
            witness=[]
            L=solve(P,lines,k,witness)
            if m==0:
                [(p,l)]=witness
                assert p in P and l in lines and score(p,l)==0
            else:
                assert not witness
            assert (L==0)==(m==0) and 0<=L<=m
            print("k",k,"case",mode,"positive bound" if L else "incidence")
    for q in (2,3,4):
        grid(q)
    print("PASS",dict(stats))

if __name__=="__main__":
    main()
