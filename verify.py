"""Independent exact finite checks. Python 3.10+, no third-party packages."""
from fractions import Fraction as Q
from itertools import product, combinations, permutations
from collections import Counter
from random import Random
import json
if not __debug__: raise SystemExit('Assertions required')
rng=Random(10582341)
cnt=Counter()
def dot(a,b): return sum(x*y for x,y in zip(a,b,strict=True))
def sub(a,b): return tuple(x-y for x,y in zip(a,b,strict=True))
def mul(c,a): return tuple(c*x for x in a)
def norm(a): return dot(a,a)
def D(a,b):return norm(sub(a,b))
def sq(p):
    x,y=p
    return x*x-y*y,2*x*y
def F(p,l):
    a,b,c=l
    return Q(2*(a*p[0]+b*p[1]+c)**2,a*a+b*b)
def red(p,t,j=0):
    a,b=sq(p)
    return p+(t*(a+t*t*j),t*b)
def blue(l,t,j=0):
    a,b,c=l
    N=a*a+b*b
    return mul(Q(-2*c,N),(a,b))+mul((-1/(2*t)+t*(Q(2*c*c,N)+t*t*j))/N,sq((a,b)))
def scale(t,L):return 2*t/(1+t*t*L)
def check(p,l,L,t):
    a,b,c=l
    N=a*a+b*b
    assert t>0 and 16*t<=L<=1 and c*c<=N and norm(p)<=1
    f=F(p,l)
    e=norm(sub(sq(p),mul(Q(2*c*c,N*N),sq((a,b)))))
    d=D(red(p,t),blue(l,t))
    assert d==1/(4*t*t)+f+t*t*e and 0<=e<=9
    assert blue(l,t)==blue(mul(Q(-7,3),l),t)
    u=d*scale(t,L)**2
    for hit in [u<1,u<=1]:assert (f<L if hit else f>L/4)
    cnt['identity']+=1
    cnt['equal']+=u==1
    cnt['nonzero_strict_hit']+=0<f and u<1
    v=D(red(p,t,Q(1)),blue(l,t,Q(1,2)))*scale(t,L)**2
    assert (v>1 or f<L) and (v<1 or f>L/4)
    return u
def algebra():
    grid=[Q(x,2) for x in range(-2,3)]
    P=[p for p in product(grid,repeat=2) if norm(p)<=1]
    H=[(a,b,c) for a,b in product(range(-2,3),repeat=2) if a or b for c in grid if c*c<=a*a+b*b]
    for p,l,L in product(P,H,[Q(1),Q(1,9)]):check(p,l,L,L/16)
    assert check((0,0),(0,1,Q(1,2)),Q(1),Q(1,16))==1
    for k in [35,300,1024,4096]:
        eps=Q(1,2**k)
        line=(0,1,0)
        w=check((Q(1,2),0),line,Q(1),Q(1,16))
        x=check((0,eps),line,Q(1),Q(1,16))
        assert x<w<1 and F((0,eps),line)>0
        assert check((0,eps),line,eps**2,eps**2/16)>1
        cnt['false_nearest_examples']+=1
    t=Q(1,16)
    for j in range(4):
        for k in range(4):
            if k!=j:
                assert red((0,0),t,Q(j,4))!=red((0,0),t,Q(k,4))
                assert blue((0,1,0),t,Q(j,4))!=blue((0,1,0),t,Q(k,4))
def mst():
    def trees(V,n):
        edges=[(D(V[i],V[j]),i,j) for i,j in combinations(range(len(V)),2)]
        best=min(d for d,i,j in edges if i<n<=j)
        vals=[]
        for T in combinations(edges,len(V)-1):
            cc=list(range(len(V)))
            for d,i,j in T:
                a,b=cc[i],cc[j]
                if a==b:break
                cc=[b if x==a else x for x in cc]
            else:vals.append((sum(d for d,i,j in T),min(d for d,i,j in T if i<n<=j)))
        # Squared edge weights give the same family of minimizers by the MST cycle test.
        low=min(k for k,v in vals)
        for k,v in vals:
            if k==low:assert v==best;cnt['optimal_trees']+=1
        cnt['trees']+=len(vals)
    t=Q(1,16)
    for P,H in [([(0,0)]*3,[(1,0,0),(-3,0,0)]), ([(0,0),(0,1),(0,-1)],[(1,0,0),(0,1,0)]), ([(1,0),(-1,0)],[(0,1,0),(1,0,0),(-1,0,0)])]:
        trees([red(p,t) for p in P]+[blue(l,t) for l in H],len(P))
    trees([(0,0),(0,0),(1,0),(1,0),(0,0)],2)
def gap(S):
    s=sorted(set(S))
    return min([Q(1)]+[y-x for x,y in zip(s,s[1:])])
def direction(v,k,tau):
    assert v[k]>0 and 4*v[k]**2>(2-tau**2)**2*norm(v)
    cnt['directions']+=1
def chain(P,H,tau,L):
    for vert in [True,False]:
        lines=[(b,a,c) if vert else (a,b,c) for a,b,c in H if (abs(a)>abs(b))==vert]
        if not lines:continue
        points=[(y,x) if vert else (x,y) for x,y in sorted(set(P))]
        eq=sorted(set((Q(-a,b),Q(-c,b)) for a,b,c in lines))
        C=8*max([1]+[abs(x) for p in points for x in p]+[abs(b) for m,b in eq])
        pp=[mul(Q(1,C),p) for p in points]
        la=gap(x for x,y in pp)/8
        pp=[(x+la*y,y) for x,y in pp]
        mm=[(m/(1+la*m),b/C/(1+la*m)) for m,b in eq]
        be=gap(m for m,b in mm)/8
        pp=[mul(1/(1+be*x),(x,y)) for x,y in pp]
        et=tau*gap(x for x,y in pp)/1000
        pp=[(x,et*y) for x,y in pp]
        ll=[(et*(m-be*b),-1,et*b) for m,b in mm]
        for ((x,y),p),((m,b),l) in product(zip(points,pp),zip(eq,ll)):
            assert (y==m*x+b)==(F(p,l)==0)
            cnt['incidences_compared']+=1
        assert len(set(p[0] for p in pp))==len(pp)
        assert len(set(l[0] for l in ll))==len(ll)
        t=min(L/16,tau*gap(l[0] for l in ll)/10000)
        r=[mul(scale(t,L),red(p,t)) for p in sorted(pp)]
        b=[mul(scale(t,L),blue(l,t)) for l in sorted(ll)]
        for group,k in [(r,0),(b,3)]:
            for x,y in combinations(group,2):
                assert D(x,y)<tau*tau
                direction(sub(y,x),k,tau)
        for x,y in product(r,b):
            direction(sub(y,x),2,tau)
            assert (1-tau)**2<D(x,y)<(1+tau)**2 and D(x,y)>(20000*tau)**2
        cnt['chain_groups']+=1
def records():
    for n in [1,2,3,4,5,6]:
        for vals in [list(range(n)),[x//2 for x in range(n)],[3]*n]:
            tot=hits=0
            for perm in permutations(vals):
                tot+=1
                hits+=sum(j==0 or x<min(perm[:j]) for j,x in enumerate(perm))
            assert Q(hits,tot)<=sum(Q(1,k) for k in range(1,n+1))
            cnt['orders']+=tot
    for b,bound in [(32,9),(128,11)]:
        n=b*b
        assert sum((10**9+k-1)//k for k in range(1,n+1))+1 < bound*10**9
        assert Q(n*n*(n-1),2*2**64)<Q(1,1000)
    # Exhaustive abstract gap answers on four singleton children. Some may directly finish before a no.
    def play(v,L,seen):
        assert 0<L<=1 and all(x>=L for x in seen)
        if not v:cnt['completed_no']+=1;return
        x=v[0]
        if x>L/4:
            play(v[1:],L/4,seen+[x])
            play(v[1:],min(L,x),seen+[x])
        if x<L:
            assert all(x<y for y in seen)
            if x==0:cnt['completed_yes']+=1;return
            play(v[1:],min(L,x),seen+[x])
    for v in product(map(Q,[0,Q(1,64),Q(1,4),Q(1,2),1,2]),repeat=4):play(v,Q(1),[])
def solve(P,H,b,closed):
    def recurse(A,B):
        L=Q(1)
        if min(len(A),len(B))<b:
            for i,j in product(A,B):
                v=F(P[i],H[j])
                if not v:return (i,j)
                L=min(L,v)
            return L
        cells=list(product([A[k::b] for k in range(b)],[B[k::b] for k in range(b)]))
        rng.shuffle(cells)
        prev=[]
        for X,Y in cells:
            t=L/16
            u=min(D(red(P[i],t),blue(H[j],t)) for i,j in product(X,Y))*scale(t,L)**2
            m=min(F(P[i],H[j]) for i,j in product(X,Y))
            cnt['queries']+=1
            if u<1 or (closed and u==1):
                assert m<L and all(m<x for x in prev)
                v=recurse(X,Y)
                if isinstance(v,tuple):return v
                L=min(L,v)
            else:L/=4
            prev.append(m)
            assert 0<L<=min(prev)
        return L
    z=recurse(list(range(len(P))),list(range(len(H))))
    if isinstance(z,tuple): assert F(P[z[0]],H[z[1]])==0;cnt['witness']+=1
    else:assert 0<z<=min(F(p,l) for p,l in product(P,H));cnt['negative']+=1
algebra();mst();records()
for k in (2,22,150):
    e=Q(1,2**k)
    P=[(0,0),(0,e),(1,e),(e,0),(1,1),(1,1),(-1,-1),(2**k,1)]
    H=[(1,0,0),(2,0,2*e),(1,e,-1),(0,1,0),(0,-5,0),(0,1,e),(1,1,e),(e,1,1),(-1,1,0)]
    for tau in [Q(1,10**6),Q(1,10**20)]:
        chain(P,H,tau,e**3)
        chain([(0,0)],[(1,0,0)],tau,Q(1))
for b,n in [(2,10),(3,13),(32,33)]:
    for closed,yes in product([False,True],repeat=2):
        P=[(Q(i,3*n),0) for i in range(n)]
        H=[(0,1,Q(i+1,2*n)) for i in range(n+2)]
        if yes:H[-1]=(0,1,0)
        solve(P,H,b,closed)
print(json.dumps(dict(sorted(cnt.items())),indent=2))
