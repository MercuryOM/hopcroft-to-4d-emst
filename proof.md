# A randomized reduction from planar point–line incidence to exact Euclidean MST in four dimensions

MercuryOM · Research draft v1.0

## 1. Statement

Given a list of points and a list of infinite lines in the real plane, **Hopcroft's problem** asks whether some input point lies on an input line. Write $n$ for the sum of the two list sizes. We also require the indices of one incident pair on a positive input.

**Theorem.** Suppose that on any list of $n$ labelled points in $\mathbb R^4$ an always-correct algorithm returns the edges of any Euclidean minimum spanning tree in worst-input expected time $T(n)$. There is a Las Vegas algorithm for Hopcroft's problem with the following guarantees:

- If $T(n)=O(n^\alpha\log^c(2n))$ for fixed $\alpha\ge1$ and $c\ge0$, the same bound holds for the reduction including the oracle calls.
- If $T(n)=o(n^{4/3})$, the total expected time is also $o(n^{4/3})$.

The same implications hold with a bichromatic closest-pair oracle or a decision oracle asking whether any red–blue distance is below 1 (alternatively, at most 1). The decision oracle need not produce a witness.

We use an exact real RAM with unit-cost arithmetic $(+,-,\times,/)$, comparisons, indexing and independent fair bits. The construction uses no rounding, minimum input separation or symbolic infinitesimals. Coincident sites retain their labels. We do not require the sum of Euclidean edge lengths as output. The analysis makes no bit-complexity claim.

## 2. An approximate encoding with a one-sided error

Scale every point by dividing by $1+\max_p(|p_x|+|p_y|)$ and divide each line's constant term by the same number. Handle an empty list immediately. All points now lie in the closed unit disk. For a line $\ell$ given by $A\cdot p+c=0$, put $N=A\cdot A>0$. Discard lines with $c^2>N$. For the remaining lines define

$$
u=A/\sqrt N,\quad h=c/\sqrt N,\quad
F(p,\ell)=2(u\cdot p+h)^2.
$$

Thus $F$ vanishes exactly at incidence. Write $Q(x,y)=(x^2-y^2,2xy)$. For $t>0$, lift the points and lines respectively to

$$
R_t(p)=(p,tQ(p)),\qquad
B_t(\ell)=\left(-2hu,\left(-\frac1{2t}+2th^2\right)Q(u)\right).
$$

The algorithm evaluates $hu=cA/N$, $h^2=c^2/N$, $Q(u)=Q(A)/N$ and $F=2(A\cdot p+c)^2/N$ directly. No square root is needed. Write $v=u\cdot p$. The first two coordinates contribute $\|p\|^2+4hv+4h^2$ to the squared distance. In the last two coordinates use $\|Q(u)\|=1$ and $Q(p)\cdot Q(u)=2v^2-\|p\|^2$. Collecting terms gives

$$
\|R_t(p)-B_t(\ell)\|^2-\frac1{4t^2}
= F(p,\ell)+t^2\|Q(p)-2h^2Q(u)\|^2.
$$

The remainder lies in $[0,9t^2]$ since $\|Q(p)\|\le1$ and $|h|\le1$. Even an incident pair can have positive remainder: take $(1,0)$ and $y=0$. A single closest pair need not witness an incidence.

## 3. A gap test

For a nonempty product block let $m$ be its minimum score $F$. Given $0<L\le1$, take $t=L/16$ and divide all lifted coordinates by

$$
r=\frac1{2t}+\frac{tL}{2},\qquad r^2-\frac1{4t^2}=\frac L2+\frac{t^2L^2}4.
$$

A hit at unit distance implies $m<L$. A miss implies $m\ge L/2-9t^2>L/4$. These implications hold for both choices of strictness. They are all that the recursion needs.

For a tree oracle, scan its red–blue edges and compare squared lengths. A shortest such edge realizes the minimum cross distance. Otherwise the tree path joining the endpoints of a minimum pair has a strictly longer cross edge, which could be replaced to reduce the weight. This argument also handles ties. Each test takes one call and linear overhead.

## 4. Turning gap tests into exact decisions

Return either a true incident pair or a positive lower bound at most 1 on every score in the block. Keep the normalization and score function fixed throughout.

~~~text
Solve(P, H):
    if either list is empty: return Bound(1)
    if min(|P|, |H|) < 32:
        scan all pairs, returning a witness if any score vanishes
        return Bound(min(1, minimum score))
    split each list into 32 nonempty groups, sizes differing by at most one
    L = 1
    for C in a fresh uniformly random order of the 1024 products:
        if GapTest(C, L) misses:
            L = L / 4
        else:
            z = Solve(C)
            if z is a witness: return z
            L = min(L, z.bound)
    return Bound(L)
~~~

After each completed iteration $L$ is positive and lower-bounds the scores of all processed pairs. The gap test preserves the invariant on a miss. On a hit the recursive contract suffices. The base case computes the score exactly. This proves correctness by induction. The lower bound can be arbitrarily pessimistic, which is harmless under the stated model.

Each recursive call is a **strict record minimum** among block minima: the current minimum is less than $L$, while every earlier minimum is at least $L$. The converse is unnecessary. Imagine the whole random order sampled before any tests. The probability that position $j$ is a strict minimum so far is at most $1/j$, including ties. Early termination only decreases the count. Hence the expected number of recursive calls is at most $H_{1024}<9$.

All child inputs have size at most $n/32+2\le n/16$. Use independent random bits for each invocation. With bars denoting nondecreasing worst-input envelopes, the expected cost obeys

$$
\overline S(n)\le O(n)+1024\,\overline T(\lfloor n/16\rfloor)+9\,\overline S(\lfloor n/16\rfloor).
$$

Uniform permutations of constant size cost constant expected time using rejection sampling. Alternatively sort independent 64-bit keys with deterministic tie-breaking. Conditional on no collision the order is uniform. The extra expected calls are at most $1024\binom{1024}{2}2^{-64}<1$, so 10 replaces 9 and the ordering step always terminates.

Summing by levels gives a geometric ratio at most $10/16$ for the first guarantee. For the second, the monotone envelope of an $o(n^{4/3})$ function is still $o(n^{4/3})$. Above any sufficiently large fixed cutoff the toll is at most $\varepsilon n^{4/3}$, giving total cost at most $\varepsilon n^{4/3}/(1-10/16^{4/3})$ there. The remaining fixed-size subproblems cost $O(n^{\log_{16}10})$ in expectation, with a constant depending on the cutoff. Letting $\varepsilon$ tend to zero proves the claim.

## Scope

The result transfers an algorithmic improvement **from** four-dimensional EMST **to** planar incidence detection. An unconditional time lower bound would require additional arguments. The [Chinese supplement](reduction.zh.md) discusses one-sided time guarantees and separated chains. Neither extension is needed above. See the [reference notes](README.md#references) for the context of the reduction.

