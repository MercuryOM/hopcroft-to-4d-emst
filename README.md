# Hopcroft’s problem reduces to exact Euclidean MST in four dimensions

[Lean proof supplement](supplements/emst-lean/) for the ordinary four-dimensional EMST reduction in the v1.1 preprint. The formalization includes correctness and key expected-cost bounds. The random-bit and real-RAM implementation arguments remain on paper. The stronger variants are outside this verification.

**MercuryOM · v1.1-preprint · Research preprint material, not peer reviewed**

We reduce planar point-line incidence detection to exact Euclidean minimum spanning trees in four dimensions. The paper specifies the computation model, degeneracy handling and expected time transfer. The reduction alone gives no new general running-time exponent for either problem.

- EMST · [English paper](preprints/v1.1-preprint/emst.pdf) · [Source and reproducibility files](preprints/v1.1-preprint/EMST-source.zip)
- [SHA-256 checksums](preprints/v1.1-preprint/SHA256SUMS.txt)

AI systems contributed to mathematical exploration, implementation, drafting and internal checks. All rights reserved for original work.

---

## Earlier materials and version history

### Hopcroft’s problem reduces to exact Euclidean MST in four dimensions

**MercuryOM · Research draft v1.0 · 27 December 2026**

Given planar points and lines with arbitrary real coordinates, can we decide whether a point lies on a line? We give a randomized reduction to computing an exact Euclidean minimum spanning tree (EMST) in four dimensions. It also works with bichromatic closest pair or a fixed unit-distance threshold oracle.

**Consequence.** A Las Vegas algorithm for four-dimensional EMST with expected time $o(n^{4/3})$ would give the same asymptotic improvement for Hopcroft’s decision problem, including recovery of an incident pair. Near-linear expected time transfers as well. Here $n$ counts input objects. The reduction neither supplies a faster general EMST algorithm nor establishes an unconditional lower bound.

[English proof](proof.md) · [中文证明与加强项](reduction.zh.md) · [Independent finite checks](verify.py)

## Why the recursion matters

The four-dimensional lift encodes squared point–line distance with a small nonnegative error. Arbitrary real inputs need not have a known gap between zero and the smallest positive score. Instead of choosing a precision in advance, we maintain a certified positive lower bound for the blocks already examined. Only a block setting a strict new minimum can trigger recursion. Randomizing their order controls the expected cost even when the gap is tiny.

The main theorem uses an exact unit-cost real RAM. The optional separated-chain extension adds sorting time. The one-sided time discussion uses almost-sure termination. The theorem in English uses ordinary always-correct oracles with expected time bounds on all inputs.

## Reproduction

Use Python 3.10 or later with assertions enabled. Both scripts use only the standard library. Run in the directory containing this file.

~~~sh
python -B verify.py
python -B check.py
~~~

Compare with [verify.txt](verify.txt) and [check.txt](check.txt). The first script implements a separate check of the identity, threshold cases, small spanning trees, order statistics, chain geometry and recursive queries. The second includes exploratory stress tests on grids. The finite tests do not certify the asymptotic analysis. The file SHA256SUMS covers all other files in this snapshot.

## References

- [Chan and Zheng, Hopcroft’s Problem, Log-Star Shaving, 2D Fractional Cascading, and Decision Trees](https://arxiv.org/abs/2111.03744), especially Sections 4 and 6.3. The benchmark is the $O(n^{4/3})$ bound.
- [Erickson, On the Relative Complexities of Some Geometric Problems](https://jeffe.cs.illinois.edu/pubs/pdf/relative.pdf), Theorem 3.6 and Section 6. The lifting and the closest-pair connection provide context for this construction.
- [Gan and Tao, 2017](https://doi.org/10.1145/3083897), [author PDF](https://www.cse.cuhk.edu.hk/~taoyf/paper/tods17.pdf), Section 2.3, Lemma 2.6. The stated equal-radius hardness comparison starts at dimension five.
- [Cheng, Mo and Ding, Euclidean Minimum Spanning Trees in Three Dimensions in Near-Linear Time](https://arxiv.org/abs/2612.39536v1), Section 6 and Appendices C and H. Their preprint discusses the four-dimensional question. The main reduction here does not assume their three-dimensional algorithm.

## Status

The original argument received a separate internal AI-assisted review. The English exposition was prepared after that review. No external peer review, formal proof or priority certification is claimed. Generative AI contributed substantially to the derivation, review, programs and writing. All rights reserved for original contributions.
