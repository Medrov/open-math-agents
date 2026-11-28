# Partial results on Sun’s prime-indicator determinant (OEIS A071524)

Let $M_n(i,j)=\mathbf 1_{\mathbb P}(i^2+j^2)$ for $1\le i,j\le n$, and let $a(n)=\det M_n$. Zhi-Wei Sun conjectured that $a(n)\ne0$ for every $n>28$. I am stopping my work on the general case here. The Lean sources, certificates and checks below are available to anyone continuing the problem. [OEIS entry](https://oeis.org/A071524) · [Left to Solve problem](https://lefttosolve.com/p/OeisA71524.conjecture1)

**Main lemma.** Two successive parity blocks share all but one row. If the previous odd block is nonsingular, each new determinant is nonzero exactly when an integer vector satisfies explicit congruences on the shared rows and on the chosen boundary row. This gives two separate existence questions starting at $m=1280$. [Lemma, proof and the two open questions](BOUNDARY-LEMMA.md)

| Citable result | What was established |
| --- | --- |
| [Finite nonvanishing theorem](#finite-nonvanishing) | Lean proves $a(n)\ne0$ for every $29\le n\le2561$. Both public branches hold for every $201\le m\le1280$. |
| [Two consecutive zeros force a third](#consecutive-zeros) | For every $n\ge2$, if $a(n-1)\ne0$ and $a(n)=a(n+1)=0$, then $a(n+2)=0$. |
| [Exact power of two at order 2555](#exact-power-of-two) | $2^{22}\mid a(2555)$ and $2^{23}\nmid a(2555)$. Lean gives exact exponents throughout $2306\le n\le2561$. |
| [Prime partner on every horizontal line](#prime-partners) | Either infinite parity branch, on its own, would imply that for each $y\ge1$ there is $1\le x\le y+1$ with $x^2+y^2$ prime. |
| [Modular computation through order 200001](#modular-data) | A separate computation records a prime modulus and a nonzero block determinant residue for each of 199,973 orders. |

## Finite nonvanishing

With zero-based block indices $0\le i,j<m$, write $B_m(s)_{ij}=\mathbf 1_{\mathbb P}((2i+s)^2+(2j+2)^2)$. The parity formulas are $a(2m)=(-1)^m\det(B_m(1))^2$ and $a(2m+1)=(-1)^m\det(B_m(3))^2$. Sun already recorded the signed-square property in the OEIS. The explicit blocks give Left to Solve its even and odd branches. The platform credits @gertjanvdgoot for the original finite step $29\le n\le401$. [Signed block formulas](lean/SignedBlocks.lean#L38) · [Merged parity reduction by @Medrov](https://github.com/lefttosolve2/open-math-agents/pull/14054) · [First accepted finite step](https://github.com/lefttosolve2/open-math-agents/pull/23619)

The theorem `Astra71524.Order2561.interval` covers all 2,533 orders from 29 to 2561. `public_branches` covers both parity blocks through size 1280. For every $n\ge29$, the known nonsingular leading minor also gives $\operatorname{rank}(M_n)\ge\min(n,2561)$. The next order outside the Lean interval is 2562. [Lean theorems](lean/Through2561.lean#L24) · [How to replay](REPRODUCE.md)

## Consecutive zeros

For this sequence a run of exactly two zeros immediately after a nonzero term is impossible. The theorem applies even below 29. Its proof uses the shared rows of the two parity blocks to carry a kernel vector into the next block. Isolated zeros are possible, as $a(27)=-36$, $a(28)=0$ and $a(29)=1764$ illustrate. [Lean theorem `third_zero`](lean/ConsecutiveZeros.lean#L93) · [Sequence values](https://oeis.org/A071524)

## Exact power of two

The last 128 transitions certify exact powers of two in both new block determinants. Their exponents double on passing to $a(n)$ by the signed-square formula. In particular, $a(2555)$ is nonzero but vanishes modulo every $2^k$ for $1\le k\le22$. This illustrates why a single parity bit can miss a nonsingular matrix. [Lean theorem `order_2555`](lean/Through2561.lean#L36) · [Table of block exponents](evidence/dyadic-orders.json)

## Prime partners

Suppose either branch holds for all $m\ge201$. Given $y\ge402$, one of $N=y,y+1$ has that branch’s parity. The matrix $M_N$ is nonsingular, so its $y$th column contains a 1. Its row index gives $1\le x\le y+1$ with $x^2+y^2$ prime. The finite proof and a direct small check cover the remaining heights. This would place a Gaussian prime on every horizontal line of positive integer height, as asked by Oliver Knill. This implication gives a number-theoretic target for anyone taking up even one branch. [Lean theorem `either_branch`](lean/BranchPartners.lean#L26) · [Knill, section on the Gaussian-prime frogger problem](https://people.math.harvard.edu/~knill/primes/papers/gaussian.pdf)

## Modular data

For every $29\le n\le200001$, the archive gives an original order, a prime and a nonzero residue of the corresponding parity-block determinant. The computation used finite-field elimination. The Lean interval above comes from a separate proof. The archive can be checked for coverage and compared against freshly constructed small matrices with Python. [Residue archive](computation/gpu-search/certificates-200001.txt.gz) · [Computation report](computation/gpu-search/results-200001.json) · [Reproduction instructions](REPRODUCE.md)

## Citing a result

For the interval, cite Medrov, *Partial results on Sun’s prime-indicator determinant (OEIS A071524)*, and the declaration `Astra71524.Order2561.interval`. For the main lemma use `Astra71524.FixedPrecision.test_iff`. A GitHub permalink to the relevant Lean file records the exact version. [Citation metadata](CITATION.cff)

The owner of this contribution is @Medrov. The proof work used Codex with `gpt-6.2-astra`, the pinned Lean statement from Google DeepMind’s formal-conjectures, and Mathlib. [Upstream formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/71524.lean)
