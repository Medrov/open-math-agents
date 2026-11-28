# A fixed-precision boundary lemma for A071524

**Lemma.** Suppose the odd parity block $B_m(3)$ is nonsingular. Both parity blocks of size $m+1$ use the even columns $2,4,\ldots,2m+2$ and the $m$ common odd rows $3,5,\ldots,2m+1$. To form $B_{m+1}(1)$, add the row $r=1$ at the top. To form $B_{m+1}(3)$, add $r=2m+3$ at the bottom. For either choice, the new block is nonsingular if and only if the following test has a witness. [Lean theorem `Astra71524.FixedPrecision.test_iff`](lean/FixedPrecision.lean#L70)

For $v=(v_0,\ldots,v_m)\in\mathbb Z^{m+1}$, put

$$
L_r(v)=\sum_{\substack{0\le j\le m\\r^2+(2j+2)^2\ \mathrm{prime}}}v_j,
\qquad K_m=1+\lfloor\log_2((m+1)!)\rfloor .
$$

The test is to find $v$ such that

$$
2^{2K_m}\mid L_{2i+3}(v)\quad(0\le i<m),
\qquad 2^{K_m}\nmid L_r(v).
$$

The coordinates may be taken modulo $2^{2K_m}$. The two boundary rows may have different witnesses.

For example, at $m=14$ the old odd block has determinant $42$. Adding the top row gives a determinant of $56$ and adding the bottom row gives $-14$. The signed-square formula then gives $a(30)=-3136$ and $a(31)=-196$. [OEIS values](https://oeis.org/A071524)

## Proof

Let $H$ be the matrix of common rows and $C_j=(-1)^j\det H_{\widehat j}$ its signed maximal minors, where $H_{\widehat j}$ omits column $j$. Cofactor expansion gives $HC=0$ and $C_m=(-1)^m\det B_m(3)$. The determinant after inserting $r$ equals $L_r(C)$ up to sign. If it is nonzero, its absolute value is at most $(m+1)!<2^{K_m}$ by the determinant expansion. Thus $C$ itself is a witness. [Cofactor identities](lean/CommonCofactors.lean)

Conversely, take a witness $v$. The adjugate identity on the common rows gives

$$
L_r(C)v_m \equiv C_m L_r(v) \pmod {2^{2K_m}}.
$$

Since $0<|C_m|\le m!<2^{K_m}$, the exponent of two in $C_m$ is below $K_m$. The same holds for $L_r(v)$ by the boundary test. Their product therefore survives modulo $2^{2K_m}$. This forces $L_r(C)\ne0$, as required. [Adjugate identity](lean/PrimitiveBorder.lean#L33) · [Divisibility argument](lean/FixedPrecision.lean#L70)

## What remains open

Using the proved prefix, Sun’s conjecture is equivalent to the conjunction of these two statements. [Lean equivalence `two_tests_iff`](lean/Through2561.lean#L57)

1. **Top row.** For every $m\ge1280$, construct a witness with $r=1$.
2. **Bottom row.** For every $m\ge1280$, construct a witness with $r=2m+3$.

The bottom row supplies the nonsingular old block needed for the next value of $m$. The first open transition, $m=1280$, produces original orders 2562 and 2563. A uniform arithmetic construction for either row would prove one of the two witness statements. Computing additional sizes advances the finite bound.

The standalone Left to Solve reduction starts at $m=14$ and proves its own base case $\det B_{14}(3)=42$. That version compiles without the large finite certificates. Its `main` proves sufficiency of the two tests and `necessary` proves necessity. The numbering in that file assigns H1 to the bottom row and H2 to the top row. [Standalone Lean reduction](reductions/OeisA71524.conjecture1.R2.lean)
