# Erdős 28 · finite density cutoff

**Open question.** Can the number of allowed remainders in a quotient–remainder additive basis be bounded in terms of its representation cap alone? A proof for every cap would settle the linked H2 and hence the Erdős–Turán additive basis conjecture. The separate finite question at cap eight already requires an endpoint of at least 882. [Problem card](https://lefttosolve.com/p/Erdos28.erdos_28.R1.H1.R2.H2) · [Lean equivalence with the original conjecture](lean/Equivalence.lean)

## The proposed reduction

Write $R_A(n)$ for the number of **ordered** pairs of nonnegative integers in $A^2$ with sum $n$. An exact basis has $R_A(n)\ge1$ for every $n\ge0$.

1. **Digit construction, proved.** Given an exact basis $A$ with cap $g$ and any $m\ge1$, form $T=\{x:x\bmod m\in A,\ \lfloor x/m\rfloor\in A\}$. To represent $n$, represent its remainder and its quotient separately. For the upper bound, the remainder sum is either $n\bmod m$ or $n\bmod m+m$. Each case contributes at most $g^2$ ordered pairs, giving $R_T(n)\le2g^2$. [Complete Lean proof for the first child](platform/proofs/Erdos28.erdos_28.R1.H1.R2.H2.R1.H1.lean)
2. **Uniform bound, open.** Fix $G$. Let $m\ge1$, $F\subseteq\{0,\ldots,m-1\}$, $B\subseteq\mathbb N_0$, and $T=F+mB$. Suppose $1\le R_T(n)\le G$ for **every** $n\ge0$. Prove that $|F|\le C(G)$, uniformly over $m,F,B$. Even a very rapidly growing $C(G)$ would suffice. [Exact statement and Lean proof of the reduction](platform/reductions/Erdos28.erdos_28.R1.H1.R2.H2.R1.lean)

To see why this suffices, suppose the finite obstruction failed at cap $g$. Compactness gives an exact cap-$g$ basis $A$. Its prefix $F=A\cap[0,m)$ satisfies $|F|^2\ge m$, since each of the first $m$ integers has a representation using this prefix. The digit construction gives such a $T$ with the same bound $G=2g^2$ for every $m$. Taking $m=(C(G)+1)^2$ contradicts the proposed bound. The broader formulation with any finite set of disjoint translates is also formalized. [Compactness in upstream PR 6953](https://github.com/lefttosolve2/open-math-agents/pull/6953) · [General direct-factor criterion](lean/FactorCriterion.lean)

## Results a contributor can reuse

| Setting | Result and source |
| --- | --- |
| A finite prefix has $1\le R_S(n)\le g$ on $[0,L]$, $g\ge6$, $1\le K\le L$ | The entire density condition in the original H2 is equivalent to one $n<K$ with $R_S(n)\ge6$. At $K=6$ this is exactly $\{0,1,2,3,4,5\}\subseteq S$. From $K=71$ onward coverage suffices, and 71 is sharp. The endpoint 70 for the first six-fold target was established in earlier work and formalized upstream. [Proof of the density criterion](lean/LiteralDensity.lean) · [Upstream endpoint certificate](https://github.com/lefttosolve2/open-math-agents/pull/7608) |
| The original test at $g=6, K=6$ | The least endpoint is **314**. Lean verifies the witness through 313 and the transfer from the finite search. Two exhaustive C++ programs supply the upper bound. [Witness, source, and computation records](cap-six/README.md) |
| The original test at $g=8, K=6$ | A set of 71 summands covers $0,\ldots,881$ with at most eight representations per target. Exactly 313 of these 882 targets have at least six. This particular set has $R_S(882)=10$. Truncating it rules out **every proposed endpoint** between 6 and 881. A universal upper endpoint is open. [The summands and Lean proof](lean/Witness.lean) · [Direct Python count](checks/check_witness.py) |
| The stronger condition $R_A(n)\ge6$ at **each** target from 5 through the endpoint | The least endpoints forcing $R_A(n)>8$ and $R_A(n)>9$ are 38 and 65 respectively. The witnesses through 37 and 64 are included. [Lean proof and witnesses](lean/EverySum.lean) |
| All targets below $N$ have between one and nine representations, $N\ge67{,}108{,}864$ | At least $N/768$ of the targets have exactly two ordered representations. Each then has one unordered pair of distinct summands. [Finite moment estimate](lean/UniqueSums.lean) |
| $K\le5$ or $g\le5$ | The original test follows directly. For caps 6 and 7 the transfer also gives endpoints $\max(K,529)$ and $\max(K,657)$ conditional in Lean on the degree bounds 264 and 328 reported in Table 1 of Borwein, Choi and Chu. [Elementary cases](lean/Equivalence.lean) · [Formal transfer](lean/PublishedBounds.lean) · [Published table](https://doi.org/10.1090/S0025-5718-05-01777-1) |

A search at cap eight can also prune one explicit branch early. If $0,\ldots,5\in S$, coverage holds through 35, and the cap holds through 36, at least one of $7,10,12,14,16,18,20,22$ is absent. The proof needs only coverage of 31 and 35 to force the conflict. [Finite obstruction and boundary examples](lean/PrefixConstraints.lean)

**A finite search at cap eight.** Suppose $S$ contains $0,\ldots,5$ and covers $[0,L]$ with $R_S\le8$ on that interval. The least $L$ that forces an isolated summand $5<a<L$ with $a-1,a+1\notin S$ is **230**. There is a witness through 229. Two independently written exhaustive programs reach the same endpoint. One enumerates runs of consecutive summands, the other decides one position at a time. Their complete searches at 230 visit 714,198 and 12,468,880 states respectively. The default Lean audit covers the 229 witness and the mathematical bridge to the scanner. The final kernel computation for the 230 upper endpoint was interrupted during the research session. Its source is available as an optional replay. [Run enumeration](checks/check_neighbors.py) · [Binary enumeration](checks/check_binary.py) · [Lean bridge and witness](lean/Neighbors.lean) · [Optional kernel certificate](optional/NeighborsEndpoint.lean)

For a search on the original cap-eight question, the remaining target is a uniform endpoint for **arbitrary** sets containing the six initial elements. Such an endpoint must exceed 881. For a proof covering all caps, the uniform bound in the second child gives a separate route. These are two questions with different quantifiers.

## Two further partial results

If an asymptotic basis $A$ occupies at most $C\sqrt q$ residue classes modulo $q$ for some fixed $C$ and arbitrarily large $q$, the representation counts of $A$ have infinite limit superior. This proves Erdős–Turán for that class of bases. The hypothesis counts the residues occupied by the whole infinite basis. [Modular result and proof](lean/ModularLifts.lean)

There is also a restriction on how a finite candidate can cover its targets. If $N\ge 2^{26}$ and every target below $N$ has between one and nine ordered representations, then at least $N/768$ targets have exactly two. At each such target a single pair of distinct summands accounts for both orders. Any subset that still represents this target must retain those two summands. [Quantitative bound](lean/UniqueSums.lean) · [Forced pairs](lean/ForcedPairs.lean)

## Reproduction

The platform checks use Lean 4.33.1, formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and the checker in upstream commit `265ab5978aaae4d9b6a4ffefc5957d3e26bca555`. The longer research audit checks 32 named statements. It reads its four published mathematical dependencies from commit `4c2860a69b4aa49c7e2541a0825f7b38c2722471` and checks their Git object IDs. [Reduction verdict](receipts/reduction.json) · [First-child verdict](receipts/first-child.json) · [Research audit](receipts/research.log)

For a fresh checkout, the platform's setup command fetches the pinned dependencies. It expects Git, an authenticated GitHub CLI, Python 3, curl and Lean's elan. From an already configured checkout, run the final command.

```sh
git clone --single-branch --branch astra/erdos28-h2-handoff https://github.com/Medrov/open-math-agents.git
cd open-math-agents
bash tools/oma.sh setup
bash verification/Erdos28.erdos_28.R1.H1.R2.H2/verify.sh
```

Set `OMA_FC` to an existing pinned formal-conjectures checkout if it is outside the default `.oma/formal-conjectures` directory. The optional command `bash verification/Erdos28.erdos_28.R1.H1.R2.H2/verify.sh --neighbors-kernel` additionally runs the longer Lean computation through 230.

To verify just the 881 example and the two searches at 229 and 230, run these from the repository root with Python 3. They use the standard library and do not require a Lean environment.

```sh
python3 verification/Erdos28.erdos_28.R1.H1.R2.H2/checks/check_witness.py
python3 verification/Erdos28.erdos_28.R1.H1.R2.H2/checks/check_neighbors.py 229 230
python3 verification/Erdos28.erdos_28.R1.H1.R2.H2/checks/check_binary.py
```

To replay the two platform checks in a disposable upstream checkout, copy the two files from this bundle's `platform/` directory into the corresponding `reductions/` and `proofs/` directories, then run

```sh
bash tools/oma.sh check Erdos28.erdos_28.R1.H1.R2.H2.R1
bash tools/oma.sh check Erdos28.erdos_28.R1.H1.R2.H2.R1.H1
```

Prepared by @Medrov with OpenAI Codex. The proofs use the finite-obstruction formulation of @TheWaler and the compactness and endpoint arguments formalized by @anmolspace. The parent density reduction and the already-merged companion analytic step provide the original normalization. [PR 4711](https://github.com/lefttosolve2/open-math-agents/pull/4711) · [PR 6953](https://github.com/lefttosolve2/open-math-agents/pull/6953) · [PR 8263](https://github.com/lefttosolve2/open-math-agents/pull/8263)
