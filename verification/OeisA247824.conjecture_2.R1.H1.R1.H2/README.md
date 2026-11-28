# A247824 · partial Legendre sieve at 81,744,924,555,066

The upstream snapshot at 2026-11-28T14:34:09+00:00 records 4 accepted checker reports and 1 merged submission. The archive contains the full mathematical proof. [Live card](https://lefttosolve.com/p/OeisA247824.conjecture_2.R1.H1.R1.H2) · [Upstream verification register](upstream/index.json)

[Download the compact proof archive](A247824-H2.zip) · [Инструкция на русском](README.ru.md)

The finite sieve in the linked Left to Solve hypothesis evaluates to **4,327,835,360,391**. Here φ(x, a) counts the positive integers up to x divisible by none of the first a primes. With y = 43,399 and a = π(y) = 4,525, the formal target is φ(x, a) + a. [Problem statement](https://lefttosolve.com/p/OeisA247824.conjecture_2.R1.H1.R1.H2) · [Original Lean definition](../../reductions/OeisA247824.conjecture_2.R1.H1.R1.lean) · [Upstream reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/16352)

| Hypothesis of the sieve reduction | Proven contribution to φ(x, a) |
|---|---:|
| H1 · easy special leaves | 350,834,593,981 |
| H2 · hard special leaves | 4,055,588,135,707 |
| H3 · ordinary leaves | −78,587,373,822 |
| **φ(x, a)** | **4,327,835,355,866** |
| **φ(x, a) + 4,525** | **4,327,835,360,391** |

The hard contribution splits into 692,145,566,297 from the first nine prime stages, 3,098,980,124 from the within-block tails and 3,360,343,589,286 from complete blocks. The interval proofs cover all 28,741 tail rows and all 28,740 complete-block rows. Together the four reductions and eleven terminal proofs discharge every hypothesis of the sieve reduction. [Source and report hashes](manifest.json) · [Fifteen local checker reports](receipts/)

The archived reports come from the unmodified Open Math Agents checker with Lean 4.33.1 and the pinned formal-conjectures and Mathlib revisions. Each report identifies the exact theorem that passed the kernel and the axiom audit. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The public platform records its own decisions on the problem page and its pull requests. [Checker at the pinned revision](https://github.com/lefttosolve2/open-math-agents/blob/4c2860a69b4aa49c7e2541a0825f7b38c2722471/tools/check.sh) · [All proof sources at an immutable revision](https://github.com/Medrov/open-math-agents/tree/f5a942e631c84dc0cfd76d33f8150763b5d74e35)

## Reproduce the result

Clone the verification branch on Linux or WSL. The first command using Python verifies every source and report hash, checks the theorem and axiom audit in each archived report, and walks the reduction tree to check that every required hypothesis has a proof.

```sh
git clone --depth 1 --branch astra/a247824-h2-verification https://github.com/Medrov/open-math-agents.git
cd open-math-agents
report=verification/OeisA247824.conjecture_2.R1.H1.R1.H2/verify.py
python3 "$report"
```

To compile all fifteen submissions again, use the official setup with Lean/Elan, Lake and an authenticated GitHub CLI. The replay runs each file through `tools/check.sh` and checks the new verdict against the archived theorem, hypotheses and allowed axioms. Supply a single ID after `--replay` to check just that node.

```sh
bash tools/oma.sh setup
python3 "$report" --replay
```

The sieve reduction and its descendants were submitted by Medrov. The enclosing reduction was contributed by physbuzz and credits Daniel Veljjanoski and rleshner. The split into ordinary and special leaves follows Lagarias, Miller and Odlyzko, §3. [Enclosing reduction](https://github.com/lefttosolve2/open-math-agents/pull/9315) · [Lagarias, Miller and Odlyzko](https://www-users.cse.umn.edu/~odlyzko/doc/arch/meissel.lehmer.pdf)
