# Reproducing the results

## Read or check the modular archive

From this directory, run

~~~sh
python3 verify.py data
~~~

This uses the Python standard library. It checks the SHA-256 of the decompressed archive, every order from 29 to 200001 in sequence, primality of all four moduli and the range of each residue. It independently reconstructs the parity blocks and recomputes all 93 determinants for $29\le n\le121$. Each archive line contains `n p residue`. The residue is for $\det B_{\lfloor n/2\rfloor}(s)$, with $s=1$ for even $n$ and $s=3$ for odd $n$. [Computation report](computation/gpu-search/results-200001.json)

## Replay the Lean proofs

The bundle includes the Lean source of every local import and the generated certificate tables. The `lemma` check only needs the one reduction file. The `results` check builds the bundled local modules one at a time, runs Lean’s `leanchecker` on each, and prints the axioms of the public theorems. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. [Finite theorem](lean/Through2561.lean) · [Recorded certificate run](evidence/dyadic-run.json) · [Axiom reports for the public theorems](evidence/public-theorems.txt)

With Git, Python 3.9 or newer, and Lean’s `elan` toolchain manager installed, prepare the pinned upstream dependency. The following commands assume the package directory is the current directory and put formal-conjectures alongside it.

~~~sh
git clone https://github.com/google-deepmind/formal-conjectures.git ../formal-conjectures
git -C ../formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd ../formal-conjectures && lake exe cache get)
python3 verify.py lemma --fc ../formal-conjectures
python3 verify.py results --fc ../formal-conjectures
~~~

The scripts check the formal-conjectures revision, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean version 4.33.1. The full finite replay uses substantially more resources than the single-file lemma. In the recorded run some Lean modules took over ten minutes and individual elaborations used more than 10 GiB. On Windows the Python entry point is also usable as `python verify.py`. [Independent form of the reduction](reductions/OeisA71524.conjecture1.R2.lean)

## Recompute the large modular search

This optional computation uses C++17, NumPy, PyOpenCL and an OpenCL device. At the largest size the packed input takes 1,250,012,500 bytes on disk and the byte-valued matrix uses 10 GB on the device before temporary buffers. From the package directory on Linux, the following reproduces the second stage. It starts from the supplied checksummed residues through order 100001. [Prime-cell sieve](computation/gpu-search/prime_rows.cpp) · [Field elimination](computation/gpu-search/search_opencl.py) · [Combination of moduli](computation/gpu-search/cover_orders.py)

~~~sh
t=computation/gpu-search
mkdir -p run
c++ -O3 -std=c++17 "$t/prime_rows.cpp" -o run/prime_rows
run/prime_rows 100000 run/rows100000.bin
python3 "$t/cover_orders.py" run/rows100000.bin --input-size 100000 --out run/large
gzip -dc run/large/certificates-200001.txt.gz | sha256sum
~~~

The uncompressed SHA-256 is `e1676fd1ca87b0bae7ee9f7758f38384b2f25f3aa802af17326bf4a565f41b24`. To recompute the first stage as well, generate the 50,000-column input and run the main elimination with its default modulus 1,000,003.

~~~sh
run/prime_rows 50000 run/rows50000.bin
python3 "$t/search_opencl.py" run/rows50000.bin --input-size 50000 --size 50000 --out run/first
~~~
