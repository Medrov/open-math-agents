# The exact endpoint for cap six and start six

The least $L\ge6$ in the original finite H2 with $g=K=6$ is **314**. At $N=6$, the density condition forces $R_S(5)=6$ and therefore all six initial summands $0,\ldots,5$. When $L\le314$, this one target already supplies every required density inequality.

For the lower bound, the 38 elements in `CapSixWitness.localDigits` have between one and six ordered representations at every target through 313. Truncation gives a witness for each smaller endpoint $L\ge6$. For the upper bound, both C++ programs in this directory exhaust the seeded subsets through 314. The first branches on the first uncovered sum. The second partitions the initial masks and propagates forced decisions. Both return an empty search at 314. The Lean theorem `least_of_bounded_search` takes this computation as an explicit mathematical hypothesis. [Witness and Lean transfer](../lean/CapSixWitness.lean) · [Full computation log and source digests](audit.log)

The lower-bound example consists of these 38 nonnegative integers.

```text
0, 1, 2, 3, 4, 5, 9, 10, 12, 21, 22, 28, 33, 37, 45, 51, 60, 67, 75,
82, 96, 104, 118, 131, 135, 144, 157, 170, 183, 196, 209, 222, 235,
249, 263, 281, 294, 307
```

Counting all ordered pairs gives 8, 125, 8, 101, 10 and 62 targets with one through six representations, respectively, on the interval from 0 through 313. At 314 this set has eleven representations.

To reproduce the upper bound with a C++17 compiler, run from this directory

```sh
g++ -O3 -std=c++17 -Wall -Wextra -pedantic verify.cpp -o /tmp/cap-six-primary
/tmp/cap-six-primary 314 314
g++ -O3 -std=c++17 -Wall -Wextra -pedantic verify_forcing.cpp -o /tmp/cap-six-forcing
/tmp/cap-six-forcing 314 314
```

Both searches exit with code 0 on exhaustion. Their recorded node counts were 1,423,470,889 and 854,816,623. The two arguments set the required coverage endpoint and the endpoint through which the representation cap is enforced. This case uses 314 for both.
