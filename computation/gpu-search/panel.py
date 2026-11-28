"""Integer panel factorization and independent leading-minor reference data."""
import gzip
from pathlib import Path

import numpy as np


REFERENCE = Path(__file__).resolve().parents[1] / 'block-residues.txt.gz'


def panel_factor(square, p, start, seed, allow_later_swaps=False):
    """Factor a diagonal panel, retaining the exact prefix range affected by each exchange."""
    height,n = square.shape
    permutation = np.arange(height)
    signed_pivots = []
    affected = set()
    for k in range(n):
        swapped = False
        if square[k, k] == 0 and (start+k < seed or allow_later_swaps):
            stop = height if allow_later_swaps else min(height, seed-start)
            candidates = np.flatnonzero(square[k+1:stop, k])
            if len(candidates):
                j = k+1+int(candidates[0])
                square[[k, j]] = square[[j, k]]
                permutation[[k, j]] = permutation[[j, k]]
                affected.update(range(start+k+1,start+j+1))
                swapped = True
        pivot = int(square[k, k])
        if not pivot:
            raise ArithmeticError(f'Zero modular pivot at block size {start+k+1}, modulus {p}')
        signed_pivots.append(-pivot if swapped else pivot)
        column = (square[k+1:, k] * pow(pivot, -1, p)) % p
        square[k+1:, k] = column
        square[k+1:, k+1:] = (square[k+1:, k+1:] - column[:, None]*square[k, k+1:]) % p
    lower_inverse = np.eye(n, dtype=np.int64)
    for i in range(1, n):
        lower_inverse[i, :i] = -(square[i, :i] @ lower_inverse[:i, :i]) % p
    upper_inverse = np.zeros((n, n), dtype=np.int64)
    for i in reversed(range(n)):
        inv = pow(int(square[i, i]), -1, p)
        upper_inverse[i, i] = inv
        partial = (square[i, i+1:] @ upper_inverse[i+1:, i+1:]) % p
        upper_inverse[i, i+1:] = (-inv * partial) % p
    return permutation, signed_pivots, lower_inverse, upper_inverse, affected


def reference_for(prime, parity, size):
    if prime != 1000003:
        return {}
    with gzip.open(REFERENCE, 'rt') as stream:
        values = (map(int, line.split()) for line in stream)
        return {order: residue for order, residue in values if order % 2 == parity and order//2 <= size}


