"""Independent nearest-neighbour search by maximal runs; Python 3.10+."""

import sys


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def search(limit):
    if limit < 11:
        raise ValueError("the maximal-run bounds below start at limit 11")
    targets = (1 << (limit + 1)) - 1
    nodes = 0
    uncovered_cuts = 0

    def add(old, rows, x):
        # Each previously chosen y, and x itself, gives one new unordered pair.
        once, twice, three, four = rows
        new = ((old | (1 << x)) << x) & targets
        if four & new:
            return None
        updated = (once | new, twice | (once & new),
                   three | (twice & new), four | (three & new))
        return old | (1 << x), updated

    def visit(start, old, rows):
        nonlocal nodes, uncovered_cuts
        nodes += 1
        once, _, three, four = rows
        holes = targets ^ once
        if not holes:
            return old
        first_hole = (holes & -holes).bit_length() - 1
        if first_hole < start:
            return None

        # A new run starts at least two positions beyond the rightmost old
        # point. Its three internal pair sums exceed all old-plus-new sums.
        bad_single = 0
        for a in positions(old):
            bad_single |= four >> a
        bad_pair = bad_single | (bad_single >> 1)
        for right in positions(old & (old << 1)):
            bad_pair |= three >> right
        pair_starts = ~bad_pair & ((1 << limit) - (1 << min(start, limit)))
        available = pair_starts | (pair_starts << 1)
        if start <= limit and not (bad_single >> limit & 1):
            available |= 1 << limit
        old_plus_new = 0
        for a in positions(old):
            old_plus_new |= available << a
        small_holes = holes & ((1 << min(2 * start, limit + 1)) - 1)
        if small_holes & ~old_plus_new:
            uncovered_cuts += 1
            return None

        # A terminal singleton is allowed to have a neighbour at limit+1.
        if first_hole == limit and start <= limit:
            terminal = add(old, rows, limit)
            if terminal is not None and terminal[1][0] == targets:
                return terminal[0]
        for x in positions(pair_starts & ((1 << (first_hole + 1)) - 1)):
            state = add(old, rows, x)
            assert state is not None
            for y in range(x + 1, min(limit, x + 3) + 1):
                state = add(*state, y)
                if state is None:
                    break
                result = visit(y + 2, *state)
                if result is not None:
                    return result
        return None

    old, rows = 0, (0, 0, 0, 0)
    for x in range(6):
        old, rows = add(old, rows, x)
    result = None
    for initial_length in range(6, 9):
        result = visit(initial_length + 1, old, rows)
        if result is not None or initial_length == 8:
            break
        old, rows = add(old, rows, initial_length)
    found = list(positions(result)) if result is not None else None
    return found, nodes, uncovered_cuts


if __name__ == "__main__":
    for endpoint in (map(int, sys.argv[1:]) if sys.argv[1:] else (229, 230)):
        witness, nodes, cuts = search(endpoint)
        print(endpoint, "SAT" if witness is not None else "UNSAT", nodes, cuts)
        if witness is not None:
            print(witness)
