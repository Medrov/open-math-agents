"""Check the adjacent-element condition by deciding membership one index at a time."""


def adjacent_model(limit):
    # In an admissible state each five-bit lane holds a coefficient in 0..8.
    # Adding one new element raises any lane by at most two. The mask tests
    # for a coefficient of at least nine before another node may use the state.
    width = 5
    size = width * (limit + 1)
    modulus_mask = (1 << size) - 1
    units = modulus_mask // 31
    high_bits = 16 * units
    seed = sum(1 << (width * i) for i in range(6))
    visits = 0

    def visit(i, word, square, bits, run):
        nonlocal visits
        visits += 1
        if i > limit:
            return bits
        represented = (square >> (width * i)) & 31
        if represented and run != 1:
            witness = visit(i + 1, word, square, bits, 0)
            if witness is not None:
                return witness
        place = 1 << (width * i)
        new_square = (square + 2 * place * word + place * place) & modulus_mask
        if (new_square + 7 * units) & high_bits:
            return None
        return visit(i + 1, word + place, new_square, bits | (1 << i), min(2, run + 1))

    result = visit(6, seed, seed * seed, 63, 2)
    return result, visits


if __name__ == "__main__":
    for endpoint, expected in [(229, True), (230, False)]:
        witness, visits = adjacent_model(endpoint)
        assert (witness is not None) == expected
        print(endpoint, "SAT" if witness is not None else "UNSAT", visits)
