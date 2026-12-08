"""Literal small-instance controls for the two arithmetic routines in mixed-proof.txt."""

from itertools import product

from check_nonstar_two_zeros import feasible_cap
from mixed_orders import worst_num


def check_coin_intervals():
    checked = 0
    for counts in product(range(4), repeat=4):
        # Choose a count of each denomination independently.
        values = {sum(k << bit for bit, k in enumerate(choice))
                  for choice in product(*(range(m + 1) for m in counts))}
        largest = max(values)
        for low in range(largest + 1):
            expected = -1
            for high in range(low, largest + 1):
                if high in values:
                    expected = max(expected, high.bit_count())
                result = feasible_cap(counts, low, high)
                if max(-1, result) != expected:
                    raise AssertionError((counts, low, high, expected, result))
                checked += 1
        feasible_cap.cache_clear()
    return checked


def check_signed_numerators():
    checked = 0
    for length in range(1, 6):
        masks = [mask for mask in range(1 << length) if not mask & (mask << 1)]
        for weights in product(range(4), repeat=length):
            worst = 0
            for signs in product((-1, 1), repeat=length):
                exponents = [sum(w * s for bit, (w, s) in enumerate(zip(weights, signs))
                                 if mask & (1 << bit)) for mask in masks]
                # For sum 2^(-e), use the smallest common exponent of two
                # that clears every denominator before summing.
                scale = max(exponents)
                numerator = sum(1 << (scale - exp) for exp in exponents)
                worst = max(worst, numerator)
                checked += 1
            if worst_num(weights) != worst:
                raise AssertionError((weights, worst, worst_num(weights)))
    return checked


if __name__ == "__main__":
    counts = check_coin_intervals(), check_signed_numerators()
    if counts != (87296, 37448):
        raise AssertionError(counts)
    print(f"Verified {counts[0]} coin intervals and {counts[1]} signed words.")
