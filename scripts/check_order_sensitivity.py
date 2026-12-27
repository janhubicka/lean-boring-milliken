#!/usr/bin/env python3
"""Exhaustive check of the two-node ordered-safety counterexample in the manuscript TODO."""
from itertools import product

CHOICES = ((0, 1, 2), (0, 1))
PAIRS = {(0, 0), (0, 1), (1, 0), (2, 1)}


def allowed(partial):
    return any(all(value is None or value == full[i]
                   for i, value in enumerate(partial)) for full in PAIRS)


def safe_choices(order):
    partials = [f for f in product((None, *CHOICES[0]), (None, *CHOICES[1]))
                if allowed(f)]
    result = {}
    for pos, x in enumerate(order):
        for f in partials:
            if f[x] is not None:
                continue
            prefix = tuple(f[y] for y in order[:pos])
            good = {v for v in CHOICES[x]
                    if allowed(tuple(v if i == x else f[i] for i in range(2)))}
            key = (x, prefix)
            result[key] = result.get(key, set(CHOICES[x])) & good
    return result


def main():
    all_partials = list(product((None, *CHOICES[0]), (None, *CHOICES[1])))
    assert allowed((None, None))
    for f in all_partials:
        if allowed(f):
            for keep in product((False, True), repeat=2):
                assert allowed(tuple(value if keep[i] else None for i, value in enumerate(f)))
    forward = safe_choices((0, 1))
    reverse = safe_choices((1, 0))
    assert all(forward.values()), forward
    assert forward[(0, ())] == {0}
    assert forward[(1, (1,))] == {0}
    assert forward[(1, (2,))] == {1}
    assert reverse[(1, ())] == set(), reverse
    print('PASS: ordered safety holds forward and fails after reversing the nodes')


if __name__ == '__main__':
    main()
