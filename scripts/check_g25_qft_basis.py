"""Numerical check of the proposed G25 measurement-basis contract.

This is NOT a Lean proof or a simulation of the measured adder implementation.
It checks the phase convention by explicitly shifting the gradient register,
then applying each Hadamard and projecting onto the declared record bit.
The adder's coherent modulo-addition contract is assumed in this experiment.
"""
import json
import numpy as np


def phase(w, g, r, x):
    return sum(((x >> (w - 1 - u)) & 1) *
               (((r >> u) & 1) * 2**(g - 1) +
                sum(((r >> (u - d)) & 1) * 2**(g - d - 1)
                    for d in range(1, min(g, u + 1))))
               for u in range(w))


def check(w, g, r):
    data = np.exp(-2j * np.pi * np.array([phase(w, g, r, x)
                                        for x in range(2**w)]) / 2**g) / np.sqrt(2**w)
    gradient = np.exp(-2j * np.pi * np.arange(2**g) / 2**g) / np.sqrt(2**g)
    state = data[:, None] * gradient[None, :]
    for u in range(w):
        bit = 1 << (w - 1 - u)
        amount = sum(((r >> (u - d)) & 1) * 2**(g - d - 1)
                     for d in range(1, min(g, u + 1)))
        # The controlled addition is a permutation of the gradient's basis labels.
        for x in range(2**w):
            if x & bit:
                state[x] = np.roll(state[x], amount)
        for x in range(2**w):
            if not x & bit:
                a, b = state[x].copy(), state[x | bit].copy()
                state[x], state[x | bit] = (a + b) / np.sqrt(2), (a - b) / np.sqrt(2)
        for x in range(2**w):
            if bool(x & bit) != bool((r >> u) & 1):
                state[x] = 0
    word = sum(((r >> u) & 1) << (w - 1 - u) for u in range(w))
    expected = np.zeros_like(state)
    expected[word] = gradient
    # Global phase does not affect the stated density operator.
    overlap = np.vdot(expected, state)
    return max(abs(1 - np.linalg.norm(state)**2),
               np.linalg.norm(state - overlap * expected))


worst = 0.0
cases = 0
for w in range(1, 7):
    for g in range(2, 7):
        for r in range(2**w):
            worst = max(worst, check(w, g, r))
            cases += 1
assert worst < 1e-10, worst
print(json.dumps({"cases": cases, "max_error": worst,
                  "scope": "gradient modular-addition abstraction; not a formal proof"}, indent=2))
