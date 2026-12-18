#!/usr/bin/env python3
"""Search for witnesses to GrammarWeights.PruneBound using rational enclosures."""

import argparse
from fractions import Fraction
from math import isqrt


def power_bounds(weight, exponent):
    """Enclose a positive rational raised to a dyadic exponent in [0,1)."""
    if not (weight > 0 and 0 <= exponent < 1):
        raise ValueError("expected positive weight and exponent in [0,1)")
    bits = exponent.denominator.bit_length() - 1
    if exponent.denominator != 1 << bits:
        raise ValueError("expected a dyadic exponent")
    scale = 1 << 96
    lo = hi = Fraction(1)
    # From least to most significant bit, update the exponent to (e + bit)/2.
    for i in range(bits):
        factor = weight if (exponent.numerator >> i) & 1 else 1
        lo = Fraction(isqrt(int(lo * factor * scale**2)), scale)
        hi = Fraction(isqrt(int(hi * factor * scale**2)) + 1, scale)
    return lo, hi


def certificate(app, leaves, exponent):
    """Return a feasible (v, c) pair, or None if the grid search fails."""
    total = sum(leaves)
    k = leaves[1]
    a_lo, a_hi = power_bounds(app, exponent)
    k_lo, _ = power_bounds(k, exponent)
    leaf_hi = sum(power_bounds(w, exponent)[1] for w in leaves)
    # Include the strict witness used in CriticalityGap at exponent one.
    for i in range(1, 129):
        v = 2 * total + app * k * total * Fraction(i, 64)
        if v < leaf_hi:
            continue
        saving = a_lo**2 * k_lo * v - 2 * app**2 * k * total
        c = min(a_lo * v, saving / (a_hi * v))
        c = Fraction(c * 10**18 // 1, 10**18)
        if c >= 0 and leaf_hi + a_hi * v**2 <= v + c * (v - leaf_hi):
            return v, c
    return None


def search(app, leaves, bits):
    """Bisect heuristically. Only successful certificates imply bounds."""
    if len(leaves) != 3 or min(app, *leaves) <= 0 or 4 * app * sum(leaves) > 1:
        raise ValueError("expected positive SKJ weights with 4 app (S + K + J) <= 1")
    low, high = Fraction(0), Fraction(1)
    best = None
    for _ in range(bits):
        exponent = (low + high) / 2
        witness = certificate(app, leaves, exponent)
        if witness is None:
            low = exponent
        else:
            high = exponent
            best = (exponent, *witness)
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--app", type=Fraction, default=Fraction(1))
    parser.add_argument("--leaves", nargs=3, type=Fraction, metavar=("S", "K", "J"),
                        default=[Fraction(1, 12)] * 3)
    parser.add_argument("--bits", type=int, default=24)
    args = parser.parse_args()
    try:
        result = search(args.app, args.leaves, args.bits)
    except ValueError as exc:
        parser.error(str(exc))
    if result is None:
        parser.exit(1, "No witness found at this resolution.\n")
    s, v, c = result
    print(f"s = {s}, v = {v}, c = {c}")
    print(f"T_c >= {1 / s} (approximately {float(1 / s):.9f})")


if __name__ == "__main__":
    main()
