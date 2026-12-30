#!/usr/bin/env python3
"""Numerical evaluation of the proved formulas in TwoRatesChoice.lean.

The Lean file proves the regime conditions, feasibility, least-loss statements,
and strict mixing.  This script only evaluates the resulting real formulas.
"""
from fractions import Fraction
import math


def evaluate(name: str, a: Fraction, g: Fraction, x: Fraction) -> float:
    R = Fraction(1)
    theta = 1.0
    af, gf, xf, Rf = map(float, (a, g, x, R))

    hold_counts = (af * Rf, Rf)
    use_counts = (xf + af * (Rf - xf), Rf - xf)
    hold_loss = hold_counts[0] ** (-theta) + gf * hold_counts[1] ** (-theta)
    use_loss = use_counts[0] ** (-theta) + gf * use_counts[1] ** (-theta)
    hold_l = -math.log2(hold_loss)
    use_l = -math.log2(use_loss)

    # workedPar: beta=betaA=betaL=betaP=band=floor=scale=1, crit=0,
    # qH=qU=0, and reference r=softMax beta [hold,use] after.
    reference = math.log(math.exp(hold_l) + math.exp(use_l))
    weight = min(1.0, max(0.0, reference))
    penalty = 1.0 / max(reference, 1.0)
    hold_net = (-penalty * max(0.0, reference - hold_l)
                + (1.0 - weight) * hold_l)
    use_net = (-penalty * max(0.0, reference - use_l)
               + (1.0 - weight) * use_l)
    probability = math.exp(use_net) / (math.exp(hold_net) + math.exp(use_net))

    print(f"{name}: a+g*a^(theta+1) = {float(a + g * a * a):.12f}")
    print(f"  hold counts = {hold_counts}, use counts = {use_counts}")
    print(f"  losses = {hold_loss:.12f}, {use_loss:.12f}")
    print(f"  roundL = {hold_l:.12f}, {use_l:.12f}")
    print(f"  softMax reference = {reference:.12f}")
    print(f"  net scores = {hold_net:.12f}, {use_net:.12f}")
    print(f"  p(use) = {probability:.12f}; p(hold) = {1.0-probability:.12f}")
    return probability


ban_p = evaluate("ban", Fraction(3, 4), Fraction(3, 4), Fraction(1, 2))
no_ban_p = evaluate("no ban", Fraction(1, 2), Fraction(1, 2), Fraction(1, 3))
assert math.isclose(ban_p, 0.33483227122677545, rel_tol=0.0, abs_tol=1e-14)
assert math.isclose(no_ban_p, 0.5754215692022703, rel_tol=0.0, abs_tol=1e-14)
