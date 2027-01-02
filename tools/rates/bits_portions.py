"""Independent bits: is one date of use best, or use in portions? (notes/two-rates.md, Section 4)

Whoever may use b bits in a stay can combine them with everything else, so the count is
V_t = 1 + a 2^(b_t) V_(t+1), and the robot's loss is the sum of g^t V_t^(-th), th = eta/zeta.
The script prints
1. a small exact example for eta = 2 zeta in which two portions beat both single dates;
2. for random cases and several th, how often a search finds a plan better than every single date;
3. for a = 0.8 and g = 0.9 by when 10, 50 and 90 % of the bits are used in the best plan found.
Needs numpy. Runs for about a minute.
"""
from fractions import Fraction as F
from math import log
from time import time

import numpy as np


def losses(plans, a, g, th):
    """The loss of each row of bits; after the last stay nothing is left for ever."""
    K = plans.shape[1]
    lv = np.full(len(plans), -log(1 - a))
    L = g ** K / (1 - g) * np.exp(-th * lv)
    for t in range(K - 1, -1, -1):
        lv = np.logaddexp(0.0, log(a) + plans[:, t] * log(2) + lv)
        L = L + g ** t * np.exp(-th * lv)
    return L


def moves(p, amounts):
    """All plans in which an amount of bits goes from one stay to another."""
    out = []
    for i in np.nonzero(p > 1e-9)[0]:
        for x in {min(x, p[i]) for x in amounts(p[i])}:
            for j in range(len(p)):
                if j != i:
                    q = p.copy()
                    q[i] -= x
                    q[j] += x
                    out.append(q)
    return np.array(out)


def search(p, a, g, th, amounts, rounds):
    """Takes the best move as long as one helps."""
    l = losses(p[None], a, g, th)[0]
    for _ in range(rounds):
        Q = moves(p, amounts)
        lq = losses(Q, a, g, th)
        m = int(lq.argmin())
        if lq[m] >= l * (1 - 1e-12):
            break
        p, l = Q[m], lq[m]
    return p, l


def exact():
    a, g = F(1, 4), F(1, 3)

    def loss(x0, x1):
        v1 = 1 + a * x1
        v0 = 1 + a * x0 * v1
        return 1 / v0 ** 2 + g / v1 ** 2 + g ** 2

    print("1. a = 1/4, g = 1/3, eta = 2 zeta, four bits, two stays and a last moment (count 1):")
    for x0, x1, s in ((16, 1, "all in stay 1"), (1, 16, "all in stay 2"), (4, 4, "two in each")):
        print("   %-14s loss %s = %.4f" % (s, loss(x0, x1), float(loss(x0, x1))))


def random_cases(seconds):
    rng = np.random.default_rng(11)
    ths = [.1, .25, .5, .8, .95, 1, 1.05, 1.2, 1.5, 2, 4, 8]
    found = {h: [0, 0, 0.0] for h in ths}
    t0 = time()
    while time() - t0 < seconds:
        th = float(rng.choice(ths))
        K = int(rng.integers(2, 9))
        a, g = rng.uniform(.1, .99, 2)
        B = 10 ** rng.uniform(-1, 1.5)
        one = np.eye(K) * B
        l1 = losses(one, a, g, th)
        k = int(l1.argmin())
        shares = (1, .9, .75, .5, .25, .1, .03, .01, .003)
        best = min(search(p, a, g, th, lambda x: [f * x for f in shares], 25)[1]
                   for p in (one[k], rng.dirichlet(np.ones(K)) * B))
        r = found[th]
        r[0] += 1
        if best < l1[k] * (1 - 1e-10):
            r[1] += 1
            r[2] = max(r[2], 1 - best / l1[k])
    print("2. random cases:")
    for h in ths:
        print("   eta/zeta = %-5g %4d cases, portions better in %4d, loss lower by up to %4.1f %%"
              % (h, found[h][0], found[h][1], 100 * found[h][2]))


def growth(a=.8, g=.9):
    print("3. a = %g, g = %g:" % (a, g))
    for th in (1.0, 2.0, 4.0):
        for B in (4, 8, 16, 32):
            K = int(1.25 * th * B * log(2) / (-log(g) - th * log(a))) + 12
            one = np.eye(K) * B
            l1 = losses(one, a, g, th)
            k = int(l1.argmin())
            best = (one[k], l1[k])
            for p in (one[k], np.where(np.arange(K) <= k, B / (k + 1), 0.0)):
                for step in (1, .25, .06):
                    p, l = search(p, a, g, th, lambda x: [step], 120)
                if l < best[1]:
                    best = (p, l)
            cum = np.cumsum(best[0])
            q = [int(np.searchsorted(cum, f * B - 1e-9)) for f in (.1, .5, .9)]
            print("   eta/zeta = %g, %2d bits: best single date %2d; 10, 50, 90 %% used by %2d,"
                  " %2d, %2d; loss %4.1f %% lower" % (th, B, k, *q, 100 * (1 - best[1] / l1[k])))


if __name__ == "__main__":
    exact()
    random_cases(25)
    growth()
