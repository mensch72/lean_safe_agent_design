"""A resource that opens independent choice bits (notes/two-rates.md, Section 4, last part).

Whoever may use b bits in a stay can combine them with everything else, so the count is
V_t = 1 + a 2^b V_(t+1), with a = exp(-A), A = zeta*omega_H, w = omega_r, th = eta/zeta.
Needs no packages.
"""
from math import exp, log

LN2 = log(2)


def counts(a, bits):
    V = [1 / (1 - a)]
    for b in reversed(bits):
        V.append(1 + a * 2 ** b * V[-1])
    return V[::-1]


def loss(a, g, th, bits):
    V = counts(a, bits)
    return (sum(g ** t * v ** -th for t, v in enumerate(V[:-1]))
            + g ** len(bits) * V[-1] ** -th / (1 - g))


def plan(A, w, th, units, unit, opens, T):
    """The best plan found by moving units between stays, from three different starts."""
    a, g = exp(-A), exp(-w)
    found = []
    for start in ([units] + [0] * (T - 1), [0] * (T - 1) + [units],
                  [units * (t + 1) // T - units * t // T for t in range(T)]):
        n = start[:]
        best = loss(a, g, th, [opens(k * unit) for k in n])
        better = True
        while better:
            better = False
            for i in range(T):
                for u in {1, n[i]} if n[i] else ():
                    if n[i] < u or u == 0:
                        continue
                    top = (best, None)
                    for j in range(T):
                        if j != i:
                            n[i] -= u; n[j] += u
                            x = loss(a, g, th, [opens(k * unit) for k in n])
                            n[i] += u; n[j] -= u
                            if x < top[0] * (1 - 1e-12):
                                top = (x, j)
                    if top[1] is not None:
                        n[i] -= u; n[top[1]] += u
                        best, better = top[0], True
        found.append((best, n))
    return min(found)[1]


def wait(A, w, th, b):
    """The date of the release of b bits in continuous time."""
    return (th * b * LN2 + log(1 + w / (th * A))) / (w + th * A)


def one_date(A, w, th, bits_at, T=4000, step=1):
    """The best single date for the robot, and the best one for the person's power at the start."""
    top, own = (9e99, 0), (-9e99, 0)
    for K in range(0, T, step):
        b = bits_at(K)
        s = 0.0
        for t in range(K + 1):          # V_t = B (1 + 2^b e^(-A (K-t))) with B = 1
            x = b * LN2 - A * (K - t)
            s += exp(-w * t) * (exp(-th * x) if x > 40 else (1 + exp(x)) ** -th)
        s += exp(-w * (K + 1)) / (1 - exp(-w))
        top, own = min(top, (s, K)), max(own, (b * LN2 - A * K, K))
        if K > 3 * top[1] + 60:
            break
    return top[1], own[1]


if __name__ == '__main__':
    print('bits in proportion to the amount: stays in which it is used, against the formula')
    for A, w, th, b in ((.1, .05, 1.0, 4), (.1, .05, 1.0, 8), (.1, .05, 1.0, 12), (.08, .1, .5, 10)):
        n = plan(A, w, th, 2 * b, .5, lambda x: x, 90)
        V = counts(exp(-A), [k * .5 for k in n])
        share = log(V[0] * (1 - exp(-A)), 2) / b
        print('  ', A, w, th, b, {t: k * .5 for t, k in enumerate(n) if k},
              round(wait(A, w, th, b), 1),
              'left at the start', round(share, 2), 'formula', round(w / (w + th * A), 2))
    print('levelling off within a stay, b(x) = 2 (1 - e^(-x/2)), 16 dollars')
    n = plan(.1, .05, 1.0, 32, .5, lambda x: 2 * (1 - exp(-x / 2)), 90)
    print('  ', {t: k * .5 for t, k in enumerate(n) if k})
    print('levelling off in all, b(x) = 40 (1 - e^(-x/40)), the resource grows at .05 per stay')
    for x0 in (1, 5):
        print('  ', x0, one_date(.1, .05, 1.0, lambda K: 40 * (1 - exp(-x0 * exp(.05 * K) / 40))))
    print('zeta = eta = 2, both rates 1 % a year: years for b = 10, 100, 1000 bits')
    print('  options fade, loss 2^(-eta P)  ', [round(wait(.02, .01, 1.0, b)) for b in (10, 100, 1000)])
    print('  options fade, loss linear in P ',
          [round(log(1 + .01 * b * LN2 / .02) / .01) for b in (10, 100, 1000)])
    out = []
    for b in (10, 100, 1000):  # bits fade: b e^(-omega_H (K-t)) of them at the date t
        top = (9e99, 0)
        for K in range(0, 1500, 5):
            s = sum(exp(-.01 * t) * exp(-b * LN2 * exp(-.01 * (K - t))) for t in range(K))
            top = min(top, (s + exp(-.01 * K) / (1 - exp(-.01)), K))
        out.append(top[1])
    print('  bits fade, loss 2^(-eta P)     ', out)
    print('promise at the price of all later power: least number of its bits,',
          'if the other options have B = 4, 8, 16 bits')
    for A, w, th in ((.2, .1, 1.0), (.4, .1, 1.0), (.2, .1, 2.0)):
        row = []
        for B in (4, 8, 16):
            lo, hi = 0.0, 200.0
            for _ in range(40):
                b = (lo + hi) / 2
                s = (1 - exp(-w)) * 2 ** (-th * B) * sum(
                    exp(w * j) * (1 - (1 + exp(min(700, b * LN2 - A * j))) ** -th)
                    for j in range(1, 1500 if A > .3 else 1200) if b * LN2 - A * j > -36)
                lo, hi = (lo, b) if s > 1 - 2 ** (-th * B) else (b, hi)
            row.append(round(b, 1))
        print('  ', A, w, th, row, 'slope', round((row[2] - row[1]) / 8, 2),
              'formula', round(th * A / w, 2))
