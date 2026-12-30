"""Axiom B of notes/two-rates.md under other assumptions on how an asset turns into power.

Prints the numbers of Section 4 of the note. Runs in about two seconds, needs no packages.
"""
from math import exp, log

from two_rates import drop


def best(A, w, options, th=1.0, beta=0.0, limit=1500):
    """The best release date (in stays) of an asset that is gone after one use.

    A = zeta*omega_H, w = omega_r, th = eta/zeta; options(K) is what the asset adds to the count if
    it is released after K stays; beta is the rate at which the count of the other options grows."""
    a, g = exp(-A), exp(-w)
    others = 1 / (1 - a)
    top = (0, -1.0)
    for K in range(limit):
        n = options(K)
        s = sum(g ** t * drop(others * exp(beta * t), n * a ** (K - t), th)
                for t in range(max(0, K - 400), K + 1))
        if s > top[1]:
            top = (K, s)
        elif K > 60 and s < top[1] / 5:
            break
    return top[0]


def growing(r, start):
    return lambda K: start * exp(r * K)


def accepted(A, w, beta, K, th=1.0):
    """The later loss that is accepted for one option after K stays (1 = all power for ever)."""
    a, g = exp(-A), exp(-w)
    others = 1 / (1 - a)
    return (1 - g) * sum(g ** (t - K) * drop(others * exp(beta * t), a ** (K - t), th)
                         for t in range(K))


if __name__ == '__main__':
    small = [10.0 ** -k for k in (1, 3, 5, 7)]
    print('other options that grow at the rate beta: zeta*omega_H = .2, omega_r = .1, r = .15')
    for th, betas in ((1.0, (0, .02, .03, .05)), (2.0, (.015, .02))):
        for b in betas:
            print('  eta/zeta', th, 'beta', b, 'omega_r + (1 + eta/zeta) beta =',
                  round(.1 + (1 + th) * b, 3),
                  [best(.2, .1, growing(.15, e), th, b) for e in small])
    print('both axioms at once: zeta*omega_H = .2, omega_r = .15, beta = .05')
    for r in (.15, .17, .19):
        print('  B, r =', r, [best(.2, .15, growing(r, e), 1.0, .05) for e in small])
    print('  A, accepted later loss', ['%.2g' % accepted(.2, .15, .05, K) for K in (10, 40, 160)])
    print('slow assets only: zeta*omega_H = .4, omega_r = .1')
    for r in (.05, .09, .1, .12):
        print('  r =', r, [best(.4, .1, growing(r, e)) for e in small])
    print('options that level off at 20, r = .15 at first: zeta*omega_H = .2, omega_r = .1')
    print('  ', [best(.2, .1, lambda K, e=e: 20 * (1 - exp(-e * exp(.15 * K) / 20)))
                 for e in small])
    print('large assets: stays per factor e of their size,',
          'and th/(omega_r + th*(zeta*omega_H - r))')
    for A, w, r, th in ((.2, .1, 0, 1.0), (.2, .4, 0, 1.0), (.2, .4, .1, 1.0), (.2, .1, 0, 2.0)):
        k = [best(A, w, growing(r, n), th) for n in (1e6, 1e12)]
        print('  ', A, w, r, th, round((k[1] - k[0]) / log(1e6), 2),
              round(th / (w + th * (A - r)), 2))
