"""The numbers of notes/two-rates.md (about ten seconds; Python 3 without packages).

A = zeta*omega_H, w = omega_r, th = eta/zeta; one stay lasts 1 unless a time is named;
one person of weight 1, so the loss of a moment is c(V) = V**-th.
"""
from math import exp, expm1, log, log1p, log2


def drop(X, e, th):
    """c(X) - c(X + e), exact also for small e"""
    return -X ** -th * expm1(-th * log1p(e / X))


def accepted(a, g, th, K, Vx=1.0, Vy=2.0):
    """later loss that a promise may cost after a wait of K stays (1 = all power for ever)"""
    s, X, e = 0.0, Vx, Vy - Vx
    for j in range(1, K + 1):
        X, e = 1 + a * X, e * a
        s += g ** -j * drop(X, e, th)
    return (1 - g) * s


def release(A, w, r, eps, th=1.0):
    """best number of stays before an asset of size eps with the growth rate r is released"""
    a, g, B, best = exp(-A), exp(-w), 1 / (1 - exp(-A)), (0, -1.0)
    for K in range(3000):
        e = eps * exp(r * K)
        s = sum(g ** t * drop(B, e * a ** (K - t), th) for t in range(max(0, K - 400), K + 1))
        if s > best[1]:
            best = (K, s)
        elif K > 60 and s < best[1] / 5:
            break
    return best[0]


def bits(z, e, x):
    """bits held back for later if omega_H/omega_r = x"""
    return log2(1 + (z + e) * x) / z


def ban(z, e, wH, wr):
    """length of the ban at the start"""
    return log(1 + e / z + wr / (z * wH)) / (wr + e * wH)


def optimal(A, w, th, d=.002, T=60.0):
    """the plan of Theorem C: M/lambda before the end of the ban (at most 1) and after it (1)"""
    b, T0 = w / (1 + th), log(1 + th + w / A) / (w + th * A)
    lam, M, before, after = exp(-w * T0) * th / A, 0.0, [], []
    for i in range(int(T / d)):
        t = (i + .5) * d
        V = exp(A * (t - T0)) if t < T0 else exp(-b * (t - T0))
        M += d * (-A * M + exp(-w * t) * th * V ** (-th - 1))
        (before if t < T0 else after).append(M / lam)
    return max(before), min(after), max(after)


def best_in_rounds(A, w, th, N=60):
    """a best plan in rounds, found by descent: first uses, and V as a share of what is left"""
    a, g = exp(-A), exp(-w)
    n, step, V, D = [1 / N] * N, .05, None, None

    def value(n):
        v, Vs = 0.0, [0.0] * N
        for t in range(N - 1, -1, -1):
            v = Vs[t] = n[t] + a * v
        return Vs, sum(g ** t * Vs[t] ** -th for t in range(N))
    V, D = value(n)
    for _ in range(30000):
        M, G = 0.0, []
        for t in range(N):
            M = a * M + g ** t * th * V[t] ** (-th - 1)
            G.append(M)
        new = [x * exp(step * (y / max(G) - 1)) for x, y in zip(n, G)]
        new = [x / sum(new) for x in new]
        V1, D1 = value(new)
        if D1 <= D:
            n, V, D, step = new, V1, D1, min(step * 1.02, 5)
        else:
            step /= 2
        if step < 1e-9:
            break
    k = g ** (1 / (1 + th))
    share, formula = V[10] / sum(n[10:]), (1 - k) / (1 - a * k)
    return [round(x, 3) for x in n[:4]], round(share, 3), round(formula, 3)


if __name__ == '__main__':
    waits, sizes = (10, 40, 160, 640), [10.0 ** -k for k in range(1, 6)]
    print('A: later loss accepted, omega_r = .3, th = 1, K = 10, 40, 160, 640')
    for A in (.4, .3, .2):
        print('  zeta*omega_H =', A,
              ['%.2g' % accepted(exp(-A), exp(-.3), 1, K) for K in waits])
    print('A with m choices per stay, g = .9, K = 10, 40, 160, 640')
    for ma in (.5, .85, .95, 1.05, 1.2):
        print('  m*a =', ma, ['%.2g' % accepted(ma, .9, 1, K) for K in waits])
    print('B: best release after ... stays, eps = 1e-1 ... 1e-5')
    for A, w, r in ((.2, .1, .15), (.2, .1, .05), (.2, .2, .15)):
        print('  zeta*omega_H =', A, 'omega_r =', w, 'r =', r,
              [release(A, w, r, eps) for eps in sizes])
    print('C: M/lambda before the end of the ban at most, after it between')
    for A, w, th in ((.15, .1, 1.0), (.2, .1, 1.0), (.5, .1, 2.0), (.1, .3, .5)):
        print('  zeta*omega_H =', A, 'omega_r =', w, 'th =', th,
              ['%.4f' % x for x in optimal(A, w, th)])
    print('C in rounds: first uses, share, formula', best_in_rounds(.3, .2, 1.0))
    print('zeta = eta = 2: omega_H/omega_r, bits held back',
          [(x, round(bits(2, 2, x), 2)) for x in (.5, .75, 1, 2, 10)])
    print('zeta = eta = 2, omega_r = 1/100 per year:',
          'omega_H, ban, longest weight of a promise (years), bits')
    for wH in (.0075, .01, .0217, .05):
        print('  ', wH, round(ban(2, 2, wH, .01), 1), round(1 / (2 * wH - .01)),
              round(bits(2, 2, wH * 100), 2))
