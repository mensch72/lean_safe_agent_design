#!/usr/bin/env python3
"""Own-reference fixed points of the stock chain of
`Trial/Power/Axioms/TwoRatesStockOwn.lean` (navigation aid to `notes/two-rates.md`, Section 11).

With A = 1 + gh^z, th = eta/zeta:
  Htail = A^(-th) + gr 2^(-th),   Utail = 1 + gr,   lh = -log2 Htail,  lu = -log2 Utail
  Hloss = A^(-th) + gr Htail,     Uloss = A^(-th) + gr Utail
  r(x)  = -log2 (x Hloss + (1-x) Uloss)
  f(x)  = 1 / (1 + exp(-beta (max(0, r-lh) - max(0, r-lu))))
  stockOwnFixedPoint   x  <=>  x = f(x),   p_soft = 1 / (1 + exp(-beta (lh - lu))).
Prints the fixed points of f found by a sign scan and bisection.  Needs no packages.
"""
import math


def data(gh, z, gr, th):
    A = 1 + gh ** z
    Ht = A ** (-th) + gr * 2.0 ** (-th)
    Ut = 1 + gr
    Hl = A ** (-th) + gr * Ht
    Ul = A ** (-th) + gr * Ut
    return Hl, Ul, -math.log2(Ht), -math.log2(Ut)


def f(x, Hl, Ul, lh, lu, beta):
    r = -math.log2(x * Hl + (1 - x) * Ul)
    sh = -beta * max(0.0, r - lh)
    su = -beta * max(0.0, r - lu)
    return 1 / (1 + math.exp(su - sh))


def fixed_points(Hl, Ul, lh, lu, beta, N=20000):
    out = []
    px, pg = 0.0, f(0.0, Hl, Ul, lh, lu, beta)
    for i in range(1, N + 1):
        x = i / N
        g = f(x, Hl, Ul, lh, lu, beta) - x
        if g * pg < 0:
            lo, hi, flo = px, x, pg
            for _ in range(60):
                mid = (lo + hi) / 2
                fm = f(mid, Hl, Ul, lh, lu, beta) - mid
                if fm * flo <= 0:
                    hi = mid
                else:
                    lo, flo = mid, fm
            out.append((lo + hi) / 2)
        px, pg = x, g
    return out


if __name__ == '__main__':
    cases = [(0.5, 1.0, 0.5, 1.0), (0.8, 2.0, 0.5, 1.0), (0.9, 2.0, 0.8, 1.0)]
    for gh, z, gr, th in cases:
        Hl, Ul, lh, lu = data(gh, z, gr, th)
        print(f'gh={gh} z={z} gr={gr} th={th}: Hloss={Hl:.6f} Uloss={Ul:.6f} '
              f'lh={lh:.6f} lu={lu:.6f}')
        for beta in (0.5, 1.0, 2.0, 5.0):
            ps = 1 / (1 + math.exp(-beta * (lh - lu)))
            xs = fixed_points(Hl, Ul, lh, lu, beta)
            print(f'  beta={beta}: p_soft={ps:.4f} fixed={[round(v, 4) for v in xs]}')
    Hl, Ul, lh, lu = data(0.7, 2.0, 0.8, 1.0)
    print('two fixed points at (0.7, 2, 0.8, 1), beta=100:',
          [round(v, 6) for v in fixed_points(Hl, Ul, lh, lu, 100.0)],
          ' 1/2 is exact:', f(0.5, Hl, Ul, lh, lu, 100.0), ' p_soft=', 1/(1+math.exp(-100*(lh-lu))))
