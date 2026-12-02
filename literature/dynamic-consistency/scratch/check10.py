import math
from check5 import deep
from check7 import size

def run_traj(tree, root, zeta=2., xieta=1., gh=0.99, gr=0.99, beta=math.inf, override=None):
    override = override or {}
    X, D, c, pol = {}, {}, {}, {}
    def solve(s):
        if s in D: return
        kind = tree[s][0]
        if kind == 'T':
            X[s] = 1.0; c[s] = 1.0; D[s] = 1.0; return
        kids = tree[s][1]
        for sp in kids.values(): solve(sp)
        k = len(kids)
        if kind == 'H':
            X[s] = 1 + sum(gh ** zeta * X[sp] for sp in kids.values())
            w = {a: size(tree, sp) + 1 / k for a, sp in kids.items()}
            Z = sum(w.values()); cont = sum(w[a] / Z * D[kids[a]] for a in kids)
        else:
            q = {a: D[sp] for a, sp in kids.items()}
            if s in override: p = override[s]
            elif beta == math.inf:
                m = min(q.values()); best = [a for a in q if abs(q[a] - m) < 1e-12]
                p = {a: (1 / len(best) if a in best else 0.0) for a in q}
            else:
                wq = {a: q[a] ** (-beta) for a in q}; Zq = sum(wq.values()); p = {a: wq[a] / Zq for a in q}
            pol[s] = p
            X[s] = 1 + sum((gh * p[a]) ** zeta * X[kids[a]] for a in kids)
            cont = sum(p[a] * q[a] for a in kids)
        c[s] = X[s] ** (-xieta); D[s] = c[s] + gr * cont
    solve(root)
    return X, D, c, pol

bX, bY = {'s1p': {'X': 1.0, 'Y': 0.0}}, {'s1p': {'X': 0.0, 'Y': 1.0}}

def breakeven(K, **kw):
    t, root = deep(K); gr = kw.get('gr', 0.99)
    X, D, c, pol = run_traj(t, root, **kw); Xb, Db, cb, _ = run_traj(t, root, override=bX, **kw)
    kids = t['s0'][1]; w = {a: size(t, sp) + 0.5 for a, sp in kids.items()}; pR = w['R'] / sum(w.values())
    states = ['s0'] + [f'p{k}' for k in range(1, K + 1)]
    terms = [gr ** (-(k + 1)) * (c[s] - cb[s]) / pR for k, s in enumerate(states)]
    return sum(terms), terms, pol['s1p'], math.log2(D[root] / Db[root])

print("(A) lead-up amplification: break-even later loss vs K, and ratio of successive increments vs gamma_h^zeta/gamma_r")
for gh, gr in ((0.99, 0.99), (0.95, 0.99), (0.9, 0.99), (0.8, 0.99), (0.999, 0.95), (0.99, 0.9)):
    row = []
    for K in (0, 10, 50, 200):
        be, terms, pol, gain = breakeven(K, gh=gh, gr=gr); row.append(f"K={K}: {be:8.3f}")
    be, terms, pol, gain = breakeven(200, gh=gh, gr=gr)
    print(f"  gamma_h={gh} gamma_r={gr}: later self picks {'Y' if pol.get('Y',0)==1 else 'X' if pol.get('X',0)==1 else pol};  " + "  ".join(row)
          + f"   increment ratio at k=200: {terms[200]/terms[199]:.4f}  (gamma_h^2/gamma_r={gh**2/gr:.4f})")

print("\n(B) root gain (bits) from binding to X vs gamma_r (trajectory goals, gamma_h=0.99)")
for gr in (0.2, 0.5, 0.6, 0.7, 0.8, 0.9, 0.95, 0.99, 0.999):
    out = []
    for K in (0, 5, 20):
        be, terms, pol, gain = breakeven(K, gr=gr); out.append(f"K={K}: {gain:+.4f}")
    print(f"  gamma_r={gr}: later self picks {'Y' if pol.get('Y',0)==1 else 'X'};  " + "  ".join(out))

print("\n(C) cost of unpredictability: soft rule mixes at s1' when it gets there, vs the same lottery drawn and announced at the root (K=10)")
for beta in (1.0, 2.0, 5.0, 20.0):
    t, root = deep(10)
    X, D, c, pol = run_traj(t, root, beta=beta)
    p = pol['s1p']
    _, DX, _, _ = run_traj(t, root, beta=beta, override=bX); _, DY, _, _ = run_traj(t, root, beta=beta, override=bY)
    early = p['X'] * DX[root] + p['Y'] * DY[root]
    print(f"  beta_r={beta:4.0f}: P(Y)={p['Y']:.3f}  D(root): mixing late={D[root]:.4f}  same odds resolved early={early:.4f}  gain={math.log2(D[root]/early):+.4f} bits;"
          f"  I_h(s1') late={math.log2(X['s1p']):.3f}")
