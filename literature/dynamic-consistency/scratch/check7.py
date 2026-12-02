import math
from check5 import deep, with_waits

def size(tree, s):
    return 1 if tree[s][0] == 'T' else 1 + sum(size(tree, sp) for sp in tree[s][1].values())

def run_traj(tree, root, zeta=2., xieta=1., gh=0.99, gr=0.99, override=None, hweights='count', eps=0.0):
    """Trajectory (prefix) goals: X(s) = 1 + sum_s' q(s,s')^zeta X(s'),  q = gh * Pr(s' | h aims at s').
    Single human: c = X^(-xi*eta).  rho=1: D = c + gr * E D(s').  Robot: beta=inf (argmin D of successor)."""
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
            hit = (1 - eps) + eps / k
            X[s] = 1 + sum((gh * hit) ** zeta * X[sp] for sp in kids.values())
            if hweights == 'count':
                w = {a: size(tree, sp) + 1 / k for a, sp in kids.items()}
            else:
                w = {a: 1.0 for a in kids}
            Z = sum(w.values()); cont = sum(w[a] / Z * D[kids[a]] for a in kids)
        else:
            q = {a: D[sp] for a, sp in kids.items()}
            if s in override: p = override[s]
            else:
                m = min(q.values()); best = [a for a in q if abs(q[a] - m) < 1e-12]
                p = {a: (1 / len(best) if a in best else 0.0) for a in q}
            pol[s] = p
            X[s] = 1 + sum((gh * p[a]) ** zeta * X[kids[a]] for a in kids)
            cont = sum(p[a] * q[a] for a in kids)
        c[s] = X[s] ** (-xieta); D[s] = c[s] + gr * cont
    solve(root)
    return X, D, c, pol

bindX = {'s1p': {'X': 1.0, 'Y': 0.0}}
print("=== tree from the last message (X: pick 1 of 4 now; Y: wait 2, pick 1 of 2), trajectory goals ===")
t, root = deep(0)
X, D, c, pol = run_traj(t, root)
Xb, Db, cb, _ = run_traj(t, root, override=bindX)
print(f"successors of s1': X_h(X)={X['X']:.3f}  X_h(Y0)={X['Y0']:.3f}   D(X)={D['X']:.4f}  D(Y0)={D['Y0']:.4f}  -> rule picks {max(pol['s1p'], key=pol['s1p'].get)}")
print(f"s1': X_h rule={X['s1p']:.3f} bound={Xb['s1p']:.3f};  D rule={D['s1p']:.4f} bound={Db['s1p']:.4f}")
print(f"s0 : X_h rule={X['s0']:.3f} bound={Xb['s0']:.3f};  I_h rule={math.log2(X['s0']):.3f} bound={math.log2(Xb['s0']):.3f}; c rule={c['s0']:.4f} bound={cb['s0']:.4f}")
for K in (0, 1, 2, 5, 10, 20):
    t, root = deep(K)
    X, D, c, pol = run_traj(t, root); Xb, Db, cb, _ = run_traj(t, root, override=bindX)
    print(f"  K={K:2d}: D(root) rule={D[root]:.4f} bound-to-X={Db[root]:.4f}  root gain={math.log2(D[root]/Db[root]):+.4f} bits")

print("\n=== sensitivity (K=0 and K=5) ===")
for label, kw in {"base": {}, "gamma_h=1": {'gh': 1.0}, "zeta=1.5": {'zeta': 1.5}, "zeta=3": {'zeta': 3.0}, "xi*eta=2": {'xieta': 2.0},
                  "gamma_r=0.9": {'gr': 0.9}, "gamma_r=0.5": {'gr': 0.5}, "uniform human avg": {'hweights': 'uniform'}, "eps=0.1 human": {'eps': 0.1}}.items():
    out = []
    for K in (0, 5):
        t, root = deep(K)
        X, D, c, pol = run_traj(t, root, **kw); Xb, Db, cb, _ = run_traj(t, root, override=bindX, **kw)
        out.append(f"K={K}: gain={math.log2(D[root]/Db[root]):+.4f}")
    t, root = deep(0); X, D, c, pol = run_traj(t, root, **kw)
    print(f"  {label:18s} later self picks {max(pol['s1p'], key=pol['s1p'].get)} (D(X)={D['X']:.3f}, D(Y0)={D['Y0']:.3f}; X_h: {X['X']:.2f} vs {X['Y0']:.2f});  " + "; ".join(out))

print("\n=== first toy tree (robot's last move goes straight to outcomes), trajectory goals ===")
toy = {'s0': ('H', {'L': 's1', 'R': 's1p'}), 's1': ('R', {'A': 'A', 'B': 'B'}), 's1p': ('R', {'Ap': 'Ap', 'Bp': 'Bp'}),
       'A': ('T',), 'B': ('T',), 'Ap': ('T',), 'Bp': ('T',)}
X, D, c, pol = run_traj(toy, 's0')
print(f"rule at s1': {pol['s1p']} (all outcomes have X_h=1, c=1);  X_h(s0)={X['s0']:.3f}")
Xb, Db, cb, _ = run_traj(toy, 's0', override={'s1': {'A': 1.0, 'B': 0.0}, 's1p': {'Ap': 1.0, 'Bp': 0.0}})
print(f"bound to a pure pair: X_h(s0)={Xb['s0']:.3f};  root gain={math.log2(D['s0']/Db['s0']):+.4f} bits")
