import math
import check4
from check4 import evaluate, fixed_h
from check5 import deep
from check7 import run_traj, size

GR = 0.99
print("Largest later loss in D(s1') that the root would still accept in exchange for binding (break-even), vs lead-up length K")
print("\n(a) first toy tree, state-set goals of the paper (actual later loss: 0.332, Pr(R)=0.4)")
for K in (0, 5, 10, 20, 50, 100):
    r, b = evaluate('A', 'Ap', fixed_h, K), evaluate('A', 'Bp', fixed_h, K)
    states = ['s0'] + [f'p{k}' for k in range(1, K + 1)]
    pre = sum(GR ** (K - k) * (r['c'][s] - b['c'][s]) for k, s in enumerate(states))
    print(f"  K={K:3d}: accumulated pre-choice gain={pre:7.3f}   break-even later loss={pre / (GR ** (K + 1) * 0.4):8.2f}   c(p_K): {r['c'][states[-1]]:.3f} vs {b['c'][states[-1]]:.3f}")

print("\n(b) deeper tree, trajectory goals X = 1 + sum q^zeta X'")
for K in (0, 5, 10, 20, 50, 100):
    t, root = deep(K)
    X, D, c, pol = run_traj(t, root); Xb, Db, cb, _ = run_traj(t, root, override={'s1p': {'X': 1.0, 'Y': 0.0}})
    kids = t['s0'][1]; w = {a: size(t, sp) + 0.5 for a, sp in kids.items()}; pR = w['R'] / sum(w.values())
    states = ['s0'] + [f'p{k}' for k in range(1, K + 1)]
    pre = sum(GR ** (K - k) * (c[s] - cb[s]) for k, s in enumerate(states))
    print(f"  K={K:3d}: accumulated pre-choice gain={pre:7.4f}   break-even later loss={pre / (GR ** (K + 1) * pR):7.3f}   (actual later loss {Db['s1p'] - D['s1p']:.4f}, Pr(R)={pR:.2f})   c(p_K): {c[states[-1]]:.4f} vs {cb[states[-1]]:.4f}")

print("\n(c) soft commitment: odds between two plans that differ only at a node reached with probability p (beta=5)")
A, Da, Db_, beta = 3.0, 0.67, 1.00, 5.0
print(f"  state-wise odds at the node itself: {(Db_ / Da) ** beta:.1f} : 1")
for p in (1.0, 0.4, 0.1, 0.01):
    print(f"  p={p:5.2f}: root-level odds {((A + p * Db_) / (A + p * Da)) ** beta:.3f} : 1")
