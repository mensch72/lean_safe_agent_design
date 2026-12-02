import math
from check import run, goals as g0, hpol as h0, honour, greedy

def build(K):
    tree = {'s0': ('H', {'L': 's1', 'R': 's1p'}),
            's1': ('R', {'A': 'A', 'B': 'B'}),
            's1p': ('R', {'Ap': 'Ap', 'Bp': 'Bp'}),
            'A': ('T',), 'B': ('T',), 'Ap': ('T',), 'Bp': ('T',)}
    prev = 's0'
    for k in range(1, K + 1):          # K deterministic waiting steps before the human's choice
        tree[f'p{k}'] = ('R', {'wait': prev}); prev = f'p{k}'
    S = frozenset(tree)
    goals = [frozenset({'A', 'Ap'}), frozenset({'A', 'Ap', 'B'}), frozenset({'Bp'}), S, frozenset()]
    return tree, goals, prev

print("beta=inf, rho=1, zeta=2, xi=eta=1, gamma_h=0.99: gain (bits) for the root self from binding the s1p-self to honour R")
for gr in (0.9, 0.99):
    for K in (0, 2, 5, 10, 20):
        tree, goals, root = build(K)
        Dr, pr, Ir, cr = run(tree, goals, h0, gr=gr, root=root)
        Da, pa, Ia, ca = run(tree, goals, h0, gr=gr, root=root, override=honour)
        print(f"gamma_r={gr} K={K:2d}: later self picks {max(pr['s1p'], key=pr['s1p'].get)} "
              f"(D(s1p) {Dr['s1p']:.3f} vs {Da['s1p']:.3f} if honouring); "
              f"root D rule={Dr[root]:.4f} bound={Da[root]:.4f} dQ={math.log2(Dr[root]/Da[root]):+.4f}")

print("\nsensitivity: other parameter choices, K=10, gamma_r=0.99")
for zeta, xi, eta in ((2, 1, 1), (2, 2, 1), (1.5, 1, 1), (2, 1, 2), (3, 1, 1)):
    tree, goals, root = build(10)
    Dr, pr, *_ = run(tree, goals, h0, gr=0.99, root=root, zeta=zeta, xi=xi, eta=eta)
    Da, pa, *_ = run(tree, goals, h0, gr=0.99, root=root, zeta=zeta, xi=xi, eta=eta, override=honour)
    print(f"zeta={zeta} xi={xi} eta={eta}: later picks {max(pr['s1p'], key=pr['s1p'].get)}, dQ_root={math.log2(Dr[root]/Da[root]):+.4f} bits")
