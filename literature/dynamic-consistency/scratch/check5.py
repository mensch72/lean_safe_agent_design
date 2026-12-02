import math
from check import run

def desc(tree, s, memo={}):
    key = (id(tree), s)
    if key in memo: return memo[key]
    out = {s}
    if tree[s][0] != 'T':
        for sp in tree[s][1].values(): out |= desc(tree, sp)
    memo[key] = out
    return out

def make_hpol(tree, goals):
    def hpol(s, gi):
        acts = tree[s][1]; g = goals[gi]
        hit = [a for a, sp in acts.items() if g & desc(tree, sp)]
        if hit: return {a: (1 / len(hit) if a in hit else 0.0) for a in acts}
        return {a: 1 / len(acts) for a in acts}
    return hpol

def singleton_goals(tree):
    return [frozenset({s}) for s in tree if tree[s][0] == 'T']

def with_waits(tree, K, first='s0'):
    prev = first
    for k in range(1, K + 1):
        tree[f'p{k}'] = ('R', {'wait': prev}); prev = f'p{k}'
    return prev

print("=== (1) the previous toy tree, goals = all outcome singletons ===")
def toy(K):
    t = {'s0': ('H', {'L': 's1', 'R': 's1p'}), 's1': ('R', {'A': 'A', 'B': 'B'}), 's1p': ('R', {'Ap': 'Ap', 'Bp': 'Bp'}),
         'A': ('T',), 'B': ('T',), 'Ap': ('T',), 'Bp': ('T',)}
    return t, with_waits(t, K)
for K in (0, 10):
    t, root = toy(K); goals = singleton_goals(t); hp = make_hpol(t, goals)
    Dr, pr, Ir, cr = run(t, goals, hp, gr=0.99, root=root)
    print(f"K={K}: terminal c: A={cr['A']}, B={cr['B']}, Ap={cr['Ap']}, Bp={cr['Bp']}; rule at s1p: {pr['s1p']}")
    print(f"   rule (uniform tie-break): I(s0)={Ir['s0']:+.3f}  D(root)={Dr[root]:.4f}")
    for name, ov in {"bound (A,A')": {'s1': {'A': 1, 'B': 0}, 's1p': {'Ap': 1, 'Bp': 0}},
                     "bound (A,B')": {'s1': {'A': 1, 'B': 0}, 's1p': {'Ap': 0, 'Bp': 1}}}.items():
        Da, pa, Ia, ca = run(t, goals, hp, gr=0.99, root=root, override=ov)
        print(f"   {name}: I(s0)={Ia['s0']:+.3f}  D(root)={Da[root]:.4f}  gain vs rule={math.log2(Dr[root]/Da[root]):+.3f} bits")

print("\n=== (2) deeper tree, singleton outcome goals: X = choose now among kX, Y = wait then choose among kY ===")
def deep(K, kL=2, kX=4, kY=2, d=4):
    t = {'s0': ('H', {'L': 's1', 'R': 's1p'}), 's1p': ('R', {'X': 'X', 'Y': 'Y0'})}
    # L-branch: same depth d below s1; human chooses among kL at the end
    prev = 's1'
    for j in range(d - 1):
        nxt = f'l{j}'; t[prev] = ('R', {'wait': nxt}); prev = nxt
    t[prev] = ('H', {f'a{i}': f'zL{i}' for i in range(kL)})
    for i in range(kL): t[f'zL{i}'] = ('T',)
    # X: human chooses immediately among kX, then waits d-2 steps
    t['X'] = ('H', {f'a{i}': (f'x{i}_0' if d > 2 else f'zX{i}') for i in range(kX)})
    for i in range(kX):
        for j in range(d - 2):
            t[f'x{i}_{j}'] = ('R', {'wait': f'x{i}_{j+1}' if j < d - 3 else f'zX{i}'})
        t[f'zX{i}'] = ('T',)
    # Y: waits d-2 steps, then human chooses among kY
    for j in range(d - 2):
        t[f'Y{j}'] = ('R', {'wait': f'Y{j+1}'})
    t[f'Y{d-2}'] = ('H', {f'a{i}': f'zY{i}' for i in range(kY)})
    for i in range(kY): t[f'zY{i}'] = ('T',)
    return t, with_waits(t, K)

def depth(t, s): return 0 if t[s][0] == 'T' else 1 + max(depth(t, sp) for sp in t[s][1].values())
def mindepth(t, s): return 0 if t[s][0] == 'T' else 1 + min(mindepth(t, sp) for sp in t[s][1].values())

for gr in (0.99,):
    for K in (0, 2, 5, 10, 20):
        t, root = deep(K); goals = singleton_goals(t); hp = make_hpol(t, goals)
        assert depth(t, 's0') == mindepth(t, 's0')
        Dr, pr, Ir, cr = run(t, goals, hp, gr=gr, root=root)
        Dx, px, Ix, cx = run(t, goals, hp, gr=gr, root=root, override={'s1p': {'X': 1.0, 'Y': 0.0}})
        if K == 0:
            print(f"all paths below s0 have length {depth(t,'s0')}; #outcomes={len(goals)}")
            print(f"later self at s1': D(X)={Dr['X']:.4f}  D(Y)={Dr['Y0']:.4f}  -> rule picks {max(pr['s1p'], key=pr['s1p'].get)}")
            print(f"I(X)={Ir['X']:+.3f} bits, I(Y0)={Ir['Y0']:+.3f} bits (human's present power at the two successors)")
            print(f"I(s0): rule={Ir['s0']:+.3f}  bound-to-X={Ix['s0']:+.3f};  c(s0): rule={cr['s0']:.4f} bound={cx['s0']:.4f}")
            print(f"D(s1'): rule={Dr['s1p']:.4f}  bound-to-X={Dx['s1p']:.4f}")
        print(f"  gamma_r={gr} K={K:2d}: D(root) rule={Dr[root]:.4f} bound-to-X={Dx[root]:.4f}  root gain={math.log2(Dr[root]/Dx[root]):+.4f} bits")

print("\nsensitivity (K=10, gamma_r=0.99):")
for zeta, xi, eta in ((2, 1, 1), (1.5, 1, 1), (2, 2, 1), (2, 1, 2), (3, 1, 1)):
    t, root = deep(10); goals = singleton_goals(t); hp = make_hpol(t, goals)
    Dr, pr, *_ = run(t, goals, hp, gr=0.99, root=root, zeta=zeta, xi=xi, eta=eta)
    Dx, *_ = run(t, goals, hp, gr=0.99, root=root, zeta=zeta, xi=xi, eta=eta, override={'s1p': {'X': 1.0, 'Y': 0.0}})
    print(f"  zeta={zeta} xi={xi} eta={eta}: rule picks {max(pr['s1p'], key=pr['s1p'].get)} (D(X)={Dr['X']:.3f}, D(Y)={Dr['Y0']:.3f}); root gain from binding to X={math.log2(Dr[root]/Dx[root]):+.4f} bits")
