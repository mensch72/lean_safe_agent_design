import math

def run(tree, goals, hpol, zeta=2., xi=1., eta=1., gh=0.99, gr=0.9, beta=math.inf, override=None, root='s0'):
    """Backward induction for the ADT-paper equations (rho=1, single human).
    D = 2^-L, c = 2^(-eta P), P = xi*I (single human), I = log2 sum_g C^zeta."""
    override = override or {}
    C, D, pol, cst, I = {}, {}, {}, {}, {}
    def solve(s):
        if s in D: return
        kind = tree[s][0]
        if kind == 'T':
            Cs = [1.0 if s in g else 0.0 for g in goals]; cont = 0.0
        elif kind == 'H':
            nxt = tree[s][1]
            for sp in nxt.values(): solve(sp)
            Cs = []
            for gi, g in enumerate(goals):
                if s in g: Cs.append(1.0); continue
                p = hpol(s, gi)
                Cs.append(gh * sum(p[a] * C[nxt[a]][gi] for a in p))
            cont = sum(sum(hpol(s, gi)[a] * D[nxt[a]] for a in hpol(s, gi)) for gi in range(len(goals))) / len(goals)
        else:
            nxt = tree[s][1]
            for sp in nxt.values(): solve(sp)
            q = {a: D[sp] for a, sp in nxt.items()}
            if s in override: p = override[s]
            elif beta == math.inf:
                m = min(q.values()); best = [a for a in q if abs(q[a] - m) < 1e-12]
                p = {a: (1 / len(best) if a in best else 0.0) for a in q}
            else:
                w = {a: q[a] ** (-beta) for a in q}; Z = sum(w.values()); p = {a: w[a] / Z for a in q}
            pol[s] = p
            Cs = []
            for gi, g in enumerate(goals):
                if s in g: Cs.append(1.0); continue
                Cs.append(gh * sum(p[a] * C[nxt[a]][gi] for a in p))
            cont = sum(p[a] * q[a] for a in p)
        C[s] = Cs
        X = sum(c ** zeta for c in Cs)
        I[s] = math.log2(X)
        cst[s] = X ** (-xi * eta)
        D[s] = cst[s] + (gr * cont if kind != 'T' else 0.0)
    solve(root)
    return D, pol, I, cst

tree = {'s0': ('H', {'L': 's1', 'R': 's1p'}),
        's1': ('R', {'A': 'A', 'B': 'B'}),
        's1p': ('R', {'Ap': 'Ap', 'Bp': 'Bp'}),
        'A': ('T',), 'B': ('T',), 'Ap': ('T',), 'Bp': ('T',)}
S = frozenset(tree)
goals = [frozenset({'A', 'Ap'}), frozenset({'A', 'Ap', 'B'}), frozenset({'Bp'}), S, frozenset()]
def hpol(s, gi):
    return [{'L': 1.0}, {'L': 1.0}, {'R': 1.0}, {'L': .5, 'R': .5}, {'L': .5, 'R': .5}][gi]

honour = {'s1': {'A': 1.0, 'B': 0.0}, 's1p': {'Ap': 0.0, 'Bp': 1.0}}
greedy = {'s1': {'A': 1.0, 'B': 0.0}, 's1p': {'Ap': 1.0, 'Bp': 0.0}}

print("== wedge 2: beta=inf, rho=1; rule vs 'honour R' continuation ==")
for gr in (0.3, 0.5, 0.8, 0.9, 0.95, 0.99):
    Dr, pr, Ir, cr = run(tree, goals, hpol, gr=gr)
    Da, pa, Ia, ca = run(tree, goals, hpol, gr=gr, override=honour)
    print(f"gr={gr}: rule picks s1p->{max(pr['s1p'], key=pr['s1p'].get)}, "
          f"I(s0) rule={Ir['s0']:.3f} alt={Ia['s0']:.3f}; D(s0) rule={Dr['s0']:.4f} alt={Da['s0']:.4f}; "
          f"D(s1p) rule={Dr['s1p']:.4f} alt={Da['s1p']:.4f}; root gain dQ={math.log2(Dr['s0']/Da['s0']):+.4f} bits")

print("\n== wedge 1: finite beta, rho=1; soft rule vs greedy successor ==")
for gr in (0.9, 0.99):
    for beta in (1., 2., 5., 20.):
        Dr, pr, Ir, cr = run(tree, goals, hpol, gr=gr, beta=beta)
        Dg, pg, Ig, cg = run(tree, goals, hpol, gr=gr, override=greedy)
        dQ = math.log2(Dr['s0'] / Dg['s0'])
        print(f"gr={gr} beta={beta}: pi(s1)={ {k: round(v,3) for k,v in pr['s1'].items()} } "
              f"D rule={Dr['s0']:.4f} greedy={Dg['s0']:.4f} dQ={dQ:+.4f} bits, odds(rewrite:keep)={2**(beta*dQ):.3f}")

print("\n== Lehmer vs power mean check ==")
q = [1.0, 2.0, 3.5]
for beta in (0.5, 1.0, 2.0, 5.0):
    leh = sum(x ** (1 - beta) for x in q) / sum(x ** (-beta) for x in q)
    pm = (sum(x ** (-beta) for x in q) / len(q)) ** (-1 / beta)
    print(f"beta={beta}: on-policy (Lehmer)={leh:.4f}  KL-regularised (power mean)={pm:.4f}  min={min(q)}")

print("\n== wedge 3: rho=2 reversal ==")
rho, c1, g = 2, 1.0, 0.9
x_safe, risky = 1.0, [(0.5, 0.2), (0.5, 1.7)]
late_safe, late_risky = x_safe ** rho, sum(p * x ** rho for p, x in risky)
early_safe, early_risky = (c1 + g * x_safe) ** rho, sum(p * (c1 + g * x) ** rho for p, x in risky)
print("later self:", "safe" if late_safe < late_risky else "risky", late_safe, late_risky)
print("earlier self wants:", "safe" if early_safe < early_risky else "risky", early_safe, early_risky)
for c1 in (1.0, 3.0, 5.0, 10.0):
    es, er = (c1 + g * x_safe) ** rho, sum(p * (c1 + g * x) ** rho for p, x in risky)
    print(f" c1={c1}: earlier self wants {'safe' if es < er else 'risky'} ({es:.3f} vs {er:.3f})")
