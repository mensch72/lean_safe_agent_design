import math
ZETA, XI, ETA, GH, GR = 2.0, 1.0, 1.0, 0.99, 0.99
G = {'g1': {'A', 'Ap'}, 'g2': {'A', 'Ap', 'B'}, 'g3': {'Bp'}, 'S': None, 'empty': set()}   # S = all states
TERM = ['A', 'B', 'Ap', 'Bp']
def inG(s, g): return True if G[g] is None else s in G[g]
def c_of(Cs): return sum(v ** ZETA for v in Cs.values()) ** (-XI * ETA)
def I_of(Cs): return math.log2(sum(v ** ZETA for v in Cs.values()))

def evaluate(a1, a1p, hpol, K, verbose=False):
    """Robot plays a1 at s1 and a1p at s1' (pure). hpol: goal -> P(L). K waiting steps before s0."""
    C, D, I, c = {}, {}, {}, {}
    for t in TERM:
        C[t] = {g: float(inG(t, g)) for g in G}; c[t] = c_of(C[t]); D[t] = c[t]; I[t] = I_of(C[t])
    for s, a in (('s1', a1), ('s1p', a1p)):
        C[s] = {g: (1.0 if G[g] is None else GH * C[a][g]) for g in G}
        c[s] = c_of(C[s]); I[s] = I_of(C[s]); D[s] = c[s] + GR * D[a]
    C['s0'] = {g: (1.0 if G[g] is None else GH * (hpol[g] * C['s1'][g] + (1 - hpol[g]) * C['s1p'][g])) for g in G}
    c['s0'] = c_of(C['s0']); I['s0'] = I_of(C['s0'])
    pL = sum(hpol.values()) / len(G)
    D['s0'] = c['s0'] + GR * (pL * D['s1'] + (1 - pL) * D['s1p'])
    prev = 's0'
    for k in range(1, K + 1):
        s = f'p{k}'
        C[s] = {g: (1.0 if G[g] is None else GH * C[prev][g]) for g in G}
        c[s] = c_of(C[s]); I[s] = I_of(C[s]); D[s] = c[s] + GR * D[prev]; prev = s
    return dict(C=C, D=D, I=I, c=c, root=prev, pL=pL)

fixed_h = {'g1': 1.0, 'g2': 1.0, 'g3': 0.0, 'S': 0.5, 'empty': 0.5}

print("terminal: goals fulfilled, I, c=D")
e = evaluate('A', 'Ap', fixed_h, 10)
for t in TERM: print(f"  {t}: I={e['I'][t]:.3f} c={e['c'][t]:.4f}")
print("later self's comparison at s1': q(A')=%.4f q(B')=%.4f -> picks A'" % (e['D']['Ap'], e['D']['Bp']))

for name, (a1, a1p) in {'rule (A, A\')': ('A', 'Ap'), "bound (A, B')": ('A', 'Bp')}.items():
    e = evaluate(a1, a1p, fixed_h, 10)
    print(f"\n{name}: P(L)={e['pL']:.2f}")
    for s in ('s1', 's1p', 's0', 'p1', 'p5', 'p10'):
        print(f"  {s:4s} I={e['I'][s]:+.3f} bits  c={e['c'][s]:.4f}  D={e['D'][s]:.4f}")

print("\nroot gain in bits of Q_r from binding s1' to B', by number of waiting steps K (gamma_r=0.99):")
for K in range(0, 13):
    r, b = evaluate('A', 'Ap', fixed_h, K), evaluate('A', 'Bp', fixed_h, K)
    print(f"  K={K:2d}: D_rule={r['D'][r['root']]:.4f} D_bound={b['D'][b['root']]:.4f} dQ={math.log2(r['D'][r['root']]/b['D'][b['root']]):+.4f}")

print("\nthreshold in gamma_r for K=0:")
for gr in (0.5, 0.6, 0.65, 0.7, 0.75, 0.8):
    GR = gr
    r, b = evaluate('A', 'Ap', fixed_h, 0), evaluate('A', 'Bp', fixed_h, 0)
    print(f"  gamma_r={gr}: dQ={math.log2(r['D']['s0']/b['D']['s0']):+.4f}")
GR = 0.99

print("\nexplicit commitment stage at the root, human best-responds to the known commitment (ties -> default), K=10:")
default = {'g1': 1.0, 'g2': 1.0, 'g3': 0.0, 'S': 0.5, 'empty': 0.5}
def best_response(a1, a1p):
    h = {}
    for g in G:
        if G[g] is None or not G[g]: h[g] = 0.5; continue
        vL, vR = float(a1 in G[g]), float(a1p in G[g])
        h[g] = 1.0 if vL > vR else 0.0 if vR > vL else default[g]
    return h
for a1 in ('A', 'B'):
    for a1p in ('Ap', 'Bp'):
        h = best_response(a1, a1p); e = evaluate(a1, a1p, h, 10)
        print(f"  commit ({a1},{a1p}): human {h}  I(s0)={e['I']['s0']:.3f}  D(root)={e['D'][e['root']]:.4f}  L(root)={-math.log2(e['D'][e['root']]):+.4f}")
e = evaluate('A', 'Ap', default, 10)
print(f"  no commitment (rule plays (A,Ap); human best-responds to uniform beliefs = default): D(root)={e['D'][e['root']]:.4f}  L(root)={-math.log2(e['D'][e['root']]):+.4f}")
