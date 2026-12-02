import sys, math
sys.dont_write_bytecode = True
from voi2 import *
log2 = math.log2
A, B = 0.8, 0.3

def setup(rounds, a=A, b=B, **kw):
    t, root = tool_tree(a, b, rounds, **kw)
    goals = tool_goals(t)
    return t, root, goals, tool_hpol(t, goals)

print("decomposition, one round, base tree (linear costs)")
t, root, goals, hpol = setup(1)
g = 0.99
for reading in ('credence', 'worlds'):
    for p in (0.5, 0.7, 0.8, 0.9):
        prior = (p, 1 - p)
        ex = eval_worlds(t, root, goals, hpol, prior, reading)
        f0 = eval_worlds(t, root, goals, hpol, prior, reading, horizon=0)
        keep = {s: f0['pi'][s] for s in f0['pi'] if s.startswith('E')}
        bd = eval_worlds(t, root, goals, hpol, prior, reading, bind=keep)
        def cbar(r, s):
            return sum(prior[th] * r['c'][s, th] for th in (0, 1)) if reading == 'worlds' else r['c'][s, 0]
        rows = {}
        for name, r, s in (('wait', ex, 'W'), ('test, result ignored', bd, 'T'), ('test, result used', ex, 'T')):
            rows[name] = (cbar(r, s), r['D'][s] - cbar(r, s), r['D'][s])
        print(f" {reading:8s} p={p}: " + " | ".join(f"{k}: pending c {v[0]:.4f}, later {v[1]:.4f}, total {v[2]:.4f}" for k, v in rows.items())
              + f" | gain bits: ignore {log2(rows['wait'][2]/rows['test, result ignored'][2]):+.4f}, use {log2(rows['wait'][2]/rows['test, result used'][2]):+.4f}")

print("\ncurvature of the present cost in the belief: c(p) = (x0 + k p^zeta)^(-xieta)")
for zeta, m in ((2.0, 1.0), (2.0, 2.0), (3.0, 1.0), (1.5, 0.5)):
    k, x0 = 5.0, 2.0
    c = lambda p: (x0 + k * p ** zeta) ** (-m)
    # find p where second difference changes sign
    h = 1e-4; flip = None; prev = None
    for i in range(1, 9999):
        p = i / 10000
        d2 = c(p + h) - 2 * c(p) + c(p - h)
        if prev is not None and (d2 > 0) != (prev > 0): flip = p
        prev = d2
    share = k * flip ** zeta / (x0 + k * flip ** zeta) if flip else None
    print(f"  zeta={zeta} xieta={m}: curvature flips at p={flip}, share of uncertain goals there {share:.4f}; formula (zeta-1)/(zeta(1+xieta)) = {(zeta-1)/(zeta*(1+m)):.4f}")

print("\nhuman chooses the tool instead of the robot (variant), one round")
def tool_tree_h(a, b):
    t, root = tool_tree(a, b, 1)
    for s in list(t):
        if s.startswith('E'):
            t[s] = ('H', dict(t[s][1]))
    return t, root
t2, root2 = tool_tree_h(A, B)
goals2 = tool_goals(t2)
def hpol2(s, i):
    kids = t2[s][1]
    if s.startswith('E'):
        want_new = LABELS[i].startswith('n') or LABELS[i] == 'x'
        return {'old': 0.0 if want_new else 1.0, 'new': 1.0 if want_new else 0.0}
    hit = [a for a, child in kids.items() if child in goals2[i]]
    return {a: (1 / len(hit) if a in hit else 0.0) for a in kids} if hit else {a: 1 / len(kids) for a in kids}
for reading in ('credence', 'worlds'):
    print(f"  {reading}: " + "  ".join(f"p={p}: {log2(eval_worlds(t2, root2, goals2, hpol2, (p, 1-p), reading)['D']['W'] / eval_worlds(t2, root2, goals2, hpol2, (p, 1-p), reading)['D']['T']):+.4f}" for p in (0.3, 0.5, 0.7, 0.8, 0.9)))
