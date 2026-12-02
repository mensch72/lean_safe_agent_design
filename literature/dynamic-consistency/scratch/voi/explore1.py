import sys, math
sys.dont_write_bytecode = True
from voi2 import *
log2 = math.log2
A, B = 0.8, 0.3

def setup(rounds, a=A, b=B):
    t, root = tool_tree(a, b, rounds)
    goals = tool_goals(t)
    return t, root, goals, tool_hpol(t, goals)

def post(p, e, a=A, b=B):
    w1, w2 = p, 1 - p
    for x in e:
        if x == 'p': w1, w2 = w1 * a, w2 * b
        if x == 'f': w1, w2 = w1 * (1 - a), w2 * (1 - b)
    return w1 / (w1 + w2)

print("thresholds for choosing the new tool (no test available, rounds=0):")
t, root, goals, hpol = setup(0)
for reading in ('credence', 'worlds'):
    lo, hi = 0.0, 1.0
    for _ in range(50):
        mid = (lo + hi) / 2
        r = eval_worlds(t, root, goals, hpol, (mid, 1 - mid), reading)
        lo, hi = (lo, mid) if r['pi']['E'].get('new', 0) > 0.5 else (mid, hi)
    print(f"  {reading}: new tool iff p > {hi:.4f}")
    for p in (0.3, 0.5, 0.7, 0.9, 1.0):
        r = eval_worlds(t, root, goals, hpol, (p, 1 - p), reading)
        print(f"    p={p}: D(E)={r['D']['E']:.4f}  D(S)={r['D']['S']:.4f}  D(K)={r['D']['K']:.4f} picks {cc.pick(r['pi']['E'])}")

print("\none round:")
t, root, goals, hpol = setup(1)
for p in (0.3, 0.5, 0.7, 0.8, 0.9, 0.95):
    prior = (p, 1 - p)
    print(f" p={p}: posterior after pass {post(p,'p'):.3f}, after fail {post(p,'f'):.3f}")
    # worlds reading
    q0 = eval_worlds(t, root, goals, hpol, prior, 'worlds', horizon=0)
    qx = eval_worlds(t, root, goals, hpol, prior, 'worlds')
    print(f"   worlds:   frozen q(test)={q0['D']['T']:.4f} q(wait)={q0['D']['W']:.4f} | exact q(test)={qx['D']['T']:.4f} q(wait)={qx['D']['W']:.4f}"
          f" | decision value {log2(q0['D']['T']/qx['D']['T']):+.4f}  total(test over wait) {log2(qx['D']['W']/qx['D']['T']):+.4f}  picks {cc.pick(qx['pi'][root])};"
          f" after pass {cc.pick(qx['pi']['Ep'])}, after fail {cc.pick(qx['pi']['Ef'])}, untested {cc.pick(qx['pi']['En'])}")
    # credence reading
    f0 = eval_worlds(t, root, goals, hpol, prior, 'credence', horizon=0)
    ex = eval_worlds(t, root, goals, hpol, prior, 'credence')
    bnd = eval_worlds(t, root, goals, hpol, prior, 'credence', bind={s: f0['pi'][s] for s in f0['pi'] if s.startswith('E')})
    print(f"   credence: exact q(test)={ex['D']['T']:.4f} q(wait)={ex['D']['W']:.4f} | prior's choice kept: q(test)={bnd['D']['T']:.4f}"
          f" | decision value {log2(bnd['D']['T']/ex['D']['T']):+.4f}  timing {log2(ex['D']['W']/bnd['D']['T']):+.4f}  total {log2(ex['D']['W']/ex['D']['T']):+.4f}  picks {cc.pick(ex['pi'][root])};"
          f" after pass {cc.pick(ex['pi']['Ep'])}, after fail {cc.pick(ex['pi']['Ef'])}, untested {cc.pick(ex['pi']['En'])}")
