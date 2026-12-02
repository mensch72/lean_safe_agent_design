import sys, math
sys.dont_write_bytecode = True
from voi2 import *
log2 = math.log2
A, B = 0.8, 0.3

def setup(rounds, a=A, b=B, **kw):
    t, root = tool_tree(a, b, rounds, **kw)
    goals = tool_goals(t)
    return t, root, goals, tool_hpol(t, goals)

def post(p, e, a=A, b=B):
    w1, w2 = p, 1 - p
    for x in e:
        if x == 'p': w1, w2 = w1 * a, w2 * b
        if x == 'f': w1, w2 = w1 * (1 - a), w2 * (1 - b)
    return w1 / (w1 + w2)

def values(p, reading, rounds=2, **kw):
    """q(root, test) and q(root, wait) when the robot's choices use: nothing learned (0), the first result only (1), everything (None)."""
    t, root, goals, hpol = setup(rounds, **kw)
    kt, kwt = t[root][1]['test'], t[root][1]['wait']
    out = {}
    for h in (0, 1, None):
        r = eval_worlds(t, root, goals, hpol, (p, 1 - p), reading, horizon=h)
        if reading == 'credence' and h is not None:
            pol = {s: r['pi'][s] for s in r['pi'] if s != root}
            r = eval_worlds(t, root, goals, hpol, (p, 1 - p), reading, bind=pol)
        out[h] = (r['D'][kt], r['D'][kwt], r)
    return out, t, root

for use in (0, 5, 20):
    print(f"\ntwo rounds, use={use}")
    for reading in ('worlds', 'credence'):
        for p in (0.2, 0.3, 0.4, 0.5, 0.7, 0.8, 0.9):
            v, t, root = values(p, reading, use=use)
            q0, q1, qx = v[0][0], v[1][0], v[None][0]
            ex = v[None][2]
            print(f"  {reading:8s} p={p}: posteriors p {post(p,'p'):.2f} pp {post(p,'pp'):.2f} f {post(p,'f'):.2f} ff {post(p,'ff'):.2f} pf {post(p,'pf'):.2f} |"
                  f" q(test): none {q0:.4f} first {q1:.4f} all {qx:.4f}; q(wait) all {v[None][1]:.4f} |"
                  f" V one-step {log2(q0/q1):+.4f}  V exact {log2(q0/qx):+.4f}  | test over wait (all) {log2(v[None][1]/qx):+.4f}"
                  f" | rule: root {cc.pick(ex['pi'][root])}, after pass {cc.pick(ex['pi']['Dp'])}, after fail {cc.pick(ex['pi']['Df'])}, after wait {cc.pick(ex['pi']['Dn'])}")
