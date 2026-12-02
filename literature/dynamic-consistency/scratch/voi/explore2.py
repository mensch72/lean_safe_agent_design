import sys, math
sys.dont_write_bytecode = True
from voi2 import *
log2 = math.log2
A, B = 0.8, 0.3

def setup(rounds, a=A, b=B, **kw):
    t, root = tool_tree(a, b, rounds, **kw)
    goals = tool_goals(t)
    return t, root, goals, tool_hpol(t, goals)

def first(t, s):
    """the state actually entered when taking an action leading to chain s"""
    return s

def one_round(p, reading, a=A, b=B, beta=INF, **kw):
    t, root, goals, hpol = setup(1, a, b, **kw)
    ex = eval_worlds(t, root, goals, hpol, (p, 1 - p), reading, beta=beta)
    kt, kw_ = t[root][1]['test'], t[root][1]['wait']
    return ex, ex['D'][kt], ex['D'][kw_], t, root, goals, hpol

print("base tree (use=0, lag=0): gain of testing over waiting, bits")
for p in (0.3, 0.5, 0.7, 0.8, 0.9):
    row = []
    for reading in ('credence', 'worlds'):
        ex, qt, qw, *_ = one_round(p, reading)
        row.append(f"{reading}: {log2(qw/qt):+.4f}")
    print(f"  p={p}: " + "   ".join(row))

print("\nby length of use phase (lag=0):")
for use in (0, 1, 2, 3, 5, 10, 20):
    row = []
    for reading in ('credence', 'worlds'):
        row.append(reading + ": " + " ".join(f"{log2(one_round(p, reading, use=use)[2]/one_round(p, reading, use=use)[1]):+.3f}" for p in (0.3, 0.5, 0.7, 0.8, 0.9)))
    print(f"  use={use:2d}: " + "   |   ".join(row))

print("\nby pending lag (use=5):")
for lag in (0, 1, 2, 5, 10):
    row = []
    for reading in ('credence', 'worlds'):
        row.append(reading + ": " + " ".join(f"{log2(one_round(p, reading, use=5, lag=lag)[2]/one_round(p, reading, use=5, lag=lag)[1]):+.3f}" for p in (0.3, 0.5, 0.7, 0.8, 0.9)))
    print(f"  lag={lag:2d}: " + "   |   ".join(row))

print("\nthresholds for 'new' by use phase:")
for use in (0, 5, 20):
    t, root, goals, hpol = setup(0, use=use)
    for reading in ('credence', 'worlds'):
        lo, hi = 0.0, 1.0
        for _ in range(50):
            mid = (lo + hi) / 2
            r = eval_worlds(t, root, goals, hpol, (mid, 1 - mid), reading)
            lo, hi = (lo, mid) if r['pi']['E'].get('new', 0) > 0.5 else (mid, hi)
        print(f"  use={use} {reading}: new iff p > {hi:.4f}")

print("\nfinite beta_r, base tree: P(test) at the root")
for beta in (1.0, 5.0, 20.0):
    for reading in ('credence', 'worlds'):
        print(f"  beta={beta} {reading}: " + "  ".join(f"p={p}: {one_round(p, reading, beta=beta)[0]['pi']['D']['test']:.3f}" for p in (0.3, 0.5, 0.7, 0.8, 0.9)))
