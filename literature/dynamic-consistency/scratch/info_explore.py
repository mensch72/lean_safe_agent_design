import sys, math
sys.path.insert(0, '.'); sys.dont_write_bytecode = True
import consistency_checks as cc

def two_world_tree(p, K=10):
    """A chance move at the root decides between world 1 (probability p) and world 2; each world is a copy of tree 1."""
    t = {}
    firsts = {}
    for w in ('1', '2'):
        tw, rootw = cc.toy_tree(K)
        ren = lambda x: f"{x}#{w}"
        for s, node in tw.items():
            t[ren(s)] = node if node[0] == 'T' else (node[0], {a: ren(ch) for a, ch in node[1].items()})
        firsts[w] = ren(rootw)
    t['root'] = ('C', {'world 1': (p, firsts['1']), 'world 2': (1 - p, firsts['2'])})
    return t

def goals_two_worlds(t):
    g1 = frozenset({'A#1', "A'#1", 'A#2', "A'#2"})
    g2 = g1 | {'B#1', 'B#2'}
    g3 = frozenset({"B'#1"})                      # in world 2 the outcome B' serves no goal
    return [g1, g2, g3, frozenset(t), frozenset()]

S1P1, S1P2 = "s1'#1", "s1'#2"
POL = {
    "discretion (rule everywhere)": {},
    "fixed plan: B' after R in both worlds": {S1P1: {"A'": 0.0, "B'": 1.0}, S1P2: {"A'": 0.0, "B'": 1.0}},
    "contingent plan: B' after R in world 1 only": {S1P1: {"A'": 0.0, "B'": 1.0}},
}
for p in (1.0, 0.9, 0.7, 0.5, 0.3, 0.1):
    t = two_world_tree(p); goals = goals_two_worlds(t)
    res = {name: cc.eval_state_goals(t, 'root', goals, lambda s, i: cc.TOY_MOVES[i], bind=b, **cc.BASE) for name, b in POL.items()}
    base = res["discretion (rule everywhere)"]
    out = [f"p={p}: D discretion={base['D']['root']:.4f} (rule picks {cc.pick(base['pi'][S1P1])} / {cc.pick(base['pi'][S1P2])})"]
    for name in list(POL)[1:]:
        out.append(f"{name}: {math.log2(base['D']['root'] / res[name]['D']['root']):+.3f} bits")
    print("  ".join(out))
t = two_world_tree(0.5); goals = goals_two_worlds(t)
r = cc.eval_state_goals(t, 'root', goals, lambda s, i: cc.TOY_MOVES[i], **cc.BASE)
print("world 2 outcomes c:", {z: round(r['c'][z], 3) for z in ('A#2', 'B#2', "A'#2", "B'#2")})
# threshold for the fixed plan
lo, hi = 0.0, 1.0
for _ in range(40):
    mid = (lo + hi) / 2
    t = two_world_tree(mid); goals = goals_two_worlds(t)
    a = cc.eval_state_goals(t, 'root', goals, lambda s, i: cc.TOY_MOVES[i], **cc.BASE)['D']['root']
    b = cc.eval_state_goals(t, 'root', goals, lambda s, i: cc.TOY_MOVES[i], bind=POL["fixed plan: B' after R in both worlds"], **cc.BASE)['D']['root']
    lo, hi = (mid, hi) if b > a else (lo, mid)
print("fixed plan pays only if p >", round(hi, 3))
