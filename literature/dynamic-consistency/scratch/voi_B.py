import sys, math
sys.path.insert(0, '.'); sys.dont_write_bytecode = True
import consistency_checks as cc
sys.path.insert(0, '/tmp')
from voi_explore import test_tree, goals_for, post, root_q
INF = math.inf
ZETA, XIETA, GH, GR = 2.0, 1.0, 0.99, 0.99

def structure():
    t = test_tree(0.5, 0.5, 0.5, 'averaged')          # only the shape is used
    return t

def chance_probs(theta, node, t, a, b):
    kids = t[node][1]
    if node.startswith('T'): ph = a if theta == 1 else b; return {'h': ph, 'l': 1 - ph}
    if node.startswith('K'): return {'good': 1.0 if theta == 1 else 0.0, 'bad': 0.0 if theta == 1 else 1.0}
    return {k: 1.0 for k in kids}                      # S nodes

def eval_B(p, a, b, mode, beta=INF):
    """Power is measured inside each candidate world; the robot's choice at a node uses its weights there.
    mode: how the weights used for CHOOSING are formed: 'frozen' (prior), 'one-step' (first observation), 'exact'."""
    t = structure(); goals = goals_for(t); n = len(goals)
    C, c, D, pi = {}, {}, {}, {}
    def weights(obs):
        if mode == 'frozen': w1 = p
        elif mode == 'one-step': w1 = post(p, obs[:1], a, b)
        else: w1 = post(p, obs, a, b)
        return {1: w1, 2: 1 - w1}
    def solve(s, obs):
        kind = t[s][0]
        if kind == 'T':
            for th in (1, 2):
                C[s, th] = [1.0 if s in g else 0.0 for g in goals]; c[s, th] = sum(v ** ZETA for v in C[s, th]) ** (-XIETA); D[s, th] = c[s, th]
            return
        if kind == 'C':
            kids = {k: ch for k, (_, ch) in t[s][1].items()}
            for k, ch in kids.items(): solve(ch, obs + (k if s.startswith('T') else ''))
            for th in (1, 2):
                pr = chance_probs(th, s, t, a, b)
                C[s, th] = [1.0 if s in g else GH * sum(pr[k] * C[kids[k], th][i] for k in kids) for i, g in enumerate(goals)]
                c[s, th] = sum(v ** ZETA for v in C[s, th]) ** (-XIETA)
                D[s, th] = c[s, th] + GR * sum(pr[k] * D[kids[k], th] for k in kids)
            return
        kids = t[s][1]
        for k, ch in kids.items(): solve(ch, obs + ('n' if s in ('W1',) or s.startswith('W2') else ''))
        w = weights(obs)
        q = {k: sum(w[th] * D[ch, th] for th in (1, 2)) for k, ch in kids.items()}
        pi[s] = cc.robot_policy(q, beta)
        for th in (1, 2):
            C[s, th] = [1.0 if s in g else GH * sum(pi[s][k] * C[kids[k], th][i] for k in kids) for i, g in enumerate(goals)]
            c[s, th] = sum(v ** ZETA for v in C[s, th]) ** (-XIETA)
            D[s, th] = c[s, th] + GR * sum(pi[s][k] * D[kids[k], th] for k in kids)
    solve('root', '')
    val = lambda node: p * D[node, 1] + (1 - p) * D[node, 2]
    return {act: val(ch) for act, ch in t['root'][1].items()}, pi

print("(B) power measured per candidate world, costs averaged over worlds")
for (a, b) in ((0.9, 0.2), (0.8, 0.3)):
    for p in (0.2, 0.4, 0.6, 0.9):
        q0, pi0 = eval_B(p, a, b, 'frozen'); q1, pi1 = eval_B(p, a, b, 'one-step'); qe, pie = eval_B(p, a, b, 'exact')
        v1, ve = math.log2(q0['test'] / q1['test']), math.log2(q0['test'] / qe['test'])
        print(f"signal ({a},{b}) p={p}: q(test) frozen={q0['test']:.4f} one-step={q1['test']:.4f} exact={qe['test']:.4f};  q(wait) exact={qe['wait']:.4f};"
              f"  VoI(test) one-step {v1:+.3f}, exact {ve:+.3f} bits;  picks: frozen {cc.pick(pi0['root'])}, one-step {cc.pick(pi1['root'])}, exact {cc.pick(pie['root'])}")
print("\n(A) paper's convention (robot's ignorance inside the tree's chance moves), for comparison")
for (a, b) in ((0.9, 0.2), (0.8, 0.3)):
    for p in (0.2, 0.4, 0.6, 0.9):
        qa, ra = root_q(p, a, b, 'averaged'); q1, r1 = root_q(p, a, b, 'one-step'); qe, re = root_q(p, a, b, 'exact')
        print(f"signal ({a},{b}) p={p}: q(test) averaged={qa['test']:.4f} one-step={q1['test']:.4f} exact={qe['test']:.4f}; q(wait) exact={qe['wait']:.4f};"
              f"  'VoI'(test) one-step {math.log2(qa['test']/q1['test']):+.3f}, exact {math.log2(qa['test']/qe['test']):+.3f};  exact picks {cc.pick(re['pi']['root'])}")
