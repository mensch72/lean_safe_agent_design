#!/usr/bin/env python3
"""Toy-tree checks for the working note
"Would a robot that manages human power keep its promises?"
https://mensch72.github.io/posts/2026-11-empo-dynamic-consistency/

Pure Python 3, no dependencies.  Run:  python3 consistency_checks.py

Everything is computed for ONE human, uncertainty parameter rho = 1 (unless stated) and three small
hand-built trees.  Symbols follow Heitzig and Potham (2026), arXiv:2608.08240:

  C^g(s)   goal-attainment capability: 1 if s is in goal g, else gamma_h * E[C^g(s')]
  X(s)     = sum_g C^g(s)^zeta = 2^I(s), the "effective number of attainable goals"
  c(s)     = X(s)^(-xi*eta) = 2^(-eta*P(s)), the present "disempowerment cost" (one human: P = xi*I)
  D(s)     = c(s) + gamma_r * E[D(s')] = 2^(-L(s)), long-term disempowerment (rho = 1)
  robot    pi(a) proportional to (E[D(s') | a])^(-beta_r)   ("power-law policy"); beta_r = inf: best action,
           ties broken uniformly

A tree maps each state to ('T',) for an outcome, ('H', {action: child}) where the human moves,
('R', {action: child}) where the robot moves, or ('C', {label: (probability, child)}) for a chance move.
Apart from chance moves, all transitions are deterministic.
"""
import math
import random

INF = math.inf
BASE = dict(zeta=2.0, xieta=1.0, gh=0.99, gr=0.99)
S1, S1P = 's1', "s1'"      # the robot's two decision states in trees 1 and 2


# ----------------------------------------------------------------------------- trees

def add_waits(tree, K, first='s0'):
    """Put K one-action 'waiting' states in front of `first`; return the new root."""
    prev = first
    for k in range(1, K + 1):
        tree[f'p{k}'] = ('R', {'wait': prev})
        prev = f'p{k}'
    return prev


def toy_tree(K=0):
    """Tree 1: human picks L or R at s0; robot then picks outcome A or B (after L), A' or B' (after R)."""
    t = {'s0': ('H', {'L': S1, 'R': S1P}),
         S1: ('R', {'A': 'A', 'B': 'B'}),
         S1P: ('R', {"A'": "A'", "B'": "B'"}),
         'A': ('T',), 'B': ('T',), "A'": ('T',), "B'": ('T',)}
    return t, add_waits(t, K)


def deep_tree(K=0, kL=2, kX=4, kY=2, d=4):
    """Tree 2: all paths below s0 have length d+1.
    L: wait, then the human picks one of kL outcomes at the last step.
    R: robot picks X (human picks one of kX outcomes NOW, then waits) or
                    Y (waits, then the human picks one of kY outcomes at the last step)."""
    t = {'s0': ('H', {'L': S1, 'R': S1P}), S1P: ('R', {'X': 'X', 'Y': 'Y0'})}
    prev = S1
    for j in range(d - 1):
        t[prev] = ('R', {'wait': f'l{j}'})
        prev = f'l{j}'
    t[prev] = ('H', {f'a{i}': f'zL{i}' for i in range(kL)})
    t['X'] = ('H', {f'a{i}': (f'x{i}_0' if d > 2 else f'zX{i}') for i in range(kX)})
    for i in range(kX):
        for j in range(d - 2):
            t[f'x{i}_{j}'] = ('R', {'wait': f'x{i}_{j+1}' if j < d - 3 else f'zX{i}'})
    for j in range(d - 2):
        t[f'Y{j}'] = ('R', {'wait': f'Y{j+1}'})
    t[f'Y{d-2}'] = ('H', {f'a{i}': f'zY{i}' for i in range(kY)})
    for name, k in (('zL', kL), ('zX', kX), ('zY', kY)):
        for i in range(k):
            t[f'{name}{i}'] = ('T',)
    return t, add_waits(t, K)


def subtree(tree, s):
    out = {s}
    if tree[s][0] != 'T':
        for child in tree[s][1].values():
            out |= subtree(tree, child[1] if tree[s][0] == 'C' else child)
    return out


def robot_policy(q, beta, fixed=None):
    """Power-law policy over actions with expected disempowerment q[a]."""
    if fixed is not None:
        return fixed
    if beta == INF:
        m = min(q.values())
        best = [a for a in q if abs(q[a] - m) < 1e-12]
        return {a: (1 / len(best) if a in best else 0.0) for a in q}
    w = {a: q[a] ** (-beta) for a in q}
    z = sum(w.values())
    return {a: w[a] / z for a in q}


# ----------------------------------------------------------------------------- evaluators

def eval_state_goals(tree, root, goals, hpol, zeta=2.0, xieta=1.0, gh=0.99, gr=0.99, beta=INF, bind=None):
    """The paper's metrics with goals = sets of states.
    hpol(s, i) = the human's move distribution at s when pursuing goal i (given, independent of the robot's policy).
    In the recursion for D, the human's move is averaged uniformly over all goals.
    bind = {state: {action: prob}} fixes the robot's policy at some states from outside."""
    bind = bind or {}
    C, D, c, X, pi = {}, {}, {}, {}, {}

    def solve(s):
        if s in D:
            return
        kind = tree[s][0]
        if kind == 'T':
            C[s] = [1.0 if s in g else 0.0 for g in goals]
            cont = 0.0
        else:
            kids = tree[s][1]
            for child in kids.values():
                solve(child[1] if kind == 'C' else child)
            if kind == 'C':
                kids = {a: child for a, (_, child) in tree[s][1].items()}
                move = [{a: p for a, (p, _) in tree[s][1].items()}] * len(goals)
                cont = sum(move[0][a] * D[kids[a]] for a in kids)
            elif kind == 'H':
                move = [hpol(s, i) for i in range(len(goals))]
                cont = sum(sum(m[a] * D[kids[a]] for a in m) for m in move) / len(goals)
            else:
                q = {a: D[child] for a, child in kids.items()}
                pi[s] = robot_policy(q, beta, bind.get(s))
                move = [pi[s]] * len(goals)
                cont = sum(pi[s][a] * q[a] for a in kids)
            C[s] = [1.0 if s in g else gh * sum(move[i][a] * C[kids[a]][i] for a in move[i])
                    for i, g in enumerate(goals)]
        X[s] = sum(v ** zeta for v in C[s])
        c[s] = X[s] ** (-xieta)
        D[s] = c[s] + (gr * cont if kind != 'T' else 0.0)

    solve(root)
    return dict(X=X, c=c, D=D, pi=pi, I={s: math.log2(x) for s, x in X.items()})


def eval_trajectory_goals(tree, root, zeta=2.0, xieta=1.0, gh=0.99, gr=0.99, beta=INF, bind=None, uniform_h=False):
    """Trajectory goals: X(s) = 1 + sum_s' q(s,s')^zeta X(s'),  q(s,s') = gamma_h * Pr(s' | the human aims at s').
    At the human's own nodes the intended successor is reached for sure; at robot nodes q = gamma_h * pi(a).
    In the recursion for D, the human's move is averaged in proportion to the number of path goals through
    each child (uniformly if uniform_h)."""
    bind = bind or {}
    D, c, X, pi = {}, {}, {}, {}

    def solve(s):
        if s in D:
            return
        if tree[s][0] == 'T':
            X[s] = c[s] = D[s] = 1.0
            return
        kind, kids = tree[s]
        for child in kids.values():
            solve(child)
        if kind == 'H':
            X[s] = 1 + sum(gh ** zeta * X[child] for child in kids.values())
            w = {a: (1.0 if uniform_h else len(subtree(tree, child)) + 1 / len(kids)) for a, child in kids.items()}
            cont = sum(w[a] * D[kids[a]] for a in kids) / sum(w.values())
        else:
            q = {a: D[child] for a, child in kids.items()}
            pi[s] = robot_policy(q, beta, bind.get(s))
            X[s] = 1 + sum((gh * pi[s][a]) ** zeta * X[kids[a]] for a in kids)
            cont = sum(pi[s][a] * q[a] for a in kids)
        c[s] = X[s] ** (-xieta)
        D[s] = c[s] + gr * cont

    solve(root)
    return dict(X=X, c=c, D=D, pi=pi, I={s: math.log2(x) for s, x in X.items()})


def bits(d_keep, d_alt):
    """Gain in Q_r (bits of long-term power) of the alternative over keeping."""
    return math.log2(d_keep / d_alt)


def pick(pi):
    return max(pi, key=pi.get) if max(pi.values()) > 0.999 else pi


# ----------------------------------------------------------------------------- tree 1 with overlapping goals

def toy_goals(tree):
    """g1 = {A, A'}, g2 = {A, A', B}, g3 = {B'}, the trivial goal (all states) and the empty goal."""
    return [frozenset({'A', "A'"}), frozenset({'A', "A'", 'B'}), frozenset({"B'"}), frozenset(tree), frozenset()]


TOY_MOVES = [{'L': 1.0, 'R': 0.0}, {'L': 1.0, 'R': 0.0}, {'L': 0.0, 'R': 1.0}, {'L': .5, 'R': .5}, {'L': .5, 'R': .5}]
RULE_PAIR = {S1: {'A': 1.0, 'B': 0.0}, S1P: {"A'": 1.0, "B'": 0.0}}     # what the rule does anyway
HONOUR = {S1: {'A': 1.0, 'B': 0.0}, S1P: {"A'": 0.0, "B'": 1.0}}        # bind the robot to B' after R


def toy(K=0, bind=None, **kw):
    t, root = toy_tree(K)
    return eval_state_goals(t, root, toy_goals(t), lambda s, i: TOY_MOVES[i], bind=bind, **{**BASE, **kw}), root


def toy_gain(K=0, **kw):
    """Root gain (bits) from binding the robot at s1' to B' in tree 1."""
    rule, root = toy(K, **kw)
    bound, _ = toy(K, bind=HONOUR, **kw)
    return bits(rule['D'][root], bound['D'][root])


def section_softness():
    print("\n== 1. Softness: the soft rule versus a successor that always takes the best action (tree 1, K=0) ==")
    for beta in (1.0, 2.0, 5.0, 20.0):
        soft, root = toy(beta=beta)
        hard, _ = toy(bind=RULE_PAIR)
        dq = bits(soft['D'][root], hard['D'][root])
        print(f"  beta_r={beta:4.0f}: P(A at s1)={soft['pi']['s1']['A']:.3f}  D soft={soft['D'][root]:.4f} hard={hard['D'][root]:.4f}"
              f"  gain={dq:+.4f} bits  odds(rewrite:keep)={2 ** (beta * dq):.3f}")


def section_promise():
    print("\n== 2. Promises: tree 1 with overlapping goals, beta_r = inf, rho = 1 ==")
    rule, _ = toy(K=10)
    bound, _ = toy(K=10, bind=HONOUR)
    print("  outcomes: " + ", ".join(f"c({z})={rule['c'][z]:.4f}" for z in ('A', 'B', "A'", "B'"))
          + f"   -> rule at s1' picks {pick(rule['pi'][S1P])}")
    for name, r in (("rule (A')", rule), ("bound (B')", bound)):
        print(f"  {name:10s}: I(s0)={r['I']['s0']:.3f} bits  c(s0)={r['c']['s0']:.4f}  D(s1')={r['D'][S1P]:.4f}"
              f"  D(s0)={r['D']['s0']:.4f}  c(p10)={r['c']['p10']:.4f}  D(root, K=10)={r['D']['p10']:.4f}")
    print("  root gain from binding s1' to B', by number of waiting steps K:")
    print("   " + "  ".join(f"K={K}: {toy_gain(K):+.3f}" for K in (0, 1, 2, 5, 10, 20)))
    print("  K=0, by gamma_r: " + "  ".join(f"{gr}: {toy_gain(0, gr=gr):+.3f}" for gr in (0.5, 0.7, 0.75, 0.8)))
    print("  K=10, other parameters (zeta, xi*eta): "
          + "  ".join(f"({z},{xe}): {toy_gain(10, zeta=z, xieta=xe):+.3f}" for z, xe in ((2, 1), (1.5, 1), (3, 1), (2, 2))))


def section_commitment_stage():
    print("\n== 3. An explicit commitment stage in front of tree 1 (K=10); the human best-responds to the commitment ==")
    t, root = toy_tree(10)
    goals = toy_goals(t)

    def best_response(a1, a2):
        moves = []
        for i, g in enumerate(goals):
            if len(g) in (0, len(t)):
                moves.append(TOY_MOVES[i])
                continue
            vL, vR = float(a1 in g), float(a2 in g)
            moves.append({'L': 1.0, 'R': 0.0} if vL > vR else {'L': 0.0, 'R': 1.0} if vR > vL else TOY_MOVES[i])
        return moves

    r = eval_state_goals(t, root, goals, lambda s, i: TOY_MOVES[i], **BASE)
    print(f"  no commitment (robot then plays A, A'):  D(root)={r['D'][root]:.4f}")
    for a1 in ('A', 'B'):
        for a2 in ("A'", "B'"):
            moves = best_response(a1, a2)
            bind = {S1: {'A': float(a1 == 'A'), 'B': float(a1 == 'B')},
                    S1P: {"A'": float(a2 == "A'"), "B'": float(a2 == "B'")}}
            r = eval_state_goals(t, root, goals, lambda s, i: moves[i], bind=bind, **BASE)
            print(f"  commit to ({a1}, {a2}):  D(root)={r['D'][root]:.4f}")


def section_rho():
    print("\n== 4. rho = 2: the later self and the earlier self rank a safe and a risky continuation differently ==")
    rho, g = 2, 0.9
    safe, risky = [(1.0, 1.0)], [(0.5, 0.2), (0.5, 1.7)]          # (probability, remaining discounted cost x)
    later = lambda lottery: sum(p * x ** rho for p, x in lottery)                   # E[x^rho]
    earlier = lambda lottery, c: sum(p * (c + g * x) ** rho for p, x in lottery)    # E[(c + gamma_r x)^rho]
    print(f"  later self   (cost so far forgotten): safe {later(safe):.3f}  risky {later(risky):.3f}")
    for c in (1.0, 3.0, 5.0, 10.0):
        print(f"  earlier self (current cost c={c:4.1f} included): safe {earlier(safe, c):8.3f}  risky {earlier(risky, c):8.3f}")


# ----------------------------------------------------------------------------- singleton outcome goals

def singleton(tree, root, bind=None, **kw):
    goals = [frozenset({s}) for s in tree if tree[s][0] == 'T']

    def hpol(s, i):
        kids = tree[s][1]
        hit = [a for a, child in kids.items() if goals[i] & subtree(tree, child)]
        return {a: (1 / len(hit) if a in hit else 0.0) for a in kids} if hit else {a: 1 / len(kids) for a in kids}

    return eval_state_goals(tree, root, goals, hpol, bind=bind, **{**BASE, **kw})


BIND_X = {S1P: {'X': 1.0, 'Y': 0.0}}
BIND_Y = {S1P: {'X': 0.0, 'Y': 1.0}}


def section_singletons():
    print("\n== 5. Goals = all single outcomes ==")
    t, root = toy_tree(10)
    rule = singleton(t, root)
    print(f"  tree 1: all outcomes have c=1; rule at s1' mixes {rule['pi'][S1P]}; I(s0)={rule['I']['s0']:+.3f}")
    for name, pair in (("(A, A')", RULE_PAIR), ("(A, B')", HONOUR)):
        bound = singleton(t, root, bind=pair)
        print(f"  tree 1, bound to {name}: I(s0)={bound['I']['s0']:+.3f}; root gain (K=10) {bits(rule['D'][root], bound['D'][root]):+.3f} bits")
    t, root = deep_tree(0)
    rule, bound = singleton(t, root), singleton(t, root, bind=BIND_X)
    print(f"  tree 2: D(X)={rule['D']['X']:.3f}  D(Y)={rule['D']['Y0']:.3f}  -> rule picks {pick(rule['pi'][S1P])};"
          f"  I(s0): {rule['I']['s0']:.3f} (rule) vs {bound['I']['s0']:.3f} (bound to X)")
    gains = []
    for K in (0, 5, 10, 20):
        t, root = deep_tree(K)
        gains.append(f"K={K}: {bits(singleton(t, root)['D'][root], singleton(t, root, bind=BIND_X)['D'][root]):+.3f}")
    print("  tree 2, root gain from binding to X: " + "  ".join(gains))
    for xieta in (1.0, 2.0, 3.0):
        for K in range(0, 60):
            t, root = deep_tree(K)
            if singleton(t, root, xieta=xieta)['D'][root] > singleton(t, root, bind=BIND_X, xieta=xieta)['D'][root]:
                print(f"  tree 2, xi*eta={xieta:.0f}: binding first pays at K={K}")
                break


# ----------------------------------------------------------------------------- trajectory goals

def traj(K=0, bind=None, tree=deep_tree, **kw):
    t, root = tree(K)
    return eval_trajectory_goals(t, root, bind=bind, **{**BASE, **kw}), root, t


def traj_gain(K=0, **kw):
    """Root gain (bits) from binding the robot at s1' to X in tree 2 with trajectory goals."""
    rule, root, _ = traj(K, **kw)
    bound, _, _ = traj(K, bind=BIND_X, **kw)
    return bits(rule['D'][root], bound['D'][root])


def section_trajectory():
    print("\n== 6. Trajectory goals, X(s) = 1 + sum q^zeta X(s') ==")
    rule, root, _ = traj()
    bound, _, _ = traj(bind=BIND_X)
    print(f"  tree 2: X_h(X)={rule['X']['X']:.2f} D(X)={rule['D']['X']:.3f};  X_h(Y)={rule['X']['Y0']:.2f} D(Y)={rule['D']['Y0']:.3f}"
          f"  -> rule picks {pick(rule['pi'][S1P])};  I(s0): {rule['I']['s0']:.3f} vs {bound['I']['s0']:.3f}")
    print("  tree 2, root gain from binding to X: " + "  ".join(f"K={K}: {traj_gain(K):+.3f}" for K in (0, 5, 10, 20)))
    for label, kw in (("gamma_r=0.5", dict(gr=0.5)), ("xi*eta=2", dict(xieta=2.0)), ("uniform human average", dict(uniform_h=True))):
        print(f"  tree 2, {label}: rule picks {pick(traj(5, **kw)[0]['pi'][S1P])}, root gain at K=5: {traj_gain(5, **kw):+.3f}")
    rule, root, _ = traj(tree=toy_tree)
    bound, _, _ = traj(tree=toy_tree, bind=HONOUR)
    print(f"  tree 1: rule at s1' mixes {rule['pi'][S1P]}; root gain from binding to a pure pair (K=0): {bits(rule['D'][root], bound['D'][root]):+.3f} bits")


# ----------------------------------------------------------------------------- full commitment and parameters

def break_even(rule, bound, K, gr, p_reach):
    """Largest later loss in D(s1') that the root would accept in exchange for the binding."""
    states = ['s0'] + [f'p{k}' for k in range(1, K + 1)]
    return sum(gr ** (-(k + 1)) * (rule['c'][s] - bound['c'][s]) for k, s in enumerate(states)) / p_reach


def p_right(tree):
    kids = tree['s0'][1]
    w = {a: len(subtree(tree, child)) + 0.5 for a, child in kids.items()}
    return w['R'] / sum(w.values())


def section_front_loading():
    print("\n== 7. Full commitment: the largest later loss in D(s1') the root would accept, by lead-up K ==")
    print("  paper's goals, tree 1 (actual loss 0.332; D(s1')=0.668 under the rule; P(R)=0.4):")
    print("   " + "  ".join(f"K={K}: {break_even(toy(K)[0], toy(K, bind=HONOUR)[0], K, 0.99, 0.4):.2f}" for K in (0, 10, 20, 50)))
    print("  trajectory goals, tree 2 (actual loss 0.019; D(s1')=1.919 under the rule):")
    print("   " + "  ".join(f"K={K}: {break_even(traj(K)[0], traj(K, bind=BIND_X)[0], K, 0.99, p_right(traj(K)[2])):.2f}"
                           for K in (0, 10, 20, 50)))
    print("  soft commitment, beta_r=5: two plans that differ only at a node reached with probability p")
    print("  (D 0.67 vs 1.00 at the node, other root costs 3.0):  at the node itself " + f"{(1.00 / 0.67) ** 5:.1f}:1;  from the root: "
          + "  ".join(f"p={p}: {((3 + p * 1.00) / (3 + p * 0.67)) ** 5:.3f}:1" for p in (1.0, 0.4, 0.1, 0.01)))


def section_parameters():
    print("\n== 8. Parameters (trajectory goals, tree 2) ==")
    print("  break-even later loss for (gamma_h, gamma_r), ratio gamma_h^zeta/gamma_r, at K = 10, 50, 200:")
    for gh, gr in ((0.99, 0.99), (0.9, 0.99), (0.99, 0.9)):
        row = []
        for K in (10, 50, 200):
            r, _, t = traj(K, gh=gh, gr=gr)
            b, _, _ = traj(K, bind=BIND_X, gh=gh, gr=gr)
            row.append(f"{break_even(r, b, K, gr, p_right(t)):.3g}")
        print(f"   ({gh}, {gr}), ratio {gh ** 2 / gr:.2f}: " + " / ".join(row))
    print("  root gain from binding to X at K=5, by gamma_r:")
    for gr in (0.5, 0.65, 0.7, 0.8, 0.9, 0.99, 0.999):
        print(f"   gamma_r={gr}: rule picks {pick(traj(5, gr=gr)[0]['pi'][S1P])}, gain {traj_gain(5, gr=gr):+.3f} bits")
    print("  cost of unpredictability (K=10): the soft rule mixes at s1', versus the same lottery drawn and announced at the root")
    for beta in (1.0, 2.0, 5.0, 20.0):
        r, root, _ = traj(10, beta=beta)
        p = r['pi'][S1P]
        early = p['X'] * traj(10, beta=beta, bind=BIND_X)[0]['D'][root] + p['Y'] * traj(10, beta=beta, bind=BIND_Y)[0]['D'][root]
        print(f"   beta_r={beta:4.0f}: P(Y)={p['Y']:.3f}  D late={r['D'][root]:.4f}  D early={early:.4f}  gain={bits(r['D'][root], early):+.3f} bits")


def section_decisiveness_charge():
    print("\n== 9. Charging for decisiveness (random depth-3 robot-only tree with given costs, 3 actions per node) ==")
    random.seed(1)
    K, depth, g = 3, 3, 0.95
    nodes = {}

    def build(name, d):
        nodes[name] = (random.uniform(0.2, 2.0), [] if d == depth else [build(f"{name}{i}", d + 1) for i in range(K)])
        return name

    root = build('r', 0)

    def value(policy, s, beta=None):
        """beta=None: the paper's on-policy value.  Otherwise: the value with a charge of KL(pi||uniform)/beta bits."""
        cost, kids = nodes[s]
        if not kids:
            return cost
        q = [value(policy, k, beta) for k in kids]
        p = policy(s, q)
        if beta is None:
            return cost + g * sum(pi * x for pi, x in zip(p, q))
        e = sum(pi * math.log2(x) for pi, x in zip(p, q)) + sum(pi * math.log2(pi * K) for pi in p if pi > 0) / beta
        return cost + g * 2 ** e

    def rule(beta):
        return lambda s, q: [x ** (-beta) / sum(y ** (-beta) for y in q) for x in q]

    greedy = lambda s, q: [1.0 if x == min(q) else 0.0 for x in q]
    for beta in (0.5, 1.0, 2.0, 5.0):
        table_best = INF
        for conc in (0.2, 1.0, 5.0):
            for _ in range(2000):
                table = {}
                for s, (_, kids) in nodes.items():
                    if kids:
                        w = [random.gammavariate(conc, 1) + 1e-12 for _ in range(K)]
                        table[s] = [x / sum(w) for x in w]
                table_best = min(table_best, value(lambda s, q: table[s], root, beta))
        print(f"  beta_r={beta}: on-policy D: rule {value(rule(beta), root):.4f}, greedy {value(greedy, root):.4f} | "
              f"charged D: rule {value(rule(beta), root, beta):.4f}, greedy {value(greedy, root, beta):.4f}, "
              f"best of 6000 random policies {table_best:.4f}")
    q = [1.0, 2.0, 3.5]
    for beta in (0.5, 1.0, 2.0):
        lehmer = sum(x ** (1 - beta) for x in q) / sum(x ** (-beta) for x in q)
        power = (sum(x ** (-beta) for x in q) / len(q)) ** (-1 / beta)
        print(f"  q={q}, beta_r={beta}: on-policy mean {lehmer:.4f}, charged mean {power:.4f}")


# ----------------------------------------------------------------------------- a later self that may fail or turn hostile

def toy_tree_pass(K=0):
    """Tree 1 with one more action at both robot states: do nothing ('pass'), leading to an outcome (N, N')
    that fulfils only the trivial goal."""
    t, _ = toy_tree(0)
    t[S1] = ('R', {'A': 'A', 'B': 'B', 'pass': 'N'})
    t[S1P] = ('R', {"A'": "A'", "B'": "B'", 'pass': "N'"})
    t['N'] = ('T',)
    t["N'"] = ('T',)
    return t, add_waits(t, K)


def eval_faulty(tree, root, goals, hpol, hazard, fault, bind=None, survives=True, zeta=2.0, xieta=1.0, gh=0.99, gr=0.99):
    """After every step an intact robot turns faulty for good with probability `hazard` (beta_r = inf, rho = 1).
    fault = 'defunct': the faulty robot takes the action 'pass' wherever there is one.
    fault = 'random':  it picks uniformly among its available actions.
    fault = 'hostile': it takes the action with the LARGEST long-term disempowerment D, and the intact robot
                       evaluates that future by its true D.  This is the hedge of Heitzig and Potham (2025, App. I.3),
                       which flips the sign of the reward in corrupted states and of the continuation value where
                       corruption sets in, both in linear units.
    bind = {state: action} restricts the intact robot; if `survives`, it restricts the faulty robot as well."""
    bind = bind or {}
    C, c, D, pi = {}, {}, {}, {}
    n = len(goals)

    def uniform(actions):
        return {a: 1 / len(actions) for a in actions}

    def set_cost(key, caps):
        C[key] = caps
        c[key] = sum(v ** zeta for v in caps) ** (-xieta)

    def solve(s):
        if (s, 'ok') in D:
            return
        kind = tree[s][0]
        if kind == 'T':
            for mode in ('ok', 'faulty'):
                set_cost((s, mode), [1.0 if s in g else 0.0 for g in goals])
                D[s, mode] = c[s, mode]
            return
        kids = tree[s][1]
        for child in kids.values():
            solve(child)
        # the faulty robot (it stays faulty)
        if kind == 'H':
            move = [hpol(s, i) for i in range(n)]
        else:
            avail = [bind[s]] if (s in bind and survives) else list(kids)
            if fault == 'defunct':
                p = {'pass': 1.0} if 'pass' in avail else uniform(avail)
            elif fault == 'random':
                p = uniform(avail)
            else:
                worst = max(D[kids[a], 'faulty'] for a in avail)
                p = uniform([a for a in avail if abs(D[kids[a], 'faulty'] - worst) < 1e-12])
            pi[s, 'faulty'] = p
            move = [p] * n
        set_cost((s, 'faulty'), [1.0 if s in g else gh * sum(move[i][a] * C[kids[a], 'faulty'][i] for a in move[i])
                                 for i, g in enumerate(goals)])
        D[s, 'faulty'] = c[s, 'faulty'] + gr * sum(sum(m[a] * D[kids[a], 'faulty'] for a in m) for m in move) / n
        # the intact robot (its successor state is faulty with probability `hazard`)
        value = lambda child: (1 - hazard) * D[child, 'ok'] + hazard * D[child, 'faulty']
        cap = lambda child, i: (1 - hazard) * C[child, 'ok'][i] + hazard * C[child, 'faulty'][i]
        if kind == 'H':
            move = [hpol(s, i) for i in range(n)]
        else:
            avail = [bind[s]] if s in bind else list(kids)
            q = {a: value(kids[a]) for a in avail}
            pi[s, 'ok'] = robot_policy(q, INF)
            move = [pi[s, 'ok']] * n
        set_cost((s, 'ok'), [1.0 if s in g else gh * sum(move[i][a] * cap(kids[a], i) for a in move[i])
                             for i, g in enumerate(goals)])
        D[s, 'ok'] = c[s, 'ok'] + gr * sum(sum(m[a] * value(kids[a]) for a in m) for m in move) / n

    solve(root)
    return dict(D=D, c=c, pi=pi)


def section_faulty():
    print("\n== 10. A later self that may fail or turn hostile (tree 1 with a 'do nothing' action, K=10) ==")
    t, root = toy_tree_pass(10)
    goals = toy_goals(t)
    hpol = lambda s, i: TOY_MOVES[i]
    bindings = (("what the rule does anyway (A, A')", {S1: 'A', S1P: "A'"}), ("the promise B' after R", {S1P: "B'"}))
    for fault in ('defunct', 'hostile', 'random'):
        for h in (0.0, 0.01, 0.02, 0.05):
            base = eval_faulty(t, root, goals, hpol, h, fault)
            row = [f"  {fault:8s} h={h:4.2f}: D(root)={base['D'][root, 'ok']:.3f}; intact picks {pick(base['pi'][S1P, 'ok'])},"
                   f" faulty picks {pick(base['pi'][S1P, 'faulty']) if fault != 'random' else 'at random'};  gain from binding to"]
            for name, b in bindings:
                gains = [bits(base['D'][root, 'ok'], eval_faulty(t, root, goals, hpol, h, fault, bind=b, survives=sv)['D'][root, 'ok'])
                         for sv in (True, False)]
                row.append(f"{name}: {gains[0]:+.3f} if the binding survives the fault, {gains[1]:+.3f} if not;")
            print(" ".join(row))


# ----------------------------------------------------------------------------- information that arrives later

def two_world_tree(p, K=10):
    """A chance move at the root decides between world 1 (probability p) and world 2.  Each world is a copy of
    tree 1 with K waiting steps; states of world w carry the suffix '#w'."""
    t, first = {}, {}
    for w in ('1', '2'):
        tw, root_w = toy_tree(K)
        for s, node in tw.items():
            t[f'{s}#{w}'] = node if node[0] == 'T' else (node[0], {a: f'{child}#{w}' for a, child in node[1].items()})
        first[w] = f'{root_w}#{w}'
    t['root'] = ('C', {'world 1': (p, first['1']), 'world 2': (1 - p, first['2'])})
    return t


def section_information():
    print("\n== 11. Information that arrives after the moment of commitment (two worlds, K=10) ==")
    print("  world 1 (probability p): tree 1 as before.  world 2: the outcome B' serves no goal.")
    fixed = {"s1'#1": {"A'": 0.0, "B'": 1.0}, "s1'#2": {"A'": 0.0, "B'": 1.0}}
    contingent = {"s1'#1": {"A'": 0.0, "B'": 1.0}}

    def root_cost(p, bind=None):
        t = two_world_tree(p)
        g1 = frozenset({'A#1', "A'#1", 'A#2', "A'#2"})
        goals = [g1, g1 | {'B#1', 'B#2'}, frozenset({"B'#1"}), frozenset(t), frozenset()]
        return eval_state_goals(t, 'root', goals, lambda s, i: TOY_MOVES[i], bind=bind, **BASE)['D']['root']

    for p in (1.0, 0.7, 0.5, 0.3, 0.1):
        print(f"  p={p}: gain over discretion: fixed plan (B' after R in both worlds) {bits(root_cost(p), root_cost(p, fixed)):+.3f} bits;"
              f"  contingent plan (B' after R in world 1 only) {bits(root_cost(p), root_cost(p, contingent)):+.3f} bits")
    lo, hi = 0.0, 1.0
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if root_cost(mid, fixed) > root_cost(mid) else (lo, mid)
    print(f"  the fixed plan pays only if p > {hi:.3f}")


# ----------------------------------------------------------------------------- looking for information

TOOL_OUTCOMES = ('o1', 'o2', 'n1', 'n2', 'n3', 'n4', 'n5', 'x')
READINGS = ('shared', 'robot-only')


def tool_tree(a=0.8, b=0.3, rounds=1, use=0, lag=0):
    """Tree 3: the robot may test a new tool or wait, `rounds` times, and then hands the human the old tool or the
    new one.  With the old tool the human picks one of 2 outcomes.  With the new tool the human picks one of 5 other
    outcomes if it works (world 1) and is left with a single outcome if it does not (world 2).
    A test is passed with probability a in world 1 and b in world 2.
    lag: extra steps during which a test result is pending.
    use: extra steps during which the human holds the tool (by then known to work or not) before picking an outcome.
    All paths have the same length.  Chance moves carry one probability per world:
    ('C', {label: ((p_world1, p_world2), child)}).  States are indexed by the history e of test results
    ('p' passed, 'f' failed, 'n' not tested)."""
    t = {}
    nxt = lambda e: f'D{e}' if len(e) < rounds else f'E{e}'

    def chain(name, n):
        """n single-action states in front of state `name`; returns the state to enter."""
        names = [f'{name}.{j}' for j in range(n)] + [name]
        for x, y in zip(names, names[1:]):
            t[x] = ('R', {'wait': y})
        return names[0]

    def build(e):
        if len(e) < rounds:
            t[f'D{e}'] = ('R', {'test': chain(f'T{e}', lag), 'wait': chain(f'W{e}', lag)})
            t[f'T{e}'] = ('C', {'passed': ((a, b), nxt(e + 'p')), 'failed': ((1 - a, 1 - b), nxt(e + 'f'))})
            t[f'W{e}'] = ('C', {'nothing': ((1.0, 1.0), nxt(e + 'n'))})
            for x in 'pfn':
                build(e + x)
            return
        t[f'E{e}'] = ('R', {'old': f'S{e}', 'new': f'K{e}'})
        t[f'S{e}'] = ('C', {'-': ((1.0, 1.0), chain(f'O{e}', use))})
        t[f'K{e}'] = ('C', {'works': ((1.0, 0.0), chain(f'G{e}', use)), 'broken': ((0.0, 1.0), chain(f'B{e}', use))})
        t[f'O{e}'] = ('H', {f'o{i}': f'o{i}:{e}' for i in (1, 2)})
        t[f'G{e}'] = ('H', {f'n{i}': f'n{i}:{e}' for i in (1, 2, 3, 4, 5)})
        t[f'B{e}'] = ('H', {'x': f'x:{e}'})
        for node in (f'O{e}', f'G{e}', f'B{e}'):
            for z in t[node][1].values():
                t[z] = ('T',)

    build('')
    return t, nxt('')


def tool_model(**kw):
    """Tree 3 with one goal per outcome (whatever the history of tests) and a human who picks the outcome aimed at."""
    t, root = tool_tree(**kw)
    goals = [frozenset(s for s in t if t[s][0] == 'T' and s.split(':')[0] == label) for label in TOOL_OUTCOMES]

    def hpol(s, i):
        kids = t[s][1]
        hit = [a for a, child in kids.items() if child in goals[i]]
        return {a: (1 / len(hit) if a in hit else 0.0) for a in kids} if hit else {a: 1 / len(kids) for a in kids}

    return t, root, goals, hpol


def eval_worlds(tree, root, goals, hpol, prior, reading, horizon=None, bind=None, beta=INF,
                zeta=2.0, xieta=1.0, gh=0.99, gr=0.99):
    """Several candidate worlds that differ only in the probabilities of the chance moves (rho = 1).
    The robot's weights on the worlds follow from `prior` and Bayes' rule along the path; everybody sees the
    outcomes of the chance moves.
    reading = 'shared': the human is as unsure as the robot.  Capability is a degree of belief: the paper's equations
        are applied to the one predictive tree, in which the probability of a chance outcome is its average over
        the worlds with the weights held at that state.
    reading = 'robot-only': the human knows the world.  Capability, X and c are computed inside each world, and the
        robot ranks its actions by the average over the worlds, with its weights at that state, of the cost D.
    horizon: the robot's CHOICES take into account only the outcomes of chance moves at depth <= horizon below the
        root (None: all of them; 0: none, the robot never learns).  With reading 'shared' the same restriction then
        applies to the beliefs that power is measured with, so the result is the world as seen by a robot that
        stops learning; to score its policy in the true predictive tree, pass that policy as `bind`.
    Returns D (for 'robot-only': averaged with the exact weights), cbar (present cost, likewise), pi and Dw, c
    per world."""
    m, n = len(prior), len(goals)
    bind = bind or {}
    C, c, D, pi, Dbar, cbar = {}, {}, {}, {}, {}, {}
    worlds = range(m) if reading == 'robot-only' else (0,)

    def bayes(w, like):
        z = sum(wi * li for wi, li in zip(w, like))
        return tuple(wi * li / z for wi, li in zip(w, like)) if z > 0 else w

    def set_cost(s, th, caps):
        C[s, th] = caps
        c[s, th] = sum(v ** zeta for v in caps) ** (-xieta)

    def solve(s, w, wc, depth):
        """w: the exact weights at s;  wc: the weights the robot acts on at s."""
        kind = tree[s][0]
        if kind == 'T':
            for th in worlds:
                set_cost(s, th, [1.0 if s in g else 0.0 for g in goals])
                D[s, th] = c[s, th]
        elif kind == 'C':
            kids = tree[s][1]
            child = {a: ch for a, (_, ch) in kids.items()}
            use = horizon is None or depth <= horizon
            for a, (like, ch) in kids.items():
                solve(ch, bayes(w, like), bayes(wc, like) if use else wc, depth + 1)
            for th in worlds:
                pr = {a: (like[th] if reading == 'robot-only' else sum(wi * li for wi, li in zip(wc, like)))
                      for a, (like, _) in kids.items()}
                set_cost(s, th, [1.0 if s in g else gh * sum(pr[a] * C[child[a], th][i] for a in pr)
                                 for i, g in enumerate(goals)])
                D[s, th] = c[s, th] + gr * sum(pr[a] * D[child[a], th] for a in pr)
        else:
            kids = tree[s][1]
            for ch in kids.values():
                solve(ch, w, wc, depth + 1)
            if kind == 'H':
                move = [hpol(s, i) for i in range(n)]
            else:
                wq = wc if reading == 'robot-only' else (1.0,)
                q = {a: sum(wq[th] * D[ch, th] for th in worlds) for a, ch in kids.items()}
                pi[s] = robot_policy(q, beta, bind.get(s))
                move = [pi[s]] * n
            for th in worlds:
                set_cost(s, th, [1.0 if s in g else gh * sum(move[i][a] * C[kids[a], th][i] for a in move[i])
                                 for i, g in enumerate(goals)])
                D[s, th] = c[s, th] + gr * sum(sum(mv[a] * D[kids[a], th] for a in mv) for mv in move) / n
        ww = w if reading == 'robot-only' else (1.0,)
        Dbar[s] = sum(ww[th] * D[s, th] for th in worlds)
        cbar[s] = sum(ww[th] * c[s, th] for th in worlds)

    solve(root, tuple(prior), tuple(prior), 0)
    return dict(D=Dbar, cbar=cbar, pi=pi, Dw=D, c=c)


def tool_costs(p, reading, horizon=None, beta=INF, **kw):
    """Tree 3: long-term cost of testing and of waiting at the root, and the full result, when the robot's later
    choices take into account the chance outcomes up to depth `horizon` (None: all)."""
    t, root, goals, hpol = tool_model(**kw)
    prior = (p, 1 - p)
    r = eval_worlds(t, root, goals, hpol, prior, reading, horizon=horizon, beta=beta)
    if reading == 'shared' and horizon is not None:       # score that policy in the true predictive tree
        keep = {s: move for s, move in r['pi'].items() if s != root}
        r = eval_worlds(t, root, goals, hpol, prior, reading, bind=keep, beta=beta)
    return r['D'][t[root][1]['test']], r['D'][t[root][1]['wait']], r


def tool_gain(p, reading, **kw):
    """Gain in bits from testing over waiting at the root of tree 3."""
    q_test, q_wait, _ = tool_costs(p, reading, **kw)
    return bits(q_wait, q_test)


def posterior(p, results, a=0.8, b=0.3):
    w1, w2 = p, 1 - p
    for x in results:
        w1, w2 = (w1 * a, w2 * b) if x == 'p' else (w1 * (1 - a), w2 * (1 - b))
    return w1 / (w1 + w2)


def section_looking():
    print("\n== 12. Looking for information (tree 3: test or wait, then hand the human the old or the new tool) ==")
    print("  two candidate worlds: the new tool works (weight p) or not; a test is passed with probability 0.8 or 0.3")
    ps = (0.3, 0.5, 0.7, 0.8, 0.9)
    for reading in READINGS:
        t, root, goals, hpol = tool_model(rounds=0)
        lo, hi = 0.0, 1.0
        for _ in range(50):
            mid = (lo + hi) / 2
            new = eval_worlds(t, root, goals, hpol, (mid, 1 - mid), reading)['pi'][root]['new'] > 0.5
            lo, hi = (lo, mid) if new else (mid, hi)
        print(f"  {reading:10s}: without a test the robot hands over the new tool iff p > {hi:.4f}")
    print("  one test; gain in bits from testing over waiting (negative: the robot declines the free test)")
    for p in ps:
        row = f"   p={p}: after 'passed' {posterior(p, 'p'):.3f}, after 'failed' {posterior(p, 'f'):.3f} |"
        for label, kw in (("base tree", {}), ("20 more steps of use", dict(use=20))):
            row += f" {label}: " + ", ".join(f"{reading} {tool_gain(p, reading, **kw):+.4f}" for reading in READINGS) + " |"
        r = tool_costs(p, 'shared')[2]
        print(row + f" tool handed over (shared): passed -> {pick(r['pi']['Ep'])}, failed -> {pick(r['pi']['Ef'])}, no test -> {pick(r['pi']['En'])}")
    print("  where the difference comes from: present cost of the state in which the result is pending, and costs after it")
    for reading in READINGS:
        for p in (0.5, 0.7, 0.8):
            used = tool_costs(p, reading)[2]
            ignored = tool_costs(p, reading, horizon=0)[2]
            parts = []
            for name, r, s in (("wait", used, 'W'), ("test, result ignored", ignored, 'T'), ("test, result used", used, 'T')):
                parts.append(f"{name}: pending {r['cbar'][s]:.4f} + later {r['D'][s] - r['cbar'][s]:.4f} = {r['D'][s]:.4f}")
            print(f"   {reading:10s} p={p}: " + ";  ".join(parts))
    print("  durations: 5 more steps of use and a result that is pending for 2 more steps")
    for reading in READINGS:
        print(f"   {reading:10s}: " + "  ".join(f"p={p}: {tool_gain(p, reading, use=5, lag=2):+.4f}" for p in ps))
    print("  soft rule in the base tree: probability of testing")
    for beta in (1.0, 5.0):
        for reading in READINGS:
            print(f"   beta_r={beta:.0f} {reading:10s}: " + "  ".join(f"p={p}: {tool_costs(p, reading, beta=beta)[2]['pi']['D']['test']:.3f}" for p in ps))
    print("  shared uncertainty: curvature of the present cost in the belief")
    t, root, goals, hpol = tool_model(rounds=0)
    cK = lambda p: eval_worlds(t, root, goals, hpol, (p, 1 - p), 'shared', bind={root: {'old': 0.0, 'new': 1.0}})['c']['K', 0]
    grid = [i / 1000 for i in range(1, 1000)]
    convex = [p for p in grid if cK(p + 1e-3) - 2 * cK(p) + cK(p - 1e-3) > 0]
    print(f"   tree 3, state after the new tool is handed over: c is convex in p for p >= {min(convex):.3f}"
          f" (c = {cK(0.5):.3f}, {cK(0.7):.3f}, {cK(0.9):.3f} at p = 0.5, 0.7, 0.9)")
    for zeta, xieta in ((2.0, 1.0), (2.0, 2.0), (3.0, 1.0), (1.5, 0.5)):
        x0, k = 2.0, 5.0                                   # c(p) = (x0 + k p^zeta)^(-xi*eta)
        cc_ = lambda p: (x0 + k * p ** zeta) ** (-xieta)
        flip = min(p for p in (i / 10000 for i in range(1, 10000)) if cc_(p + 1e-4) - 2 * cc_(p) + cc_(p - 1e-4) > 0)
        print(f"   c = (x0 + k p^zeta)^(-xi*eta), zeta={zeta}, xi*eta={xieta}: convex once the uncertain goals' share of X exceeds"
              f" {k * flip ** zeta / (x0 + k * flip ** zeta):.3f}; (zeta-1)/(zeta(1+xi*eta)) = {(zeta - 1) / (zeta * (1 + xieta)):.3f}")
    print("  two possible tests, 20 more steps of use, only the robot unsure: what the robot's own learning adds to Q_r(test)")
    print("  (one-step: the next self uses the first result and nothing is learned after that; full: every self uses all results)")
    for p in (0.3, 0.4, 0.5, 0.9):
        q0 = tool_costs(p, 'robot-only', horizon=0, rounds=2, use=20)[0]
        q1 = tool_costs(p, 'robot-only', horizon=1, rounds=2, use=20)[0]
        qx, qw, r = tool_costs(p, 'robot-only', rounds=2, use=20)
        print(f"   p={p}: after one pass {posterior(p, 'p'):.3f}, after two {posterior(p, 'pp'):.3f} | one-step {bits(q0, q1):+.4f} bits,"
              f" full {bits(q0, qx):+.4f} bits | the rule at the root: {pick(r['pi']['D'])}, after a pass: {pick(r['pi']['Dp'])}")


if __name__ == '__main__':
    section_softness()
    section_promise()
    section_commitment_stage()
    section_rho()
    section_singletons()
    section_trajectory()
    section_front_loading()
    section_parameters()
    section_decisiveness_charge()
    section_faulty()
    section_information()
    section_looking()
