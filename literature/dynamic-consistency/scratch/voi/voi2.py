import sys, math
sys.dont_write_bytecode = True
sys.path.insert(0, '/home/claude/mensch72.github.io/posts/2026-11-empo-dynamic-consistency')
import consistency_checks as cc
INF = math.inf

def tool_tree(a, b, rounds=1, use=0, lag=0):
    """The robot may test a new tool or wait, `rounds` times, and then hands the human the old tool or the new one.
    Old tool: the human picks one of 2 outcomes.  New tool: one of 5 outcomes if it works (world 1), a single
    outcome if it does not (world 2).  A test is passed with probability a in world 1 and b in world 2.
    `lag`: extra steps during which a test result is pending;  `use`: extra steps during which the human holds
    the tool (already known to work or not) before picking an outcome.  All paths have the same length.
    Chance moves carry one probability per world: ('C', {label: ((p_world1, p_world2), child)}).
    States are indexed by the history e of test results ('p' passed, 'f' failed, 'n' not tested)."""
    t = {}
    nxt = lambda e: f'D{e}' if len(e) < rounds else f'E{e}'

    def chain(first, n, last):
        """`first` -> n single-action states -> `last`; returns the name of the state to enter."""
        names = [f'{first}.{j}' for j in range(n)] + [last]
        for x, y in zip(names, names[1:]):
            t[x] = ('R', {'wait': y})
        return names[0]

    def build(e):
        if len(e) < rounds:
            t[f'D{e}'] = ('R', {'test': chain(f'T{e}', lag, f'T{e}'), 'wait': chain(f'W{e}', lag, f'W{e}')})
            t[f'T{e}'] = ('C', {'passed': ((a, b), nxt(e + 'p')), 'failed': ((1 - a, 1 - b), nxt(e + 'f'))})
            t[f'W{e}'] = ('C', {'nothing': ((1.0, 1.0), nxt(e + 'n'))})
            for x in 'pfn':
                build(e + x)
            return
        t[f'E{e}'] = ('R', {'old': f'S{e}', 'new': f'K{e}'})
        t[f'S{e}'] = ('C', {'-': ((1.0, 1.0), chain(f'O{e}', use, f'O{e}'))})
        t[f'K{e}'] = ('C', {'works': ((1.0, 0.0), chain(f'G{e}', use, f'G{e}')),
                            'broken': ((0.0, 1.0), chain(f'B{e}', use, f'B{e}'))})
        t[f'O{e}'] = ('H', {f'o{i}': f'o{i}:{e}' for i in (1, 2)})
        t[f'G{e}'] = ('H', {f'n{i}': f'n{i}:{e}' for i in (1, 2, 3, 4, 5)})
        t[f'B{e}'] = ('H', {'x': f'x:{e}'})
        for node in (f'O{e}', f'G{e}', f'B{e}'):
            for z in t[node][1].values():
                t[z] = ('T',)

    build('')
    return t, nxt('')

LABELS = ('o1', 'o2', 'n1', 'n2', 'n3', 'n4', 'n5', 'x')

def tool_goals(t):
    """One goal per outcome, whatever the history of tests."""
    return [frozenset(s for s in t if t[s][0] == 'T' and s.split(':')[0] == lab) for lab in LABELS]

def tool_hpol(t, goals):
    def hpol(s, i):
        kids = t[s][1]
        hit = [a for a, child in kids.items() if child in goals[i]]
        return {a: (1 / len(hit) if a in hit else 0.0) for a in kids} if hit else {a: 1 / len(kids) for a in kids}
    return hpol

def eval_worlds(tree, root, goals, hpol, prior, reading, horizon=None, bind=None, beta=INF,
                zeta=2.0, xieta=1.0, gh=0.99, gr=0.99):
    """Several candidate worlds that differ only in the probabilities of the chance moves (rho = 1).
    The robot's weights on the worlds follow from `prior` and Bayes' rule along the path.
    reading = 'credence': the paper's equations on the single predictive tree.  The probability of a chance outcome
        is its average over worlds with the robot's weights at that state, so capability is a degree of belief.
    reading = 'worlds': capability, X and c are computed inside each world.  The robot ranks its actions by the
        average over worlds, with its weights at that state, of the long-term cost D.
    horizon: the robot's CHOICES use only the outcomes of chance moves at depth <= horizon below the root
        (None: all, 0: none).  In the 'credence' reading the same restriction applies to what power is measured
        with, so that the result is the world as a robot that stops learning sees it; score the resulting policy
        in the true predictive tree by passing it as `bind` with horizon=None.
    Returns D[s] (for 'worlds': the weighted average), c, pi, and the exact weights w[s]."""
    m, n = len(prior), len(goals)
    bind = bind or {}
    C, c, D, pi, W, Dbar = {}, {}, {}, {}, {}, {}
    worlds = range(m) if reading == 'worlds' else (0,)

    def bayes(w, like):
        z = sum(wi * li for wi, li in zip(w, like))
        return tuple(wi * li / z for wi, li in zip(w, like)) if z > 0 else w

    def set_cost(s, th, caps):
        C[s, th] = caps
        c[s, th] = sum(v ** zeta for v in caps) ** (-xieta)

    def solve(s, w, wc, depth):
        """w: exact weights at s;  wc: the weights the robot acts on at s."""
        W[s] = w
        kind = tree[s][0]
        if kind == 'T':
            for th in worlds:
                set_cost(s, th, [1.0 if s in g else 0.0 for g in goals])
                D[s, th] = c[s, th]
        else:
            kids = tree[s][1]
            if kind == 'C':
                child = {a: ch for a, (_, ch) in kids.items()}
                for a, (like, ch) in kids.items():
                    use = horizon is None or depth <= horizon
                    solve(ch, bayes(w, like), bayes(wc, like) if use else wc, depth + 1)
                for th in worlds:
                    wm = wc if reading == 'credence' else None
                    pr = {a: (sum(wi * li for wi, li in zip(wm, like)) if reading == 'credence' else like[th])
                          for a, (like, _) in kids.items()}
                    move = [pr] * n
                    set_cost(s, th, [1.0 if s in g else gh * sum(pr[a] * C[child[a], th][i] for a in pr) for i, g in enumerate(goals)])
                    D[s, th] = c[s, th] + gr * sum(pr[a] * D[child[a], th] for a in pr)
            else:
                for ch in kids.values():
                    solve(ch, w, wc, depth + 1)
                if kind == 'H':
                    move = [hpol(s, i) for i in range(n)]
                else:
                    wq = wc if reading == 'worlds' else (1.0,)
                    q = {a: sum(wq[th] * D[ch, th] for th in worlds) for a, ch in kids.items()}
                    pi[s] = cc.robot_policy(q, beta, bind.get(s))
                    move = [pi[s]] * n
                for th in worlds:
                    set_cost(s, th, [1.0 if s in g else gh * sum(move[i][a] * C[kids[a], th][i] for a in move[i])
                                     for i, g in enumerate(goals)])
                    D[s, th] = c[s, th] + gr * sum(sum(mv[a] * D[kids[a], th] for a in mv) for mv in move) / n
        Dbar[s] = sum(w[th] * D[s, th] for th in worlds) if reading == 'worlds' else D[s, 0]

    solve(root, tuple(prior), tuple(prior), 0)
    return dict(D=Dbar, Dw=D, c=c, pi=pi, w=W)
