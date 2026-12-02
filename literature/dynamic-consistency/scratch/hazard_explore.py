import sys, math
sys.path.insert(0, '.'); sys.dont_write_bytecode = True
import consistency_checks as cc
INF = math.inf

def toy_tree_pass(K=0):
    t, _ = cc.toy_tree(0)
    t[cc.S1] = ('R', {'A': 'A', 'B': 'B', 'pass': 'N'})
    t[cc.S1P] = ('R', {"A'": "A'", "B'": "B'", 'pass': "N'"})
    t['N'] = ('T',); t["N'"] = ('T',)
    return t, cc.add_waits(t, K)

def eval_faulty(tree, root, goals, hpol, hazard, fault, bind=None, survives=True, zeta=2.0, xieta=1.0, gh=0.99, gr=0.99, literal=False):
    """After every step an intact robot turns faulty for good with probability `hazard`.
    fault: 'pass' (takes 'pass' where available), 'random' (uniform over available actions),
           'evil' (takes the action with the largest long-term disempowerment D).
    bind = {state: action}; survives: whether the binding also restricts the faulty robot.
    literal=True: the log-unit sign flips as literally written in the ADT appendix (for comparison only)."""
    bind = bind or {}
    C, X, c, D, Dc, pi = {}, {}, {}, {}, {}, {}
    def setc(key, caps):
        C[key] = caps; X[key] = sum(v ** zeta for v in caps); c[key] = X[key] ** (-xieta)
    def uni(acts): return {a: 1 / len(acts) for a in acts}
    def solve(s):
        if (s, 'ok') in D: return
        kind = tree[s][0]
        if kind == 'T':
            for m in ('ok', 'bad'):
                setc((s, m), [1.0 if s in g else 0.0 for g in goals]); D[s, m] = c[s, m]
            Dc[s] = 1 / c[s, 'bad']
            return
        kids = tree[s][1]
        for ch in kids.values(): solve(ch)
        n = len(goals)
        # faulty mode
        if kind == 'H':
            move = [hpol(s, i) for i in range(n)]
        else:
            avail = [bind[s]] if (s in bind and survives) else list(kids)
            if fault == 'pass': p = {'pass': 1.0} if 'pass' in avail else uni(avail)
            elif fault == 'random': p = uni(avail)
            else:
                if literal:
                    best = min(Dc[kids[a]] for a in avail); p = uni([a for a in avail if abs(Dc[kids[a]] - best) < 1e-12])
                else:
                    worst = max(D[kids[a], 'bad'] for a in avail); p = uni([a for a in avail if abs(D[kids[a], 'bad'] - worst) < 1e-12])
            pi[s, 'bad'] = p; move = [p] * n
        setc((s, 'bad'), [1.0 if s in g else gh * sum(move[i][a] * C[kids[a], 'bad'][i] for a in move[i]) for i, g in enumerate(goals)])
        D[s, 'bad'] = c[s, 'bad'] + gr * sum(sum(m[a] * D[kids[a], 'bad'] for a in m) for m in move) / n
        Dc[s] = 1 / c[s, 'bad'] + gr * sum(sum(m[a] * Dc[kids[a]] for a in m) for m in move) / n
        # intact mode
        bad_value = (lambda ch: 1 / Dc[ch]) if (literal and fault == 'evil') else (lambda ch: D[ch, 'bad'])
        val = lambda ch: (1 - hazard) * D[ch, 'ok'] + hazard * bad_value(ch)
        cap = lambda ch, i: (1 - hazard) * C[ch, 'ok'][i] + hazard * C[ch, 'bad'][i]
        if kind == 'H':
            move = [hpol(s, i) for i in range(n)]
        else:
            avail = [bind[s]] if s in bind else list(kids)
            q = {a: val(kids[a]) for a in avail}; best = min(q.values())
            p = uni([a for a in avail if abs(q[a] - best) < 1e-12])
            pi[s, 'ok'] = p; move = [p] * n
        setc((s, 'ok'), [1.0 if s in g else gh * sum(move[i][a] * cap(kids[a], i) for a in move[i]) for i, g in enumerate(goals)])
        D[s, 'ok'] = c[s, 'ok'] + gr * sum(sum(m[a] * val(kids[a]) for a in m) for m in move) / n
    solve(root)
    return dict(D=D, c=c, pi=pi, X=X, Dc=Dc)

BINDS = {"none": {}, "as the rule (A, A')": {cc.S1: 'A', cc.S1P: "A'"}, "promise (B' after R)": {cc.S1P: "B'"}, "promise + rule (A, B')": {cc.S1: 'A', cc.S1P: "B'"}}
K = 10
t, root = toy_tree_pass(K); goals = cc.toy_goals(t); hp = lambda s, i: cc.TOY_MOVES[i]
# sanity: hazard 0 reproduces the old numbers
r0 = eval_faulty(t, root, goals, hp, 0.0, 'evil')
print("hazard 0: D(root) =", round(r0['D'][root, 'ok'], 4), " (expected 4.4274);  bound to B':", round(eval_faulty(t, root, goals, hp, 0.0, 'evil', bind=BINDS["promise (B' after R)"])['D'][root, 'ok'], 4), "(expected 3.6253)")
for fault in ('pass', 'random', 'evil'):
    print(f"\n=== fault = {fault} ===")
    for h in (0.0, 0.01, 0.02, 0.05):
        base = eval_faulty(t, root, goals, hp, h, fault)
        row = [f"h={h:4.2f}: D none={base['D'][root,'ok']:.3f}; faulty picks s1:{cc.pick(base['pi'][cc.S1,'bad'])} s1':{cc.pick(base['pi'][cc.S1P,'bad'])}; intact picks {cc.pick(base['pi'][cc.S1P,'ok'])}"]
        print("  " + row[0])
        for name, b in list(BINDS.items())[1:]:
            g1 = math.log2(base['D'][root, 'ok'] / eval_faulty(t, root, goals, hp, h, fault, bind=b, survives=True)['D'][root, 'ok'])
            g0 = math.log2(base['D'][root, 'ok'] / eval_faulty(t, root, goals, hp, h, fault, bind=b, survives=False)['D'][root, 'ok'])
            print(f"      {name:26s}: gain if binding survives the fault {g1:+.3f} bits | if not {g0:+.3f} bits")
print("\n=== literal log-unit sign flips (ADT appendix as written), evil ===")
for h in (0.0, 0.01, 0.05):
    base = eval_faulty(t, root, goals, hp, h, 'evil', literal=True)
    print(f"  h={h}: D(root)={base['D'][root,'ok']:.4f}  L(root)={-math.log2(base['D'][root,'ok']):+.3f} bits;  1/Dc(first successor)={1/base['Dc']['p9']:.4f} vs intact D there={base['D']['p9','ok']:.4f}")
