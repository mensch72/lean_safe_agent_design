import sys, math, re
sys.path.insert(0, '.')
sys.dont_write_bytecode = True
import consistency_checks as cc
note = open('index.qmd').read()
ok = True
def check(label, value, written):
    """value: computed float; written: the string as it appears in the note."""
    global ok
    dec = len(written.split('.')[1]) if '.' in written else 0
    good = (f"{abs(value):.{dec}f}" == written.lstrip('+-−')) and (written in note or written.lstrip('+-') in note)
    ok &= good
    print(f"{'ok ' if good else 'BAD'} {label:55s} computed {value:+.5f}  written {written}")

# Reason 1
for beta, g, o in ((1.0, '0.34', '1.26'), (2.0, '0.27', '1.46'), (5.0, '0.11', '1.48')):
    soft, root = cc.toy(beta=beta); hard, _ = cc.toy(bind=cc.RULE_PAIR)
    dq = cc.bits(soft['D'][root], hard['D'][root])
    check(f"softness gain beta={beta}", dq, g); check(f"softness odds beta={beta}", 2 ** (beta * dq), o)
# Tree 1 table
r, root = cc.toy(10); b, _ = cc.toy(10, bind=cc.HONOUR)
for label, v, w in (("I(s0) rule", r['I']['s0'], '1.55'), ("I(s0) bound", b['I']['s0'], '1.96'), ("c(s0) rule", r['c']['s0'], '0.342'),
                    ("c(s0) bound", b['c']['s0'], '0.258'), ("D(s1') rule", r['D'][cc.S1P], '0.668'), ("D(s1') bound", b['D'][cc.S1P], '1.000'),
                    ("D(s0) rule", r['D']['s0'], '1.003'), ("D(s0) bound", b['D']['s0'], '1.050'), ("D(root) rule", r['D'][root], '4.43'),
                    ("D(root) bound", b['D'][root], '3.63'), ("later loss", b['D'][cc.S1P] - r['D'][cc.S1P], '0.33')):
    check("tree1 " + label, v, w)
for K, w in ((1, '0.04'), (5, '0.22'), (10, '0.29'), (20, '0.33')):
    check(f"tree1 gain K={K}", cc.toy_gain(K), w)
print("   tree1 K=0 gain by gamma_r:", {g: round(cc.toy_gain(0, gr=g), 4) for g in (0.6, 0.7, 0.72, 0.75)})
print("   quarter:", 1 - b['c']['s0'] / r['c']['s0'], 1 - b['c']['p10'] / r['c']['p10'])
# singletons
t, root = cc.toy_tree(10); r = cc.singleton(t, root); b = cc.singleton(t, root, bind=cc.HONOUR)
check("singleton tree1 I rule", r['I']['s0'], '-0.06'); check("singleton tree1 I bound", b['I']['s0'], '0.94')
check("singleton tree1 gain", cc.bits(r['D'][root], b['D'][root]), '0.92')
t, root = cc.deep_tree(0); r = cc.singleton(t, root); b = cc.singleton(t, root, bind=cc.BIND_X)
check("tree2 D(X)", r['D']['X'], '3.27'); check("tree2 D(Y)", r['D']['Y0'], '2.52')
check("tree2 I rule", r['I']['s0'], '1.86'); check("tree2 I bound", b['I']['s0'], '2.44')
for K, w in ((0, '-0.11'), (5, '+0.08'), (10, '+0.20'), (20, '+0.34')):
    t, root = cc.deep_tree(K)
    check(f"tree2 singleton gain K={K}", cc.bits(cc.singleton(t, root)['D'][root], cc.singleton(t, root, bind=cc.BIND_X)['D'][root]), w)
print("   chain costs in X:", [round(r['c'][s], 3) for s in ('X', 'x0_0', 'x0_1')], " in Y:", [round(r['c'][s], 3) for s in ('Y0', 'Y1', 'Y2')])
# path goals
r, root, _ = cc.traj(); b, _, _ = cc.traj(bind=cc.BIND_X)
for label, v, w in (("X_h(X)", r['X']['X'], '12.5'), ("X_h(Y)", r['X']['Y0'], '4.8'), ("D(X)", r['D']['X'], '1.88'), ("D(Y)", r['D']['Y0'], '1.76'),
                    ("I rule", r['I']['s0'], '3.61'), ("I bound", b["I"]["s0"], "4.29"), ("D(s1') rule", r['D'][cc.S1P], '1.92'),
                    ("later loss", b['D'][cc.S1P] - r['D'][cc.S1P], '0.02')):
    check("path " + label, v, w)
for K, w in ((0, '0.01'), (5, '0.09'), (10, '0.12'), (20, '0.15')):
    check(f"path gain K={K}", cc.traj_gain(K), w)
r, root, _ = cc.traj(tree=cc.toy_tree); b, _, _ = cc.traj(tree=cc.toy_tree, bind=cc.HONOUR)
check("path tree1 tie-break", cc.bits(r['D'][root], b['D'][root]), '0.17')
print("   path goals: later self's pick by gamma_r:", {g: cc.pick(cc.traj(5, gr=g)[0]['pi'][cc.S1P]) for g in (0.5, 0.6, 0.65, 0.7)})
# front-loading
for K, w in ((0, '0.21'), (10, '2.57'), (20, '5.35'), (50, '16.2')):
    check(f"break-even tree1 K={K}", cc.break_even(cc.toy(K)[0], cc.toy(K, bind=cc.HONOUR)[0], K, 0.99, 0.4), w)
for K, w in ((0, '0.04'), (10, '0.31'), (20, '0.45'), (50, '0.65')):
    check(f"break-even path K={K}", cc.break_even(cc.traj(K)[0], cc.traj(K, bind=cc.BIND_X)[0], K, 0.99, cc.p_right(cc.traj(K)[2])), w)
check("soft commitment at node", (1.00 / 0.67) ** 5, '7.4'); check("soft commitment from root p=0.1", ((3 + .1) / (3 + .067)) ** 5, '1.05')
# parameters
for (gh, gr), ws in (((0.99, 0.99), ('0.31', '0.65', '0.88')), ((0.9, 0.99), ('0.45', '0.55', '0.55')), ((0.99, 0.9), ('0.53', '8.5', None))):
    for K, w in zip((10, 50, 200), ws):
        r, _, t = cc.traj(K, gh=gh, gr=gr); b, _, _ = cc.traj(K, bind=cc.BIND_X, gh=gh, gr=gr)
        v = cc.break_even(r, b, K, gr, cc.p_right(t))
        if w: check(f"break-even gh={gh} gr={gr} K={K}", v, w)
        else: print(f"    break-even gh={gh} gr={gr} K={K}: {v:.3g} (written: about 10^6)")
    print(f"    ratio {gh**2/gr:.2f}")
for g, w in ((0.7, '0.41'), (0.8, '0.28'), (0.9, '0.16'), (0.99, '0.09'), (0.999, '0.08')):
    check(f"path gain K=5 gamma_r={g}", cc.traj_gain(5, gr=g), w)
for beta in (1.0, 2.0, 5.0, 20.0):
    r, root, _ = cc.traj(10, beta=beta); p = r['pi'][cc.S1P]
    early = p['X'] * cc.traj(10, beta=beta, bind=cc.BIND_X)[0]['D'][root] + p['Y'] * cc.traj(10, beta=beta, bind=cc.BIND_Y)[0]['D'][root]
    print(f"    unpredictability beta={beta}: {cc.bits(r['D'][root], early):+.3f} bits (written: about 0.1)")
print("ALL OK" if ok else "SOME MISMATCH")

# ---- additions: hazard and information
ok2 = True
def check2(label, value, written):
    global ok2
    dec = len(written.split('.')[1]) if '.' in written else 0
    good = (f"{abs(value):.{dec}f}" == written.lstrip('+-−')) and (written in note)
    ok2 &= good
    print(f"{'ok ' if good else 'BAD'} {label:55s} computed {value:+.5f}  written {written}")
t, root = cc.toy_tree_pass(10); goals = cc.toy_goals(t); hp = lambda s, i: cc.TOY_MOVES[i]
B = {"rule": {cc.S1: 'A', cc.S1P: "A'"}, "promise": {cc.S1P: "B'"}}
exp = {0.01: ('0.22', '0.37', '0.24'), 0.02: ('0.41', '0.44', '0.21'), 0.05: ('0.80', '0.57', '0.14')}
for fault in ('defunct', 'hostile'):
    for h, (a, b, c_) in exp.items():
        base = cc.eval_faulty(t, root, goals, hp, h, fault)['D'][root, 'ok']
        g = lambda bd, sv: cc.bits(base, cc.eval_faulty(t, root, goals, hp, h, fault, bind=B[bd], survives=sv)['D'][root, 'ok'])
        check2(f"{fault} h={h} rule/holds", g('rule', True), a); check2(f"{fault} h={h} promise/holds", g('promise', True), b)
        check2(f"{fault} h={h} promise/lapses", g('promise', False), c_)
        assert abs(g('rule', False)) < 1e-12
fixed = {"s1'#1": {"A'": 0.0, "B'": 1.0}, "s1'#2": {"A'": 0.0, "B'": 1.0}}; cont = {"s1'#1": {"A'": 0.0, "B'": 1.0}}
def rc(p, bind=None):
    tt = cc.two_world_tree(p); g1 = frozenset({'A#1', "A'#1", 'A#2', "A'#2"})
    gs = [g1, g1 | {'B#1', 'B#2'}, frozenset({"B'#1"}), frozenset(tt), frozenset()]
    return cc.eval_state_goals(tt, 'root', gs, lambda s, i: cc.TOY_MOVES[i], bind=bind, **cc.BASE)['D']['root']
for p, (a, b) in {1.0: ('+0.30', '+0.30'), 0.7: ('+0.15', '+0.20'), 0.5: ('+0.06', '+0.13'), 0.3: ('−0.02', '+0.08'), 0.1: ('−0.10', '+0.02')}.items():
    check2(f"info p={p} fixed", cc.bits(rc(p), rc(p, fixed)), a); check2(f"info p={p} contingent", cc.bits(rc(p), rc(p, cont)), b)
print("ADDITIONS OK" if ok2 else "ADDITIONS MISMATCH")

# ---- additions: looking for information (tree 3)
ok3 = True
def check3(label, value, written):
    global ok3
    dec = len(written.split('.')[1]) if '.' in written else 0
    good = (f"{abs(value):.{dec}f}" == written.lstrip('+-−')) and (written in note) and ((value < 0) == (written[0] in '-−') or abs(value) < 1e-9)
    ok3 &= good
    print(f"{'ok ' if good else 'BAD'} {label:55s} computed {value:+.5f}  written {written}")
def truth(label, cond):
    global ok3
    ok3 &= bool(cond)
    print(f"{'ok ' if cond else 'BAD'} {label}")
ps = (0.3, 0.5, 0.7, 0.8, 0.9)
table = {('shared', 0): ('0', '−0.068', '−0.008', '−0.090', '−0.015'), ('robot-only', 0): ('0', '+0.004', '+0.071', '−0.006', '0'),
         ('shared', 20): ('0', '+0.077', '+0.160', '+0.036', '−0.005'), ('robot-only', 20): ('0', '+0.100', '+0.185', '+0.063', '0')}
for (reading, use), row in table.items():
    for p, w in zip(ps, row):
        v = cc.tool_gain(p, reading, use=use)
        if w == '0': truth(f"tree3 gain {reading} use={use} p={p} is zero ({v:+.2e})", abs(v) < 1e-9)
        else: check3(f"tree3 gain {reading} use={use} p={p}", v, w)
for reading, w in (('shared', '0.614'), ('robot-only', '0.625')):
    t, root, goals, hpol = cc.tool_model(rounds=0); lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if cc.eval_worlds(t, root, goals, hpol, (mid, 1 - mid), reading)['pi'][root]['new'] > 0.5 else (mid, hi)
    check3(f"tree3 threshold {reading}", hi, w)
for reading in cc.READINGS:
    for use in (0, 20):
        for p in ps:
            r = cc.tool_costs(p, reading, use=use)[2]['pi']
            changes = (cc.pick(r['Ep']) != cc.pick(r['En'])) or (cc.pick(r['Ef']) != cc.pick(r['En']))
            truth(f"tree3 {reading} use={use} p={p}: a result changes the tool = {changes}", changes == (p in (0.5, 0.7, 0.8)))
            if changes: truth(f"   long-use entry positive" if use else "   (base)", (use == 0) or cc.tool_gain(p, reading, use=use) > 0)
used = cc.tool_costs(0.7, 'shared')[2]; ign = cc.tool_costs(0.7, 'shared', horizon=0)[2]
check3("tree3 shared p=0.7 wait", used['D']['W'], '2.64'); check3("tree3 shared p=0.7 test ignored", ign['D']['T'], '2.81')
check3("tree3 shared p=0.7 test used", used['D']['T'], '2.65')
check3("tree3 shared p=0.7 later saving", (ign['D']['T'] - ign['cbar']['T']) - (used['D']['T'] - used['cbar']['T']), '0.32')
check3("tree3 shared p=0.7 pending increase", used['cbar']['T'] - ign['cbar']['T'], '0.17')
truth("tree3 shared p=0.7: ignoring changes nothing in the pending state", abs(ign['cbar']['T'] - used['cbar']['W']) < 1e-12)
for reading, p, expect in (('shared', 0.5, True), ('shared', 0.8, True), ('robot-only', 0.8, True), ('shared', 0.7, False), ('robot-only', 0.5, False), ('robot-only', 0.7, False)):
    u = cc.tool_costs(p, reading)[2]['D']['T']; i = cc.tool_costs(p, reading, horizon=0)[2]['D']['T']
    truth(f"tree3 {reading} p={p}: earlier self prefers the result ignored = {i < u - 1e-12}", (i < u - 1e-12) == expect)
for reading, row in (('shared', ('-0.14', '-0.02', '-0.11')), ('robot-only', ('-0.01', '+0.08', '-0.02'))):
    for p, w in zip((0.5, 0.7, 0.8), row):
        check3(f"tree3 durations {reading} p={p}", cc.tool_gain(p, reading, use=5, lag=2), w)
for beta in (1.0,):
    for reading in cc.READINGS:
        pr = [cc.tool_costs(p, reading, beta=beta)[2]['pi']['D']['test'] for p in ps]
        truth(f"tree3 beta=1 {reading}: P(test) in [0.495, 0.515): {[round(x, 3) for x in pr]}", all(0.495 <= x < 0.515 for x in pr))
for p, w1, wx in ((0.3, '0', '+0.04'), (0.4, '-0.01', '+0.11')):
    q0 = cc.tool_costs(p, 'robot-only', horizon=0, rounds=2, use=20)[0]; q1 = cc.tool_costs(p, 'robot-only', horizon=1, rounds=2, use=20)[0]
    qx = cc.tool_costs(p, 'robot-only', rounds=2, use=20)[0]
    if w1 == '0': truth(f"tree3 one-step p={p} zero ({cc.bits(q0, q1):+.2e})", abs(cc.bits(q0, q1)) < 1e-9)
    else: check3(f"tree3 one-step p={p}", cc.bits(q0, q1), w1)
    check3(f"tree3 full p={p}", cc.bits(q0, qx), wx)
truth("posteriors at p=0.3: one pass below, two passes above 0.625", cc.posterior(0.3, 'p') < 0.625 < cc.posterior(0.3, 'pp'))
z, m, x0, k = 2.0, 1.0, 2.0, 5.0
c_ = lambda p: (x0 + k * p ** z) ** (-m)
flip = min(p for p in (i / 100000 for i in range(1, 100000)) if c_(p + 1e-5) - 2 * c_(p) + c_(p - 1e-5) > 0)
truth(f"curvature threshold share {k*flip**z/(x0+k*flip**z):.4f} = 1/4", abs(k * flip ** z / (x0 + k * flip ** z) - 0.25) < 1e-3)
print("TREE 3 OK" if ok3 else "TREE 3 MISMATCH")
