import sys, math
sys.path.insert(0, '.'); sys.dont_write_bytecode = True
import consistency_checks as cc

def post(p, obs, a, b):
    """Posterior weight of model 1 after the observations in `obs` ('h', 'l' or 'n' for none)."""
    w1, w2 = p, 1 - p
    for o in obs:
        if o == 'h': w1, w2 = w1 * a, w2 * b
        elif o == 'l': w1, w2 = w1 * (1 - a), w2 * (1 - b)
    return w1 / (w1 + w2)

def test_tree(p, a, b, mode):
    """Two candidate world models.  In model 1 the risky action leads to the GOOD outcome, in model 2 to BAD.
    A test shows 'h' with probability a in model 1 and b in model 2.  The robot may test, wait or decide, twice.
    mode: 'averaged' (weights never updated), 'one-step' (updated after the first observation only),
          'exact' (updated after every observation)."""
    def belief(obs):
        if mode == 'averaged': return p
        if mode == 'one-step': return post(p, obs[:1], a, b)
        return post(p, obs, a, b)
    t = {'root': ('R', {'test': 'T1', 'wait': 'W1'}),
         'W1': ('R', {'go': 'D_n'})}
    def hi(w): return w * a + (1 - w) * b
    t['T1'] = ('C', {'h': (hi(belief('')), 'D_h'), 'l': (1 - hi(belief('')), 'D_l')})
    for x in 'hln':
        t[f'D_{x}'] = ('R', {'test': f'T2_{x}', 'wait': f'W2_{x}'})
        w = belief(x)                                   # belief when the second test is taken
        t[f'T2_{x}'] = ('C', {'h': (hi(w), f'E_{x}h'), 'l': (1 - hi(w), f'E_{x}l')})
        t[f'W2_{x}'] = ('R', {'go': f'E_{x}n'})
        for y in 'hln':
            e = x + y
            t[f'E_{e}'] = ('R', {'safe': f'S_{e}', 'risky': f'K_{e}'})
            t[f'S_{e}'] = ('C', {'s': (1.0, f'SAFE_{e}')})
            g = belief(e)
            t[f'K_{e}'] = ('C', {'good': (g, f'GOOD_{e}'), 'bad': (1 - g, f'BAD_{e}')})
            for z in ('SAFE', 'GOOD', 'BAD'): t[f'{z}_{e}'] = ('T',)
    return t

def goals_for(t):
    good = {s for s in t if s.startswith('GOOD_')}; safe = {s for s in t if s.startswith('SAFE_')}
    gs = [frozenset(good | safe)] * 0
    out = [frozenset(good | safe), frozenset(good | safe | {'_x'}) - {'_x'}]   # two goals fulfilled by GOOD and SAFE
    out = [frozenset(good | safe), frozenset(good | safe)]                      # (identical sets are separate goals here)
    out += [frozenset(good)] * 3                                                # three more fulfilled by GOOD only
    out += [frozenset(t), frozenset()]
    return out

def root_q(p, a, b, mode, policy_from=None, beta=math.inf):
    """q(root, action) under `mode`.  If policy_from is given, the robot's choices are those of the rule in that
    other mode (used to score the non-learning policy in the true predictive tree)."""
    t = test_tree(p, a, b, mode); goals = goals_for(t)
    bind = None
    if policy_from is not None:
        t0 = test_tree(p, a, b, policy_from)
        r0 = cc.eval_state_goals(t0, 'root', goals_for(t0), None, beta=beta, **cc.BASE)
        bind = {s: pi for s, pi in r0['pi'].items()}
    r = cc.eval_state_goals(t, 'root', goals, None, bind=bind, beta=beta, **cc.BASE)
    q = {act: r['D'][child] for act, child in t['root'][1].items()}
    return q, r

for (a, b) in ((0.9, 0.2), (0.8, 0.3)):
    for p in (0.2, 0.4, 0.6, 0.9):
        qa, ra = root_q(p, a, b, 'averaged')
        q1, r1 = root_q(p, a, b, 'one-step')
        qe, re = root_q(p, a, b, 'exact')
        voi1 = math.log2(qa['test'] / q1['test']); voie = math.log2(qa['test'] / qe['test'])
        print(f"signal ({a},{b}) prior p={p}: averaged model q(test)={qa['test']:.4f} q(wait)={qa['wait']:.4f} picks {cc.pick(ra['pi']['root'])};"
              f"  VoI(test): one-step {voi1:+.3f} bits, exact {voie:+.3f} bits;  with one-step term picks {cc.pick(r1['pi']['root'])}, exact picks {cc.pick(re['pi']['root'])};"
              f"  exact policy after h: {cc.pick(re['pi']['D_h'])}, after hh: {cc.pick(re['pi']['E_hh'])}, after hn: {cc.pick(re['pi']['E_hn'])}")
