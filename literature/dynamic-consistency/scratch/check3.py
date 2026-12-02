import math, random
random.seed(1)
# depth-3 robot-only tree with exogenous (policy-independent) cost c(s); 3 actions per node; rho=1
K, DEPTH, g = 3, 3, 0.95
nodes = {}
def build(name, d):
    nodes[name] = {'c': random.uniform(0.2, 2.0), 'kids': [] if d == DEPTH else [build(f"{name}{i}", d + 1) for i in range(K)]}
    return name
root = build('r', 0)
internal = [n for n in nodes if nodes[n]['kids']]

def D_on(pol, s):                      # paper's on-policy value: c + g * sum_a pi_a q_a
    n = nodes[s]
    if not n['kids']: return n['c']
    q = [D_on(pol, k) for k in n['kids']]
    return n['c'] + g * sum(p * x for p, x in zip(pol(s, q, 'on'), q))

def D_reg(pol, s, beta):               # KL-charged value: c + g * 2^(E log2 q + KL(pi||unif)/beta)
    n = nodes[s]
    if not n['kids']: return n['c']
    q = [D_reg(pol, k, beta) for k in n['kids']]
    p = pol(s, q, 'reg')
    e = sum(pi * math.log2(x) for pi, x in zip(p, q)) + sum(pi * math.log2(pi * K) for pi in p if pi > 0) / beta
    return n['c'] + g * 2 ** e

def rule(beta):
    def pol(s, q, mode):
        w = [x ** (-beta) for x in q]; Z = sum(w); return [v / Z for v in w]
    return pol
def greedy(s, q, mode):
    m = min(q); return [1.0 if x == m else 0.0 for x in q]
def fixed(table):
    return lambda s, q, mode: table[s]

for beta in (0.5, 1.0, 2.0, 5.0):
    r_on, g_on = D_on(rule(beta), root), D_on(greedy, root)
    r_reg, g_reg = D_reg(rule(beta), root, beta), D_reg(greedy, root, beta)
    best = min(D_reg(fixed({s: (lambda w: [x / sum(w) for x in w])([random.gammavariate(a, 1) + 1e-12 for _ in range(K)])
                            for s in internal}), root, beta)
               for a in (0.2, 1.0, 5.0) for _ in range(4000))
    print(f"beta={beta}: on-policy D: rule={r_on:.4f} greedy={g_on:.4f} | KL-charged D: rule={r_reg:.4f} greedy={g_reg:.4f} "
          f"best of 12000 random policies={best:.4f} | rule on-policy == KL-charged? {abs(r_on - r_reg) < 1e-9}")
