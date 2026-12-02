import math
from check import run
from check5 import deep, singleton_goals, make_hpol
print("smallest K with positive root gain from binding s1' to X (gamma_r=gamma_h=0.99):")
for zeta, xi, eta in ((2, 1, 1), (1.5, 1, 1), (3, 1, 1), (2, 2, 1), (2, 1, 2), (2, 3, 1)):
    first = None
    for K in range(0, 121):
        t, root = deep(K); goals = singleton_goals(t); hp = make_hpol(t, goals)
        Dr, pr, *_ = run(t, goals, hp, gr=0.99, root=root, zeta=zeta, xi=xi, eta=eta)
        Dx, *_ = run(t, goals, hp, gr=0.99, root=root, zeta=zeta, xi=xi, eta=eta, override={'s1p': {'X': 1.0, 'Y': 0.0}})
        if pr['s1p']['Y'] == 1.0 and Dr[root] > Dx[root]:
            first = (K, math.log2(Dr[root] / Dx[root])); break
    print(f"  zeta={zeta} xi={xi} eta={eta}: rule picks {'Y' if pr['s1p']['Y']==1.0 else pr['s1p']}; first K={first}")
