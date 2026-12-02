import math, itertools
from check5 import deep
from check7 import run_traj
bindX = {'s1p': {'X': 1.0, 'Y': 0.0}}
for xieta in (2.0, 3.0):
    found = []
    for kL, kX, kY, d, K in itertools.product((1, 2, 4), (3, 4, 8, 16), (2, 3, 4), (3, 4, 6), (0, 5, 20, 60)):
        t, root = deep(K, kL=kL, kX=kX, kY=kY, d=d)
        X, D, c, pol = run_traj(t, root, xieta=xieta)
        if pol['s1p'].get('Y', 0) != 1.0: continue          # need the later self to strictly pick Y
        Xb, Db, cb, _ = run_traj(t, root, xieta=xieta, override=bindX)
        gain = math.log2(D[root] / Db[root])
        if gain > 1e-9: found.append((gain, kL, kX, kY, d, K))
    found.sort(reverse=True)
    print(f"xi*eta={xieta}: {len(found)} strict reversals found; best (gain, kL, kX, kY, d, K): {[tuple(round(v,4) if i==0 else v for i,v in enumerate(f)) for f in found[:3]]}")
