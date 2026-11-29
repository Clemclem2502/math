# Independent second model: no auxiliary difference variables (CaDiCaL).
# Usage: python3 encoding_b_cadical.py Q K [S]  (same arguments as encoding_a.py)
# For each column pair (i,j) and each two common rows r!=s: forbid equal differences directly.
import sys, time, itertools
from pysat.solvers import Cadical153 as Glucose4
Q=int(sys.argv[1]); K=int(sys.argv[2]); CASE=[int(t) for t in sys.argv[3].split(',')] if len(sys.argv)>3 else None
F=Q+2-K; R=F+K
def fin(r,c): return not (r>=F and r-F==c)
var={}; 
def x(r,c,a):
  k=(r,c,a)
  if k not in var: var[k]=len(var)+1
  return var[k]
cl=[]
for r in range(R):
  for c in range(K):
    if fin(r,c):
      cl.append([x(r,c,a) for a in range(Q)])
      for a in range(Q):
        for b in range(a+1,Q): cl.append([-x(r,c,a),-x(r,c,b)])
for r in range(R):
  if fin(r,0): cl.append([x(r,0,0)])
for c in range(K): cl.append([x(0,c,0)])
cl.append([x(F,1,0)])
if CASE:
  rest=[v for v in range(1,Q) if v not in CASE]
  for r,v in enumerate([0]+sorted(CASE)): cl.append([x(r,1,v)])
  for k,v in zip(range(2,K),sorted(rest)): cl.append([x(F+k,1,v)])
for i,j in itertools.combinations(range(K),2):
  rows=[r for r in range(R) if fin(r,i) and fin(r,j)]
  assert len(rows)==Q
  for r,s in itertools.combinations(rows,2):
    for a in range(Q):
      for b in range(Q):
        for a2 in range(Q):
          b2=(a2+b-a)%Q   # val_s_j - val_s_i == val_r_j - val_r_i
          cl.append([-x(r,i,a),-x(r,j,b),-x(s,i,a2),-x(s,j,b2)])
print(f"ALT CASE={CASE} Q={Q} K={K} vars={len(var)} clauses={len(cl)}",flush=True)
t=time.time()
with Glucose4(bootstrap_with=cl) as S:
  res=S.solve(); print("SAT" if res else "UNSAT", f"{time.time()-t:.1f}s",flush=True)
  if res:
    m=set(l for l in S.get_model() if l>0)
    for r in range(R): print(' '.join('∞' if not fin(r,c) else str(next(a for a in range(Q) if x(r,c,a) in m)) for c in range(K)))
