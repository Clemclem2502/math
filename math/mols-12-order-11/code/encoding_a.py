# Encoding A: search for Z_11-invariant TD(K,12) base structures (see paper, Sections 3-4).
# Usage: python3 encoding_a.py Q K [S]   e.g. python3 encoding_a.py 11 8 1,2,3,4
# S = coordinate-1 values of F_2..F_F (an orbit representative); omit S for the unsplit problem.
import sys, time, itertools
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
Q=int(sys.argv[1]); K=int(sys.argv[2]); out=None
CASE=[int(t) for t in sys.argv[3].split(',')] if len(sys.argv)>3 else None
F=Q+2-K; R=F+K
pool=IDPool(); cnf=CNF()
def finite(r,c): return not (r>=F and r-F==c)
def x(r,c,a): return pool.id(('x',r,c,a))
for r in range(R):
  for c in range(K):
    if not finite(r,c): continue
    lits=[x(r,c,a) for a in range(Q)]
    for cl in CardEnc.equals(lits=lits,bound=1,vpool=pool,encoding=EncType.pairwise).clauses: cnf.append(cl)
# normalizations
for r in range(R):
  if finite(r,0): cnf.append([x(r,0,0)])
if F>=1:
  for c in range(K): cnf.append([x(0,c,0)])
cnf.append([x(F+0,1,0)])  # I_0 row: column 1 is 0
# ordering in column 1: F2<F3<..., I_2<I_3<... (value(r) < value(s))
def less(r,s,c):
  for a in range(Q):
    for b in range(a+1):
      cnf.append([-x(r,c,a),-x(s,c,b)])
for r in range(1,F-1): less(r,r+1,1)
for k in range(2,K-1): less(F+k,F+k+1,1)
if CASE is not None:
  rest=[v for v in range(1,Q) if v not in CASE]
  fvals=[0]+sorted(CASE); assert len(fvals)==F
  ivals=sorted(rest); assert len(ivals)==K-2
  for r,v in enumerate(fvals): cnf.append([x(r,1,v)])
  for k,v in zip(range(2,K),ivals): cnf.append([x(F+k,1,v)])
# difference constraints
for i,j in itertools.combinations(range(K),2):
  rows=[r for r in range(R) if finite(r,i) and finite(r,j)]
  assert len(rows)==Q
  for d in range(Q):
    ys=[]
    for r in rows:
      y=pool.id(('y',i,j,r,d)); ys.append(y)
      for a in range(Q):
        b=(a+d)%Q
        cnf.append([-x(r,i,a),-x(r,j,b),y])
        cnf.append([-y,-x(r,i,a),x(r,j,b)])
    cnf.append(ys)
    for cl in CardEnc.atmost(lits=ys,bound=1,vpool=pool,encoding=EncType.pairwise).clauses: cnf.append(cl)
print(f"CASE={CASE} Q={Q} K={K} F={F} vars={pool.top} clauses={len(cnf.clauses)}",flush=True)
if out: cnf.to_file(out); print("wrote",out); sys.exit()
t=time.time()
with Cadical153(bootstrap_with=cnf.clauses) as s:
  res=s.solve(); print("SAT" if res else "UNSAT", f"{time.time()-t:.1f}s",flush=True)
  if res:
    m=set(l for l in s.get_model() if l>0)
    for r in range(R):
      print(' '.join('∞' if not finite(r,c) else str(next(a for a in range(Q) if x(r,c,a) in m)) for c in range(K)))
