# Order-5 problem of Proposition 8 (unresolved). Usage:
#   python3 order5_search.py 12 "[sigma, sigma]" --norm                      (S alone: S, S^sigma, S^sigma^2 orthogonal)
#   python3 order5_search.py 12 "[sigma, sigma]" --withL "sigma" --norm      (with the sixth square L)
# where sigma = [1,2,3,4,0,6,7,8,9,5,10,11]. --fixAG with N=11 runs the affine-plane soundness test.
# Encoding C: Latin square S of order N with S, S_1, S_2 mutually orthogonal, where
# S_i(u,v) = S(sr^{-i} u, sc^{-i} v) for given permutations sr (rows) and sc (columns).
# Usage: python3 p5_c.py N '<json [sr, sc]>' [--norm]
import sys, json, time, itertools
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
N=int(sys.argv[1]); sr,sc=json.loads(sys.argv[2])
def inv(p):
  q=[0]*len(p)
  for i,x in enumerate(p): q[x]=i
  return q
def powp(p,k):
  q=list(range(len(p)))
  for _ in range(k): q=[p[x] for x in q]
  return q
pool=IDPool(); cl=[]
def S(u,v,w): return pool.id(('S',u,v,w))
def eo(lits,enc=EncType.pairwise):
  cl.append(list(lits)); cl.extend(CardEnc.atmost(lits=list(lits),bound=1,vpool=pool,encoding=enc).clauses)
cells=list(itertools.product(range(N),repeat=2))
for (u,v) in cells: eo([S(u,v,w) for w in range(N)])
for u in range(N):
  for w in range(N): eo([S(u,v,w) for v in range(N)])
for v in range(N):
  for w in range(N): eo([S(u,v,w) for u in range(N)])
for i in (1,2):
  ri=powp(inv(sr),i); ci=powp(inv(sc),i)
  for w1 in range(N):
    for w2 in range(N):
      zs=[]
      for (u,v) in cells:
        a=S(u,v,w1); b=S(ri[u],ci[v],w2)   # S(u,v)=w1 and S_i(u,v)=w2
        z=pool.id(('z',i,u,v,w1,w2)); zs.append(z)
        cl.extend([[-z,a],[-z,b],[z,-a,-b]])
      eo(zs,EncType.seqcounter)
if '--withL' in sys.argv:   # add the sixth square L: Latin, L(sr u, sc v) = sl(L(u,v)), L orthogonal to S
  sl=json.loads(sys.argv[sys.argv.index('--withL')+1])
  def Lv(u,v,w): return pool.id(('L',u,v,w))
  for (u,v) in cells: eo([Lv(u,v,w) for w in range(N)])
  for u in range(N):
    for w in range(N): eo([Lv(u,v,w) for v in range(N)])
  for v in range(N):
    for w in range(N): eo([Lv(u,v,w) for u in range(N)])
  for (u,v) in cells:
    for w in range(N): cl.append([-Lv(u,v,w), Lv(sr[u],sc[v],sl[w])])
  for w1 in range(N):
    for w2 in range(N):
      zs=[]
      for (u,v) in cells:
        z=pool.id(('zl',u,v,w1,w2)); zs.append(z); a=S(u,v,w1); b=Lv(u,v,w2)
        cl.extend([[-z,a],[-z,b],[z,-a,-b]])
      eo(zs,EncType.seqcounter)
if '--fixAG' in sys.argv:   # soundness test: plug in S(u,v) = v-u mod N
  for (u,v) in cells: cl.append([S(u,v,(v-u)%N)])
if '--fixAGbad' in sys.argv:   # negative control: S(u,v) = v+u mod N
  for (u,v) in cells: cl.append([S(u,v,(v+u)%N)])
if '--norm' in sys.argv:   # relabel symbols: first row is 0..N-1
  for v in range(N): cl.append([S(0,v,v)])
print(f"N={N} vars={pool.top} clauses={len(cl)}",flush=True)
t=time.time()
with Cadical153(bootstrap_with=cl) as Sv:
  res=Sv.solve(); print("SAT" if res else "UNSAT",f"{time.time()-t:.1f}s",flush=True)
  if res:
    m=set(l for l in Sv.get_model() if l>0)
    for u in range(N): print('ROW',' '.join(str(next(w for w in range(N) if S(u,v,w) in m)) for v in range(N)))
