# Usage: python3 verify.py Q base_blocks.txt   (rows of base blocks, ∞ for the fixed point)
# Expand a Z_Q base structure (rows of tokens, '∞' = fixed point) to an OA(K, Q+1) and check strength 2 / index 1.
import sys, itertools
Q=int(sys.argv[1]); lines=[l.split() for l in open(sys.argv[2]) if l.strip()]
K=len(lines[0]); INF=Q
base=[[INF if t=='∞' else int(t) for t in l] for l in lines]
rows={tuple([INF]*K)}
for b in base:
  for t in range(Q): rows.add(tuple(INF if v==INF else (v+t)%Q for v in b))
assert len(rows)==(Q+1)**2, len(rows)
for i,j in itertools.combinations(range(K),2):
  pairs={(r[i],r[j]) for r in rows}
  assert len(pairs)==(Q+1)**2, (i,j)
print(f"OK: OA({K},{Q+1}) of index 1, i.e. {K-2} MOLS of order {Q+1}")
