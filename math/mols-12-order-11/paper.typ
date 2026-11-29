#set document(title: "Mutually orthogonal Latin squares of order 12 with an automorphism of order 11")
#set page(paper: "a4", margin: (x: 2.8cm, y: 3cm), numbering: "1")
#set text(font: "New Computer Modern", size: 11pt)
#set par(justify: true, leading: 0.62em, first-line-indent: 1.2em)
#set heading(numbering: "1.")
#show heading: it => block(above: 1.4em, below: 0.8em)[#set text(size: 11.5pt, weight: "bold"); #it]
#set math.equation(numbering: none)

#let thmcounter = counter("thm")
#let env(name, body) = {
  thmcounter.step()
  block(above: 0.9em, below: 0.9em)[*#name #context thmcounter.display().* #emph(body)]
}
#let theorem(body) = env("Theorem", body)
#let lemma(body) = env("Lemma", body)
#let proposition(body) = env("Proposition", body)
#let corollary(body) = env("Corollary", body)
#let proof(body) = block(above: 0.6em, below: 0.9em)[_Proof._ #body #h(1fr) $square$]
#let remark(body) = block(above: 0.9em, below: 0.9em)[_Remark._ #body]

#align(center)[
  #text(size: 15pt)[Mutually orthogonal Latin squares of order 12\ with an automorphism of order 11]
  #v(0.8em)
  #text(size: 11pt)[Clément]
  #v(0.3em)
  #text(size: 9.5pt)[29 November 2026]
]

#v(1em)
#align(center)[#block(width: 85%)[
  #set par(first-line-indent: 0pt)
  #set text(size: 9.5pt)
  *Abstract.* The existence of a projective plane of order 12, equivalently of 11 mutually orthogonal Latin squares (MOLS) of order 12, is open, and the best known lower bound is $N(12) >= 5$. We study the intermediate question of whether 6 MOLS of order 12 exist, under symmetry assumptions. An elementary sub-design argument shows that an automorphism of prime order of a transversal design $"TD"(8,12)$ which fixes every group has order 2, 3 or 11. We then determine, by an exhaustive computer search, exactly how many MOLS of order 12 can share a symmetry of order 11. Two MOLS of order 12 with an automorphism of order 11 exist, but three do not. In particular, no set of five or six MOLS of order 12 admits an automorphism of order 11. The search reduces the problem to a small quasi-difference structure over $ZZ_11$, splits it into a few dozen symmetry classes, and refutes every class with a SAT solver, using two independent encodings. We also show by hand that no $"TD"(8,12)$ admits an automorphism of order 7, and we reduce the case of order 5 to a Latin square of order 12 orthogonal to two of its own conjugates under a permutation of cycle type $5^2 1^2$, a problem our solvers have not settled. The computational results have not been formally verified.
]]

= Introduction

A projective plane of order $n$ exists if and only if there are $n-1$ mutually orthogonal Latin squares of order $n$. Order 12 is the smallest order for which existence is unknown. The question has been attacked mainly through the automorphisms a hypothetical plane could have. Janko and van Trung showed that every collineation group of a projective plane of order 12 is a ${2,3}$-group, and a long series of papers ending with Akiyama, Suetake and Tanaka (2019, 2023) shows that such a group is cyclic of order 1, 2 or 3.

For MOLS of order 12 the gap is wide. Let $N(n)$ denote the maximum number of MOLS of order $n$. Then $5 <= N(12) <= 11$, and the lower bound has stood for decades. A natural weaker question is whether $N(12) >= 6$. The standard group-based constructions, using difference matrices or orthomorphism graphs over groups of order 12, are known not to reach 6. Evans's computations (2013) of the orthomorphism graphs of the groups of order 12 have clique number at most 4.

This note excludes another natural family, namely MOLS with a symmetry of order 11 fixing one symbol. This is the "1-rotational" or quasi-difference setting, since $12 = 11 + 1$.

#theorem[A set of $t$ mutually orthogonal Latin squares of order 12 whose transversal design $"TD"(t+2,12)$ admits an automorphism of order 11 exists if and only if $t <= 2$. In particular, no set of five or six MOLS of order 12 admits such an automorphism.]

Combined with Corollary 4 and Proposition 7 below, every automorphism of prime order of a hypothetical $"TD"(8,12)$ has order 2, 3 or 5. Proposition 8 reduces the case of order 5 to a single Latin square of order 12 that is orthogonal to two shifted copies of itself.

Theorem 1 says nothing new about the projective plane itself, since collineations of order 11 of a plane of order 12 were already excluded. It concerns only the weaker problem $N(12) >= 6$.

= Transversal designs and their automorphisms

A _transversal design_ $"TD"(k,n)$ consists of a set $X$ of $k n$ points partitioned into $k$ _groups_ of size $n$, and a set $cal(B)$ of $k$-subsets of $X$ called _blocks_. Every block meets every group in exactly one point, and any two points in different groups lie in exactly one common block. Then $|cal(B)| = n^2$. A $"TD"(k,n)$ is equivalent to $k-2$ MOLS of order $n$: the groups are the row index, the column index and the $k-2$ squares. An _automorphism_ is a permutation of $X$ mapping blocks to blocks. Two points lie in a common block exactly when they are in different groups, so automorphisms permute the groups. A _sub-design_ $"TD"(k,m)$ is a choice of $m$ points in each group together with $m^2$ blocks contained in their union which form a $"TD"(k,m)$.

#lemma[Let $k >= 3$ and $0 < m < n$. If a $"TD"(k,n)$ contains a sub-design $"TD"(k,m)$, then $n >= (k-1) m$.]
#proof[Let $S_1, dots, S_k$ be the point sets of the sub-design in the groups $G_1, dots, G_k$. Choose $x in G_1 without S_1$. For each point $y in S_2 union dots.c union S_k$, let $B_y$ be the block through $x$ and $y$. Suppose $B_y = B_z$ with $y != z$. Then $y$ and $z$ lie in different groups, and $B_y$ is the unique block through $y$ and $z$. That block belongs to the sub-design, so its point in $G_1$ lies in $S_1$. But that point is $x$, a contradiction. Hence the $(k-1)m$ blocks $B_y$ are distinct. All of them contain $x$, which lies in exactly $n$ blocks.]

#lemma[Let $k >= 3$ and let $g$ be a nontrivial automorphism of a $"TD"(k,n)$ that maps every group to itself. Let $f_i$ be the number of points of the $i$-th group fixed by $g$. Then either at most one $f_i$ is nonzero, or $f_1 = dots.c = f_k = f$ with $1 <= f$ and $(k-1) f <= n$.]
#proof[A block mapped to itself by $g$ meets each invariant group in one point, so all its points are fixed. Conversely, for $i != j$, a fixed point $a$ of the $i$-th group and a fixed point $b$ of the $j$-th group lie in a unique block, and $g$ maps it to a block through $a$ and $b$, hence to itself. Therefore the number $N$ of fixed blocks satisfies $N = f_i f_j$ for all $i != j$. If two of the $f_i$ are nonzero then $N > 0$, so every $f_i$ is nonzero, and comparing $N = f_i f_j = f_i f_l$ shows that all $f_i$ are equal to some $f$. The fixed points and fixed blocks then form a sub-design $"TD"(k,f)$. Here $f < n$ because $g$ is nontrivial, and Lemma 2 gives $(k-1) f <= n$.]

#corollary[Let $g$ be an automorphism of prime order $p$ of a $"TD"(k,12)$ with $k >= 3$.
+ If $p = 11$ and $k <= 10$, then $g$ fixes every group and exactly one point in each group.
+ If $k = 8$ and $g$ fixes every group, then $p in {2, 3, 11}$.
+ If $k = 8$, then $p in {2,3,5,7,11}$, and if $p in {5,7}$ then $g$ moves some group.]
#proof[On each invariant group, $g$ has cycles of length 1 and $p$, so $f_i equiv 12 med (mod p)$. For (1): a permutation of order 11 of at most 10 groups is trivial, so $g$ fixes every group. Then $f_i equiv 1 med (mod 11)$, so $f_i in {1, 12}$. Every $f_i$ is nonzero, so by Lemma 3 all $f_i$ are equal, and they are not all 12 because $g != 1$. For (2): by Lemma 3 either some $f_i = 0$, so $p | 12$, or all $f_i = f$ with $7 f <= 12$, so $f = 1$ and $p | 11$. For (3): a prime $p > 12$ cannot act nontrivially on a group of 12 points and cannot permute 8 groups, so $p <= 11$. If $g$ moves a group then $p <= 8$.]

= Reduction to a difference structure over $ZZ_11$

Let $g$ be an automorphism of order 11 of a $"TD"(k,12)$ with $3 <= k <= 10$. By Corollary 4(1) we may label each group as $ZZ_11 union {infinity}$ so that $g$ acts by $x |-> x+1$ and fixes $infinity$. We write blocks as vectors $(x_0, dots, x_(k-1))$.

#proposition[Up to this labelling, the blocks are the all-$infinity$ block together with the $g$-orbits of $13$ _base blocks_:
- $F = 13 - k$ _full_ base blocks $F_1, dots, F_F$ with all coordinates in $ZZ_11$;
- for each coordinate $i$, one base block $I_i$ with $infinity$ in coordinate $i$ and elements of $ZZ_11$ elsewhere.

They satisfy the following condition.

(D) For all $i != j$, the 11 base blocks that are finite in coordinates $i$ and $j$ have pairwise distinct differences $x_j - x_i$.

Conversely, every such array of base blocks defines a $"TD"(k,12)$ with an automorphism of order 11.]
#proof[The block through $infinity_i$ and $infinity_j$ is fixed by $g$, so all its points are fixed, and it is the all-$infinity$ block. A block other than this one contains at most one $infinity$, since two would repeat a pair. It is not fixed, so its orbit has length 11. Each $infinity_i$ lies in 12 blocks: the all-$infinity$ block and exactly one orbit of length 11, whose representative is $I_i$. The remaining $144 - 1 - 11k$ blocks are finite and fall into $13 - k$ orbits. The orbit of a block with finite coordinates $(x_i, x_j)$ covers exactly the 11 pairs in $ZZ_11^2$ with difference $x_j - x_i$. So the $121$ finite pairs in coordinates $i, j$ are covered exactly once if and only if (D) holds. Pairs involving an $infinity$ are covered exactly once by the orbits of the $I_i$ and the all-$infinity$ block. The converse is the same computation.]

The following operations preserve the structure: replacing a base block by a translate; translating one coordinate, $x_i |-> x_i + c_i$, which commutes with $g$; multiplying every coordinate by a unit $u in ZZ_11^*$, which replaces $g$ by $g^u$ and preserves the group $⟨g⟩$; permuting coordinates, which permutes the $I_i$ accordingly; and reordering the full base blocks.

#lemma[Every solution of (D) is equivalent to one in which
+ $F_1 = (0, dots, 0)$;
+ every base block except $I_0$ has $0$ in coordinate 0, and $I_0$ has $0$ in coordinate 1;
+ the coordinate-1 entries of $F_2, dots, F_F$ form a fixed representative $S$ of an orbit of $(F-1)$-subsets of $ZZ_11^*$ under multiplication by units, listed in increasing order;
+ the coordinate-1 entries of $I_2, dots, I_(k-1)$ are the elements of $ZZ_11^* without S$ in increasing order.]
#proof[Translate the coordinates to make $F_1 = 0$. Then translate every other base block so that its first finite coordinate among coordinates 0 and 1 is 0, as in (2). The 11 base blocks finite in coordinates 0 and 1 are $F_1, dots, F_F, I_2, dots, I_(k-1)$. By (D) and (2), their coordinate-1 entries are distinct, and $F_1$ contributes 0. So the entries of $F_2, dots, F_F$ form a subset $S subset ZZ_11^*$ of size $F - 1$, and those of $I_2, dots, I_(k-1)$ form its complement in $ZZ_11^*$. Multiplying by a unit preserves (1) and (2) and replaces $S$ by $u S$. Finally reorder the full blocks, and permute coordinates $2, dots, k-1$.]

The number of orbits of $(F-1)$-subsets of $ZZ_11^*$ under multiplication is 5, 12, 22, 26 and 22 for $k = 4, 5, 6, 7, 8$ respectively. After this normalization, coordinates 0 and 1 are completely determined in each case.

= Computation

For each orbit representative $S$ we encoded the normalized problem (D) as a Boolean satisfiability instance and solved it to completion.

_Encoding A._ One-hot variables $x_(r,c,a)$ say that base block $r$ has value $a$ in coordinate $c$. Auxiliary variables $y_(i,j,r,d)$ are tied to the event $x_(r,j) - x_(r,i) = d$ in both directions. For every $(i,j,d)$ exactly one of the 11 relevant $y_(i,j,r,d)$ holds. Solver: CaDiCaL 1.5.3 through PySAT.

_Encoding B._ A separate program sharing no code with encoding A. It uses only the one-hot variables, and for every pair $i < j$ and every two base blocks $r != s$ finite in both coordinates it forbids equal differences by direct clauses, up to about $2 dot 10^6$ clauses. Solver: CaDiCaL 1.5.3, and Glucose 4 for two of the $k = 8$ cases.

#v(0.4em)
#align(center)[
#table(
  columns: 4,
  stroke: none,
  align: (left, center, center, center),
  table.hline(),
  [Instance], [Cases], [Result], [Total time],
  table.hline(stroke: 0.4pt),
  [$k = 5$ (3 MOLS), encoding A], [12], [all unsatisfiable], [0.6 h],
  [$k = 5$ (3 MOLS), encoding B], [12], [all unsatisfiable], [0.6 h],
  [$k = 6$ (4 MOLS), encoding A], [22], [all unsatisfiable], [1.1 h],
  [$k = 6$ (4 MOLS), encoding B], [22], [all unsatisfiable], [1.1 h],
  [$k = 7$ (5 MOLS), encoding A], [26], [all unsatisfiable], [1.5 h],
  [$k = 7$ (5 MOLS), encoding B], [26], [all unsatisfiable], [1.4 h],
  [$k = 8$ (6 MOLS), encoding A], [22], [all unsatisfiable], [1.3 h],
  [$k = 8$ (6 MOLS), encoding B], [22], [all unsatisfiable], [2.4 h],
  table.hline(),
)
#v(0.2em)
#text(size: 9.5pt)[Table 1. Exhaustive searches for $ZZ_11$-invariant $"TD"(k,12)$. Times are summed over cases, on single cores.]
]
#v(0.4em)

With CaDiCaL each case took between 2.5 and 5 minutes on a single core. The two Glucose runs took about 35 minutes each.

_Validation._ We ran the same programs on instances where solutions are known to exist. With $ZZ_7$ in place of $ZZ_11$ and $k = 9$ (order 8), both encodings find solutions. The normalized case split for $ZZ_7$ with $k = 6, 7$ finds a solution in every case. Over $ZZ_11$, both encodings find $ZZ_11$-invariant $"TD"(3,12)$ and $"TD"(4,12)$, that is, one and two MOLS of order 12 with an automorphism of order 11, and for $k = 4$ the normalized case split finds a solution in each of its 5 cases. Every solution found was expanded into a full orthogonal array and checked directly by an independent program for index one.

Theorem 1 follows. Table 2 gives two MOLS of order 12 with an automorphism of order 11. The case $k = 5$ shows that no $"TD"(5,12)$ has an automorphism of order 11. Deleting groups of a $"TD"(k,12)$ with $k > 5$ gives a $"TD"(5,12)$ with the same automorphism, so no larger $k$ is possible either. The cases $k = 6, 7, 8$ were nevertheless also checked separately, by both encodings.

#v(0.4em)
#align(center)[
#set text(size: 10pt)
#table(
  columns: 14,
  stroke: none,
  column-gutter: 0.2em,
  align: center,
  table.hline(),
  [$x_0$], [0], [0], [0], [0], [0], [0], [0], [0], [0], [$infinity$], [0], [0], [0],
  [$x_1$], [0], [3], [4], [5], [6], [7], [8], [9], [10], [0], [$infinity$], [1], [2],
  [$x_2$], [0], [9], [5], [1], [4], [10], [2], [8], [7], [2], [3], [$infinity$], [6],
  [$x_3$], [0], [7], [6], [4], [3], [1], [9], [5], [2], [6], [8], [10], [$infinity$],
  table.hline(),
)
#v(0.2em)
#text(size: 9.5pt)[Table 2. The 13 base blocks (columns) of a $"TD"(4,12)$, i.e. two MOLS of order 12, with an automorphism of order 11. Develop each column modulo 11, fixing $infinity$, and add the all-$infinity$ block.]
]

= Automorphisms of order 7 and 5

The same ideas handle automorphisms that permute the groups.

#proposition[No $"TD"(8,12)$ admits an automorphism of order 7.]
#proof[Let $g$ have order 7. If $g$ fixes every group, Corollary 4(2) gives a contradiction. Otherwise $g$ permutes the eight groups as a 7-cycle and fixes one group $G$. Label the cycled groups $G_1, dots, G_7$ so that $g(G_i) = G_(i+1)$, indices mod 7, and label their points $(i, s)$ with $s$ in a fixed 12-set so that $g(i,s) = (i+1, s)$. This is possible because $g^7 = 1$. A block fixed by $g$ has points $(i, s_i)$ with $s_(i+1) = s_i$, so $s_i$ is constant. Two fixed blocks with the same constant would share seven points, so there are at most 12 fixed blocks. On the other hand, $g$ acts on $G$ with order 1 or 7, so it fixes at least 5 points of $G$, since $12 equiv 5 med (mod 7)$. For each fixed point $x in G$, the 12 blocks through $x$ are permuted by $g$ in orbits of length 1 or 7, so at least 5 of them are fixed. Blocks through different points of $G$ are different, so there are at least 25 fixed blocks, a contradiction.]

For order 5 the counting is consistent, and only a structural reduction is available.

#proposition[Let $g$ be an automorphism of order 5 of a $"TD"(8,12)$. Then $g$ permutes five groups cyclically and fixes three groups $A, B, C$. On each of $A, B, C$ it acts, for suitable labels in ${0, dots, 11}$, as $sigma = (0 thin 1 thin 2 thin 3 thin 4)(5 thin 6 thin 7 thin 8 thin 9)$, fixing 10 and 11. Moreover, the design is equivalent to a Latin square $L$ of order 12 with $L(sigma u, sigma v) = sigma L(u,v)$, together with a Latin square $S$ of order 12 such that the six squares
$ L, quad S, quad S^sigma, quad S^(sigma^2), quad S^(sigma^3), quad S^(sigma^4), quad "where" quad S^(sigma^i)(u,v) = S(sigma^(-i) u, sigma^(-i) v), $
are mutually orthogonal. In particular $S$ is orthogonal to $S^sigma$ and to $S^(sigma^2)$.]
#proof[By Corollary 4(2), $g$ moves some group, so it permutes the groups as one 5-cycle and fixes three. Restricted to the groups $A, B, C$, $g$ is an automorphism of a $"TD"(3,12)$. It is nontrivial there: otherwise it fixes every point of $A$ and $B$, hence every block. A point $P$ of a cycled group would then be mapped to a point $g(P)$ in a different group that lies on all 12 blocks through $P$, which is impossible. Each $f_i equiv 12 equiv 2 med (mod 5)$ is nonzero, so by Lemma 3 all three equal some $f$ with $2 f <= 12$. Hence $f = 2$, and the cycle type is $5^2 1^2$. Index the blocks by their points $(u, v)$ in $A$ and $B$. Label the cycled groups $G_0, dots, G_4$ with $g(i, s) = (i+1, s)$ as before, and let $L(u,v)$ and $S_i(u,v)$ be the points of block $(u,v)$ in $C$ and $G_i$. Since $g$ maps block $(u,v)$ to block $(sigma u, sigma v)$, we get $L(sigma u, sigma v) = sigma L(u,v)$ and $S_(i+1)(sigma u, sigma v) = S_i(u,v)$, so $S_i = S_0^(sigma^i)$. The design axioms say exactly that $L, S_0, dots, S_4$ are mutually orthogonal Latin squares. Orthogonality of $S_i$ and $S_j$ is equivalent to that of $S_0$ and $S_(j-i)$, and $S_0 perp S_3$ is equivalent to $S_0 perp S_2$.]

= Status and limitations

The result is computer-assisted. Unsatisfiability was established by two independent encodings for every $k$ from 5 to 8, mostly with the same solver (CaDiCaL). Two of the $k = 8$ cases were also solved with Glucose. Both encodings rely on the same normalization (Lemma 6), which is proved above and was tested on the $ZZ_7$ instances and on $ZZ_11$ with $k = 4$. No proof certificates (DRAT or LRAT) were produced or checked, and the result has not been formalized in Lean. A Lean proof would require checking a large unsatisfiability certificate in the kernel.

We have not found Theorem 1 or Proposition 7 in the literature we consulted, but they may be known to specialists. Lemma 2 is classical. Lemma 3, Corollary 4 and Proposition 7 are elementary consequences of it.

The main open step in this direction is the order-5 problem of Proposition 8: is there a Latin square $S$ of order 12, together with a $sigma$-invariant Latin square $L$, such that $L, S, S^sigma, dots, S^(sigma^4)$ are mutually orthogonal? Several SAT formulations of it, validated on the affine plane of order 11, ran for more than two hours on four cores without an answer. After that come automorphisms of order 2 and 3. Theorem 1 settles the order-11 case completely, and shows that this symmetry is far too strong for the question $N(12) >= 6$.

*Acknowledgement.* The computations and a first draft of this note were produced with the help of Claude, an AI system by Anthropic. All code and logs are published alongside this note.

= References

#set par(first-line-indent: 0pt, hanging-indent: 1.2em)
#set text(size: 9.5pt)
K. Akiyama, C. Suetake, M. Tanaka. The nonexistence of projective planes of order 12 with a collineation group of order 9. _Australas. J. Combin._ 74 (2019), 112–160.

K. Akiyama, C. Suetake, M. Tanaka. Projective planes of order 12 do not have a collineation group of order 4. _J. Combin. Des._ (2023), doi:10.1002/jcd.21869.

C. J. Colbourn, J. H. Dinitz (eds.). _Handbook of Combinatorial Designs_, 2nd ed., Chapman & Hall/CRC, 2007.

A. B. Evans. A class of orthogonal latin square graphs. _Australas. J. Combin._ 57 (2013), 189–216.

Z. Janko, T. van Trung. Projective planes of order 12 do not possess an elation of order 3. _Studia Sci. Math. Hungar._ 16 (1981).

Z. Janko, T. van Trung. The full collineation group of any projective plane of order 12 is a ${2,3}$-group. _Geom. Dedicata_ 12 (1982).
