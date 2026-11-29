#set document(title: "Automorphisms of six mutually orthogonal Latin squares of order 12")
#set page(paper: "a4", margin: (x: 2.8cm, y: 3cm), numbering: "1")
#set text(font: "New Computer Modern", size: 11pt)
#set par(justify: true, leading: 0.62em, first-line-indent: 1.2em)
#set heading(numbering: "1.")
#show heading: it => block(above: 1.4em, below: 0.8em)[#set text(size: 11.5pt, weight: "bold"); #it]
#set math.equation(numbering: none)
#show raw.where(block: true): it => block(inset: (left: 1.2em), above: 0.8em, below: 0.8em)[#set text(size: 8.5pt); #it]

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
#let TD = math.op("TD")
#let Fix = math.op("Fix")

#align(center)[
  #text(size: 15pt)[Automorphisms of six mutually orthogonal\ Latin squares of order 12]
  #v(0.8em)
  #text(size: 11pt)[Clément]
  #v(0.3em)
  #text(size: 9.5pt)[29 November 2026]
]

#v(1em)
#align(center)[#block(width: 85%)[
  #set align(left)
  #set par(first-line-indent: 0pt)
  #set text(size: 9.5pt)
  *Abstract.* The existence of a projective plane of order 12, equivalently of 11 mutually orthogonal Latin squares (MOLS) of order 12, is open. Even the existence of 6 MOLS of order 12, that is, of a transversal design $TD(8,12)$, is open; the best known lower bound is $N(12) >= 5$. We show that if $g$ is an automorphism of prime order $p$ of a $TD(8,12)$, then $p in {2, 3, 5, 11}$. Moreover, an automorphism of order 5 fixes exactly three groups, two points in each of them and four blocks, and an automorphism of order 11 fixes every group, one point in each group and one block. As a consequence, the full automorphism group has order $2^a 3^b 5^c 11^d$ with $c, d <= 1$, and it has no element of order 33 or 55. The proofs count fixed points modulo primes and use no computer search. Both results have been formally verified in Lean 4 with the Mathlib library. We also reduce, by hand, the two remaining odd cases to explicit combinatorial problems: a quasi-difference structure over $ZZ_11$ for order 11, and a Latin square orthogonal to two of its own conjugates for order 5.
]]

= Introduction

A projective plane of order $n$ exists if and only if there are $n-1$ mutually orthogonal Latin squares of order $n$. Order 12 is the smallest order for which existence is unknown. The question has been attacked mainly through the automorphisms a hypothetical plane could have. Janko and van Trung showed that every collineation group of a projective plane of order 12 is a ${2,3}$-group, and a long series of papers ending with Akiyama, Suetake and Tanaka (2019, 2023) shows that such a group is cyclic of order 1, 2 or 3.

For MOLS of order 12 the gap is much wider. Let $N(n)$ denote the maximum number of MOLS of order $n$. Then $5 <= N(12) <= 11$, and the lower bound has stood for decades. A natural intermediate question is whether $N(12) >= 6$, that is, whether a transversal design $TD(8,12)$ exists. Such a design need not extend to a plane, so the results on collineations of planes say nothing about it. The standard group-based constructions, which use difference matrices or orthomorphism graphs over groups of order 12, are known not to reach 6 squares (Evans 2013).

This note gives the corresponding restriction on prime-order symmetries of a $TD(8,12)$.

#theorem[Let $g$ be an automorphism of prime order $p$ of a transversal design $TD(8,12)$. Then $p in {2, 3, 5, 11}$. Moreover:
+ if $p = 5$, then $g$ fixes exactly three groups, exactly two points in each of them, and exactly four blocks;
+ if $p = 11$, then $g$ fixes every group, exactly one point in each group, and exactly one block.]

The proof, in Section 3, uses only elementary counting: fixed points of a permutation of prime order $p$ are counted modulo $p$, and incidences through a moved point or a moved group are counted directly. No case is settled by computer.

In Section 4 we combine Theorem 1 with Sylow's theorem to restrict the full automorphism group.

#theorem[Let $Gamma$ be the automorphism group of a $TD(8,12)$. Then $|Gamma| = 2^a 3^b 5^c 11^d$ with $c, d in {0, 1}$. Moreover, an automorphism of order 11 commutes with no automorphism of order 3 or 5. In particular, no automorphism has order 33 or 55.]

Theorems 1 and 2 have been formalized in Lean 4 with Mathlib, as described in Section 6.

Section 5 reduces the two remaining odd primes, by hand, to explicit problems. For $p = 11$ the design becomes a quasi-difference structure over $ZZ_11$ with 13 base blocks (Proposition 13). For $p = 5$ it becomes a pair of Latin squares $L, S$ of order 12, where $L$ is invariant under a permutation $sigma$ of cycle type $5^2 1^2$ and $S$ is orthogonal to $L$, to $S^sigma$ and to $S^(sigma^2)$ (Proposition 14). Neither problem is solved here.

= Transversal designs and fixed points

A _transversal design_ $TD(k,n)$ consists of a set $X$ of $k n$ points partitioned into $k$ _groups_ of size $n$, and a set $cal(B)$ of $k$-subsets of $X$ called _blocks_, such that every block meets every group in exactly one point, and any two points in different groups lie in exactly one common block. A $TD(k,n)$ is equivalent to $k-2$ MOLS of order $n$: the groups are the row index, the column index and the $k-2$ squares. In particular $|cal(B)| = n^2$.

An _automorphism_ is a permutation of $X$ that maps blocks to blocks and groups to groups. (The second condition follows from the first, since two distinct points lie in a common block exactly when they are in different groups.) Let $g$ be an automorphism. We say that $g$ _fixes_ a group, a point or a block if it maps it to itself. For a fixed group $G_i$ we write $F_i$ for the set of fixed points in $G_i$ and $f_i = |F_i|$. For a fixed point $x$ we write $b(x)$ for the number of fixed blocks through $x$.

#lemma[Let $g$ be a permutation of a finite set $Y$ with $g^p = 1$, where $p$ is prime. Then the number of points of $Y$ fixed by $g$ is congruent to $|Y|$ modulo $p$.]
#proof[The orbits of the cyclic group $chevron.l g chevron.r$ on $Y$ have size dividing $p$, so size 1 or $p$. The fixed points are the orbits of size 1.]

#lemma[Let $g$ be an automorphism of a $TD(k,n)$ with $k >= 2$.
+ Every point lies on exactly $n$ blocks.
+ A block that contains two fixed points from different groups is fixed.
+ A fixed block meets every fixed group in a fixed point.
+ If $g^p = 1$ with $p$ prime, then the number of fixed groups is congruent to $k$, each $f_i$ is congruent to $n$, and each $b(x)$ is congruent to $n$, modulo $p$.]
#proof[(1) Let $x$ be a point and $G_j$ a group not containing $x$. Each point of $G_j$ lies on exactly one block through $x$, and each block through $x$ contains exactly one point of $G_j$. So the blocks through $x$ are in bijection with $G_j$. (2) If $a, b in B$ are fixed and lie in different groups, then $g(B)$ is a block through $a$ and $b$, so $g(B) = B$. (3) If $B$ and $G_i$ are fixed, the point of $B$ in $G_i$ is mapped to a point of $g(B) = B$ in $G_i$, hence to itself. (4) Apply Lemma 3 to the action of $g$ on the set of groups, on a fixed group, and on the $n$ blocks through a fixed point.]

= Proof of Theorem 1

We first prove three counting lemmas for an arbitrary $TD(k,n)$.

#lemma[Suppose that $g$ fixes every group of a $TD(k,n)$ and moves a point $P$ of the group $G_(i_0)$. Then $sum_(j != i_0) f_j <= n$.]
#proof[Let $S$ be the set of fixed points outside $G_(i_0)$. Each $y in S$ lies in a different group from $P$, hence on a block through $P$. We claim that a block $B$ through $P$ contains at most one point of $S$. Suppose it contains two, $y != z$. They lie in different groups, since $B$ meets each group once, so $B$ is fixed by Lemma 4(2). Then $g(P) in B$, and $g(P) in G_(i_0)$ because $g$ fixes $G_(i_0)$. So $g(P)$ and $P$ are points of $B$ in the same group, and $g(P) = P$, a contradiction. Hence $|S|$ is at most the number of blocks through $P$, which is $n$ by Lemma 4(1).]

#lemma[Suppose that $g$ maps some group $G_c$ of a $TD(k,n)$ to a different group. Then $g$ fixes at most $n$ blocks. Consequently, for every fixed group $G_i$, $sum_(x in F_i) b(x) <= n$.]
#proof[Let $B$ and $C$ be fixed blocks through the same point $y$ of $G_c$. Both contain $g(y)$, which lies in a group different from $G_c$. So $B$ and $C$ share two points in different groups, and $B = C$. Since every block meets $G_c$, there are at most $|G_c| = n$ fixed blocks. For the second statement, fixed blocks through distinct points of $G_i$ are distinct, because a block meets $G_i$ only once. So $sum_(x in F_i) b(x)$ is at most the number of fixed blocks.]

#lemma[If $g$ fixes two distinct groups $G_i$ and $G_j$ of a $TD(k,n)$, then $g$ fixes exactly $f_i f_j$ blocks.]
#proof[Send a fixed block $B$ to the pair formed by its points in $G_i$ and $G_j$. These points are fixed by Lemma 4(3), so the map goes into $F_i times F_j$. It is injective, since two blocks sharing two points in different groups are equal. It is surjective: for $a in F_i$ and $b in F_j$, the block through $a$ and $b$ is fixed by Lemma 4(2).]

_Proof of Theorem 1._ Let $g != 1$ be an automorphism of a $TD(8,12)$ with $g^p = 1$, $p$ prime. Let $r$ be the number of fixed groups. By Lemma 4(4), $r equiv 8$, $f_i equiv 12$ for every fixed group $G_i$, and $b(x) equiv 12$ for every fixed point $x$, all modulo $p$.

_The case $p >= 13$._ Since $r <= 8 < p$ and $r equiv 8$, we get $r = 8$, so every group is fixed. Then each $f_i <= 12 < p$ and $f_i equiv 12$ give $f_i = 12$. So $g$ fixes every point, and $g = 1$, a contradiction.

_The case $p = 7$._ Here $12 equiv 5$ and $8 equiv 1$ modulo 7. Suppose first that $g$ fixes every group. As $g != 1$, it moves a point $P$, say in $G_(i_0)$. For $j != i_0$ we have $f_j equiv 5$, so $f_j >= 5$ and $sum_(j != i_0) f_j >= 35 > 12$, contradicting Lemma 5. Suppose now that $g$ moves some group. Since $r equiv 1$, there is a fixed group $G_i$, and $f_i >= 5$. For $x in F_i$ we have $b(x) equiv 5$, so $b(x) >= 5$. Then $sum_(x in F_i) b(x) >= 25 > 12$, contradicting Lemma 6.

Hence $p <= 11$ and $p != 7$, so $p in {2, 3, 5, 11}$.

_The case $p = 5$._ Here $12 equiv 2$ and $8 equiv 3$ modulo 5. If $g$ fixed every group, the argument of the case $p = 7$ would give $sum_(j != i_0) f_j >= 7 dot 2 = 14 > 12$, contradicting Lemma 5. So $g$ moves some group. Then $r <= 7$ and $r equiv 3$, so $r = 3$. Let $G_i$ be a fixed group. For $x in F_i$, $b(x) equiv 2$ gives $b(x) >= 2$, so Lemma 6 gives $2 f_i <= 12$. Since $f_i equiv 2$ and $f_i <= 6$, we get $f_i = 2$. By Lemma 7 applied to two of the three fixed groups, $g$ fixes exactly $2 dot 2 = 4$ blocks.

_The case $p = 11$._ Here $12 equiv 1$ modulo 11. Since $r <= 8 < 11$ and $r equiv 8$, every group is fixed. Each $f_j equiv 1$ and $f_j <= 12$, so $f_j in {1, 12}$. As $g != 1$, it moves a point $P$, say in $G_(i_0)$, so $f_(i_0) != 12$ and $f_(i_0) = 1$. If $f_(j_1) = 12$ for some $j_1 != i_0$, then $sum_(j != i_0) f_j >= 12 + 6 dot 1 = 18 > 12$, contradicting Lemma 5. So $f_j = 1$ for every $j$, and by Lemma 7 exactly one block is fixed. #h(1fr) $square$

#remark[The same method gives restrictions for $TD(k,12)$ with $k > 8$, but the case analysis changes, and we treat only $k = 8$. A $TD(13,12)$ is a projective plane of order 12 with one point removed. For collineations of such a plane much stronger results are known, so Theorem 1 says nothing new about the plane itself.]

= The automorphism group

In this section $D$ is a $TD(8,12)$ and $Gamma$ is its automorphism group. For a prime $q$, an automorphism $g$ with $g^q = 1$ and $g != 1$ has order $q$, and Theorem 1 applies to it.

#lemma[Let $p$ be a prime and $f$ a permutation of a finite set $Y$ with $|Y| < p^2$. If $f^(p^2) = 1$, then $f^p = 1$.]
#proof[The length of every cycle of $f$ divides $p^2$ and is at most $|Y| < p^2$, so it divides $p$.]

#lemma[Let $g in Gamma$.
+ If $g^25 = 1$, then $g^5 = 1$.
+ If $g^121 = 1$, then $g^11 = 1$.]
#proof[(1) The permutation induced by $g$ on the 8 groups satisfies Lemma 8 with $p = 5$, so $g^5$ fixes every group. If $g^5 != 1$, then $g^5$ has order 5 and fixes exactly three groups by Theorem 1(1), a contradiction. (2) Apply Lemma 8 with $p = 11$ to $g$ acting on the 96 points.]

#lemma[Let $g, h in Gamma$ commute, with $g^5 = h^5 = 1$ and $g != 1$. Then $h$ is a power of $g$.]
#proof[By Theorem 1(1), $g$ fixes exactly three groups. Since $h$ commutes with $g$, it permutes these three groups, and by Lemma 3 the number of them that $h$ fixes is congruent to 3 modulo 5. So $h$ fixes all three. The other five groups have no fixed point under $g$, so they form a single $g$-orbit $Omega$, and $h$ maps $Omega$ to itself. Choose $G in Omega$ and $m$ with $h(G) = g^m (G)$. The automorphism $q = g^(-m) h$ fixes $G$ and the three groups fixed by $g$, and $q^5 = 1$. If $q != 1$, it fixes at least four groups, contradicting Theorem 1(1). So $h = g^m$.]

#lemma[Let $g, h in Gamma$ commute, with $g^11 = h^11 = 1$ and $g != 1$. Then $h$ is a power of $g$.]
#proof[We may assume $h != 1$. By Theorem 1(2), $g$ and $h$ fix every group, and $g$ fixes exactly one point $z$ of the group $G_0$. The point $h(z)$ lies in $G_0$ and is fixed by $g$, since $g h(z) = h g(z) = h(z)$, so $h(z) = z$. The eleven other points of $G_0$ are not fixed by $g$, so they form a single $g$-orbit. Choose $x in G_0$ with $x != z$. Then $h(x) in G_0$ and $h(x) != z$, so $h(x) = g^m (x)$ for some $m$. The automorphism $q = g^(-m) h$ fixes $x$ and $z$, and $q^11 = 1$. If $q != 1$, this contradicts Theorem 1(2). So $h = g^m$.]

#lemma[Let $h, k in Gamma$ commute, with $h$ of order 11 and $k^3 = 1$ or $k^5 = 1$. Then $k = 1$.]
#proof[Let $G$ be a group fixed by $k$, let $z$ be the unique point of $G$ fixed by $h$ (Theorem 1(2)), and let $F$ be the set of points of $G$ fixed by $k$. As in the previous proof, $k(z) = z$. Since $h$ commutes with $k$ and fixes $G$, it maps $F$ to itself, and the only point of $F$ fixed by $h$ is $z$. Lemma 3 gives $|F| equiv 1 med (mod 11)$, so $|F| in {1, 12}$.

Suppose $k != 1$. If $k^5 = 1$, Theorem 1(1) gives a group fixed by $k$ with exactly two fixed points, a contradiction. If $k^3 = 1$, the number of groups fixed by $k$ is congruent to $8 equiv 2$ modulo 3 by Lemma 4(4), so there are at least two, say $G_i$ and $G_j$. On a fixed group $|F| equiv 12 equiv 0 med (mod 3)$, so $|F| = 12$. By Lemma 7, $k$ fixes $12 dot 12 = 144$ blocks, so by Lemma 6 it fixes every group. Then $k$ fixes every point of every group, and $k = 1$, a contradiction.]

_Proof of Theorem 2._ $Gamma$ is finite. If a prime $p$ divides $|Gamma|$, Cauchy's theorem gives an element of order $p$, so $p in {2, 3, 5, 11}$ by Theorem 1. Suppose that $25$ divides $|Gamma|$. By Sylow's theorem $Gamma$ has a subgroup $P$ of order 25, which is abelian since its order is the square of a prime. Every $x in P$ satisfies $x^25 = 1$, hence $x^5 = 1$ by Lemma 9. Take $g in P$ with $g != 1$. By Lemma 10, every element of $P$ is a power of $g$, so $|P| <= 5$, a contradiction. The same argument with Lemmas 9(2) and 11 shows that 121 does not divide $|Gamma|$. Finally, Lemma 12 is the statement about commuting elements. If $g$ had order 55, then $g^5$ of order 11 would commute with $g^11$ of order 5. If $g$ had order 33, then $g^3$ of order 11 would commute with $g^11$ of order 3. #h(1fr) $square$

= The remaining odd primes

The results of this section are proved by hand. They have not been formalized.

== Order 11

Let $g$ be an automorphism of order 11 of a $TD(8,12)$. By Theorem 1(2), $g$ fixes every group, and on each group it fixes one point and permutes the other eleven in one cycle. So we may label each group as $ZZ_11 union {infinity}$ in such a way that $g$ acts by $x |-> x + 1$ on $ZZ_11$ and fixes $infinity$. We write a block as the vector $(x_0, dots, x_7)$ of its points in the eight groups.

#proposition[With this labelling, the blocks are the all-$infinity$ block together with the $g$-orbits of $13$ _base blocks_:
- five _full_ base blocks $F_1, dots, F_5$ with all coordinates in $ZZ_11$;
- for each coordinate $i$, one base block $I_i$ with $infinity$ in coordinate $i$ and elements of $ZZ_11$ elsewhere.

They satisfy the following condition.

(D) For all $i != j$, the 11 base blocks that are finite in coordinates $i$ and $j$ have pairwise distinct differences $x_j - x_i$.

Conversely, every such array of 13 base blocks defines a $TD(8,12)$ with an automorphism of order 11.]
#proof[The block through $infinity_0$ and $infinity_1$ contains two fixed points in different groups, so it is fixed by Lemma 4(2), and all its points are fixed by Lemma 4(3). Hence it is the all-$infinity$ block, which is the unique fixed block by Theorem 1. Any other block contains at most one $infinity$, since two would repeat a pair already covered by the all-$infinity$ block. It is not fixed, so its orbit has length 11. Each $infinity_i$ lies on 12 blocks: the all-$infinity$ block and one orbit of length 11, whose representative we call $I_i$. The remaining $144 - 1 - 8 dot 11 = 55$ blocks have all coordinates finite and fall into 5 orbits, with representatives $F_1, dots, F_5$. The orbit of a block with finite coordinates $(x_i, x_j)$ covers exactly the 11 pairs in $ZZ_11^2$ with difference $x_j - x_i$. Hence the 121 pairs of finite points in coordinates $i$ and $j$ are each covered exactly once if and only if (D) holds. Pairs involving an $infinity$ are covered exactly once by the all-$infinity$ block and the orbits of the $I_l$. The converse is the same computation read backwards.]

Condition (D) involves, for each of the 28 pairs of coordinates, the $5 + 6 = 11$ base blocks finite in both. Deciding whether (D) can be satisfied is the order-11 case of the problem.

== Order 5

Let $sigma$ be the permutation $(0 thin 1 thin 2 thin 3 thin 4)(5 thin 6 thin 7 thin 8 thin 9)$ of ${0, dots, 11}$, which fixes 10 and 11. For a Latin square $S$ on ${0, dots, 11}$ write $S^sigma (u,v) = S(sigma^(-1) u, sigma^(-1) v)$.

#proposition[A $TD(8,12)$ with an automorphism of order 5 exists if and only if there are Latin squares $L$ and $S$ of order 12 such that
+ $L(sigma u, sigma v) = sigma L(u,v)$ for all $u, v$;
+ $S$ is orthogonal to $L$, to $S^sigma$ and to $S^(sigma^2)$.]
#proof[Let $g$ be an automorphism of order 5. By Theorem 1(1), $g$ fixes three groups $A$, $B$, $C$, and its action on the five other groups is a 5-cycle. On each of $A$, $B$, $C$ it fixes two points and permutes the other ten in two 5-cycles, so we can label each of them by ${0, dots, 11}$ so that $g$ acts as $sigma$. Label the cycled groups $G_0, dots, G_4$ so that $g(G_i) = G_(i+1)$, indices modulo 5. Label the points of $G_0$ by ${0, dots, 11}$ arbitrarily, and give $g^i (y)$ in $G_i$ the same label as $y$ in $G_0$. Since $g^5 = 1$, $g$ maps the point with label $s$ in $G_i$ to the point with label $s$ in $G_(i+1)$ for all $i$.

Each pair $(u,v) in A times B$ lies on exactly one block, and this gives a bijection between $A times B$ and the blocks. Let $L(u,v)$ and $S_i (u,v)$ be the labels of the points of the block $(u,v)$ in $C$ and in $G_i$. The design axioms say exactly that $L, S_0, dots, S_4$ are mutually orthogonal Latin squares. The automorphism $g$ maps the block $(u,v)$ to the block $(sigma u, sigma v)$, so $L(sigma u, sigma v) = sigma L(u,v)$ and $S_(i+1)(sigma u, sigma v) = S_i (u,v)$, that is, $S_i = S^(sigma^i)$ with $S = S_0$.

Substituting $(u, v) -> (sigma^i u, sigma^i v)$ shows that $S^(sigma^i) perp S^(sigma^j)$ if and only if $S^(sigma^(i-j)) perp S$, and $L perp S^(sigma^i)$ if and only if $L perp S$, using condition 1 and the fact that permuting the symbols of a square preserves orthogonality. Since orthogonality is symmetric, $S^(sigma^d) perp S$ is equivalent to $S^(sigma^(-d)) perp S$. So the orthogonality of $L, S, S^sigma, dots, S^(sigma^4)$ reduces to conditions 1 and 2.

Conversely, given $L$ and $S$, the squares $L, S, S^sigma, dots, S^(sigma^4)$ are mutually orthogonal by the same substitutions, hence form a $TD(8,12)$. The map acting as $sigma$ on the first three groups and as $(i, s) |-> (i+1, s)$ on the other five maps blocks to blocks, and it has order 5.]

= Formal verification

Theorems 1 and 2 have been formalized in Lean 4 (version 4.33.1) with the Mathlib library (commit `0df444a`). The files `lean/TD812.lean` (Theorem 1) and `lean/AutGroup.lean` (Theorem 2) in the repository accompanying this note are self-contained apart from Mathlib, and they contain no `sorry`. The only axioms used are the three standard ones of Lean and Mathlib (`propext`, `Classical.choice`, `Quot.sound`). The design and the automorphisms are defined from scratch:

```
structure TD (k n : ℕ) where
  blocks : Finset (Finset (Fin k × Fin n))
  meets : ∀ B ∈ blocks, ∀ i : Fin k, ∃! x : Fin n, (i, x) ∈ B
  pair : ∀ p q : Fin k × Fin n, p.1 ≠ q.1 → ∃! B, B ∈ blocks ∧ p ∈ B ∧ q ∈ B

structure IsAut (D : TD k n) (g : Equiv.Perm (Fin k × Fin n)) : Prop where
  grp : ∀ p q : Fin k × Fin n, p.1 = q.1 ↔ (g p).1 = (g q).1
  blk : ∀ B ∈ D.blocks, B.map g.toEmbedding ∈ D.blocks

theorem prime_order (D : TD 8 12) (g : Equiv.Perm (Fin 8 × Fin 12))
    (hg : IsAut D g) (p : ℕ) (hp : p.Prime) (hgp : g ^ p = 1) (hg1 : g ≠ 1) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 11
```

Part 1 of Theorem 1 is formalized as `order_five` and `order_five_fixedBlocks`, and part 2 as `order_eleven` and `order_eleven_fixedBlocks`. The formal proof follows Section 3: Lemma 3 is derived from Mathlib's count of fixed points of a permutation of prime-power order, and Lemmas 4 to 7 are proved for an arbitrary $TD(k,n)$. Theorem 2 is formalized as `prime_dvd_card_autGroup`, `not_dvd_card_autGroup_25`, `not_dvd_card_autGroup_121`, `eq_one_of_commute_order_eleven`, `orderOf_ne_33` and `orderOf_ne_55`. By unique factorization, the first three statements together say that $|Gamma| = 2^a 3^b 5^c 11^d$ with $c, d <= 1$. Here the automorphisms form the subgroup `autGroup D` of the permutations of the points. Cauchy's theorem, Sylow's theorem and the commutativity of groups of order $p^2$ are taken from Mathlib. Propositions 13 and 14 are not formalized.

= Status and open problems

Theorems 1 and 2 are elementary. We have not found them in the literature we consulted, but they may be known to specialists. They have not been refereed.

For six MOLS of order 12, the possible prime orders of an automorphism are now 2, 3, 5 and 11, and the primes 5 and 11 divide the order of the automorphism group at most once. The natural next steps are:
+ decide whether condition (D) of Proposition 13 can be satisfied, which settles automorphisms of order 11;
+ decide whether the squares $L$ and $S$ of Proposition 14 exist, which settles automorphisms of order 5;
+ describe the fixed structure of automorphisms of order 2 and 3, where the congruences of Lemma 4(4) are much weaker.

*Acknowledgement.* This note and its Lean formalization were produced with the help of Claude, an AI system by Anthropic.

= References

#set par(first-line-indent: 0pt, hanging-indent: 1.2em)
#set text(size: 9.5pt)
K. Akiyama, C. Suetake, M. Tanaka. The nonexistence of projective planes of order 12 with a collineation group of order 9. _Australas. J. Combin._ 74 (2019), 112–160.

K. Akiyama, C. Suetake, M. Tanaka. Projective planes of order 12 do not have a collineation group of order 4. _J. Combin. Des._ (2023), doi:10.1002/jcd.21869.

C. J. Colbourn, J. H. Dinitz (eds.). _Handbook of Combinatorial Designs_, 2nd ed., Chapman & Hall/CRC, 2007.

A. B. Evans. A class of orthogonal latin square graphs. _Australas. J. Combin._ 57 (2013), 189–216.

Z. Janko, T. van Trung. Projective planes of order 12 do not possess an elation of order 3. _Studia Sci. Math. Hungar._ 16 (1981).

Z. Janko, T. van Trung. The full collineation group of any projective plane of order 12 is a ${2,3}$-group. _Geom. Dedicata_ 12 (1982).

The Mathlib Community. The Lean mathematical library. _Proceedings of CPP 2020_, 367–381.
