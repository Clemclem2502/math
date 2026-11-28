#set page(paper: "a4", margin: 2.5cm)
#set text(size: 11pt)
#set par(justify: true)
#set heading(numbering: "1.")

#align(center)[
  #text(size: 17pt, weight: "bold")[Erdős Problem 101]\
  #v(2pt)
  #text(size: 12pt)[Four-point lines among points with no five collinear]\
  #v(4pt)
  #text(size: 10pt)[Clement · November 2026]
]

= The problem

Let $S$ be a set of $n$ points in the plane such that no five points of $S$ lie on one line. A line is a _four-point line_ if it contains exactly four points of $S$. Let $f(n)$ be the largest possible number of four-point lines over all such sets.

*Conjecture (Erdős).* $f(n) = o(n^2)$, that is, $f(n) / n^2 -> 0$ as $n -> infinity$.

This is open. It is listed as Problem 101 on erdosproblems.com, and its Lean statement is `Erdos101.erdos_101` in Google DeepMind's _formal-conjectures_ library. The best known constructions give $n^(2 - c \/ sqrt(log n))$ four-point lines (Solymosi and Stojaković), so the conjecture, if true, is close to sharp.

= What is proved here

#block(fill: luma(240), inset: 10pt, radius: 4pt)[
*Theorem.* For every finite set $S$ of $n$ points in the plane, the number of lines containing exactly four points of $S$ is at most $n^2 \/ 12$. Consequently $f(n) <= n^2 \/ 12$, so $f(n) = O(n^2)$.
]

This is the easy, classical bound. It does *not* settle the conjecture, which asks for the much stronger $o(n^2)$. The hypothesis "no five collinear" is not needed for it.

= Proof

Count ordered pairs $(p, q)$ of distinct points of $S$. There are $n(n-1) <= n^2$ of them.

Each four-point line $L$ contains exactly four points of $S$, so it contains $4 dot 3 = 12$ ordered pairs of distinct points of $S$.

Two distinct points lie on exactly one line. So an ordered pair $(p, q)$ with $p != q$ belongs to at most one four-point line, namely the line through $p$ and $q$. The sets of pairs belonging to different four-point lines are therefore disjoint.

Adding up over all four-point lines,
$ 12 dot \#{"four-point lines"} <= n(n-1) <= n^2. $
Dividing by 12 gives the bound. Taking the maximum over all admissible $S$ gives $12 f(n) <= n^2$, and so $f(n) <= (1\/12) n^2$ for every $n$, which is the $O(n^2)$ statement. #h(1fr) $square$

= The Lean formalization

The file `Erdos101.lean` in this folder checks the proof in Lean 4 with Mathlib, on top of formal-conjectures at commit `9097e2f90e66` (Lean v4.33.1). It proves three theorems:

- `twelve_mul_ncard_le`: for a finite $S$, $12 dot \#{"four-point lines"} <= |S|^2$.
- `twelve_mul_max_le`: $12 f(n) <= n^2$, where $f$ is formal-conjectures' `numLinesWithFourPointMax`.
- `erdos_101_bigO`: $f(n) = O(n^2)$.

The Lean proof follows the argument above. For each line $L$ it takes the off-diagonal pairs of $S inter L$, a set of size 12. It shows that these sets are pairwise disjoint, using the Mathlib lemma that two distinct points of a line span that line, and that their union lies inside the $n^2 - n$ off-diagonal pairs of $S$. The only axioms used are Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`.

= Status

The open problem, $o(n^2)$, remains unsolved. This folder records a verified partial result, not a solution.
