# Open Problems: Research and Verified Results

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Write-ups: Typst](https://img.shields.io/badge/write--ups-Typst-239dad.svg)](math/projective-plane-order-12/paper/main.typ)
[![Lean 4 + Mathlib: verified](https://img.shields.io/badge/Lean%204%20%2B%20Mathlib-verified%2C%20no%20sorry-brightgreen.svg)](math/projective-plane-order-12/lean/TD812.lean)
[![Proofs: by hand, no computation](https://img.shields.io/badge/proofs-by%20hand%2C%20no%20computation-blue.svg)](THEOREMS.md)

> **Headline result (2026-11-29).** If six mutually orthogonal Latin squares of order 12 have a symmetry of prime order p, then p is 2, 3, 5 or 11, and for p = 5 and p = 11 the fixed structure is determined exactly. Their full symmetry group has order 2^a · 3^b · 5^c · 11^d with c, d ≤ 1, and no symmetry of order 33 or 55. The proofs are by hand and are formally verified in Lean 4. The existence of a projective plane of order 12, and even of six such squares, remains open. [Paper (PDF)](math/projective-plane-order-12/paper/main.pdf) · [Lean proofs](math/projective-plane-order-12/lean/)

This repository collects work on open mathematical problems. Each problem gets one folder under `math/`, with a research-style write-up, a Lean formalization of what is proved, and an audit of what has and has not been checked. A result is recorded only once it is proved. Results rest on proofs, not on computer searches. Partial results on open problems are labelled as such, and a problem is never claimed as solved unless it is.

| Repository snapshot | Status |
|---|---|
| Problems studied | 1 (projective plane of order 12) |
| Open problems solved | none |
| New partial results | 2 theorems on the symmetries of six MOLS of order 12: prime orders (with exact fixed structure for orders 5 and 11), and the order of the full symmetry group |
| Write-ups | 1 paper, PDF and Typst source |
| Formal verification | Lean 4 + Mathlib, both theorems in full, no `sorry`, standard axioms only |

## Navigation map

| Document | Purpose |
|---|---|
| [THEOREMS.md](THEOREMS.md) | Precise statement of every result, how it is proved, and where |
| [JOURNEY.md](JOURNEY.md) | Research log: what was tried, what worked and what failed |
| [math/projective-plane-order-12/README.md](math/projective-plane-order-12/README.md) | The order-12 plane problem and the results so far |
| [math/projective-plane-order-12/paper/main.pdf](math/projective-plane-order-12/paper/main.pdf) | The paper (source: [main.typ](math/projective-plane-order-12/paper/main.typ)) |
| [math/projective-plane-order-12/lean/](math/projective-plane-order-12/lean/) | The Lean 4 formalization: `TD812.lean` (Theorem 1), `AutGroup.lean` (Theorem 2) |
| [math/projective-plane-order-12/AUDIT.md](math/projective-plane-order-12/AUDIT.md) | What has been checked, by which method, and what has not |

## 1. Projective plane of order 12 (`math/projective-plane-order-12/`): OPEN, partial results

Does a projective plane of order 12 exist? This is the `eq_12` variant of [Erdős Problem 723](https://www.erdosproblems.com/723) in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures). Equivalently: are there 11 mutually orthogonal Latin squares (MOLS) of order 12? The best known lower bound is 5 MOLS. The results here concern the intermediate open question of 6 MOLS, a transversal design TD(8,12), through the symmetries such a set could have.

| Result | Statement | Proof | Lean |
|---|---|---|---|
| Theorem 1 | An automorphism of prime order p of a TD(8,12) has p ∈ {2, 3, 5, 11} | By hand: fixed points counted mod p | ✅ `prime_order` |
| Theorem 1(1) | For p = 5 it fixes exactly 3 groups, 2 points in each, and 4 blocks | By hand | ✅ `order_five`, `order_five_fixedBlocks` |
| Theorem 1(2) | For p = 11 it fixes every group, 1 point in each, and 1 block | By hand | ✅ `order_eleven`, `order_eleven_fixedBlocks` |
| Theorem 2 | The automorphism group has order 2^a 3^b 5^c 11^d with c, d ≤ 1 | By hand: Theorem 1, Sylow, commuting symmetries | ✅ `prime_dvd_card_autGroup`, `not_dvd_card_autGroup_25`, `not_dvd_card_autGroup_121` |
| Theorem 2 | A symmetry of order 11 commutes with none of order 3 or 5; no symmetry of order 33 or 55 | By hand | ✅ `eq_one_of_commute_order_eleven`, `orderOf_ne_33`, `orderOf_ne_55` |
| Proposition 13 | Order 11 is equivalent to a quasi-difference structure over Z₁₁ (condition (D)) | By hand | not formalized |
| Proposition 14 | Order 5 is equivalent to Latin squares L, S with L σ-invariant and S ⊥ L, S^σ, S^σ² | By hand | not formalized |
| Orders 2, 3, 5, 11 | Can 6 MOLS of order 12 have such a symmetry? | none yet | Open |

## 2. Checking the proofs

The Lean file is a standalone Lake project pinned to Lean 4.33.1 and Mathlib commit `0df444a`:

```sh
cd math/projective-plane-order-12/lean
lake exe cache get   # download the compiled Mathlib
lake build           # checks TD812.lean and AutGroup.lean
```

To rebuild the PDF: `pip install typst`, then `python3 -c "import typst; typst.compile('math/projective-plane-order-12/paper/main.typ', output='math/projective-plane-order-12/paper/main.pdf')"`.

## 3. Attribution, citation and license

Research by Clément, carried out with the help of Claude, an AI system by Anthropic.

```bibtex
@misc{clement2026mols12,
  author       = {Clément},
  title        = {Automorphisms of six mutually orthogonal Latin squares of order 12},
  year         = {2026},
  howpublished = {\url{https://github.com/Clemclem2502/math}},
  note         = {Partial results on the projective plane of order 12, formally verified in Lean 4}
}
```

See also [CITATION.cff](CITATION.cff). Released under the [MIT License](LICENSE).
