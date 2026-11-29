# Open Problems: Research and Verified Results

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Write-ups: Typst](https://img.shields.io/badge/write--ups-Typst-239dad.svg)](math/projective-plane-order-12/paper/main.typ)
[![Checks: SAT (PySAT)](https://img.shields.io/badge/checks-SAT%20%28PySAT%29-informational.svg)](math/projective-plane-order-12/code)
[![Formal proofs: none yet](https://img.shields.io/badge/Lean%204-none%20yet-lightgrey.svg)](THEOREMS.md)

> **Headline result (2026-11-29).** At most two mutually orthogonal Latin squares of order 12 can share a symmetry of order 11, and no set of six can have a symmetry of order 7. These are new partial results on the existence of a projective plane of order 12, which remains open. [Paper (PDF)](math/projective-plane-order-12/paper/main.pdf)

This repository collects work on open mathematical problems. Each problem gets one folder under `math/`, with a research-style write-up, the code and logs behind any computation, and an audit of what has and has not been checked. A result is recorded only once it is actually proved. Partial results on open problems are labelled as such, and the problem itself is never claimed as solved unless it is.

| Repository snapshot | Status |
|---|---|
| Problems studied | 1 (projective plane of order 12) |
| Open problems solved | none |
| New partial results | 2 (symmetries of order 11 and of order 7) |
| Write-ups | 1 paper, PDF and Typst source |
| Computer verification | SAT, two independent encodings, 164 solver runs, all logged |
| Formal verification | none yet (no Lean proof, no DRAT certificates) |

## Navigation map

| Document | Purpose |
|---|---|
| [THEOREMS.md](THEOREMS.md) | Precise statement of every result, how it is proved, and where |
| [JOURNEY.md](JOURNEY.md) | Research log: what was tried, what worked and what failed |
| [math/projective-plane-order-12/README.md](math/projective-plane-order-12/README.md) | The order-12 plane problem and the results so far |
| [math/projective-plane-order-12/paper/main.pdf](math/projective-plane-order-12/paper/main.pdf) | The paper (source: [main.typ](math/projective-plane-order-12/paper/main.typ)) |
| [math/projective-plane-order-12/AUDIT.md](math/projective-plane-order-12/AUDIT.md) | What has been checked, by which method, and what has not |
| [math/projective-plane-order-12/code/](math/projective-plane-order-12/code) | Search programs and SAT encodings |
| [math/projective-plane-order-12/logs/](math/projective-plane-order-12/logs) | Output of every solver run |

## 1. Projective plane of order 12 (`math/projective-plane-order-12/`): OPEN, partial results

Does a projective plane of order 12 exist? This is the `eq_12` variant of [Erdős Problem 723](https://www.erdosproblems.com/723) in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures). Equivalently: are there 11 mutually orthogonal Latin squares (MOLS) of order 12? The best known lower bound is 5 MOLS. The results here concern the intermediate question of 6 MOLS, through the symmetries such a set could have.

| Result | Statement | Method | Status |
|---|---|---|---|
| Theorem 1 | t MOLS of order 12 with a symmetry of order 11 exist if and only if t ≤ 2 | Reduction to a difference structure over Z₁₁, SAT | Proved, computer-assisted |
| Proposition 7 | No 6 MOLS of order 12 have a symmetry of order 7 | Counting fixed blocks | Proved by hand |
| Proposition 8 | A symmetry of order 5 of 6 MOLS(12) reduces to one invariant Latin square and one square orthogonal to its own shifts | Structure of the fixed groups | Proved by hand |
| Order 5 | Can 6 MOLS of order 12 have a symmetry of order 5? | Exhaustive search over invariant squares | Open, search in progress |
| Orders 2 and 3 | Can 6 MOLS of order 12 have a symmetry of order 2 or 3? | none yet | Open |

## 2. Reproduction

```sh
pip install python-sat typst
cd math/projective-plane-order-12
python3 code/order11/encoding_a.py 11 5 1,2,3,4,5,6,7        # one of the 164 order-11 cases (UNSAT)
python3 code/order11/verify.py 11 code/order11/example_two_mols_base_blocks.txt   # the 2 MOLS example
python3 -c "import typst; typst.compile('paper/main.typ', output='paper/main.pdf')"
```

The case lists `code/order11/cases_k*.txt` give every run, and `logs/order11/all_runs.txt` holds the output of all of them.

## 3. Attribution, citation and license

Research by Clément, carried out with the help of Claude, an AI system by Anthropic. All code and logs are published so that every computation can be rerun.

```bibtex
@misc{clement2026mols12,
  author       = {Clément},
  title        = {Mutually orthogonal Latin squares of order 12 with an automorphism of order 11},
  year         = {2026},
  howpublished = {\url{https://github.com/Clemclem2502/math}},
  note         = {Partial results on the projective plane of order 12}
}
```

See also [CITATION.cff](CITATION.cff). Released under the [MIT License](LICENSE).
