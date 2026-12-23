# Changelog

## 0.1.0 — 2026-12-24

Development-Revision: `8295cdb29bcff66b0c37b69cdabb1ae7a50e378f` (private development repository)

First public version. The library's code is that of the development revision, with docstrings added
or edited. The pin of random-trees-lean moves from `v1.1.2` to `v1.1.3`, and three theorems are added
to the comparison with the Challenge.

- Convergence of uniform quadrangulations, with the uniform measure on their vertices, to the
  Brownian map: `uniformQuadrangulation_tendsto_ghp`.
- Identification of the limit distance: `quadrangulation_limit_eq_dStar`, `tendsto_codingTripleLaw`.
- Law of the distance between two uniform points, and zero set of $D^*$: `dStar_twoPoint_law`,
  `ae_dStar_eq_zero_iff`.
- Existence and uniqueness of the law of the labelled Brownian excursion:
  `existsUnique_isLabelledExcursionLaw`.
- Cori–Vauquelin–Schaeffer correspondence, with the cyclic order of the edges and the distances:
  `exists_codingEquiv`.

Universality, that is, convergence of other models of maps to the same limit, is not formalized.

Pins: Lean `v4.35.0`, Mathlib `v4.35.0`, random-trees-lean `v1.1.3`.
