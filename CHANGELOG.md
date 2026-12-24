# Changelog

## 0.2.0 — 2026-12-24

Development-Revision: `529fb7e4befd22a56702ed29fc5b39d1cbbf6b70` (private development repository)

Six new statements, all almost sure, five of them on the Brownian map itself. No statement of 0.1.0 is
changed, renamed or removed.

- Hausdorff dimension $4$: `ae_dimH_eq_four`.
- For every $\delta\in(0,1)$, mass of every closed ball of radius $r$ at most $C r^{4-\delta}$, with
  $C$ random: `ae_forall_exists_mass_closedBall_le`.
- Geodesics: existence between any two points, `ae_hasGeodesics`; uniqueness between typical points,
  `ae_ae_exists_unique_geodesic`; description of all those to the point of least label,
  `ae_isGeodesicBetween_iff_simpleTime`.
- Identification of $D^\ast$ by the law of the distance between two uniform points:
  `ae_forall_eq_dStar_of_map_eq`.
- New definitions `IsGeodesicBetween` and `simpleTime`; new folder `BrownianMap/Sphere`.
- A second pair of comparison files, `BrownianMapGeometryChallenge.lean` and
  `BrownianMapGeometrySolution.lean`, with `comparator-geometry.json`, and the option `--config` of
  `scripts/local_compare.py`.

Universality is still not formalized. Pins unchanged: Lean `v4.35.0`, Mathlib `v4.35.0`,
random-trees-lean `v1.1.3`.

## 0.1.0 — 2026-12-24

Development-Revision: `8295cdb29bcff66b0c37b69cdabb1ae7a50e378f` (private development repository)

First public version. The library's code is that of the development revision, with docstrings added
or edited. The pin of random-trees-lean moves from `v1.1.2` to `v1.1.3`, and three theorems are added
to the comparison with the Challenge.

- Convergence of uniform quadrangulations, with the uniform measure on their vertices, to the
  Brownian map: `uniformQuadrangulation_tendsto_ghp`.
- Identification of the limit distance: `quadrangulation_limit_eq_dStar`, `tendsto_codingTripleLaw`.
- Law of the distance between two uniform points, and zero set of $D^\ast$: `dStar_twoPoint_law`,
  `ae_dStar_eq_zero_iff`.
- Existence and uniqueness of the law of the labelled Brownian excursion:
  `existsUnique_isLabelledExcursionLaw`.
- Cori–Vauquelin–Schaeffer correspondence, with the cyclic order of the edges and the distances:
  `exists_codingEquiv`.

Universality, that is, convergence of other models of maps to the same limit, is not formalized.

Pins: Lean `v4.35.0`, Mathlib `v4.35.0`, random-trees-lean `v1.1.3`.
