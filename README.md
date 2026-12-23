# The Brownian map in Lean

[![Lean CI](https://github.com/igor-kortchemski/brownian-map-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/brownian-map-lean/actions/workflows/lean.yml?query=branch%3Amain)

A Lean 4 library, on top of Mathlib, about the Brownian map (also called the Brownian sphere) as
the scaling limit of uniform random quadrangulations of the sphere. **It proves that uniform
quadrangulations, with their rescaled graph distances and the uniform probability measure on their
vertices, converge in law to the Brownian map, for the Gromov–Hausdorff–Prokhorov topology.** The
proofs contain no `sorry` and use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The convergence is due to Le Gall and to Miermont. The main source is J.-F. Le Gall, *Uniqueness
and universality of the Brownian map*, Ann. Probab. 41 (2013), 2880–2960
([doi:10.1214/12-AOP792](https://doi.org/10.1214/12-AOP792),
[arXiv:1105.4842v2](https://arxiv.org/abs/1105.4842v2)), cited below as [LG13]. The library covers
its quadrangulation case only, not triangulations or $q$-angulations with $q\ge 6$. Universality,
that is, convergence of other models of maps to the same limit, is not formalized.

Links: [main results](#main-results) · [where to start](#where-to-start) ·
[verification](#build-and-verify) · [correspondence record](FORMALIZATION_REPORT.md) ·
[module map](docs/MODULES.md).

## Main results

Let $\mathbf e$ be a Brownian excursion of duration one and, given $\mathbf e$, let $Z$ be a
centred Gaussian process on $[0,1]$ with covariance $\min_{[s,t]}\mathbf e$. For $s\le t$ put

$$
D^\circ(s,t)=Z_s+Z_t-2\max\Bigl(\min_{[s,t]}Z,\ \min_{[0,s]\cup[t,1]}Z\Bigr),
$$

and $D^\circ(t,s)=D^\circ(s,t)$. Let $D^*(s,t)$ be the infimum of the total costs of the finite chains
of times from $s$ to $t$, where a step between two times of the same point of the tree coded by
$\mathbf e$ is free and any other step costs $D^\circ$. The Brownian map is the quotient of $[0,1]$ by
$D^*=0$, with the distance $D^*$ and the image of Lebesgue measure.

| Result | Lean | Statement |
| --- | --- | --- |
| [LG13], Theorem 1.1, $q=4$, with measures | [`uniformQuadrangulation_tendsto_ghp`](BrownianMap/Identification/QuadrangulationLimit.lean) | the vertex set of a uniform rooted quadrangulation with $n$ faces, with the graph distance times $(9/(8n))^{1/4}$ and the uniform probability measure, converges in law to the Brownian map |
| [LG13], Theorem 7.2 for $p=2$ | [`quadrangulation_limit_eq_dStar`](BrownianMap/Identification/DStarLimit.lean) | in every subsequential limit $(\mathbf e,Z,D)$ of the rescaled contour, labels and corner distances, almost surely $D=D^*$ on $[0,1]^2$ |
| Convergence of the triples | [`tendsto_codingTripleLaw`](BrownianMap/Identification/DStarLimit.lean) | the whole sequence of these triples converges in law to $(\mathbf e,Z,D^*)$ |
| [LG13], Corollary 7.3 | [`dStar_twoPoint_law`](BrownianMap/Identification/TwoPointLaw.lean), [`dStar_twoPoint_law_min`](BrownianMap/Identification/TwoPointLaw.lean) | for uniform times $U,V$, independent of each other and of $(\mathbf e,Z)$, the distance $D^*(U,V)$ has the law of $Z_U-\min Z$ and of $-\min Z$ |
| Zero set of $D^*$ | [`ae_dStar_eq_zero_iff`](BrownianMap/Identification/TwoPointLaw.lean) | almost surely, $D^*(s,t)=0$ exactly when $D^\circ(s',t')=0$ for some times $s',t'$ of the same points of the tree as $s,t$ |
| Labelled Brownian excursion | [`existsUnique_isLabelledExcursionLaw`](BrownianMap/Snake/Existence.lean) | the law of $(\mathbf e,Z)$ exists and is unique |
| Cori–Vauquelin–Schaeffer correspondence | [`exists_codingEquiv`](BrownianMap/Quadrangulations/Correspondence.lean) | labelled plane trees with $n\ge 1$ edges and a sign correspond bijectively to rooted pointed quadrangulations with $n$ faces, with the edges, their cyclic order and the distances |

All names are in the namespace `BrownianMap`. The [correspondence record](FORMALIZATION_REPORT.md)
gives the other statements, the encodings, and the places where the proof departs from [LG13]. The
excursion is the standard one (not doubled), and the maps may have multiple edges. The
convergence theorem says that there is a law of the labelled excursion $(\mathbf e,Z)$ whose Brownian
map is the limit; `existsUnique_isLabelledExcursionLaw` says that this law is the only one.

A first example, compiled in [BrownianMapTest](BrownianMapTest/MainResults.lean):

```lean
module

import BrownianMap.Identification.QuadrangulationLimit
import BrownianMap.Snake.Existence

open BrownianMap MeasureTheory Filter Topology
open scoped unitInterval

example (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) (hL : IsLabelledExcursionLaw L) :
    Tendsto (fun n : ℕ => quadrangulationSpaceLaw (n + 1)) atTop (𝓝 (sphereLaw L)) := by
  obtain ⟨L', hL', h⟩ := uniformQuadrangulation_tendsto_ghp
  rwa [existsUnique_isLabelledExcursionLaw.unique hL hL']
```

## Where to start

- [Identification/QuadrangulationLimit.lean](BrownianMap/Identification/QuadrangulationLimit.lean),
  [DStarLimit.lean](BrownianMap/Identification/DStarLimit.lean) and
  [TwoPointLaw.lean](BrownianMap/Identification/TwoPointLaw.lean): the main statements.
- [Geometry/ChainDistance.lean](BrownianMap/Geometry/ChainDistance.lean) and
  [Snake/Law.lean](BrownianMap/Snake/Law.lean): $D^*$, the labelled excursion, the Brownian map.
- [Quadrangulations/Rooted.lean](BrownianMap/Quadrangulations/Rooted.lean) and
  [LabelledTree.lean](BrownianMap/Quadrangulations/LabelledTree.lean): quadrangulations, labelled
  trees and the quadrangulation they code.
- [BrownianMapChallenge.lean](BrownianMapChallenge.lean): six theorems, the convergence of
  quadrangulations among them, with every definition they reach, importing only Mathlib. Its
  `sorry`s are deliberate; [BrownianMapSolution.lean](BrownianMapSolution.lean) imports the library's
  proofs, and does not import the Challenge.

Plane trees and their scaling limits, the coding of maps by mobiles and the
Gromov–Hausdorff–Prokhorov space come from
[random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean).

## Build and verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` and random-trees-lean `v1.1.3`; every dependency
is locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone --branch v0.1.0 https://github.com/igor-kortchemski/brownian-map-lean.git
cd brownian-map-lean
lake exe cache get
python3 scripts/check.py
```

The check, which CI runs on each push, builds every module with warnings as errors, compiles the
examples, and verifies that every constant depends only on the three axioms above. Do not run
`lake update`. To browse the code, open the folder in VS Code with the Lean 4 extension.

To compare the Challenge with the Solution, run `python3 -I scripts/local_compare.py ../compare-out`.
It checks that the declarations of [comparator.json](comparator.json) agree in both files and replays
the Solution in two kernel checkers, `leanchecker` and NanoDa; it is not an official Palomar report.
The [release notes](https://github.com/igor-kortchemski/brownian-map-lean/releases) state which checks
were completed on the released commit.

To use the library in another Lake project with the same `lean-toolchain`:

```toml
[[require]]
name = "brownianMap"
git = "https://github.com/igor-kortchemski/brownian-map-lean.git"
rev = "v0.1.0"
```

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski. Claude
Code coordinated the work; most proofs were written by DeepSeek models, others by Kimi and Claude
models. The arguments that replace steps of [LG13] were worked out on paper with Claude, GPT and
Gemini models before they were formalized. The main statements were audited by agents that had not
written them, and approved by the maintainer. The Lean kernel checks the proofs; no human line-by-line
review of them is claimed. The [correspondence record](FORMALIZATION_REPORT.md#how-the-formalization-was-produced)
gives the details.

## Versions, contributions, license and citation

This is a first public version: names may change before `1.0.0`, and each change is listed in the
[changelog](CHANGELOG.md). Maintainer: Igor Kortchemski. Report problems or propose changes through
the [issue tracker](https://github.com/igor-kortchemski/brownian-map-lean/issues) or a pull request
that passes `scripts/check.py` without new axioms or `sorry`.

The code is licensed under [Apache-2.0](LICENSE). To cite the mathematics, cite the papers; to cite
this library, see [CITATION.cff](CITATION.cff) and give the release used.
