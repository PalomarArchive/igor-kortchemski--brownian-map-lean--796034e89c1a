# Correspondence record

This record maps the results of the library to their sources, explains the encodings, and says where
the Lean proof departs from the published ones. All declarations are in the namespace `BrownianMap`
unless a longer name is given.

## Sources and scope

| Key | Work |
| --- | --- |
| LG13 | J.-F. Le Gall, *Uniqueness and universality of the Brownian map*, Ann. Probab. 41 (2013), 2880–2960, [doi:10.1214/12-AOP792](https://doi.org/10.1214/12-AOP792), [arXiv:1105.4842v2](https://arxiv.org/abs/1105.4842v2) (numbering used here) |
| Mie13 | G. Miermont, *The Brownian map is the scaling limit of uniform random plane quadrangulations*, Acta Math. 210 (2013), 319–401, [arXiv:1104.1606](https://arxiv.org/abs/1104.1606) |
| LG10 | J.-F. Le Gall, *Geodesics in large planar maps and in the Brownian map*, Acta Math. 205 (2010), 287–360, [arXiv:0804.3012](https://arxiv.org/abs/0804.3012) |
| LG07 | J.-F. Le Gall, *The topological structure of scaling limits of large planar maps*, Invent. Math. 169 (2007), 621–670, [arXiv:math/0607567](https://arxiv.org/abs/math/0607567) |
| LGM | J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math. Proc. 15 (2012), 155–211, [arXiv:1101.4856](https://arxiv.org/abs/1101.4856) |
| Mou25 | M. Mourichoux, *Local scaling limits of quadrangulations rooted on geodesics*, [arXiv:2511.16538](https://arxiv.org/abs/2511.16538) |

The library formalizes the quadrangulation case ($q=4$) of LG13, Theorem 1.1, in a form that also
keeps the uniform measure on the vertices, and the results of LG13 on the limit distance that lead
to it. It does not treat triangulations, $q$-angulations with $q\ge 6$, or Boltzmann maps:
universality, that is, convergence of other models of maps to the same limit, is not formalized.

The library also proves results on the Brownian map itself: its Hausdorff dimension, the volume of its
balls, and its geodesics. Not formalized: that the Brownian map is homeomorphic to the sphere, the
number of geodesics between exceptional points. No lower bound on the volume of balls is stated.

## Statements

| Source | Declaration | Module | Notes |
| --- | --- | --- | --- |
| LG13, Theorem 1.1, $q=4$; Mie13, main theorem | `uniformQuadrangulation_tendsto_ghp` | `Identification.QuadrangulationLimit` | Gromov–Hausdorff–Prokhorov topology with the uniform measures; the sources state the Gromov–Hausdorff convergence |
| LG13, Theorems 2.3 and 7.2, $p=2$ | `quadrangulation_limit_eq_dStar` | `Identification.DStarLimit` | for every subsequential limit in law, almost surely, for all pairs of times at once |
| LG13, Theorem 2.3, existence of limits | `exists_tendsto_codingTripleLaw` | same | |
| LGM, Theorem 4.3 | `tendsto_codingTripleLaw_map_code` | same | joint convergence of contour and labels |
| Full sequence of triples | `tendsto_codingTripleLaw` | same | limit $(\mathbf e,Z,D^\ast)$ |
| LG13, Corollary 7.3 | `dStar_twoPoint_law`, `dStar_twoPoint_law_of_map_eq`, `dStar_twoPoint_law_min` | `Identification.TwoPointLaw` | with $Z_U-\min Z$, on any probability space, and with $-\min Z$ |
| $D^\ast(s_\ast,t)=Z_t-\min Z$ | `ae_dStar_eq_sub_of_isMin` | same | for all $t$ and all times $s_\ast$ of least label |
| LG07, Theorem 3.4, with $D=D^\ast$ | `ae_dStar_eq_zero_iff` | same | zero set of $D^\ast$ |
| LGM, Section 4.2 | `existsUnique_isLabelledExcursionLaw` | `Snake.Existence` | existence and uniqueness of the law of the labelled excursion |
| Companion to LG13, Section 7 | `ae_eq_of_ae_le_of_map_eq` | `Identification.IdentificationLemma` | ordered random functions with the same law at a uniform point are equal; not used in the proof given here |
| LGM, Theorem 5.5 | `exists_codingEquiv` | `Quadrangulations.Correspondence` | Cori–Vauquelin–Schaeffer correspondence, with the edges, their cyclic order and the distances |
| LGM, proof of Corollary 5.6 | `card_vertex_and_injective_pointing` | same | $n+2$ vertices; different pointings give different pointed maps |
| LGM, Propositions 5.8 and 5.9 | `LabelledTree.dist_none`, `LabelledTree.dist_corner_le`, `LabelledTree.le_dist_corner` | same | radial formula, upper bound, cactus bound |

### Geometry of the Brownian map

Let $(\mathbf e,Z)$ be a labelled Brownian excursion, $M=[0,1]/\lbrace D^\ast=0\rbrace$ with the distance $D^\ast$, and
$\nu$ the image of Lebesgue measure. Each statement holds almost surely in $(\mathbf e,Z)$, for the
quotient $M$ built from this pair. None is stated for the isometry class of $M$, that is, under the
law `sphereLaw L`.

| Source | Declaration | Module | Notes |
| --- | --- | --- | --- |
| LG07, Theorem 6.1 | `ae_dimH_eq_four` | `Sphere.Dimension` | $\dim_H M=4$ |
| LG10, Corollary 6.2 | `ae_forall_exists_mass_closedBall_le` | `Sphere.Volume` | for every $\delta\in(0,1)$ there is $C$ with $\nu(\bar B(x,r))\le C r^{4-\delta}$ for all $x\in M$ and $r>0$; the source also bounds the moments of $C$, which is not done here |
| LG13, Section 2.6 | `ae_hasGeodesics` | `Sphere.Geodesics` | any two points are joined by a geodesic |
| LG10, Corollary 8.3 (i) | `ae_ae_exists_unique_geodesic` | same | exactly one geodesic from $x$ to $y$, for $\nu\otimes\nu$-almost all $(x,y)$ |
| LG13, Theorem 2.4 | `ae_isGeodesicBetween_iff_simpleTime` | same | for all $x$ at once, the geodesics from $x$ to the point of least label are exactly the simple geodesics from the times of $x$; LG10, Theorem 1.4, also counts these geodesics, which is not done here |

The sources prove these results for the subsequential limits of rescaled maps. Here they are about
$D^\ast$, and follow from results on subsequential limits, some of them listed below, and from $D=D^\ast$.

### Identification of $D^\ast$ by the law of one distance

`ae_forall_eq_dStar_of_map_eq` (`Identification.Criterion`) states as a criterion the last step of
LG13, Section 8.3, the proof of (59). Let $D$ be a random continuous function on $[0,1]^2$, on the
probability space of $(\mathbf e,Z)$. Suppose that, almost surely for all times,
$D(s,u)\le D(s,t)+D(t,u)$, $D\le D^\circ$, and $D(s,t)=0$ if $s,t$ code the same point of the tree. Let $U,V$ be
independent uniform times, with $(U,V)$ independent of $(\mathbf e,Z,D)$. If $D(U,V)$ has the law of
$Z_U-\min Z$, then almost surely $D=D^\ast$ on $[0,1]^2$. Symmetry and nonnegativity of $D$ are not
assumed. This is not a convergence theorem: for another model of maps, the hypotheses would have to be
proved.

### Results on subsequential limits

The library also proves, for the subsequential limits $(\mathbf e,Z,D)$:

| Result | Declaration | Module |
| --- | --- | --- |
| All geodesics to the point of least label are simple geodesics (LG10) | `IsScaledTripleLimit.ae_forall_isRadialGeodesic_eq` | `Geodesics.RadialUnique` |
| At most one geodesic joins two typical points (LG10) | `IsScaledTripleLimit.ae_ae_eq_zero_of_add_eq` | `Geodesics.UniformSlowCount` |
| Every ball of radius $r$ has volume at most $C_\delta r^{4-\delta}$ | `IsScaledTripleLimit.ae_forall_exists_volume_le` | `Limits.LabelGeodesic` |
| The least label is attained at one time, which codes a leaf | `IsScaledCodeLimit.ae_exists_forall_lt` | `Snake.UniqueMinimumTime` |

## Encodings

| Object | Lean | Meaning |
| --- | --- | --- |
| $D^\circ(s,t)$ | `cyclicCost z s t` | $z_s+z_t-2\max(\min_{[s,t]}z,\min_{[0,s]\cup[t,1]}z)$ for $s\le t$, extended by symmetry |
| $d_{\mathbf e}(s,t)$ | `BGW.ContinuumTrees.Coding.codingDist e s t` | $\mathbf e_s+\mathbf e_t-2\min_{[s,t]}\mathbf e$ |
| $D^\ast(s,t)$ | `dStar e z s t` | infimum over finite chains of times; a step costs $0$ when $d_{\mathbf e}=0$ and $D^\circ$ otherwise |
| Law of $(\mathbf e,Z)$ | `IsLabelledExcursionLaw L` | the first path is the standard Brownian excursion (three-dimensional Bessel bridge); given it, the second is Gaussian, centred, with covariance $\min_{[s,t]}\mathbf e$ |
| Brownian map of a pair $(\mathbf e,Z)$ | `(dStarCode e z).Quotient` | the metric space $M=[0,1]/\lbrace D^\ast=0\rbrace$; `proj` is the projection of $[0,1]$ and `mass` the image of Lebesgue measure |
| Geodesic from $x$ to $y$ | `IsGeodesicBetween x y γ` | $\gamma$ is isometric on $[0,d(x,y)]$, with $\gamma(0)=x$ and $\gamma(d(x,y))=y$; its values elsewhere play no role |
| Simple geodesic from the time $s$ | `simpleTime z s r` | the simple geodesic is $r\mapsto$ `proj (simpleTime z s r)`, for $0\le r\le z_s-\min z$; `simpleTime z s r` is the first time $t\ge s$ with $z_t=z_s-r$ if $z$ takes a value at most $z_s-r$ on $[s,1]$, otherwise the first $t\ge0$ with this label |
| Law of the Brownian map | `sphereLaw L` | the space $[0,1]/\lbrace D^\ast=0\rbrace$ with the image of Lebesgue measure |
| Quadrangulations | `RootedQuadrangulation n` | isomorphism classes of rooted planar maps with $2n$ edges whose faces all have degree $4$, encoded by rotation systems |
| Law of the rescaled map | `quadrangulationSpaceLaw n` | uniform rooted quadrangulation, as its vertex set with the graph distance times $(9/(8n))^{1/4}$ and the uniform probability measure; $n\ge1$ |
| Labelled trees | `LabelledTree n` | plane trees with $n$ edges and integer labels, $0$ at the root, varying by at most $1$ along each edge |
| Rescaled triple | `codingTripleLaw n` | contour, labels and corner distances of a uniform labelled tree, interpolated linearly at the times $k/2n$ |

Points to keep in mind:

- The convergence theorem says "there is a law $L$ of the labelled excursion such that …".
  `existsUnique_isLabelledExcursionLaw` says that $L$ is unique.
- `quadrangulation_limit_eq_dStar` is stated for the distances in the graph drawn from the corners
  of a labelled tree. `exists_codingEquiv` identifies them with the distances of the pointed
  quadrangulation that the tree codes; no declaration restates
  `quadrangulation_limit_eq_dStar` in terms of pointed quadrangulations.
- The limit forgets the root and the distinguished point.
- The statements on the geometry are about every law $L$ with `IsLabelledExcursionLaw L`; by
  `existsUnique_isLabelledExcursionLaw` there is exactly one.
- The sign `true` in `exists_codingEquiv` orients the root edge away from the root of the tree,
  which is $\epsilon=-1$ in LGM. This does not matter for a fair sign.

## Where the proof departs from the sources

The strategy is that of LG13: take a subsequential limit $D$, note that $D\le D^\ast$, and show that
$D$ and $D^\ast$ agree along geodesics between typical points except on few short steps. The main
differences are the following.

| Source | Here | Modules |
| --- | --- | --- |
| LG13, Sections 3.3 and 4: maps with geodesic boundaries, winding argument | parts of finite trees ("slices") whose traversal cannot be shortened, obtained by grafting subtrees; no winding argument | `Geodesics.GoodBlocks`, `Geodesics.TraversalWeight` |
| LG13, Lemma 5.2: many good scales | a statement on the ancestral line of a first hit in a finite tree, with the spinal decomposition of Mou25, Proposition 3.1 | `Quadrangulations.SpineChain`, `Quadrangulations.GoodScales`, `Quadrangulations.GoodScalesUniform` |
| LG13, Lemmas 5.3 and 7.1: points where the distance decreases at full speed | barriers on both sides of a geodesic in finite trees; only an inequality between distances passes to the limit | `Quadrangulations.TwoBarriers`, `Quadrangulations.SlowTrees`, `Geodesics.SlowCount` |
| LG10, Sections 5 and 6: a typical minimal geodesic avoids the skeleton, by an estimate on trees with positive labels | comparison of a uniform tree with the tree without a grafted part; the deterministic part of LG10 is kept | `Limits.RemovalLaw`, `Geodesics.NoJump`, `Geodesics.RadialUnique` |
| LG07, Theorem 3.4: points at distance $0$ | separation of walks by two corners of a finite tree | `Limits.Separation`, `Identification.ZeroSet` |
| LG13, Theorem 7.2: end of the proof | $D$ is the largest pseudodistance with the upper bounds satisfied by $D^\ast$ | `Identification.MaximalDistance`, `Limits.LargestDistance` |
| LG10, Corollary 6.2: volume of balls | moment bounds on finite trees | `Quadrangulations.FreeTreeEstimates`, `Limits.VolumeBall` |
| LGM, Theorem 4.3 and Section 4.2: tightness, existence of the labelled excursion | moment bounds by counting paths; the excursion is obtained as a limit of uniform trees | `Snake.LabelConvergence`, `Snake.LabelledExcursion` |

The convergence of the rescaled contour of uniform plane trees to the Brownian excursion, the
Bouttier–Di Francesco–Guitter coding of maps by mobiles, and the Gromov–Hausdorff–Prokhorov space
come from [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean), pinned at
`v1.1.3`. Brownian motion comes from the Brownian motion and Kolmogorov extension projects, whose
sources that library includes.

Some modules prove results that the theorems above do not use: `Geometry.ApproximateGeodesic`,
`Geometry.NonCrossingWalks`, `Probability.ClosedSetSelection`, `Probability.LimitComparison`,
`Quadrangulations.{CutGraphCrossing, CutGraphSeparation, FirstVisitClock, LeastCorners, SizeAverage, Winding.FaceSum}`,
`Snake.{MinimumLaw, MinimumTail, PositiveCodeLaw, PositiveTreeComparison, RiseBetweenHits}`. They are
kept for reuse. The [module map](docs/MODULES.md) lists every module.

## What is checked, and how

- `scripts/check.py`, run by CI: every module builds with warnings as errors, the examples compile,
  every constant of the library, private ones included, depends only on `propext`,
  `Classical.choice` and `Quot.sound`, and every definition has a docstring.
- `scripts/local_compare.py`: `BrownianMapChallenge.lean` restates
  `uniformQuadrangulation_tendsto_ghp`, `tendsto_codingTripleLaw`, `exists_tendsto_codingTripleLaw`,
  `quadrangulation_limit_eq_dStar`, `dStar_twoPoint_law` and `existsUnique_isLabelledExcursionLaw`,
  with every definition that they reach, importing only Mathlib. The script checks that these
  statements and definitions are those of the library, and replays the exported proofs in
  `leanchecker` and NanoDa.
- The same script, with `--config comparator-geometry.json`: `BrownianMapGeometryChallenge.lean`
  restates in the same way the five theorems on the geometry and `ae_forall_eq_dStar_of_map_eq`.
- The other results, `exists_codingEquiv` among them, are checked by the build and the axiom audit,
  not by these comparisons.

The release notes state which checks were completed on each released commit.

## How the formalization was produced

The code and documentation were produced in December 2026 with AI assistance, under the direction of
Igor Kortchemski. Claude Code (Claude models) coordinated the work, wrote the plan, the statements
and some proofs. Most proofs were written by DeepSeek models, others by Kimi models.

- **Statements.** The 17 main statements of version 0.1.0 were audited against the sources by agents that had not
  written them, and restated in words by agents that saw only the Lean text (the convergence theorem
  in an earlier form). Agents enumerated small cases to test the finite statements. The maintainer
  approved the statements, which were then fixed; the proofs were checked against the fixed text. The
  convergence theorem was fixed on the approval of two independent agent reviewers, from two model
  families; the maintainer approved it after its proof. The six statements added in version 0.2.0 went
  through the same steps, audited by agents of two model families and approved by the maintainer before
  their proofs, which Claude models wrote.
- **Arguments.** The arguments that replace steps of the sources were first written on paper with
  Claude, GPT and Gemini models, read by a model other than the author's, and corrected where
  a reader found an error. The formal proof does not rest on these texts.
- **Proofs.** The Lean kernel checks the proofs. Agents audited the lemmas for vacuous or misstated
  results. No human line-by-line review of the proofs is claimed.
