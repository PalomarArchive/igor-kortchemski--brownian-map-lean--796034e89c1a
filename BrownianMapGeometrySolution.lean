/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Identification.Criterion
public import BrownianMap.Sphere.Dimension
public import BrownianMap.Sphere.Geodesics
public import BrownianMap.Sphere.Volume

/-!
# Solution for the Challenge on the geometry of the Brownian sphere

This module exports the library's proofs of the six theorems of `BrownianMapGeometryChallenge`,
without importing the Challenge:

* `BrownianMap.ae_dimH_eq_four`,
* `BrownianMap.ae_forall_exists_mass_closedBall_le`,
* `BrownianMap.ae_hasGeodesics`,
* `BrownianMap.ae_ae_exists_unique_geodesic`,
* `BrownianMap.ae_isGeodesicBetween_iff_simpleTime`,
* `BrownianMap.ae_forall_eq_dStar_of_map_eq`.
-/
