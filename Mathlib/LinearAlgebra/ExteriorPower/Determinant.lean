/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# The determinant on exterior powers

An endomorphism `L` of a finite free module `M` of rank at most `n` induces on `⋀[R]^n M` the
homothety of ratio `LinearMap.det L` (`exteriorPower.map_eq_det_smul`). In rank `n` this is
Bourbaki's definition of the determinant. Above the rank, `⋀[R]^n M` is zero
(`exteriorPower.subsingleton_of_span_eq_top_of_card_lt`).

## References

* {cite "bourbaki1989"}[N. Bourbaki, _Algebra I_, Chapter III, §8.1 Definition 1]
-/

public section

open Module

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- On a finite free module of rank at most `n`, the map induced by an endomorphism `L` on the
`n`th exterior power is the homothety of ratio `LinearMap.det L`. -/
theorem map_eq_det_smul [Module.Free R M] [Module.Finite R M] {n : ℕ} (h : finrank R M ≤ n)
    (L : M →ₗ[R] M) : map n L = LinearMap.det L • LinearMap.id := by
  ext : 1
  rw [map_comp_ιMulti, AlternatingMap.compLinearMap_eq_det_smul (by simpa using h),
    LinearMap.smul_compAlternatingMap, LinearMap.id_compAlternatingMap]

end exteriorPower
