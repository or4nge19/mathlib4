/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Multilinear maps on finite-dimensional spaces are continuous

Let `𝕜` be a complete nontrivially normed field. A linear map on a finite-dimensional Hausdorff
topological vector space over `𝕜` is continuous (`LinearMap.continuous_of_finiteDimensional`).
This file proves the multilinear analogue: a multilinear map on finitely many finite-dimensional
Hausdorff topological vector spaces is jointly continuous, whatever the topological vector space
in which it takes values.

## Main results

* `MultilinearMap.continuous_of_finiteDimensional`: a multilinear map on a finite family of
  finite-dimensional Hausdorff spaces over a complete field is continuous.
* `MultilinearMap.toContinuousMultilinearMap`: the linear equivalence between multilinear maps
  and continuous multilinear maps in this setting.
* `AlternatingMap.continuous_of_finiteDimensional` and
  `AlternatingMap.toContinuousAlternatingMap`: the same results for alternating maps.

## Implementation notes

Expanding each argument in a basis writes the map as a finite sum of products of coordinate
functions times fixed vectors. Each coordinate function is continuous, being a linear map on a
finite-dimensional space, so only continuity of addition and of scalar multiplication is needed
in the target.
-/

@[expose] public section

open Module

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Finite ι]
  {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul 𝕜 (E i)] [∀ i, T2Space (E i)]
  [∀ i, FiniteDimensional 𝕜 (E i)]
  {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul 𝕜 G] [T2Space G] [FiniteDimensional 𝕜 G]
  {F : Type*} [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
  [ContinuousSMul 𝕜 F]

namespace MultilinearMap

/-- A multilinear map on finitely many finite-dimensional Hausdorff topological vector spaces
over a complete field is continuous. -/
theorem continuous_of_finiteDimensional (f : ((i : ι) → E i) →ₘₗ[𝕜] F) : Continuous f := by
  classical
  cases nonempty_fintype ι
  let b (i : ι) := Module.finBasis 𝕜 (E i)
  have hf : ⇑f = fun v ↦ ∑ k : (i : ι) → Fin (finrank 𝕜 (E i)),
      (∏ i, (b i).coord (k i) (v i)) • f fun i ↦ b i (k i) := by
    ext v
    calc f v = f fun i ↦ ∑ k, (b i).coord k (v i) • b i k := by
          simp only [Basis.coord_apply, Basis.sum_repr]
      _ = _ := by simp only [f.map_sum, f.map_smul_univ, RingHom.id_apply]
  have hc (i : ι) (k : Fin (finrank 𝕜 (E i))) :
      Continuous fun v : (i : ι) → E i ↦ (b i).coord k (v i) :=
    ((b i).coord k).continuous_of_finiteDimensional.comp (continuous_apply i)
  rw [hf]
  fun_prop

/-- In finite dimension, multilinear maps are the same as continuous multilinear maps. -/
noncomputable def toContinuousMultilinearMap :
    (((i : ι) → E i) →ₘₗ[𝕜] F) ≃ₗ[𝕜] ContinuousMultilinearMap 𝕜 E F where
  toFun f := ⟨f, f.continuous_of_finiteDimensional⟩
  invFun f := f.toMultilinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_toContinuousMultilinearMap (f : ((i : ι) → E i) →ₘₗ[𝕜] F) :
    ⇑(toContinuousMultilinearMap f) = f :=
  rfl

@[simp]
theorem toContinuousMultilinearMap_symm_apply (f : ContinuousMultilinearMap 𝕜 E F) :
    toContinuousMultilinearMap.symm f = f.toMultilinearMap :=
  rfl

end MultilinearMap

namespace AlternatingMap

/-- An alternating map on a finite-dimensional Hausdorff topological vector space over a complete
field, with finitely many arguments, is continuous. -/
theorem continuous_of_finiteDimensional (f : G [⋀^ι]→ₗ[𝕜] F) : Continuous f :=
  f.toMultilinearMap.continuous_of_finiteDimensional

/-- In finite dimension, alternating maps are the same as continuous alternating maps. -/
noncomputable def toContinuousAlternatingMap :
    (G [⋀^ι]→ₗ[𝕜] F) ≃ₗ[𝕜] (G [⋀^ι]→L[𝕜] F) where
  toFun f := { f with cont := f.continuous_of_finiteDimensional }
  invFun f := f.toAlternatingMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_toContinuousAlternatingMap (f : G [⋀^ι]→ₗ[𝕜] F) :
    ⇑(toContinuousAlternatingMap f) = f :=
  rfl

@[simp]
theorem toContinuousAlternatingMap_symm_apply (f : G [⋀^ι]→L[𝕜] F) :
    toContinuousAlternatingMap.symm f = f.toAlternatingMap :=
  rfl

end AlternatingMap
