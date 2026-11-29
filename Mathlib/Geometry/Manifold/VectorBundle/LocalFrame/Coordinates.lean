/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

import Mathlib.Geometry.Manifold.ContMDiff.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Coefficients of sections in a local frame

Let `V → M` be a vector bundle with finite-dimensional fibres, over a complete field, and let
`S` be a `C^n` local frame of `V` on a set `u` (`hS : IsLocalFrameOn I F n S u`). The frame `S` is
an arbitrary family of sections, not necessarily induced by a trivialization.

We prove that a section `σ` is `C^k` (for `k ≤ n`) or differentiable, within `u` at a point of
`u`, if and only if all its coefficients `LinearMap.piApply (hS.coeff i) σ` in the frame are.
The implication from the coefficients to the section is in
`Mathlib/Geometry/Manifold/VectorBundle/LocalFrame.lean`; this file proves the converse.

## Main definitions

* `IsLocalFrameOn.coeffL`: the `i`-th coefficient in a local frame, as a continuous linear form
  on each fibre.

## Main results

* `IsLocalFrameOn.contMDiffWithinAt_iff_coeff`, `IsLocalFrameOn.contMDiffOn_iff_coeff`: a section
  is `C^k` within `u` (at a point, resp. on `u`) iff all its coefficients in a `C^n` local frame
  are, for `k ≤ n`. The point may lie on the boundary of `u`.
* `IsLocalFrameOn.contMDiffAt_coeff`: the coefficients of a section `C^k` at `x` are `C^k` at `x`,
  if the frame is defined on a neighbourhood of `x`.
* `IsLocalFrameOn.mdifferentiableWithinAt_iff_coeff`, `IsLocalFrameOn.mdifferentiableOn_iff_coeff`,
  `IsLocalFrameOn.mdifferentiableAt_coeff`: the same for differentiability.
* `VectorBundle.eventually_linearIndependent`: finitely many continuous sections which are linearly
  independent at `x` remain so near `x`.

## Implementation notes

Read in the preferred trivialization at `x`, the frame vectors are the columns of a family `A y`
of linear maps `(ι → 𝕜) →L[𝕜] F`, which is `C^n` within `u` at `x` and invertible on `u`. The
coefficients of `σ y` are obtained by applying `(A y).inverse` to the trivialization of `σ y`, and
`ContinuousLinearMap.inverse` is `C^n` near an invertible map.
-/

public noncomputable section

open Bundle FiberBundle Set Filter Module
open scoped Manifold ContDiff Topology

namespace IsLocalFrameOn

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module 𝕜 (V y)] [∀ y, TopologicalSpace (V y)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {ι : Type*} {S : ι → Π y, V y} {u : Set M} {n k : ℕ∞ω} {x : M}
  (hS : IsLocalFrameOn I F n S u) {σ : Π y, V y}

private theorem exists_leftInverse_in_chart [Fintype ι] (hx : x ∈ u) :
    ∃ L : M → F →L[𝕜] (ι → 𝕜), CMDiffAt[u] n L x ∧
      ∀ᶠ y in 𝓝[u] x, ∀ v : V y, ∀ i,
        L y ((trivializationAt F V x) ⟨y, v⟩).2 i = hS.coeff i y v := by
  classical
  let e := trivializationAt F V x
  let c y i := (e ⟨y, S i y⟩).2
  let A (y : M) : (ι → 𝕜) →L[𝕜] F := ∑ i, (ContinuousLinearMap.proj i).smulRight (c y i)
  have hA : CMDiffAt[u] n A x := by
    apply contMDiffWithinAt_clm_apply_iff.mpr
    intro z
    simp only [A, sum_apply, ContinuousLinearMap.smulRight_apply]
    exact contMDiffWithinAt_finsetSum fun i _ ↦
      (contMDiffWithinAt_const (I := I) (I' := 𝓘(𝕜)) (c := z i)).smul
        ((contMDiffWithinAt_section_iff (x₀ := x)).mp (hS.contMDiffOn i x hx))
  let b (y : M) (hy : y ∈ u) (he : y ∈ e.baseSet) :=
    (hS.toBasisAt hy).map (e.linearEquivAt 𝕜 y he)
  have eqA (y : M) (hy : y ∈ u) (he : y ∈ e.baseSet) :
      A y = (b y hy he).equivFunL.symm.toContinuousLinearMap := by
    ext z
    change (∑ i, (ContinuousLinearMap.proj i).smulRight (c y i)) z = (b y hy he).equivFun.symm z
    rw [Basis.equivFun_symm_apply, sum_apply]
    simp [b, c]
  have he := mem_baseSet_trivializationAt F V x
  refine ⟨fun y ↦ (A y).inverse, ?_, ?_⟩
  · have hinv : ContDiffAt 𝕜 n ContinuousLinearMap.inverse (A x) := by
      rw [eqA x hx he]
      exact contDiffAt_map_inverse _
    exact hinv.contMDiffAt.comp_contMDiffWithinAt x hA
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_baseSet.mem_nhds he)]
      with y hy hey
    intro v i
    rw [eqA y hy hey, ContinuousLinearMap.inverse_equiv]
    change (b y hy hey).equivFun (e.linearEquivAt 𝕜 y hey v) i = _
    simp [b, Basis.equivFun_apply, coeff, hy, e.symm_apply_apply_mk hey]

variable [FiniteDimensional 𝕜 F]

/-- The continuous coordinate covector dual to a local frame vector. -/
@[expose] def coeffL (i : ι) (y : M) : V y →L[𝕜] 𝕜 where
  toLinearMap := hS.coeff i y
  cont := by
    let e := VectorBundle.continuousLinearEquivAt 𝕜 F V y
    have h := ((hS.coeff i y).comp e.symm.toLinearMap).continuous_of_finiteDimensional.comp
      e.continuous
    simpa [Function.comp_def] using h

@[simp] theorem coeffL_apply (i : ι) (y : M) (v : V y) :
    hS.coeffL i y v = hS.coeff i y v := rfl

/-- Reading a section in a moving frame preserves its regularity within the frame domain. -/
theorem contMDiffWithinAt_coeff (hx : x ∈ u) (hk : k ≤ n)
    (hσ : CMDiffAt[u] k (T% σ) x) (i : ι) :
    CMDiffAt[u] k (LinearMap.piApply (hS.coeff i) σ) x := by
  let _ := hS.fintypeOfFiniteDimensional hx
  obtain ⟨L, hL, h⟩ := hS.exists_leftInverse_in_chart hx
  have hc := ((hL.of_le hk).clm_apply (contMDiffWithinAt_section_iff.mp hσ))
  exact (contMDiffWithinAt_pi_module_iff.mp hc i).congr_of_eventuallyEq_of_mem
      (h.mono fun y hy ↦ (hy (σ y) i).symm) hx

/-- Reading a differentiable section in a differentiable frame preserves differentiability
within the frame domain. -/
theorem mdifferentiableWithinAt_coeff (hx : x ∈ u) (hn : n ≠ 0)
    (hσ : MDiffAt[u] (T% σ) x) (i : ι) : MDiffAt[u] (LinearMap.piApply (hS.coeff i) σ) x := by
  let _ := hS.fintypeOfFiniteDimensional hx
  obtain ⟨L, hL, h⟩ := hS.exists_leftInverse_in_chart hx
  have hc := (hL.mdifferentiableWithinAt hn).clm_apply
    ((mdifferentiableWithinAt_section I σ).mp hσ)
  exact (mdifferentiableWithinAt_pi_space.mp hc i)
    |>.congr_of_eventuallyEq_of_mem (h.mono fun y hy ↦ (hy (σ y) i).symm) hx

/-- Read a section germ in a frame defined on a neighborhood of the point. -/
theorem contMDiffAt_coeff (hu : u ∈ 𝓝 x) (hk : k ≤ n) (hσ : CMDiffAt k (T% σ) x) (i : ι) :
    CMDiffAt k (LinearMap.piApply (hS.coeff i) σ) x :=
  (hS.contMDiffWithinAt_coeff (mem_of_mem_nhds hu) hk hσ.contMDiffWithinAt i).contMDiffAt hu

/-- Read a differentiable section germ in a frame defined on a neighborhood of the point. -/
theorem mdifferentiableAt_coeff (hu : u ∈ 𝓝 x) (hn : n ≠ 0) (hσ : MDiffAt (T% σ) x) (i : ι) :
    MDiffAt (LinearMap.piApply (hS.coeff i) σ) x :=
  (hS.mdifferentiableWithinAt_coeff (mem_of_mem_nhds hu) hn hσ.mdifferentiableWithinAt i)
    |>.mdifferentiableAt hu

/-- Relative regularity is equivalent to regularity of all the coordinates in a frame of
at least the same order. The point may lie on the boundary of the frame domain. -/
theorem contMDiffWithinAt_iff_coeff (hx : x ∈ u) (hk : k ≤ n) :
    CMDiffAt[u] k (T% σ) x ↔ ∀ i, CMDiffAt[u] k (LinearMap.piApply (hS.coeff i) σ) x := by
  refine ⟨hS.contMDiffWithinAt_coeff hx hk, fun hc ↦ ?_⟩
  let _ := hS.fintypeOfFiniteDimensional hx
  have hsum := ContMDiffWithinAt.sum_section (s := Finset.univ) fun i _ ↦
    (hc i).smul_section ((hS.contMDiffOn i x hx).of_le hk)
  exact hsum.congr_of_mem (fun y hy ↦ congrArg (TotalSpace.mk' F y) (hS.coeff_sum_eq σ hy)) hx

/-- Relative differentiability is detected by the scalar coordinates in any differentiable
finite frame. -/
theorem mdifferentiableWithinAt_iff_coeff (hx : x ∈ u) (hn : n ≠ 0) :
    MDiffAt[u] (T% σ) x ↔ ∀ i, MDiffAt[u] (LinearMap.piApply (hS.coeff i) σ) x := by
  refine ⟨hS.mdifferentiableWithinAt_coeff hx hn, fun hc ↦ ?_⟩
  let _ := hS.fintypeOfFiniteDimensional hx
  have hsum := MDifferentiableWithinAt.sum_section (s := Finset.univ) fun i _ ↦
    (hc i).smul_section ((hS.contMDiffOn i x hx).mdifferentiableWithinAt hn)
  exact hsum.congr_of_mem (fun y hy ↦ congrArg (TotalSpace.mk' F y) (hS.coeff_sum_eq σ hy)) hx

/-- Regularity in any finite local frame, on its domain. -/
theorem contMDiffOn_iff_coeff (hk : k ≤ n) : CMDiff[u] k (T% σ) ↔
    ∀ i, CMDiff[u] k (LinearMap.piApply (hS.coeff i) σ) :=
  ⟨fun h i y hy ↦ hS.contMDiffWithinAt_coeff hy hk (h y hy) i,
    fun h y hy ↦ (hS.contMDiffWithinAt_iff_coeff hy hk).mpr fun i ↦ h i y hy⟩

/-- Differentiability in any differentiable finite frame, on its domain. -/
theorem mdifferentiableOn_iff_coeff (hn : n ≠ 0) :
    MDiff[u] (T% σ) ↔ ∀ i, MDiff[u] (LinearMap.piApply (hS.coeff i) σ) :=
  ⟨fun h i y hy ↦ hS.mdifferentiableWithinAt_coeff hy hn (h y hy) i,
    fun h y hy ↦ (hS.mdifferentiableWithinAt_iff_coeff hy hn).mpr fun i ↦ h i y hy⟩

end IsLocalFrameOn

namespace VectorBundle

variable {𝕜 F M : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace M] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)] [∀ y, Module 𝕜 (V y)]
  [∀ y, TopologicalSpace (V y)] [FiberBundle F V] [VectorBundle 𝕜 F V] {ι : Type*} [Finite ι]

/-- Finitely many sections of a vector bundle which are continuous at `x` and linearly
independent at `x` remain linearly independent near `x`. The fibres need not be
finite-dimensional. -/
theorem eventually_linearIndependent {X : ι → Π y, V y} {x : M}
    (hX : ∀ i, ContinuousAt (fun y ↦ TotalSpace.mk' F y (X i y)) x)
    (h : LinearIndependent 𝕜 (X · x)) : ∀ᶠ y in 𝓝 x, LinearIndependent 𝕜 (X · y) := by
  let e := trivializationAt F V x
  let c y (i : ι) := (e ⟨y, X i y⟩).2
  have equiv {y : M} (hy : y ∈ e.baseSet) :
      LinearIndependent 𝕜 (c y) ↔ LinearIndependent 𝕜 (X · y) :=
    (e.linearEquivAt 𝕜 y hy).toLinearMap.linearIndependent_iff (LinearEquiv.ker _)
  have hx := mem_baseSet_trivializationAt F V x
  have hc : ContinuousAt c x := continuousAt_pi.mpr fun i ↦ (continuousAt_section F x).mp (hX i)
  filter_upwards [hc ((equiv hx).mpr h).eventually, e.open_baseSet.mem_nhds hx] with y hy he
  exact (equiv he).mp hy

end VectorBundle
