/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame.Coordinates

/-!
# Covariant derivatives in a local frame

Let `V → M` be a vector bundle with finite-dimensional fibres over a complete field, `D` a
covariant derivative on a set `s ∋ x`, and `S` a differentiable local frame of `V` on a
neighbourhood of `x`. Writing a section as `σ = ∑ i, cᵢ • Sᵢ`, the Leibniz rule gives
`D σ x = ∑ i, (cᵢ x • D Sᵢ x + dcᵢ x ⊗ Sᵢ x)`, so `D` at `x` is determined by its values on the
frame. In coordinates, `D` is described by its **connection one-forms** `ω i j`, the `i`-th
coefficient of the derivative of the `j`-th frame vector.

## Main definitions

* `IsLocalFrameOn.connectionForm`: the connection one-form `ω i j` of `D` in the frame `S`, i.e.
  `ω i j y v` is the `i`-th coefficient of `D (S j) y v`.

## Main results

* `IsCovariantDerivativeOn.apply_eq_sum_frame`: the Leibniz formula in a local frame.
* `IsCovariantDerivativeOn.eq_iff_frame`: two covariant derivatives agree at `x` on all sections
  differentiable at `x` if and only if they agree at `x` on the vectors of one local frame.
* `IsLocalFrameOn.coeff_apply`: in coordinates, `D` acts by `dc + ω c`.
* `IsLocalFrameOn.connectionForm_eq_of_frame`: the transformation of the connection one-forms
  under a change of frame.

## Implementation notes

The covariant derivative axioms are only used at the point `x`: `s` need not be a neighbourhood
of `x`, while the frame must be defined on a neighbourhood of `x`. The frame is arbitrary (for
instance, it need not come from a trivialization) and only differentiability of its vectors is
used. For the tangent bundle and `ℝ`, the connection one-forms evaluated on the frame vectors are
the Christoffel symbols.
-/

public noncomputable section

open Bundle Filter Set
open scoped Manifold Topology

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module 𝕜 (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul 𝕜 (V y)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {D D' : (Π y, V y) → (Π y, TangentSpace I y →L[𝕜] V y)} {s t u : Set M} {x : M}
  {ι : Type*} {S : ι → Π y, V y} {n : ℕ∞ω}

namespace IsCovariantDerivativeOn

/-- **The Leibniz formula in a local frame**: if `S` is a differentiable local frame on a
neighbourhood of `x`, then `D σ x = ∑ i, (cᵢ x • D Sᵢ x + dcᵢ x ⊗ Sᵢ x)`, where `cᵢ` are the
coefficients of `σ` in the frame. -/
theorem apply_eq_sum_frame [Fintype ι] (hD : IsCovariantDerivativeOn F D s)
    (hS : IsLocalFrameOn I F n S u) (hn : n ≠ 0) (hs : x ∈ s) (hu : u ∈ 𝓝 x)
    {σ : Π y, V y} (hσ : MDiffAt (T% σ) x) :
    D σ x = ∑ i, (LinearMap.piApply (hS.coeff i) σ x • D (S i) x +
      (mvfderiv I (LinearMap.piApply (hS.coeff i) σ) x).smulRight (S i x)) := by
  have : FiniteDimensional 𝕜 F := ((hS.toBasisAt (mem_of_mem_nhds hu)).map
    (VectorBundle.continuousLinearEquivAt 𝕜 F V x).toLinearEquiv).finiteDimensional_of_finite
  have hc i := hS.mdifferentiableAt_coeff hu hn hσ i
  have hS' i := ((hS.contMDiffOn i).contMDiffAt hu).mdifferentiableAt hn
  have ht i := (hc i).smul_section (hS' i)
  calc
    D σ x = D (fun z ↦ ∑ i, LinearMap.piApply (hS.coeff i) σ z • S i z) x :=
      hD.congr_of_eventuallyEq_of_mem hσ (MDifferentiableAt.sum_section (fun i _ ↦ ht i)) hs
        (hS.eventually_eq_sum_coeff_smul σ hu)
    _ = _ :=
      (hD.sum Finset.univ hs (fun i _ ↦ ht i)).trans
        (Finset.sum_congr rfl fun i _ ↦ hD.leibniz (hS' i) (hc i) hs)

/-- Two covariant derivatives agree at `x` on all sections differentiable at `x` if and only if
they agree at `x` on the vectors of a differentiable local frame defined near `x`. The two
covariant derivatives may be defined on different sets. -/
theorem eq_iff_frame [FiniteDimensional 𝕜 F] (hD : IsCovariantDerivativeOn F D s)
    (hD' : IsCovariantDerivativeOn F D' t) (hS : IsLocalFrameOn I F n S u) (hn : n ≠ 0)
    (hs : x ∈ s) (ht : x ∈ t) (hu : u ∈ 𝓝 x) :
    (∀ σ : Π y, V y, MDiffAt (T% σ) x → D σ x = D' σ x) ↔ ∀ i, D (S i) x = D' (S i) x := by
  let _ := hS.fintypeOfFiniteDimensional (mem_of_mem_nhds hu)
  refine ⟨fun h i ↦ h _ (((hS.contMDiffOn i).contMDiffAt hu).mdifferentiableAt hn), ?_⟩
  intro h σ hσ
  rw [hD.apply_eq_sum_frame hS hn hs hu hσ, hD'.apply_eq_sum_frame hS hn ht hu hσ]
  simp only [h]

end IsCovariantDerivativeOn

namespace IsLocalFrameOn

variable [FiniteDimensional 𝕜 F] (hS : IsLocalFrameOn I F n S u)

variable (D) in
/-- The connection one-form of `D` in the local frame `S`, in row `i` and column `j`: `ω i j y v`
is the `i`-th coefficient of `D (S j) y v`. Its values are meaningful only for `y ∈ u`. -/
@[expose] def connectionForm (i j : ι) (y : M) : TangentSpace I y →L[𝕜] 𝕜 :=
  hS.coeffL i y ∘L D (S j) y

@[simp] theorem connectionForm_apply (i j : ι) (y : M) (v : TangentSpace I y) :
    hS.connectionForm D i j y v = hS.coeff i y (D (S j) y v) :=
  rfl

/-- In coordinates, a covariant derivative acts by `dc + ω c`: the `i`-th coefficient of
`D σ x v` is `d cᵢ x v + ∑ j, ω i j x v * cⱼ x`, where `c` are the coefficients of `σ`. -/
theorem coeff_apply [Fintype ι] (hD : IsCovariantDerivativeOn F D s) (hn : n ≠ 0) (hs : x ∈ s)
    (hu : u ∈ 𝓝 x) {σ : Π y, V y} (hσ : MDiffAt (T% σ) x) (i : ι) (v : TangentSpace I x) :
    hS.coeff i x (D σ x v) = mvfderiv I (LinearMap.piApply (hS.coeff i) σ) x v +
      ∑ j, hS.connectionForm D i j x v * hS.coeff j x (σ x) := by
  classical
  rw [hD.apply_eq_sum_frame hS hn hs hu hσ]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_add,
    map_smul, hS.coeff_apply_frame (mem_of_mem_nhds hu), smul_eq_mul, Finset.sum_add_distrib]
  simp [connectionForm_apply, mul_comm, add_comm]

/-- **Change of frame for the connection one-forms.** If `T` is a second differentiable local
frame near `x`, the connection one-forms of `D` in `T` are obtained from those in `S` by expressing
the derivatives of the vectors of `T` in the frame `S` and then in the frame `T`. -/
theorem connectionForm_eq_of_frame [Fintype ι] {κ : Type*} {T : κ → Π y, V y} {t : Set M}
    {m : ℕ∞ω} (hT : IsLocalFrameOn I F m T t) (hD : IsCovariantDerivativeOn F D s)
    (hn : n ≠ 0) (hm : m ≠ 0) (hs : x ∈ s) (hu : u ∈ 𝓝 x) (ht : t ∈ 𝓝 x)
    (i j : κ) (v : TangentSpace I x) :
    hT.connectionForm D i j x v = ∑ k, hT.coeff i x (S k x) *
      (mvfderiv I (LinearMap.piApply (hS.coeff k) (T j)) x v +
        ∑ l, hS.connectionForm D k l x v * hS.coeff l x (T j x)) := by
  have hTj := ((hT.contMDiffOn j).contMDiffAt ht).mdifferentiableAt hm
  rw [connectionForm_apply, ← hS.sum_coeff_smul (mem_of_mem_nhds hu) (D (T j) x v)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hS.coeff_apply hD hn hs hu hTj, mul_comm]

end IsLocalFrameOn
