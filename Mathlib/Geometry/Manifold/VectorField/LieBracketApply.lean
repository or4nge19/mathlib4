/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.Notation

/-!
# The Lie bracket of vector fields as a commutator of derivations

Let `X` and `Y` be vector fields on a manifold `M`, differentiable at `x`, and let `f : M → F` be a
function to a normed space which is `C^n` at `x`, for `minSmoothness 𝕜 2 ≤ n`. We show that
differentiating `f` along the Lie bracket `[X, Y]` is the commutator of differentiating along `X`
and along `Y`:
`df_x [X, Y] = d(df(Y))_x (X x) - d(df(X))_x (Y x)`.
This is the manifold version of `VectorField.fderiv_apply_lieBracket`.

## Main results

* `VectorField.mvfderiv_apply_mlieBracket`: the differentiation operator along `[X, Y]` is the
  commutator of the differentiation operators along `X` and `Y`.
* `MDifferentiableAt.differentiableWithinAt_mpullbackWithin_vectorField`: the pullback of a vector
  field differentiable at `x` through the inverse of the extended chart at `x` is differentiable at
  the chart point. Unlike its version within a set,
  `MDifferentiableWithinAt.differentiableWithinAt_mpullbackWithin_vectorField`, this only uses
  that the manifold is `C^1`, and no completeness of the model space.
* `VectorField.fderivWithin_comp_extChartAt_symm_apply_mpullbackWithin`: in the extended chart at
  `x`, differentiating `f` along the pullback of a vector field is the pullback of differentiating
  `f` along the vector field.

## Implementation notes

Everything is computed in the extended chart at `x`, where the result is
`VectorField.fderivWithin_apply_lieBracket`, applied to `f ∘ (extChartAt I x).symm` on `range I`.
The two pullbacks of vector fields are read through the preferred trivialization of the tangent
bundle at `x`, whose inverse is the derivative of the inverse chart; this is why only `C^1`
regularity of the manifold is needed.
-/

public section

open Set Function Filter Bundle
open scoped Topology Manifold ContDiff

namespace VectorField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : M → F} {X Y : Π x : M, TangentSpace I x} {x : M} {z : E} {n : ℕ∞ω}

/-- On the target of the extended chart at `x`, the pullback of a vector field through the inverse
chart is its principal part in the preferred trivialization of the tangent bundle at `x`. -/
theorem mpullbackWithin_extChartAt_symm_eq_trivializationAt
    (X : Π x : M, TangentSpace I x) (hz : z ∈ (extChartAt I x).target) :
    mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm X (range I) z =
      (trivializationAt E (TangentSpace I) x
        ⟨(extChartAt I x).symm z, X ((extChartAt I x).symm z)⟩).2 := by
  have hy : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    have := (extChartAt I x).map_target hz
    rwa [extChartAt_source] at this
  have hb : (extChartAt I x).symm z ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [mpullbackWithin_apply, ContinuousLinearMap.inverse_eq
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz)
      (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz),
    ← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem 𝕜 hb _

/-- The pullback through the inverse of the extended chart at `x` of a vector field which is
differentiable at `x` is differentiable within `range I` at the chart point. -/
theorem _root_.MDifferentiableAt.differentiableWithinAt_mpullbackWithin_vectorField
    (hX : MDiffAt (T% X) x) :
    DifferentiableWithinAt 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm X (range I))
      (range I) (extChartAt I x x) := by
  have hread : MDiffAt (fun y ↦ (trivializationAt E (TangentSpace I) x ⟨y, X y⟩).2)
      ((extChartAt I x).symm (extChartAt I x x)) := by
    rw [extChartAt_to_inv]
    exact (mdifferentiableAt_section I X).1 hX
  have hcomp := hread.comp_mdifferentiableWithinAt _
    (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target x))
  refine (mdifferentiableWithinAt_iff_differentiableWithinAt.1 hcomp).congr_of_eventuallyEq
    ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    exact mpullbackWithin_extChartAt_symm_eq_trivializationAt X hz
  · exact mpullbackWithin_extChartAt_symm_eq_trivializationAt X (mem_extChartAt_target x)

/-- In the extended chart at `x`, differentiating `f` along the pullback of a vector field `X`
is the same as differentiating `f` along `X`, at any point where `f` is differentiable. -/
theorem fderivWithin_comp_extChartAt_symm_apply_mpullbackWithin
    (hz : z ∈ (extChartAt I x).target) (hf : MDiffAt f ((extChartAt I x).symm z)) :
    fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (range I) z
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm X (range I) z) =
      mvfderiv I f ((extChartAt I x).symm z) (X ((extChartAt I x).symm z)) := by
  have hzr : z ∈ range I := extChartAt_target_subset_range x hz
  let L : E →L[𝕜] F :=
    (mfderiv% f ((extChartAt I x).symm z)).comp (mfderiv[range I] (extChartAt I x).symm z)
  have hd : HasFDerivWithinAt (f ∘ (extChartAt I x).symm) L (range I) z :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hf.hasMFDerivAt.comp_hasMFDerivWithinAt z
      (mdifferentiableWithinAt_extChartAt_symm (I := I) hz).hasMFDerivWithinAt)
  rw [hd.fderivWithin (I.uniqueDiffOn z hzr)]
  exact congrArg (mfderiv% f ((extChartAt I x).symm z))
    ((isInvertible_mfderivWithin_extChartAt_symm hz).self_apply_inverse _)

/-- A function on the model space which is differentiable within `range I` at the chart point
of `x` gives, after composition with the extended chart at `x`, a function on `M` whose derivative
at `x` is the derivative within `range I` of the original function. -/
theorem _root_.DifferentiableWithinAt.hasMFDerivAt_comp_extChartAt {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {k : E → F'}
    (hk : DifferentiableWithinAt 𝕜 k (range I) (extChartAt I x x)) :
    HasMFDerivAt I 𝓘(𝕜, F') (k ∘ extChartAt I x) x
      (fderivWithin 𝕜 k (range I) (extChartAt I x x)) := by
  have := (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hk.hasFDerivWithinAt).comp x
    ((mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x)).hasMFDerivAt
      |>.hasMFDerivWithinAt (s := univ)) (fun y _ ↦ mem_range_self _)
  rw [hasMFDerivWithinAt_univ] at this
  refine this.congr_mfderiv ?_
  ext v
  exact congrArg (fderivWithin 𝕜 k (range I) (extChartAt I x x))
    (by rw [mfderiv_extChartAt_self]; rfl)

/-- The differentiation operator along the Lie bracket `[X, Y]` is the commutator of the
differentiation operators along `X` and `Y`. -/
theorem mvfderiv_apply_mlieBracket (hf : CMDiffAt n f x) (hn : minSmoothness 𝕜 2 ≤ n)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mvfderiv I f x (mlieBracket I X Y x) =
      mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ mvfderiv I f y (X y)) x (Y x) := by
  set φ := extChartAt I x
  set g := f ∘ φ.symm
  set X' := mpullbackWithin 𝓘(𝕜, E) I φ.symm X (range I)
  set Y' := mpullbackWithin 𝓘(𝕜, E) I φ.symm Y (range I)
  have hφx : φ.symm (φ x) = x := extChartAt_to_inv x
  have hg : ContDiffWithinAt 𝕜 n g (range I) (φ x) := by
    have := (contMDiffAt_iff.1 hf).2
    simpa [g, φ, Function.comp_def] using this
  have h2 : (2 : ℕ∞ω) ≤ n := le_minSmoothness.trans hn
  have h1 : (1 : ℕ∞ω) ≤ n := le_trans (by norm_num) h2
  have hdg : DifferentiableWithinAt 𝕜 (fderivWithin 𝕜 g (range I)) (range I) (φ x) :=
    ((hg.of_le h2).fderivWithin_right I.uniqueDiffOn (by norm_num) (mem_range_self _))
      |>.differentiableWithinAt one_ne_zero
  -- differentiating `f` at `x` in a direction is differentiating `g` at `φ x`
  have hfx (v : TangentSpace I x) : mvfderiv I f x v = fderivWithin 𝕜 g (range I) (φ x) v := by
    have heq : f =ᶠ[𝓝 x] g ∘ φ := by
      filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
      simp only [g, comp_apply, φ.left_inv hy]
    change (mfderiv% f x) v = _
    rw [heq.mfderiv_eq,
      ((hg.of_le h1).differentiableWithinAt one_ne_zero).hasMFDerivAt_comp_extChartAt.mfderiv]
    rfl
  -- `f` is differentiable near `x`
  have hfnear : ∀ᶠ y in 𝓝 x, MDiffAt f y := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hf.of_le h1)] with y hy
    exact hy.mdifferentiableAt one_ne_zero
  -- differentiating `y ↦ df_y (Z y)` along a tangent vector at `x`, in the chart
  have key (Z : Π x : M, TangentSpace I x) (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
      mvfderiv I (fun y ↦ mvfderiv I f y (Z y)) x v =
        fderivWithin 𝕜 (fun z ↦ fderivWithin 𝕜 g (range I) z
          (mpullbackWithin 𝓘(𝕜, E) I φ.symm Z (range I) z)) (range I) (φ x) v := by
    set k := fun z ↦ fderivWithin 𝕜 g (range I) z
      (mpullbackWithin 𝓘(𝕜, E) I φ.symm Z (range I) z)
    have hk : DifferentiableWithinAt 𝕜 k (range I) (φ x) :=
      hdg.clm_apply hZ.differentiableWithinAt_mpullbackWithin_vectorField
    have heq : (fun y ↦ mvfderiv I f y (Z y)) =ᶠ[𝓝 x] k ∘ φ := by
      filter_upwards [hfnear, extChartAt_source_mem_nhds (I := I) x] with y hy hys
      have hyφ : φ.symm (φ y) = y := φ.left_inv hys
      have := fderivWithin_comp_extChartAt_symm_apply_mpullbackWithin (X := Z)
        (φ.map_source hys) (by rwa [hyφ])
      simp only [comp_apply, k]
      rw [this, hyφ]
    change (mfderiv% (fun y ↦ mvfderiv I f y (Z y)) x) v = _
    rw [heq.mfderiv_eq, hk.hasMFDerivAt_comp_extChartAt.mfderiv]
    rfl
  have hpull (Z : Π x : M, TangentSpace I x) :
      mpullbackWithin 𝓘(𝕜, E) I φ.symm Z (range I) (φ x) = Z x := by
    have h : Z (φ.symm (φ x)) = Z x := by rw [hφx]
    simp only [mpullbackWithin_apply, h]
    exact mfderivWithin_extChartAt_symm_inverse_apply _
  have hbr : mlieBracket I X Y x = lieBracketWithin 𝕜 X' Y' (range I) (φ x) := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_apply, preimage_univ, univ_inter]
    exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).inverse_apply_eq.2
      (by rw [mfderiv_extChartAt_self]; rfl)
  rw [hbr]
  refine (hfx _).trans ?_
  rw [key Y hY, key X hX, fderivWithin_apply_lieBracket hg hn I.uniqueDiffOn
    (I.range_subset_closure_interior (mem_range_self _)) (mem_range_self _)
    hX.differentiableWithinAt_mpullbackWithin_vectorField
    hY.differentiableWithinAt_mpullbackWithin_vectorField]
  exact congrArg₂ (· - ·) (congrArg _ (hpull X)) (congrArg _ (hpull Y))

end VectorField
