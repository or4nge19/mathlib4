/-
Copyright (c) 2020 Anne Baanen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anne Baanen, Kexing Ying, Eric Wieser, Matteo Cipollina
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Real quadratic forms

Sylvester's law of inertia `equivalent_one_neg_one_weighted_sum_squared`:
A real quadratic form is equivalent to a weighted
sum of squares with the weights being ±1 or 0.

When the real quadratic form is nondegenerate we can take the weights to be ±1,
as in `QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared`.

Two nondegenerate real quadratic forms of the same finite dimension and the same
negative index are equivalent,
`QuadraticForm.equivalent_of_finrank_eq_of_sigNeg_eq`.
-/

@[expose] public section

open Finset Module QuadraticMap SignType

namespace QuadraticForm
variable {ι : Type*} [Fintype ι]

/-- The isometry between a weighted sum of squares with weights `u` on the
(non-zero) real numbers and the weighted sum of squares with weights `sign ∘ u`. -/
noncomputable def isometryEquivSignWeightedSumSquares (w : ι → ℝ) :
    IsometryEquiv (weightedSumSquares ℝ w)
      (weightedSumSquares ℝ (fun i ↦ (sign (w i) : ℝ))) := by
  let u i := if h : w i = 0 then (1 : ℝˣ) else Units.mk0 (w i) h
  have hu : ∀ i : ι, 1 / √|(u i : ℝ)| ≠ 0 := fun i ↦
    have : (u i : ℝ) ≠ 0 := (u i).ne_zero
    by positivity
  have hwu : ∀ i, w i / |(u i : ℝ)| = sign (w i) := fun i ↦ by
    by_cases hi : w i = 0
    · simp [hi]
    · simp only [hi, ↓reduceDIte, Units.val_mk0, u]; field_simp; simp
  convert
    QuadraticMap.isometryEquivBasisRepr (weightedSumSquares ℝ w)
      ((Pi.basisFun ℝ ι).unitsSMul fun i => .mk0 _ (hu i))
  ext1 v
  classical
  suffices ∑ i, (w i / |(u i : ℝ)|) * v i ^ 2 = ∑ i, w i * (v i ^ 2 * |(u i : ℝ)|⁻¹) by
    simpa [basisRepr_apply, Basis.unitsSMul_apply, ← _root_.sq, mul_pow, ← hwu, Pi.single_apply]
  exact sum_congr rfl fun j _ ↦ by ring

/-- **Sylvester's law of inertia**: A nondegenerate real quadratic form is equivalent to a weighted
sum of squares with the weights being ±1, `SignType` version. -/
theorem equivalent_sign_ne_zero_weighted_sum_squared {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (Q : QuadraticForm ℝ M) (hQ : (associated (R := ℝ) Q).SeparatingLeft) :
    ∃ w : Fin (Module.finrank ℝ M) → SignType,
      (∀ i, w i ≠ 0) ∧ Equivalent Q (weightedSumSquares ℝ fun i ↦ (w i : ℝ)) :=
  let ⟨w, ⟨hw₁⟩⟩ := Q.equivalent_weightedSumSquares_units_of_nondegenerate' hQ
  ⟨sign ∘ ((↑) : ℝˣ → ℝ) ∘ w, fun i => sign_ne_zero.2 (w i).ne_zero,
    ⟨hw₁.trans (isometryEquivSignWeightedSumSquares (((↑) : ℝˣ → ℝ) ∘ w))⟩⟩

/-- **Sylvester's law of inertia**: A nondegenerate real quadratic form is equivalent to a weighted
sum of squares with the weights being ±1. -/
theorem equivalent_one_neg_one_weighted_sum_squared {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (Q : QuadraticForm ℝ M) (hQ : (associated (R := ℝ) Q).SeparatingLeft) :
    ∃ w : Fin (Module.finrank ℝ M) → ℝ,
      (∀ i, w i = -1 ∨ w i = 1) ∧ Equivalent Q (weightedSumSquares ℝ w) :=
  let ⟨w, hw₀, hw⟩ := Q.equivalent_sign_ne_zero_weighted_sum_squared hQ
  ⟨(w ·), fun i ↦ by cases hi : w i <;> simp_all, hw⟩

/-- **Sylvester's law of inertia**: A real quadratic form is equivalent to a weighted
sum of squares with the weights being ±1 or 0, `SignType` version. -/
theorem equivalent_signType_weighted_sum_squared {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (Q : QuadraticForm ℝ M) :
    ∃ w : Fin (Module.finrank ℝ M) → SignType,
      Equivalent Q (weightedSumSquares ℝ fun i ↦ (w i : ℝ)) :=
  let ⟨w, ⟨hw₁⟩⟩ := Q.equivalent_weightedSumSquares
  ⟨sign ∘ w, ⟨hw₁.trans (isometryEquivSignWeightedSumSquares w)⟩⟩

/-- **Sylvester's law of inertia**: A real quadratic form is equivalent to a weighted
sum of squares with the weights being ±1 or 0. -/
theorem equivalent_one_zero_neg_one_weighted_sum_squared {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (Q : QuadraticForm ℝ M) :
    ∃ w : Fin (Module.finrank ℝ M) → ℝ,
      (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ Equivalent Q (weightedSumSquares ℝ w) :=
  let ⟨w, hw⟩ := Q.equivalent_signType_weighted_sum_squared
  ⟨(w ·), fun i ↦ by cases h : w i <;> simp [h], hw⟩

/-- **Sylvester's law of inertia, classification**: two nondegenerate real quadratic forms of the
same finite dimension and the same negative index `sigNeg` are equivalent. -/
theorem equivalent_of_finrank_eq_of_sigNeg_eq {M M' : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup M'] [Module ℝ M'] [FiniteDimensional ℝ M']
    {Q : QuadraticForm ℝ M} {Q' : QuadraticForm ℝ M'}
    (hQ : (associated (R := ℝ) Q).SeparatingLeft)
    (hQ' : (associated (R := ℝ) Q').SeparatingLeft)
    (hdim : finrank ℝ M = finrank ℝ M') (hneg : sigNeg Q = sigNeg Q') :
    Equivalent Q Q' := by
  classical
  obtain ⟨w, hw, hQw⟩ := Q.equivalent_one_neg_one_weighted_sum_squared hQ
  obtain ⟨w', hw', hQw'⟩ := Q'.equivalent_one_neg_one_weighted_sum_squared hQ'
  -- the numbers of negative weights agree
  have hncard (n : ℕ) (u : Fin n → ℝ) :
      Fintype.card {i // u i < 0} = {i | u i < 0}.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.refl _)
  have hneg' : Fintype.card {i // w i < 0} = Fintype.card {j // w' j < 0} := by
    rw [hncard, hncard, ← sigNeg_of_equiv_weightedSumSquares hQw,
      ← sigNeg_of_equiv_weightedSumSquares hQw', hneg]
  -- a bijection of the indices matching the weights
  have hcard (b : Bool) : Fintype.card {i // decide (w i < 0) = b} =
      Fintype.card {j // decide (w' j < 0) = b} := by
    cases b
    · rw [Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp :
          {i // decide (w i < 0) = false} ≃ {i // ¬ w i < 0}),
        Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp :
          {j // decide (w' j < 0) = false} ≃ {j // ¬ w' j < 0}),
        Fintype.card_subtype_compl, Fintype.card_subtype_compl, hneg',
        Fintype.card_fin, Fintype.card_fin, hdim]
    · rw [Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp :
          {i // decide (w i < 0) = true} ≃ {i // w i < 0}),
        Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp :
          {j // decide (w' j < 0) = true} ≃ {j // w' j < 0}), hneg']
  set σ : Fin (finrank ℝ M) ≃ Fin (finrank ℝ M') :=
    Equiv.ofFiberEquiv fun b ↦ Fintype.equivOfCardEq (hcard b)
  have hσ (i : Fin (finrank ℝ M)) : w' (σ i) = w i := by
    have h : decide (w' (σ i) < 0) = decide (w i < 0) :=
      Equiv.ofFiberEquiv_map (fun b ↦ Fintype.equivOfCardEq (hcard b)) i
    rcases hw i with h1 | h1 <;> rcases hw' (σ i) with h2 | h2 <;>
      simp only [h1, h2] at h ⊢ <;> norm_num at h
  have hww : w = w' ∘ σ := funext fun i ↦ (hσ i).symm
  rw [hww] at hQw
  exact hQw.trans (⟨isometryEquivWeightedSumSquaresComp w' σ⟩ : Equivalent _ _) |>.trans
    hQw'.symm

end QuadraticForm
