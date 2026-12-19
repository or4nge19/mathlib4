/-
Copyright (c) 2026 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/

module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Radical

import Mathlib.Basic.Sign.Basic

/-!
# Signature of a quadratic form

We define the signature of a quadratic form over a linearly ordered field, show that it can be
computed from any sum-of-squares representation, and show that together with the dimension of the
radical it classifies quadratic forms up to equivalence over Euclidean fields.

A _Euclidean field_ is here a linearly ordered field in which every nonnegative element is a
square, such as `ℝ` (`Real.isSquare_iff.2`) or any real closed field (`IsSquare.of_nonneg`); the
results below take this as a hypothesis `hsq : ∀ {x : 𝕜}, 0 ≤ x → IsSquare x`.

## Main results and definitions

* `sigPos`, `sigNeg`: for a quadratic form `Q`, the maximal dimension of a subspace on which `Q`
  is positive-definite (resp. negative-definite).
* `QuadraticForm.sigPos_of_equiv_weightedSumSquares`,
  `QuadraticForm.sigNeg_of_equiv_weightedSumSquares`: for any isomorphism from `Q` to a
  weighted sum of squares, `sigPos Q` and `sigNeg Q` are the number of positive and negative
  weights. (This is the uniqueness part of **Sylvester's law of inertia**; over `ℝ` the existence
  is `QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared` in file
  `Mathlib.LinearAlgebra.QuadraticForm.Real`.)
* `QuadraticForm.equivalent_iff_sigPos_eq_and_sigNeg_eq_and_finrank_radical_eq`: over a
  Euclidean field, two quadratic forms on finite-dimensional spaces are equivalent if and only if
  they have the same `sigPos`, `sigNeg` and radical dimension.
* `QuadraticForm.equivalent_iff_sigPos_eq_and_sigNeg_eq_and_finrank_eq`: the same with the
  dimension of the spaces in place of that of the radicals.
* `QuadraticForm.equivalent_iff_sigPos_eq_and_sigNeg_eq`: on one space, `sigPos` and `sigNeg`
  classify, with no hypothesis on the radicals.
* `QuadraticForm.equivalent_iff_sigPos_eq_and_sigNeg_eq_of_radical_eq_bot`,
  `QuadraticForm.equivalent_iff_sigPos_eq_and_finrank_eq_of_radical_eq_bot`,
  `QuadraticForm.equivalent_iff_sigNeg_eq_and_finrank_eq_of_radical_eq_bot`: forms with trivial
  radical are classified by `sigPos` and `sigNeg`, by `sigPos` and dimension, or by `sigNeg` and
  dimension.

The hypothesis on squares cannot be dropped: over `ℚ`, the forms `x ↦ x ^ 2` and `x ↦ 2 * x ^ 2`
have the same signature but are not equivalent.

## References

* {cite "bourbaki2007"}[N. Bourbaki, _Algèbre. Chapitre IX_]

## Acknowledgements

This file is based on work carried out by Sina Keller, Philipp Schumann, and Nicolas Trutmann in
the course of their studies at ETH Zürich.
-/

open Finset QuadraticMap

public noncomputable section

variable {R M M' : Type*} [AddCommGroup M] [AddCommGroup M']

section LinearOrder

variable [CommRing R] [LinearOrder R] [Module R M] (Q : QuadraticForm R M)
  [Module R M'] {Q' : QuadraticForm R M'} {V : Submodule R M}

section Equiv
variable {Q}

@[simp] lemma QuadraticMap.IsometryEquiv.map_posDef_iff (e : IsometryEquiv Q Q') :
    (Q'.restrict (V.map e.toLinearMap)).PosDef ↔ (Q.restrict V).PosDef := by
  simp [PosDef, -Submodule.mem_map_equiv]

@[simp] lemma QuadraticMap.IsometryEquiv.map_negDef_iff (e : IsometryEquiv Q Q') :
    ((-Q').restrict (V.map e.toLinearMap)).PosDef ↔ ((-Q).restrict V).PosDef := by
  simp [PosDef, -Submodule.mem_map_equiv]

end Equiv

open scoped Classical in
/-- For quadratic forms on finite-dimensional spaces, the maximal finrank of a positive-definite
subspace of `M`. (Defined as `0` if `M` is infinite-dimensional). -/
/-
Note the proof of nonemptiness needed for `max'` is a little fiddly since we are not assuming
`Nontrivial R`, and the `⊥` submodule of a module over the zero ring has finrank 1, not 0.
-/
def sigPos : ℕ := max' {r ∈ Iic (Module.finrank R M) |
    ∃ V : Submodule R M, Module.finrank R V = r ∧ (Q.restrict V).PosDef}
  ⟨Module.finrank R (⊥ : Submodule R M), by
    simp only [mem_filter, mem_Iic]
    refine ⟨?_, ⟨⊥, rfl, fun x hx' ↦ (hx' <| Subsingleton.elim x 0).elim⟩⟩
    nontriviality R
    simp [finrank_bot]⟩

lemma sigPos_le_finrank : sigPos Q ≤ Module.finrank R M := by
  classical
  exact mem_Iic.mp <| mem_of_mem_filter _ <| max'_mem _ _

/-- Defining property of `sigPos`. -/
lemma sigPos_isGreatest [Module.Finite R M] [StrongRankCondition R] : IsGreatest
    {r | ∃ V : Submodule R M, Module.finrank R V = r ∧ (Q.restrict V).PosDef} (sigPos Q) := by
  classical
  refine ⟨(mem_filter.mp <| max'_mem _ _).2, ?_⟩
  rintro _ ⟨V, rfl, hV⟩
  apply le_max'
  rw [mem_filter, mem_Iic]
  exact ⟨V.finrank_le, V, rfl, hV⟩

lemma exists_finrank_eq_sigPos_and_posDef [Module.Finite R M] [StrongRankCondition R] :
    ∃ V : Submodule R M, Module.finrank R V = sigPos Q ∧ (Q.restrict V).PosDef :=
  (sigPos_isGreatest Q).1

lemma le_sigPos_of_posDef [Module.Finite R M] [StrongRankCondition R]
    {V : Submodule R M} (hV : (Q.restrict V).PosDef) :
    Module.finrank R V ≤ sigPos Q :=
  (sigPos_isGreatest Q).2 ⟨V, by tauto⟩

/-- For quadratic forms on finite-dimensional spaces, the maximal finrank of a negative-definite
subspace of `M`. (Defined as `0` if `M` is infinite-dimensional). -/
def sigNeg : ℕ := sigPos (-Q)

lemma sigNeg_le_finrank : sigNeg Q ≤ Module.finrank R M :=
  sigPos_le_finrank (-Q)

/-- Defining property of `sigNeg`. -/
lemma sigNeg_isGreatest [Module.Finite R M] [StrongRankCondition R] : IsGreatest
    {r | ∃ V : Submodule R M, Module.finrank R V = r ∧ ((-Q).restrict V).PosDef} (sigNeg Q) :=
  sigPos_isGreatest (-Q)

lemma exists_finrank_eq_sigNeg_and_negDef [Module.Finite R M] [StrongRankCondition R] :
    ∃ V : Submodule R M, Module.finrank R V = sigNeg Q ∧ ((-Q).restrict V).PosDef :=
  exists_finrank_eq_sigPos_and_posDef (-Q)

lemma le_sigNeg_of_negDef [Module.Finite R M] [StrongRankCondition R]
    {V : Submodule R M} (hV : ((-Q).restrict V).PosDef) :
    Module.finrank R V ≤ sigNeg Q :=
  le_sigPos_of_posDef (-Q) hV

variable {Q}

@[simp] lemma sigPos_neg : sigPos (-Q) = sigNeg Q := by rfl -- `by` needed since def not exposed

@[simp] lemma sigNeg_neg : sigNeg (-Q) = sigPos Q := by rw [← sigPos_neg, neg_neg]

set_option backward.isDefEq.respectTransparency false in
lemma QuadraticMap.Equivalent.sigPos_eq (h : Equivalent Q Q') : sigPos Q = sigPos Q' := by
  obtain ⟨e⟩ := h
  unfold sigPos
  congr! with j
  · exact e.toLinearEquiv.finrank_eq
  · apply (Submodule.orderIsoMapComap e.toLinearEquiv).exists_congr
    intro V
    refine .and ?_ (IsometryEquiv.map_posDef_iff _).symm
    rw [← (e.finrank_map_eq _)]
    rfl

lemma QuadraticMap.Equivalent.sigNeg_eq (h : Equivalent Q Q') : sigNeg Q = sigNeg Q' :=
  sigPos_eq <| match h with | ⟨e⟩ => ⟨e, by simp⟩

end LinearOrder

section Field
namespace QuadraticForm

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
  [Module 𝕜 M] [Module 𝕜 M'] {Q : QuadraticForm 𝕜 M}

/-- Key lemma for Sylvester's law of inertia: the sum of `sigPos Q` and the dimension of any
negative-semidefinite subspace is bounded above by the dimension of the whole space. -/
lemma sigPos_add_finrank_le_of_nonpos [FiniteDimensional 𝕜 M]
    {V : Subspace 𝕜 M} (hV : ∀ x ∈ V, Q x ≤ 0) :
    sigPos Q + Module.finrank 𝕜 V ≤ Module.finrank 𝕜 M := by
  obtain ⟨Vp, hr, hVp⟩ := exists_finrank_eq_sigPos_and_posDef Q
  rw [← hr]
  apply Submodule.finrank_add_finrank_le_of_disjoint
  intro W hWp hWm
  rw [le_bot_iff, Submodule.eq_bot_iff]
  intro x hx
  by_contra hx'
  have := hVp ⟨x, hWp hx⟩ (by simpa using hx')
  have := hV x (hWm hx)
  grind [restrict_apply]

variable {ι : Type*} [Fintype ι] {w : ι → 𝕜} [IsStrictOrderedRing 𝕜]

private lemma posDef_spanSubset (s : Set ι) (hs : ∀ i ∈ s, 0 < w i) :
    (weightedSumSquares 𝕜 w).restrict (Pi.spanSubset 𝕜 s) |>.PosDef := by
  intro ⟨v, hv⟩ hv'
  rw [restrict_apply, weightedSumSquares_apply]
  apply sum_pos'
  · intro i _
    by_cases hi : i ∈ s
    · exact smul_nonneg (hs i hi).le (mul_self_nonneg _)
    · simp [Pi.mem_spanSubset_iff.mp hv i hi]
  · simp only [ne_eq, Submodule.mk_eq_zero, funext_iff, not_forall, Pi.zero_apply] at hv'
    obtain ⟨i, hi⟩ := hv'
    refine ⟨i, mem_univ _, ?_⟩
    have : i ∈ s := by
      contrapose hi
      exact Pi.mem_spanSubset_iff.mp hv i hi
    exact smul_pos (hs i this) (mul_self_pos.mpr hi)

private lemma negSemidef_spanSubset (s : Set ι) (hs : ∀ i ∈ s, w i ≤ 0) :
    ∀ x ∈ Pi.spanSubset 𝕜 s, (weightedSumSquares 𝕜 w) x ≤ 0 := by
  intro x hx
  simp only [weightedSumSquares_apply, smul_eq_mul]
  apply sum_nonpos
  intro i _
  by_cases hi : i ∈ s
  · exact mul_nonpos_of_nonpos_of_nonneg (hs i hi) (mul_self_nonneg _)
  · rw [Pi.mem_spanSubset_iff.mp hx i hi, mul_zero, mul_zero]

/-- Key lemma for Sylvester's law of inertia: compute the signature of a weighted sum of squares. -/
lemma sigPos_weightedSumSquares :
    sigPos (weightedSumSquares 𝕜 w) = {i | 0 < w i}.ncard := by
  let p : Set ι := {i | 0 < w i}
  let m : Set ι := {i | w i ≤ 0}
  convert_to sigPos _ = p.ncard
  have : p.ncard + m.ncard = Nat.card ι := by
    convert Set.ncard_add_ncard_compl p
    ext
    grind
  have : p.ncard ≤ sigPos (weightedSumSquares 𝕜 w) :=
    (sigPos_isGreatest _).2 ⟨Pi.spanSubset 𝕜 p, Pi.dim_spanSubset,
      posDef_spanSubset p (by grind)⟩
  suffices sigPos (weightedSumSquares 𝕜 w) + m.ncard ≤ Nat.card ι by lia
  simpa using sigPos_add_finrank_le_of_nonpos <| negSemidef_spanSubset m (fun _ hi ↦ hi)

lemma sigNeg_weightedSumSquares :
    sigNeg (weightedSumSquares 𝕜 w) = {i | w i < 0}.ncard := by
  simp only [sigNeg]
  convert sigPos_weightedSumSquares (w := -w) using 2
  · ext; simp
  · simp

private lemma sigPos_add_sigNeg_add_radical₁ :
    sigPos (weightedSumSquares 𝕜 w) + sigNeg (weightedSumSquares 𝕜 w) +
      Module.finrank 𝕜 (weightedSumSquares 𝕜 w).radical = Nat.card ι := by
  rw [radical_weightedSumSquares, sigPos_weightedSumSquares, sigNeg_weightedSumSquares,
    Pi.dim_spanSubset]
  calc {i | 0 < w i}.ncard + {i | w i < 0}.ncard + {i | w i = 0}.ncard
  _ = {i | 0 < w i}.ncard + {i | w i ≤ 0}.ncard := by
    rw [add_assoc, add_left_cancel_iff, ← Set.ncard_union_eq]
    · congr! 1
      ext
      grind
    · grind [disjoint_iff_ne]
  _ = Set.univ.ncard := by
    rw [← Set.ncard_union_eq]
    · congr! 1
      ext
      grind [le_iff_lt_or_eq]
    · grind [disjoint_iff_ne]
  _ = Nat.card ι := Set.ncard_univ _

lemma sigPos_add_sigNeg_add_radical [FiniteDimensional 𝕜 M] :
    sigPos Q + sigNeg Q + Module.finrank 𝕜 Q.radical = Module.finrank 𝕜 M := by
  have : Invertible (2 : 𝕜) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨w, e⟩ := Q.equivalent_weightedSumSquares
  rw [e.sigPos_eq, e.sigNeg_eq, e.rank_radical_eq]
  convert QuadraticForm.sigPos_add_sigNeg_add_radical₁ (w := w)
  exact Eq.symm (Nat.card_fin (Module.finrank 𝕜 M))

/-- A quadratic form with trivial radical has `sigPos Q + sigNeg Q = finrank 𝕜 M`. Both sides
are `0` if `M` is infinite-dimensional. -/
lemma sigPos_add_sigNeg_of_radical_eq_bot (hQ : Q.radical = ⊥) :
    sigPos Q + sigNeg Q = Module.finrank 𝕜 M := by
  by_cases hM : Module.Finite 𝕜 M
  · rw [← sigPos_add_sigNeg_add_radical (Q := Q), hQ, finrank_bot, add_zero]
  · have h₁ := sigPos_le_finrank Q
    have h₂ := sigNeg_le_finrank Q
    rw [Module.finrank_of_not_finite hM] at h₁ h₂ ⊢
    lia

/-- Uniqueness part of **Sylvester's law of inertia** (positive part):
for any weighted sum of squares equivalent to `Q`,
the number of strictly positive weights is equal to `sigPos Q`. -/
lemma sigPos_of_equiv_weightedSumSquares (hQ : Equivalent Q (weightedSumSquares 𝕜 w)) :
    sigPos Q = {i | 0 < w i}.ncard := by
  rw [hQ.sigPos_eq]
  exact sigPos_weightedSumSquares

/-- Uniqueness part of **Sylvester's law of inertia** (negative part):
for any weighted sum of squares equivalent to `Q`,
the number of strictly negative weights is equal to `sigNeg Q`. -/
lemma sigNeg_of_equiv_weightedSumSquares (hQ : Equivalent Q (weightedSumSquares 𝕜 w)) :
    sigNeg Q = {i | w i < 0}.ncard := by
  rw [hQ.sigNeg_eq]
  exact sigNeg_weightedSumSquares

/-! ### Classification over Euclidean fields

A Euclidean field is a linearly ordered field in which every nonnegative element is a square. Each
result of this section takes that property as its hypothesis `hsq`: over `ℝ` pass
`Real.isSquare_iff.2`, over a real closed field `IsSquare.of_nonneg`. Over such fields quadratic
forms on finite-dimensional spaces are classified by `sigPos`, `sigNeg` and the dimension of the
radical. The forward implications need neither `hsq` nor finite dimension: they are
`QuadraticMap.Equivalent.sigPos_eq`, `QuadraticMap.Equivalent.sigNeg_eq` and
`QuadraticMap.Equivalent.rank_radical_eq`. -/

section Classification

open SignType

variable {Q' : QuadraticForm 𝕜 M'}

/-- Over a Euclidean field, a weighted sum of squares is equivalent to the one whose weights are
the signs of its weights. Over `ℝ` the isometry itself is
`QuadraticForm.isometryEquivSignWeightedSumSquares`. -/
theorem equivalent_weightedSumSquares_sign (hsq : ∀ {x : 𝕜}, 0 ≤ x → IsSquare x) :
    Equivalent (weightedSumSquares 𝕜 w) (weightedSumSquares 𝕜 fun i ↦ (sign (w i) : 𝕜)) := by
  have h (i : ι) : ∃ u : 𝕜ˣ, (sign (w i) : 𝕜) * u ^ 2 = w i := by
    obtain hi | hi := eq_or_ne (w i) 0
    · exact ⟨1, by simp [hi]⟩
    obtain ⟨r, hr⟩ := hsq (abs_nonneg (w i))
    refine ⟨Units.mk0 r fun hr0 ↦ hi ?_, ?_⟩
    · simpa [hr0] using hr
    · rw [Units.val_mk0, pow_two, ← hr, sign_mul_abs]
  choose u hu using h
  exact ⟨isometryEquivWeightedSumSquaresWeightedSumSquares u hu⟩

/-- **Sylvester's law of inertia**, classification: over a Euclidean field, two quadratic forms on
finite-dimensional spaces are equivalent if and only if they have the same `sigPos`, `sigNeg` and
radical dimension. -/
theorem equivalent_iff_sigPos_eq_and_sigNeg_eq_and_finrank_radical_eq
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 M'] (hsq : ∀ {x : 𝕜}, 0 ≤ x → IsSquare x) :
    Equivalent Q Q' ↔ sigPos Q = sigPos Q' ∧ sigNeg Q = sigNeg Q' ∧
      Module.finrank 𝕜 Q.radical = Module.finrank 𝕜 Q'.radical := by
  refine ⟨fun h ↦ ⟨h.sigPos_eq, h.sigNeg_eq, h.rank_radical_eq⟩, fun ⟨hp, hn, hr⟩ ↦ ?_⟩
  have : Invertible (2 : 𝕜) := invertibleOfNonzero two_ne_zero
  obtain ⟨w, hw⟩ := Q.equivalent_weightedSumSquares
  obtain ⟨w', hw'⟩ := Q'.equivalent_weightedSumSquares
  rw [sigPos_of_equiv_weightedSumSquares hw, sigPos_of_equiv_weightedSumSquares hw'] at hp
  rw [sigNeg_of_equiv_weightedSumSquares hw, sigNeg_of_equiv_weightedSumSquares hw'] at hn
  rw [finrank_radical_of_equiv_weightedSumSquares hw,
    finrank_radical_of_equiv_weightedSumSquares hw'] at hr
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Set.coe_ofPred, Set.coe_ofPred] at hp hn hr
  have hcard (s : SignType) :
      Nat.card {i // sign (w i) = s} = Nat.card {j // sign (w' j) = s} := by
    cases s <;> simp only [sign_eq_zero_iff, sign_eq_neg_one_iff, sign_eq_one_iff] <;> assumption
  have e (s : SignType) : {i // sign (w i) = s} ≃ {j // sign (w' j) = s} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hcard s)
  have hσ : (fun i ↦ (sign (w i) : 𝕜)) = (fun j ↦ (sign (w' j) : 𝕜)) ∘ Equiv.ofFiberEquiv e :=
    funext fun i ↦ by rw [Function.comp_apply, Equiv.ofFiberEquiv_map e i]
  have hsign : Equivalent (weightedSumSquares 𝕜 fun i ↦ (sign (w i) : 𝕜))
      (weightedSumSquares 𝕜 fun j ↦ (sign (w' j) : 𝕜)) := by
    rw [hσ]
    exact (weightedSumSquaresReindex_equivalent _ _).symm
  exact hw.trans <| (equivalent_weightedSumSquares_sign hsq).trans <|
    hsign.trans <| (equivalent_weightedSumSquares_sign hsq).symm.trans hw'.symm

/-- **Sylvester's law of inertia**, classification with the dimension of the spaces in place of
that of the radicals: over a Euclidean field, two quadratic forms on finite-dimensional spaces are
equivalent if and only if they have the same `sigPos` and `sigNeg` and the spaces have the same
dimension. -/
theorem equivalent_iff_sigPos_eq_and_sigNeg_eq_and_finrank_eq
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 M'] (hsq : ∀ {x : 𝕜}, 0 ≤ x → IsSquare x) :
    Equivalent Q Q' ↔ sigPos Q = sigPos Q' ∧ sigNeg Q = sigNeg Q' ∧
      Module.finrank 𝕜 M = Module.finrank 𝕜 M' := by
  have h := sigPos_add_sigNeg_add_radical (Q := Q)
  have h' := sigPos_add_sigNeg_add_radical (Q := Q')
  rw [equivalent_iff_sigPos_eq_and_sigNeg_eq_and_finrank_radical_eq hsq]
  lia

/-- **Sylvester's law of inertia** on one space: over a Euclidean field, two quadratic forms on the
same finite-dimensional space are equivalent if and only if they have the same `sigPos` and
`sigNeg`. No hypothesis on the radicals is needed. -/
theorem equivalent_iff_sigPos_eq_and_sigNeg_eq {Q₁ Q₂ : QuadraticForm 𝕜 M}
    [FiniteDimensional 𝕜 M] (hsq : ∀ {x : 𝕜}, 0 ≤ x → IsSquare x) :
    Equivalent Q₁ Q₂ ↔ sigPos Q₁ = sigPos Q₂ ∧ sigNeg Q₁ = sigNeg Q₂ := by
  rw [equivalent_iff_sigPos_eq_and_sigNeg_eq_and_finrank_eq hsq]
  lia

/-- **Sylvester's law of inertia** for nondegenerate forms: over a Euclidean field, two quadratic
forms with trivial radical on finite-dimensional spaces are equivalent if and only if they have the
same `sigPos` and `sigNeg`. A hypothesis `hQ : Q.Nondegenerate` is passed as
`hQ.radical_eq_bot`. -/
theorem equivalent_iff_sigPos_eq_and_sigNeg_eq_of_radical_eq_bot [FiniteDimensional 𝕜 M]
    [FiniteDimensional 𝕜 M'] (hsq : ∀ {x : 𝕜}, 0 ≤ x → IsSquare x) (hQ : Q.radical = ⊥)
    (hQ' : Q'.radical = ⊥) :
    Equivalent Q Q' ↔ sigPos Q = sigPos Q' ∧ sigNeg Q = sigNeg Q' := by
  rw [equivalent_iff_sigPos_eq_and_sigNeg_eq_and_finrank_radical_eq hsq, hQ, hQ', finrank_bot,
    finrank_bot]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, rfl⟩⟩

/-- **Sylvester's law of inertia** for nondegenerate forms, by `sigPos` and dimension: over a
Euclidean field, two quadratic forms with trivial radical on finite-dimensional spaces are
equivalent if and only if the forms have the same `sigPos` and the spaces the same dimension. A
hypothesis `hQ : Q.Nondegenerate` is passed as `hQ.radical_eq_bot`. -/
theorem equivalent_iff_sigPos_eq_and_finrank_eq_of_radical_eq_bot [FiniteDimensional 𝕜 M]
    [FiniteDimensional 𝕜 M'] (hsq : ∀ {x : 𝕜}, 0 ≤ x → IsSquare x) (hQ : Q.radical = ⊥)
    (hQ' : Q'.radical = ⊥) :
    Equivalent Q Q' ↔ sigPos Q = sigPos Q' ∧ Module.finrank 𝕜 M = Module.finrank 𝕜 M' := by
  rw [equivalent_iff_sigPos_eq_and_sigNeg_eq_of_radical_eq_bot hsq hQ hQ',
    ← sigPos_add_sigNeg_of_radical_eq_bot hQ, ← sigPos_add_sigNeg_of_radical_eq_bot hQ']
  lia

/-- **Sylvester's law of inertia** for nondegenerate forms, by `sigNeg` and dimension: over a
Euclidean field, two quadratic forms with trivial radical on finite-dimensional spaces are
equivalent if and only if the forms have the same `sigNeg` and the spaces the same dimension. A
hypothesis `hQ : Q.Nondegenerate` is passed as `hQ.radical_eq_bot`. -/
theorem equivalent_iff_sigNeg_eq_and_finrank_eq_of_radical_eq_bot [FiniteDimensional 𝕜 M]
    [FiniteDimensional 𝕜 M'] (hsq : ∀ {x : 𝕜}, 0 ≤ x → IsSquare x) (hQ : Q.radical = ⊥)
    (hQ' : Q'.radical = ⊥) :
    Equivalent Q Q' ↔ sigNeg Q = sigNeg Q' ∧ Module.finrank 𝕜 M = Module.finrank 𝕜 M' := by
  rw [equivalent_iff_sigPos_eq_and_sigNeg_eq_of_radical_eq_bot hsq hQ hQ',
    ← sigPos_add_sigNeg_of_radical_eq_bot hQ, ← sigPos_add_sigNeg_of_radical_eq_bot hQ']
  lia

end Classification

end QuadraticForm
