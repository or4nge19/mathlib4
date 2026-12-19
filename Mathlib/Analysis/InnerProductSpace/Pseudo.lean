/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Pseudo-inner product spaces

A pseudo-inner product on a vector space `E` with a topology, over a normed field `𝕜` with an
involution, is a continuous Hermitian form on `E` which is nondegenerate. It need not be positive:
over `ℝ` it is a continuous nondegenerate symmetric bilinear form, such as the Minkowski product,
and it is the fibre of a pseudo-Riemannian metric.

## Main definitions

* `PseudoInnerProductSpace 𝕜 E`: the form `pseudoInnerSL : E →L⋆[𝕜] E →L[𝕜] 𝕜`, a continuous
  conjugate-linear map into the strong dual, with conjugate symmetry and nondegeneracy.
* `pseudoInner 𝕜 v w`: the form evaluated at `v` and `w`, conjugate-linear in `v`.
* `InnerProductSpace.toPseudoInnerProductSpace`: an inner product space is a pseudo-inner product
  space, with `pseudoInner 𝕜 = inner 𝕜` by `rfl`.
* `PseudoInnerProductSpace.neg`: the opposite form.

The finite-dimensional theory, the construction `PseudoInnerProductSpace.ofSesqForm` from a
sesquilinear form and the musical isomorphism `PseudoInnerProductSpace.flatEquiv`, is in
`Mathlib.Analysis.InnerProductSpace.Pseudo.FiniteDimensional`.

## Main statements

* `PseudoInnerProductSpace.isSymm_toLinearMap₁₂`,
  `PseudoInnerProductSpace.nondegenerate_toLinearMap₁₂`: the underlying sesquilinear form is
  Hermitian (`LinearMap.IsSymm`) and nondegenerate (`LinearMap.Nondegenerate`); over `ℝ`,
  `isSymm_toBilinForm` and `nondegenerate_toBilinForm` say the same of the bilinear form.
* `PseudoInnerProductSpace.injective_pseudoInnerSL`: the map `v ↦ pseudoInner 𝕜 v ·` into
  `StrongDual 𝕜 E` is injective.

## Implementation notes

The following variable block is the standard way to say "let `E` be a pseudo-inner product space":
```
variable {𝕜 E : Type*} [NormedField 𝕜] [StarRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [PseudoInnerProductSpace 𝕜 E]
```

The class takes the topology and the module structure of `E` as parameters and does not extend
`Inner`. An inner product space carries the pseudo-inner product given by its inner product,
through the instance `InnerProductSpace.toPseudoInnerProductSpace`, so that results stated for
pseudo-inner products apply to inner product spaces, and `inner 𝕜` keeps its meaning. A different
form on a type which has an inner product, for instance the Minkowski product on a space which also
carries the Euclidean one, is installed locally with `letI` or lives on a type synonym. On the
fibres of a vector bundle the form is meant to come from data on the bundle, as the inner products
of `Bundle.RiemannianBundle` do.

Nondegeneracy is weak: `v ↦ pseudoInner 𝕜 v ·` is injective. This is the nondegeneracy of an
inner product on a space which need not be complete. Surjectivity onto `StrongDual 𝕜 E` holds in
finite dimension, whatever the topology (`PseudoInnerProductSpace.surjective_pseudoInnerSL`), and,
for inner products on complete spaces, by the Fréchet–Riesz theorem (`InnerProductSpace.toDual`);
it is not part of the definition.

No compatibility of the topology with the vector space operations is assumed: results which need
it assume it. The scalars are a normed field because the strong topology on `StrongDual 𝕜 E` is
defined over one; the involution is the star operation of `𝕜`, trivial on `ℝ`.

*Pseudo* is meant as in pseudo-Riemannian geometry and pseudo-Euclidean space: the form need not be
definite, but it is nondegenerate. It is not the *pseudo* of `PseudoMetricSpace`; positive
semidefinite, possibly degenerate, inner products are `InnerProductSpace`s over a
`SeminormedAddCommGroup`.

## References

* {cite "oneill1983"}[B. O'Neill, _Semi-Riemannian Geometry: With Applications to Relativity_],
  Chapter 2.

## Tags

pseudo-inner product, indefinite inner product, nondegenerate Hermitian form, scalar product,
pseudo-Riemannian metric
-/

@[expose] public section

open ComplexConjugate Module

/-! ### The class -/

/-- A *pseudo-inner product space* is a vector space `E` with a topology, over a normed field `𝕜`
with an involution, together with a continuous conjugate-symmetric form `pseudoInnerSL` which is
nondegenerate. No positivity is required. -/
class PseudoInnerProductSpace (𝕜 E : Type*) [NormedField 𝕜] [StarRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] where
  /-- The form, as a continuous map, conjugate-linear in its first argument, into the dual. -/
  pseudoInnerSL : E →L⋆[𝕜] E →L[𝕜] 𝕜
  /-- The form is conjugate-symmetric. -/
  protected pseudoInner_conj_symm (v w : E) : conj (pseudoInnerSL w v) = pseudoInnerSL v w
  /-- The form is nondegenerate: only `0` is orthogonal to every vector. -/
  protected pseudoInner_nondegenerate (v : E) : (∀ w, pseudoInnerSL v w = 0) → v = 0

section NormedField

variable {𝕜 E : Type*} [NormedField 𝕜] [StarRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- A pseudo-inner product space structure is determined by its form. -/
@[ext]
lemma PseudoInnerProductSpace.ext {g g' : PseudoInnerProductSpace 𝕜 E}
    (h : g.pseudoInnerSL = g'.pseudoInnerSL) : g = g' := by
  cases g
  cases g'
  congr

variable (𝕜) in
/-- The pseudo-inner product of `v` and `w`, conjugate-linear in `v` and linear in `w`. -/
def pseudoInner [PseudoInnerProductSpace 𝕜 E] (v w : E) : 𝕜 :=
  PseudoInnerProductSpace.pseudoInnerSL v w

/-! ### Algebraic identities -/

variable [PseudoInnerProductSpace 𝕜 E]

@[simp]
lemma PseudoInnerProductSpace.pseudoInnerSL_apply_apply (v w : E) :
    pseudoInnerSL v w = pseudoInner 𝕜 v w :=
  rfl

@[simp]
lemma pseudoInner_conj_symm (v w : E) : conj (pseudoInner 𝕜 w v) = pseudoInner 𝕜 v w :=
  PseudoInnerProductSpace.pseudoInner_conj_symm v w

lemma pseudoInner_self_conj (v : E) : conj (pseudoInner 𝕜 v v) = pseudoInner 𝕜 v v :=
  pseudoInner_conj_symm v v

/-- The square `pseudoInner 𝕜 v v` is fixed by the involution: it is real when `𝕜 = ℂ`. -/
lemma isSelfAdjoint_pseudoInner_self (v : E) : IsSelfAdjoint (pseudoInner 𝕜 v v) :=
  pseudoInner_self_conj v

lemma pseudoInner_eq_zero_symm {v w : E} :
    pseudoInner 𝕜 v w = 0 ↔ pseudoInner 𝕜 w v = 0 := by
  rw [← pseudoInner_conj_symm]
  exact star_eq_zero

/-- With a trivial involution, as over `ℝ`, the form is symmetric. -/
lemma pseudoInner_comm [TrivialStar 𝕜] (v w : E) : pseudoInner 𝕜 w v = pseudoInner 𝕜 v w :=
  (conj_trivial (pseudoInner 𝕜 w v)).symm.trans (pseudoInner_conj_symm v w)

lemma real_pseudoInner_comm {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [PseudoInnerProductSpace ℝ F] (v w : F) : pseudoInner ℝ w v = pseudoInner ℝ v w :=
  pseudoInner_comm v w

@[simp]
lemma pseudoInner_zero_left (w : E) : pseudoInner 𝕜 0 w = 0 := by
  simp only [pseudoInner, map_zero, zero_apply]

@[simp]
lemma pseudoInner_zero_right (v : E) : pseudoInner 𝕜 v 0 = 0 := by
  simp only [pseudoInner, map_zero]

lemma pseudoInner_add_left (u v w : E) :
    pseudoInner 𝕜 (u + v) w = pseudoInner 𝕜 u w + pseudoInner 𝕜 v w := by
  simp only [pseudoInner, map_add, add_apply]

lemma pseudoInner_add_right (u v w : E) :
    pseudoInner 𝕜 u (v + w) = pseudoInner 𝕜 u v + pseudoInner 𝕜 u w := by
  simp only [pseudoInner, map_add]

@[simp]
lemma pseudoInner_neg_left (v w : E) : pseudoInner 𝕜 (-v) w = -pseudoInner 𝕜 v w := by
  simp only [pseudoInner, map_neg, neg_apply]

@[simp]
lemma pseudoInner_neg_right (v w : E) : pseudoInner 𝕜 v (-w) = -pseudoInner 𝕜 v w := by
  simp only [pseudoInner, map_neg]

lemma pseudoInner_sub_left (u v w : E) :
    pseudoInner 𝕜 (u - v) w = pseudoInner 𝕜 u w - pseudoInner 𝕜 v w := by
  simp only [pseudoInner, map_sub, sub_apply]

lemma pseudoInner_sub_right (u v w : E) :
    pseudoInner 𝕜 u (v - w) = pseudoInner 𝕜 u v - pseudoInner 𝕜 u w := by
  simp only [pseudoInner, map_sub]

lemma pseudoInner_smul_left (v w : E) (r : 𝕜) :
    pseudoInner 𝕜 (r • v) w = conj r * pseudoInner 𝕜 v w := by
  simp only [pseudoInner, ContinuousLinearMap.map_smulₛₗ₂, smul_eq_mul]

lemma pseudoInner_smul_right (v w : E) (r : 𝕜) :
    pseudoInner 𝕜 v (r • w) = r * pseudoInner 𝕜 v w := by
  simp only [pseudoInner, map_smul, smul_eq_mul]

lemma real_pseudoInner_smul_left {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [PseudoInnerProductSpace ℝ F] (v w : F) (r : ℝ) :
    pseudoInner ℝ (r • v) w = r * pseudoInner ℝ v w :=
  pseudoInner_smul_left v w r

lemma sum_pseudoInner {ι : Type*} (s : Finset ι) (f : ι → E) (w : E) :
    pseudoInner 𝕜 (∑ i ∈ s, f i) w = ∑ i ∈ s, pseudoInner 𝕜 (f i) w := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, pseudoInner_add_left, ih]

lemma pseudoInner_sum {ι : Type*} (s : Finset ι) (v : E) (f : ι → E) :
    pseudoInner 𝕜 v (∑ i ∈ s, f i) = ∑ i ∈ s, pseudoInner 𝕜 v (f i) := by
  simp only [pseudoInner, map_sum]

/-- Expand `pseudoInner 𝕜 (u + v) (u + v)`. -/
lemma pseudoInner_add_add_self (u v : E) :
    pseudoInner 𝕜 (u + v) (u + v) =
      pseudoInner 𝕜 u u + pseudoInner 𝕜 u v + pseudoInner 𝕜 v u + pseudoInner 𝕜 v v := by
  rw [pseudoInner_add_left, pseudoInner_add_right, pseudoInner_add_right]
  ring

/-- Expand `pseudoInner 𝕜 (u - v) (u - v)`. -/
lemma pseudoInner_sub_sub_self (u v : E) :
    pseudoInner 𝕜 (u - v) (u - v) =
      pseudoInner 𝕜 u u - pseudoInner 𝕜 u v - pseudoInner 𝕜 v u + pseudoInner 𝕜 v v := by
  rw [pseudoInner_sub_left, pseudoInner_sub_right, pseudoInner_sub_right]
  ring

/-- Expand `pseudoInner ℝ (u + v) (u + v)`: the form is recovered from its squares. -/
lemma real_pseudoInner_add_add_self {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [PseudoInnerProductSpace ℝ F] (u v : F) :
    pseudoInner ℝ (u + v) (u + v) =
      pseudoInner ℝ u u + 2 * pseudoInner ℝ u v + pseudoInner ℝ v v := by
  rw [pseudoInner_add_add_self, real_pseudoInner_comm u v]
  ring

lemma ext_pseudoInner_right {u v : E} (h : ∀ w, pseudoInner 𝕜 u w = pseudoInner 𝕜 v w) :
    u = v :=
  sub_eq_zero.mp <| PseudoInnerProductSpace.pseudoInner_nondegenerate (𝕜 := 𝕜) _ fun w ↦ by
    rw [PseudoInnerProductSpace.pseudoInnerSL_apply_apply, pseudoInner_sub_left, h w, sub_self]

lemma ext_pseudoInner_left {u v : E} (h : ∀ w, pseudoInner 𝕜 w u = pseudoInner 𝕜 w v) :
    u = v :=
  ext_pseudoInner_right (𝕜 := 𝕜) fun w ↦ by
    rw [← pseudoInner_conj_symm, h, pseudoInner_conj_symm]

variable (𝕜) in
lemma ext_iff_pseudoInner_left {u v : E} :
    u = v ↔ ∀ w, pseudoInner 𝕜 w u = pseudoInner 𝕜 w v :=
  ⟨fun h _ ↦ h ▸ rfl, ext_pseudoInner_left⟩

variable (𝕜) in
lemma ext_iff_pseudoInner_right {u v : E} :
    u = v ↔ ∀ w, pseudoInner 𝕜 u w = pseudoInner 𝕜 v w :=
  ⟨fun h _ ↦ h ▸ rfl, ext_pseudoInner_right⟩

namespace PseudoInnerProductSpace

/-- A vector pairing to zero with every vector is zero. -/
lemma eq_zero_of_pseudoInner_eq_zero {v : E} (h : ∀ w, pseudoInner 𝕜 v w = 0) : v = 0 :=
  PseudoInnerProductSpace.pseudoInner_nondegenerate v h

/-- A vector to which every vector pairs to zero is zero. -/
lemma eq_zero_of_pseudoInner_right_eq_zero {w : E} (h : ∀ v, pseudoInner 𝕜 v w = 0) : w = 0 :=
  eq_zero_of_pseudoInner_eq_zero fun v ↦ pseudoInner_eq_zero_symm.mp (h v)

lemma injective_pseudoInnerSL :
    Function.Injective (pseudoInnerSL : E →L⋆[𝕜] StrongDual 𝕜 E) :=
  fun _ _ h ↦ ext_pseudoInner_right fun w ↦ congr($h w)

/-! ### Sesquilinear and bilinear forms -/

/-- The form is Hermitian, in the sense of Mathlib's sesquilinear forms. -/
lemma isSymm_toLinearMap₁₂ :
    (pseudoInnerSL : E →L⋆[𝕜] E →L[𝕜] 𝕜).toLinearMap₁₂.IsSymm :=
  ⟨fun v w ↦ PseudoInnerProductSpace.pseudoInner_conj_symm w v⟩

lemma separatingLeft_toLinearMap₁₂ :
    (pseudoInnerSL : E →L⋆[𝕜] E →L[𝕜] 𝕜).toLinearMap₁₂.SeparatingLeft :=
  fun v ↦ PseudoInnerProductSpace.pseudoInner_nondegenerate (𝕜 := 𝕜) v

lemma separatingRight_toLinearMap₁₂ :
    (pseudoInnerSL : E →L⋆[𝕜] E →L[𝕜] 𝕜).toLinearMap₁₂.SeparatingRight :=
  fun w hw ↦ eq_zero_of_pseudoInner_right_eq_zero (𝕜 := 𝕜) (w := w) hw

/-- The form is nondegenerate, in the sense of Mathlib's sesquilinear forms. -/
lemma nondegenerate_toLinearMap₁₂ :
    (pseudoInnerSL : E →L⋆[𝕜] E →L[𝕜] 𝕜).toLinearMap₁₂.Nondegenerate :=
  ⟨separatingLeft_toLinearMap₁₂, separatingRight_toLinearMap₁₂⟩

section Real

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [PseudoInnerProductSpace ℝ F]

/-- Over `ℝ` the form is a symmetric bilinear form. -/
lemma isSymm_toBilinForm : (pseudoInnerSL : F →L[ℝ] F →L[ℝ] ℝ).toBilinForm.IsSymm :=
  ⟨fun v w ↦ real_pseudoInner_comm w v⟩

/-- Over `ℝ` the form is a nondegenerate bilinear form. -/
lemma nondegenerate_toBilinForm :
    (pseudoInnerSL : F →L[ℝ] F →L[ℝ] ℝ).toBilinForm.Nondegenerate :=
  ⟨fun _ hv ↦ eq_zero_of_pseudoInner_eq_zero hv, fun _ hw ↦ eq_zero_of_pseudoInner_right_eq_zero hw⟩

end Real

end PseudoInnerProductSpace

end NormedField

/-! ### Scalars `ℝ` or `ℂ` -/

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [PseudoInnerProductSpace 𝕜 E]

lemma pseudoInner_self_im (v : E) : RCLike.im (pseudoInner 𝕜 v v) = 0 :=
  RCLike.conj_eq_iff_im.mp (pseudoInner_self_conj v)

lemma pseudoInner_self_ofReal_re (v : E) :
    (RCLike.re (pseudoInner 𝕜 v v) : 𝕜) = pseudoInner 𝕜 v v :=
  RCLike.conj_eq_iff_re.mp (pseudoInner_self_conj v)

end RCLike

/-! ### Inner product spaces -/

section InnerProductSpace

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- An inner product space is a pseudo-inner product space, whose form is the inner product. -/
noncomputable instance (priority := 100) InnerProductSpace.toPseudoInnerProductSpace :
    PseudoInnerProductSpace 𝕜 F where
  pseudoInnerSL := innerSL 𝕜
  pseudoInner_conj_symm := inner_conj_symm
  pseudoInner_nondegenerate v h := inner_self_eq_zero.mp (h v)

@[simp]
lemma pseudoInner_eq_inner (v w : F) : pseudoInner 𝕜 v w = inner 𝕜 v w :=
  rfl

@[simp]
lemma PseudoInnerProductSpace.pseudoInnerSL_eq_innerSL :
    (pseudoInnerSL : F →L⋆[𝕜] F →L[𝕜] 𝕜) = innerSL 𝕜 :=
  rfl

end InnerProductSpace

namespace PseudoInnerProductSpace

/-! ### The opposite form -/

section Neg

variable {𝕜 E : Type*} [NormedField 𝕜] [StarRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

variable (𝕜 E) in
/-- The opposite form `-pseudoInner 𝕜`: the same metric in the opposite sign convention. -/
abbrev neg [PseudoInnerProductSpace 𝕜 E] : PseudoInnerProductSpace 𝕜 E where
  pseudoInnerSL := -pseudoInnerSL
  pseudoInner_conj_symm v w := by simp
  pseudoInner_nondegenerate v h := ext_pseudoInner_right (𝕜 := 𝕜) fun w ↦ by simpa using h w

@[simp]
lemma pseudoInner_neg [PseudoInnerProductSpace 𝕜 E] (v w : E) :
    (letI := neg 𝕜 E; pseudoInner 𝕜 v w) = -pseudoInner 𝕜 v w :=
  rfl

end Neg

end PseudoInnerProductSpace
