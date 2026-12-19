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

* `PseudoInnerProductSpace 𝕜 E`: the form `pseudoInnerSL 𝕜 : E →L⋆[𝕜] E →L[𝕜] 𝕜`, a continuous
  conjugate-linear map into the strong dual, with conjugate symmetry and nondegeneracy.
* `pseudoInner 𝕜 v w`: the form evaluated at `v` and `w`, conjugate-linear in `v`.
* `InnerProductSpace.toPseudoInnerProductSpace`: an inner product space is a pseudo-inner product
  space, with `pseudoInner 𝕜 = inner 𝕜` by `rfl`.
* `PseudoInnerProductSpace.neg`: the opposite form.
* `PseudoInnerProductSpace.induced`: the form pulled back along a continuous linear map, when the
  pulled-back form is nondegenerate.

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
* `PseudoInnerProductSpace.t2Space`: a pseudo-inner product space is Hausdorff.
* `continuous_pseudoInner`: on a normed space the form is jointly continuous.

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
carries the Euclidean one, belongs on a type synonym. On the fibres of a vector bundle the form is
meant to come from data on the bundle, as the inner products of `Bundle.RiemannianBundle` do.

Nondegeneracy is weak: `v ↦ pseudoInner 𝕜 v ·` is injective. This is the nondegeneracy of an
inner product on a space which need not be complete. Surjectivity onto `StrongDual 𝕜 E` holds in
finite dimension, whatever the topology (`PseudoInnerProductSpace.surjective_pseudoInnerSL`), and,
for inner products on complete spaces, by the Fréchet–Riesz theorem (`InnerProductSpace.toDual`);
it is not part of the definition.

No compatibility of the topology with the vector space operations is assumed: results which need
it assume it. The scalars are a normed field because the strong topology on `StrongDual 𝕜 E` is
defined over one; the involution is the star operation of `𝕜`, trivial on `ℝ`.

The form is continuous in its second argument, and its curried form `pseudoInnerSL 𝕜` is continuous
into the strong dual: this is hypocontinuity in the sense of
`ContinuousLinearMap.continuous_of_continuous_uncurry`, which is weaker in general than joint
continuity. Joint continuity is not part of the definition; it holds when `E` is a normed space
(`continuous_pseudoInner`). The form is continuous in its first argument when the involution of `𝕜`
is continuous (`continuous_pseudoInner_left`), or when scalar multiplication on `E` is continuous,
as on a topological vector space (`continuous_pseudoInner_left_of_continuousSMul`); in the second
case the involution is continuous anyway, unless `E` is trivial
(`PseudoInnerProductSpace.continuousStar_of_continuousSMul`). Points are always separated by the
continuous functionals `pseudoInner 𝕜 v ·`, so `E` is Hausdorff (`PseudoInnerProductSpace.t2Space`).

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

open ComplexConjugate Filter Module Topology

/-! ### The class -/

/-- A *pseudo-inner product space* is a vector space `E` with a topology, over a normed field `𝕜`
with an involution, together with a continuous conjugate-symmetric form `pseudoInnerSL 𝕜` which is
nondegenerate. No positivity is required. -/
class PseudoInnerProductSpace (𝕜 E : Type*) [NormedField 𝕜] [StarRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] where
  /-- The form, as a continuous map, conjugate-linear in its first argument, into the dual. -/
  pseudoInnerSL (𝕜) : E →L⋆[𝕜] E →L[𝕜] 𝕜
  /-- The form is conjugate-symmetric. -/
  protected pseudoInner_conj_symm (v w : E) : conj (pseudoInnerSL w v) = pseudoInnerSL v w
  /-- The form is nondegenerate: only `0` is orthogonal to every vector. -/
  protected pseudoInner_nondegenerate (v : E) : (∀ w, pseudoInnerSL v w = 0) → v = 0

export PseudoInnerProductSpace (pseudoInnerSL)

section NormedField

variable {𝕜 E : Type*} [NormedField 𝕜] [StarRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- A pseudo-inner product space structure is determined by the values of its form. -/
@[ext]
lemma PseudoInnerProductSpace.ext {g g' : PseudoInnerProductSpace 𝕜 E}
    (h : ∀ v w, g.pseudoInnerSL v w = g'.pseudoInnerSL v w) : g = g' := by
  cases g
  cases g'
  congr
  ext v w
  exact h v w

variable (𝕜) in
/-- The pseudo-inner product of `v` and `w`, conjugate-linear in `v` and linear in `w`. -/
def pseudoInner [PseudoInnerProductSpace 𝕜 E] (v w : E) : 𝕜 :=
  pseudoInnerSL 𝕜 v w

/-! ### Algebraic identities -/

variable [PseudoInnerProductSpace 𝕜 E]

@[simp]
lemma PseudoInnerProductSpace.pseudoInnerSL_apply_apply (v w : E) :
    pseudoInnerSL 𝕜 v w = pseudoInner 𝕜 v w :=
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

/-- With a trivial involution, as over `ℝ`, the form is linear in its first argument. -/
lemma pseudoInner_smul_left_of_trivialStar [TrivialStar 𝕜] (v w : E) (r : 𝕜) :
    pseudoInner 𝕜 (r • v) w = r * pseudoInner 𝕜 v w := by
  rw [pseudoInner_smul_left, conj_trivial]

lemma sum_pseudoInner {ι : Type*} (s : Finset ι) (f : ι → E) (w : E) :
    pseudoInner 𝕜 (∑ i ∈ s, f i) w = ∑ i ∈ s, pseudoInner 𝕜 (f i) w := by
  simp only [pseudoInner, map_sum, sum_apply]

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

/-- Expand `pseudoInner 𝕜 (u + v) (u + v)` for a trivial involution, as over `ℝ`: the form is
recovered from its squares. -/
lemma pseudoInner_add_add_self_of_trivialStar [TrivialStar 𝕜] (u v : E) :
    pseudoInner 𝕜 (u + v) (u + v) =
      pseudoInner 𝕜 u u + 2 * pseudoInner 𝕜 u v + pseudoInner 𝕜 v v := by
  rw [pseudoInner_add_add_self, pseudoInner_comm u v]
  ring

/-- Expand `pseudoInner 𝕜 (u - v) (u - v)` for a trivial involution, as over `ℝ`. -/
lemma pseudoInner_sub_sub_self_of_trivialStar [TrivialStar 𝕜] (u v : E) :
    pseudoInner 𝕜 (u - v) (u - v) =
      pseudoInner 𝕜 u u - 2 * pseudoInner 𝕜 u v + pseudoInner 𝕜 v v := by
  rw [pseudoInner_sub_sub_self, pseudoInner_comm u v]
  ring

variable (𝕜) in
lemma ext_pseudoInner_right {u v : E} (h : ∀ w, pseudoInner 𝕜 u w = pseudoInner 𝕜 v w) :
    u = v :=
  sub_eq_zero.mp <| PseudoInnerProductSpace.pseudoInner_nondegenerate (𝕜 := 𝕜) _ fun w ↦ by
    rw [PseudoInnerProductSpace.pseudoInnerSL_apply_apply, pseudoInner_sub_left, h w, sub_self]

variable (𝕜) in
lemma ext_pseudoInner_left {u v : E} (h : ∀ w, pseudoInner 𝕜 w u = pseudoInner 𝕜 w v) :
    u = v :=
  ext_pseudoInner_right 𝕜 fun w ↦ by rw [← pseudoInner_conj_symm, h, pseudoInner_conj_symm]

variable (𝕜) in
lemma ext_iff_pseudoInner_left {u v : E} :
    u = v ↔ ∀ w, pseudoInner 𝕜 w u = pseudoInner 𝕜 w v :=
  ⟨fun h _ ↦ h ▸ rfl, ext_pseudoInner_left 𝕜⟩

variable (𝕜) in
lemma ext_iff_pseudoInner_right {u v : E} :
    u = v ↔ ∀ w, pseudoInner 𝕜 u w = pseudoInner 𝕜 v w :=
  ⟨fun h _ ↦ h ▸ rfl, ext_pseudoInner_right 𝕜⟩

namespace PseudoInnerProductSpace

variable (𝕜) in
/-- A vector in the left slot which pairs to zero with every vector is zero. -/
lemma eq_zero_of_pseudoInner_left_eq_zero {v : E} (h : ∀ w, pseudoInner 𝕜 v w = 0) : v = 0 :=
  PseudoInnerProductSpace.pseudoInner_nondegenerate v h

variable (𝕜) in
/-- A vector in the right slot to which every vector pairs to zero is zero. -/
lemma eq_zero_of_pseudoInner_right_eq_zero {w : E} (h : ∀ v, pseudoInner 𝕜 v w = 0) : w = 0 :=
  eq_zero_of_pseudoInner_left_eq_zero 𝕜 fun v ↦ pseudoInner_eq_zero_symm.mp (h v)

lemma injective_pseudoInnerSL : Function.Injective (pseudoInnerSL 𝕜 (E := E)) :=
  fun _ _ h ↦ ext_pseudoInner_right 𝕜 fun w ↦ congr($h w)

/-! ### Sesquilinear and bilinear forms -/

/-- The form is Hermitian, in the sense of Mathlib's sesquilinear forms. -/
lemma isSymm_toLinearMap₁₂ : (pseudoInnerSL 𝕜 (E := E)).toLinearMap₁₂.IsSymm :=
  ⟨fun v w ↦ PseudoInnerProductSpace.pseudoInner_conj_symm w v⟩

lemma separatingLeft_toLinearMap₁₂ : (pseudoInnerSL 𝕜 (E := E)).toLinearMap₁₂.SeparatingLeft :=
  PseudoInnerProductSpace.pseudoInner_nondegenerate

lemma separatingRight_toLinearMap₁₂ :
    (pseudoInnerSL 𝕜 (E := E)).toLinearMap₁₂.SeparatingRight :=
  fun _ ↦ eq_zero_of_pseudoInner_right_eq_zero 𝕜

/-- The form is nondegenerate, in the sense of Mathlib's sesquilinear forms. -/
lemma nondegenerate_toLinearMap₁₂ : (pseudoInnerSL 𝕜 (E := E)).toLinearMap₁₂.Nondegenerate :=
  ⟨separatingLeft_toLinearMap₁₂, separatingRight_toLinearMap₁₂⟩

section Real

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [PseudoInnerProductSpace ℝ F]

/-- Over `ℝ` the form is a symmetric bilinear form. -/
lemma isSymm_toBilinForm : (pseudoInnerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).toBilinForm.IsSymm :=
  ⟨fun v w ↦ pseudoInner_comm w v⟩

/-- Over `ℝ` the form is a nondegenerate bilinear form. -/
lemma nondegenerate_toBilinForm : (pseudoInnerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).toBilinForm.Nondegenerate :=
  ⟨fun _ ↦ eq_zero_of_pseudoInner_left_eq_zero ℝ, fun _ ↦ eq_zero_of_pseudoInner_right_eq_zero ℝ⟩

end Real

end PseudoInnerProductSpace

/-! ### Continuity -/

@[fun_prop]
lemma continuous_pseudoInner_right (v : E) : Continuous (pseudoInner 𝕜 v) :=
  (pseudoInnerSL 𝕜 v).continuous

@[fun_prop]
lemma continuous_pseudoInner_left [ContinuousStar 𝕜] (w : E) :
    Continuous fun v ↦ pseudoInner 𝕜 v w :=
  (continuous_star.comp (continuous_pseudoInner_right w)).congr fun v ↦ pseudoInner_conj_symm v w

/-- The form is continuous in its first argument when scalar multiplication on `E` is continuous,
whatever the involution: evaluation at `w` is continuous on the strong dual. -/
@[fun_prop]
lemma continuous_pseudoInner_left_of_continuousSMul [ContinuousSMul 𝕜 E] (w : E) :
    Continuous fun v ↦ pseudoInner 𝕜 v w :=
  (continuous_eval_const w).comp (pseudoInnerSL 𝕜).continuous

variable (E) in
/-- On a nonzero pseudo-inner product space with continuous scalar multiplication the involution
of `𝕜` is continuous: `star t` is `pseudoInner 𝕜 (t • v) w / pseudoInner 𝕜 v w` whenever
`pseudoInner 𝕜 v w ≠ 0`. -/
lemma PseudoInnerProductSpace.continuousStar_of_continuousSMul [ContinuousSMul 𝕜 E]
    [Nontrivial E] : ContinuousStar 𝕜 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨w, hw⟩ := not_forall.mp (mt (eq_zero_of_pseudoInner_left_eq_zero 𝕜) hv)
  have hc : Continuous fun t : 𝕜 ↦ pseudoInner 𝕜 (t • v) w * (pseudoInner 𝕜 v w)⁻¹ := by
    fun_prop
  refine ⟨hc.congr fun t ↦ ?_⟩
  rw [pseudoInner_smul_left, mul_assoc, mul_inv_cancel₀ hw, mul_one, starRingEnd_apply]

end NormedField

/-- A pseudo-inner product space is Hausdorff: the continuous functionals `pseudoInner 𝕜 v ·`
separate its points. This is not an instance, since `T2Space E` does not determine `𝕜`. -/
lemma PseudoInnerProductSpace.t2Space (𝕜 E : Type*) [NormedField 𝕜] [StarRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PseudoInnerProductSpace 𝕜 E] :
    T2Space E :=
  .of_injective_continuous (f := fun v w ↦ pseudoInner 𝕜 w v)
    (fun _ _ h ↦ ext_pseudoInner_left 𝕜 (congr_fun h)) (continuous_pi continuous_pseudoInner_right)

section Normed

variable {𝕜 F α : Type*} [NontriviallyNormedField 𝕜] [StarRing 𝕜] [SeminormedAddCommGroup F]
  [NormedSpace 𝕜 F] [PseudoInnerProductSpace 𝕜 F]

/-- On a normed space the form is jointly continuous. -/
lemma continuous_pseudoInner : Continuous fun p : F × F ↦ pseudoInner 𝕜 p.1 p.2 :=
  ((pseudoInnerSL 𝕜).continuous.comp continuous_fst).clm_apply continuous_snd

lemma Filter.Tendsto.pseudoInner {f g : α → F} {l : Filter α} {x y : F}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun t ↦ pseudoInner 𝕜 (f t) (g t)) l (𝓝 (pseudoInner 𝕜 x y)) :=
  (continuous_pseudoInner.tendsto _).comp (hf.prodMk_nhds hg)

variable [TopologicalSpace α] {f g : α → F} {x : α} {s : Set α}

lemma ContinuousWithinAt.pseudoInner (hf : ContinuousWithinAt f s x)
    (hg : ContinuousWithinAt g s x) :
    ContinuousWithinAt (fun t ↦ pseudoInner 𝕜 (f t) (g t)) s x :=
  Filter.Tendsto.pseudoInner hf hg

@[fun_prop]
lemma ContinuousAt.pseudoInner (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun t ↦ pseudoInner 𝕜 (f t) (g t)) x :=
  Filter.Tendsto.pseudoInner hf hg

@[fun_prop]
lemma ContinuousOn.pseudoInner (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ pseudoInner 𝕜 (f t) (g t)) s :=
  fun x hx ↦ (hf x hx).pseudoInner (hg x hx)

@[fun_prop]
lemma Continuous.pseudoInner (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t ↦ pseudoInner 𝕜 (f t) (g t) :=
  continuous_pseudoInner.comp (hf.prodMk hg)

end Normed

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

-- See note [lower instance priority]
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
lemma PseudoInnerProductSpace.pseudoInnerSL_eq_innerSL : pseudoInnerSL 𝕜 (E := F) = innerSL 𝕜 :=
  rfl

end InnerProductSpace

namespace PseudoInnerProductSpace

variable {𝕜 E F : Type*} [NormedField 𝕜] [StarRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-! ### The opposite form -/

variable (𝕜 E) in
/-- The opposite form `-pseudoInner 𝕜`: the same metric in the opposite sign convention.

See {library_note}`reducible non-instances`. -/
abbrev neg [PseudoInnerProductSpace 𝕜 E] : PseudoInnerProductSpace 𝕜 E where
  pseudoInnerSL := -pseudoInnerSL 𝕜
  pseudoInner_conj_symm v w := by simp
  pseudoInner_nondegenerate v h := eq_zero_of_pseudoInner_left_eq_zero 𝕜 fun w ↦ by
    simpa using h w

@[simp]
lemma pseudoInner_neg [PseudoInnerProductSpace 𝕜 E] (v w : E) :
    (letI := neg 𝕜 E; pseudoInner 𝕜 v w) = -pseudoInner 𝕜 v w :=
  rfl

@[simp]
lemma pseudoInnerSL_neg [PseudoInnerProductSpace 𝕜 E] :
    (letI := neg 𝕜 E; pseudoInnerSL 𝕜 (E := E)) = -pseudoInnerSL 𝕜 :=
  rfl

/-! ### Pullback -/

/-- Along an injective continuous linear map with dense range, such as a continuous linear
equivalence or the inclusion of a dense subspace, the pulled-back form is nondegenerate: this is
the hypothesis of `PseudoInnerProductSpace.induced`. -/
lemma nondegenerate_of_injective_of_denseRange [PseudoInnerProductSpace 𝕜 E] {G : Type*}
    [FunLike G F E] [ContinuousLinearMapClass G 𝕜 F E] (f : G) (hf : Function.Injective f)
    (hf' : DenseRange f) (v : F) (h : ∀ w, pseudoInner 𝕜 (f v) (f w) = 0) : v = 0 :=
  hf <| (eq_zero_of_pseudoInner_left_eq_zero 𝕜 fun w ↦
    congr_fun (hf'.equalizer (continuous_pseudoInner_right (f v)) continuous_const
      (funext h)) w).trans (map_zero f).symm

/-- The form pulled back along a continuous linear map `f`, when the pulled-back form is
nondegenerate: for instance along an injective map with dense range
(`nondegenerate_of_injective_of_denseRange`), or along the inclusion of a subspace on which the
form is nondegenerate. Dense range is not necessary: on `ℝ × ℝ` with the form
`x.2 * y.1 + x.1 * y.2`, the diagonal `t ↦ (t, t)` does not have dense range, yet the pulled-back
form `2 * t * s` is nondegenerate.

See {library_note}`reducible non-instances`. -/
abbrev induced [PseudoInnerProductSpace 𝕜 E] {G : Type*} [FunLike G F E]
    [ContinuousLinearMapClass G 𝕜 F E] (f : G)
    (hf : ∀ v, (∀ w, pseudoInner 𝕜 (f v) (f w) = 0) → v = 0) : PseudoInnerProductSpace 𝕜 F where
  pseudoInnerSL :=
    let g : F →L[𝕜] E := ⟨LinearMap.ofClass f, map_continuous f⟩
    ((ContinuousLinearMap.precomp 𝕜 g).comp (pseudoInnerSL 𝕜)).comp g
  pseudoInner_conj_symm v w := pseudoInner_conj_symm (f v) (f w)
  pseudoInner_nondegenerate := hf

@[simp]
lemma pseudoInner_induced [PseudoInnerProductSpace 𝕜 E] {G : Type*} [FunLike G F E]
    [ContinuousLinearMapClass G 𝕜 F E] (f : G)
    (hf : ∀ v, (∀ w, pseudoInner 𝕜 (f v) (f w) = 0) → v = 0) (v w : F) :
    (letI := induced f hf; pseudoInner 𝕜 v w) = pseudoInner 𝕜 (f v) (f w) :=
  rfl

end PseudoInnerProductSpace
