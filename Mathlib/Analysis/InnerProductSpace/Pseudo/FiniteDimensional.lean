/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Pseudo.Basic

/-!
# Finite-dimensional pseudo-inner product spaces

In finite dimension a pseudo-inner product is strongly nondegenerate: every continuous linear
functional is `pseudoInner 𝕜 v ·` for some `v`, whatever the topology of `E`. When `E` is a
topological vector space over a complete field, `v ↦ pseudoInner 𝕜 v ·` is a continuous
conjugate-linear equivalence onto the dual, the musical isomorphism `♭`. No separation axiom is
assumed for it: a pseudo-inner product space is Hausdorff anyway
(`PseudoInnerProductSpace.t2Space`). On an inner product space `♭` is the Fréchet–Riesz equivalence
`InnerProductSpace.toDual`. Conversely, on a Hausdorff topological vector space every Hermitian
sesquilinear form with trivial kernel is continuous and defines a pseudo-inner product.

## Main definitions

* `PseudoInnerProductSpace.ofSesqForm`: the pseudo-inner product of a Hermitian sesquilinear form
  with trivial left kernel.
* `PseudoInnerProductSpace.flatEquiv`: the musical isomorphism `v ↦ pseudoInner 𝕜 v ·` from `E`
  onto `StrongDual 𝕜 E`.

## Main statements

* `PseudoInnerProductSpace.surjective_pseudoInnerSL`: every continuous linear functional is
  `pseudoInner 𝕜 v ·`, for a vector `v` which is unique by
  `PseudoInnerProductSpace.injective_pseudoInnerSL`.
* `PseudoInnerProductSpace.ofSesqForm_toLinearMap₁₂`: every pseudo-inner product is `ofSesqForm`
  of its sesquilinear form.
* `PseudoInnerProductSpace.flatEquiv_eq_toDual`: on an inner product space `flatEquiv` is
  `InnerProductSpace.toDual`.

## Tags

pseudo-inner product, musical isomorphism, nondegenerate Hermitian form
-/

@[expose] public section

open ComplexConjugate Module

namespace PseudoInnerProductSpace

/-! ### Strong nondegeneracy -/

section NormedField

variable {𝕜 E : Type*} [NormedField 𝕜] [StarRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [PseudoInnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- In finite dimension every continuous linear functional is `pseudoInner 𝕜 v ·` for some `v`,
unique by `injective_pseudoInnerSL`. No compatibility of the topology with the vector space
operations is needed. -/
lemma surjective_pseudoInnerSL : Function.Surjective (pseudoInnerSL 𝕜 (E := E)) := by
  let ι : StrongDual 𝕜 E →ₗ[𝕜] Module.Dual 𝕜 E := ContinuousLinearMap.coeLM 𝕜
  have hι : Function.Injective ι := ContinuousLinearMap.coe_injective
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 E) := .of_injective ι hι
  let φ : E →ₗ⋆[𝕜] StrongDual 𝕜 E := (pseudoInnerSL 𝕜).toLinearMap
  let e := LinearEquiv.ofInjective φ injective_pseudoInnerSL
  have hrank := lift_rank_eq_of_equiv_equiv (starRingEnd 𝕜) e.toAddEquiv
    (starRingAut (R := 𝕜)).bijective fun r v ↦ map_smulₛₗ e r v
  rw [← finrank_eq_rank, ← finrank_eq_rank, Cardinal.lift_natCast, Cardinal.lift_natCast,
    Nat.cast_inj] at hrank
  have hle : finrank 𝕜 (StrongDual 𝕜 E) ≤ finrank 𝕜 E :=
    (LinearMap.finrank_le_finrank_of_injective hι).trans Subspace.dual_finrank_eq.le
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (hle.trans hrank.le)))

lemma bijective_pseudoInnerSL : Function.Bijective (pseudoInnerSL 𝕜 (E := E)) :=
  ⟨injective_pseudoInnerSL, surjective_pseudoInnerSL⟩

end NormedField

/-! ### Construction from a sesquilinear form -/

section OfSesqForm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [StarRing 𝕜] [ContinuousStar 𝕜]
  [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]

/-- The pseudo-inner product given by a Hermitian sesquilinear form with trivial left kernel on a
finite-dimensional Hausdorff space, where continuity is automatic. Over `ℝ` the form is a symmetric
bilinear form.

See {library_note}`reducible non-instances`. -/
abbrev ofSesqForm [T2Space E] (B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜) (hB : B.IsSymm) (hB' : B.SeparatingLeft) :
    PseudoInnerProductSpace 𝕜 E where
  pseudoInnerSL :=
    { toLinearMap := LinearMap.toContinuousLinearMap.toLinearMap.comp B
      cont := by
        have := isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := E)
        exact IsModuleTopology.continuous_of_linearMapₛₗ
          (continuous_star : Continuous (starRingEnd 𝕜)) _ }
  pseudoInner_conj_symm v w := hB.eq w v
  pseudoInner_nondegenerate := hB'

@[simp]
lemma pseudoInner_ofSesqForm [T2Space E] (B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜) (hB : B.IsSymm)
    (hB' : B.SeparatingLeft) (v w : E) :
    (letI := ofSesqForm B hB hB'; pseudoInner 𝕜 v w) = B v w :=
  rfl

/-- In finite dimension every pseudo-inner product is `ofSesqForm` of its sesquilinear form. -/
lemma ofSesqForm_toLinearMap₁₂ [g : PseudoInnerProductSpace 𝕜 E] :
    haveI := t2Space 𝕜 E
    ofSesqForm (pseudoInnerSL 𝕜).toLinearMap₁₂ isSymm_toLinearMap₁₂
      separatingLeft_toLinearMap₁₂ = g :=
  ext fun _ _ ↦ rfl

end OfSesqForm

/-! ### Musical isomorphisms -/

section Musical

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [StarRing 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E] [PseudoInnerProductSpace 𝕜 E]

variable (𝕜 E) in
/-- The musical isomorphism `♭ : v ↦ pseudoInner 𝕜 v ·` from `E` onto its dual. It is
conjugate-linear, and its inverse `♯` raises indices. The involution of `𝕜` need not be assumed
continuous: unless `E` is trivial, it is (`continuousStar_of_continuousSMul`). -/
noncomputable def flatEquiv : E ≃L⋆[𝕜] StrongDual 𝕜 E :=
  let e : E ≃ₗ⋆[𝕜] StrongDual 𝕜 E :=
    .ofBijective (pseudoInnerSL 𝕜).toLinearMap bijective_pseudoInnerSL
  { e with
    continuous_toFun := (pseudoInnerSL 𝕜).continuous
    continuous_invFun := by
      obtain _ | _ := subsingleton_or_nontrivial E
      · exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
      · have := continuousStar_of_continuousSMul (𝕜 := 𝕜) E
        have := isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := StrongDual 𝕜 E)
        exact IsModuleTopology.continuous_of_linearMapₛₗ
          (continuous_star : Continuous (starRingEnd 𝕜)) e.symm.toLinearMap }

@[simp]
lemma flatEquiv_apply (v : E) : flatEquiv 𝕜 E v = pseudoInnerSL 𝕜 v :=
  rfl

lemma flatEquiv_apply_apply (v w : E) : flatEquiv 𝕜 E v w = pseudoInner 𝕜 v w :=
  rfl

@[simp]
lemma flatEquiv_symm_pseudoInnerSL (v : E) : (flatEquiv 𝕜 E).symm (pseudoInnerSL 𝕜 v) = v :=
  (flatEquiv 𝕜 E).symm_apply_apply v

@[simp]
lemma pseudoInnerSL_flatEquiv_symm (η : StrongDual 𝕜 E) :
    pseudoInnerSL 𝕜 ((flatEquiv 𝕜 E).symm η) = η :=
  (flatEquiv 𝕜 E).apply_symm_apply η

@[simp]
lemma pseudoInner_flatEquiv_symm_left (η : StrongDual 𝕜 E) (v : E) :
    pseudoInner 𝕜 ((flatEquiv 𝕜 E).symm η) v = η v := by
  rw [← flatEquiv_apply_apply, ContinuousLinearEquiv.apply_symm_apply]

@[simp]
lemma pseudoInner_flatEquiv_symm_right (η : StrongDual 𝕜 E) (v : E) :
    pseudoInner 𝕜 v ((flatEquiv 𝕜 E).symm η) = conj (η v) := by
  rw [← pseudoInner_conj_symm, pseudoInner_flatEquiv_symm_left]

end Musical

/-! ### Inner product spaces -/

section InnerProductSpace

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

/-- On a finite-dimensional inner product space the musical isomorphism is the Fréchet–Riesz
equivalence `InnerProductSpace.toDual`. So `simp` rewrites `flatEquiv 𝕜 F v` to
`InnerProductSpace.toDual 𝕜 F v`, which is `innerSL 𝕜 v` by `InnerProductSpace.toDual_apply`. -/
@[simp]
lemma flatEquiv_eq_toDual :
    haveI := FiniteDimensional.completeSpace 𝕜 F
    flatEquiv 𝕜 F = (InnerProductSpace.toDual 𝕜 F).toContinuousLinearEquiv := by
  ext v w
  simp

end InnerProductSpace

end PseudoInnerProductSpace
