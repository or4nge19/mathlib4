module
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Tests for pseudo-Riemannian bundles

A Riemannian bundle is a pseudo-Riemannian bundle for the forms given by its inner products, and
the pairing lemmas apply to these inner products. On a tangent bundle whose fibers carry a family
of pseudo-inner products, instance search finds the lower orders of smoothness and fails quickly
on higher ones. The trivial bundles, with a definite or an indefinite form, and the tangent bundle
of a vector space with a pseudo-inner product are pseudo-Riemannian. A bundle structure defined by a
continuous or a smooth metric is found to be continuous.
-/

open Bundle
open scoped ContDiff Manifold

section Riemannian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/--
error: failed to synthesize
  IsContinuousPseudoRiemannianBundle E fun x => TangentSpace I x

Hint: Additional diagnostic information may be available using the
`set_option diagnostics true` command.
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 1000 in -- uses about 500 as of 2026-12-19
#synth IsContinuousPseudoRiemannianBundle E (fun x : M ↦ TangentSpace I x)

section Smooth

variable [IsContMDiffPseudoRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The pairing lemmas give the smoothness of inner products. -/
example {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (fun x ↦ inner ℝ (X x) (Y x)) :=
  hX.pseudoInner_bundle hY

/-- Unlike `MDifferentiable.inner_bundle`, `MDifferentiable.pseudoInner_bundle` has no instance
argument for the norms on the fibers, and applies to tangent spaces without the workaround of
`MDifferentiable.inner_bundle'` for lean4#14949. -/
example {X Y : Π x : M, TangentSpace I x} (hX : MDiff (T% X)) (hY : MDiff (T% Y)) :
    MDiff (fun x ↦ inner ℝ (X x) (Y x)) := by
  fail_if_success exact hX.inner_bundle hY
  exact hX.pseudoInner_bundle hY

/-- A `C^∞` Riemannian bundle is continuous. -/
example : IsContinuousPseudoRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffPseudoRiemannianBundle.isContinuousPseudoRiemannianBundle (IB := I) (n := ∞) ‹_›

end Smooth

/-- The pairing lemmas give the continuity of inner products. -/
example [IsContinuousPseudoRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {X Y : Π x : M, TangentSpace I x} (hX : Continuous (T% X)) (hY : Continuous (T% Y)) :
    Continuous (fun x ↦ inner ℝ (X x) (Y x)) :=
  hX.pseudoInner_bundle hY

/-! The deprecated names unfold to the pseudo-Riemannian classes. -/

section Deprecated

set_option linter.deprecated false

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

set_option maxHeartbeats 1000 in -- uses about 290 as of 2026-12-19
example : IsContMDiffPseudoRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) := inferInstance

set_option maxHeartbeats 1000 in -- uses about 350 as of 2026-12-19
example : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) := inferInstance

example (h : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)) :
    ∃ g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun b ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) b (g b))
      ∧ ∀ (x : M) (v w : TangentSpace I x), inner ℝ v w = g x v w :=
  h.exists_contMDiff

example (h : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)) :
    ∃ g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      Continuous (fun b ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) b (g b))
      ∧ ∀ (x : M) (v w : TangentSpace I x), inner ℝ v w = g x v w :=
  h.exists_continuous

variable {n n' : ℕ∞ω} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

example (h : IsContinuousRiemannianBundle F V) : IsContinuousRiemannianBundle F V :=
  ⟨IsContinuousRiemannianBundle.exists_continuous (self := h)⟩

example [h : IsContMDiffRiemannianBundle I n F V] (hn : n' ≤ n) :
    IsContMDiffRiemannianBundle I n' F V :=
  @IsContMDiffRiemannianBundle.of_le _ _ _ _ _ I n n' _ _ _ F _ _ V _ _ _ _ _ h hn

variable [∀ x, PseudoInnerProductSpace ℝ (V x)]

/-- Lowering the regularity of the inner products still works in the presence of a different
family of pseudo-inner products. -/
example [IsContMDiffRiemannianBundle I n F V] (hn : n' ≤ n) :
    IsContMDiffRiemannianBundle I n' F V :=
  IsContMDiffRiemannianBundle.of_le hn

/-- Select the inner products locally for anonymous construction. -/
example (h : IsContMDiffRiemannianBundle I n F V) : IsContMDiffRiemannianBundle I n F V := by
  let _ : ∀ x, PseudoInnerProductSpace ℝ (V x) :=
    fun x ↦ InnerProductSpace.toPseudoInnerProductSpace
  exact ⟨IsContMDiffRiemannianBundle.exists_contMDiff (self := h)⟩

end Deprecated

end Riemannian

section PseudoRiemannian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

section Smooth

variable [IsContMDiffPseudoRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

set_option maxHeartbeats 1000 in -- uses about 250 as of 2026-12-19
example : IsContMDiffPseudoRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) := inferInstance

example {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (fun x ↦ pseudoInner ℝ (X x) (Y x)) :=
  hX.pseudoInner_bundle hY

example {X Y : Π x : M, TangentSpace I x} (hX : MDiff (T% X)) (hY : MDiff (T% Y)) :
    MDiff (fun x ↦ pseudoInner ℝ (X x) (Y x)) :=
  hX.pseudoInner_bundle hY

end Smooth

section Failure

variable [IsContMDiffPseudoRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/--
error: failed to synthesize
  IsContMDiffPseudoRiemannianBundle I 2 E fun x => TangentSpace I x

Hint: Additional diagnostic information may be available using the
`set_option diagnostics true` command.
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 1000 in -- uses about 260 as of 2026-12-19
#synth IsContMDiffPseudoRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)

end Failure

section Auxiliary

/-! With an auxiliary Riemannian metric on the same fibers, `pseudoInner ℝ` is the local family of
pseudo-inner products. -/

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

example (x : M) (v w : TangentSpace I x) :
    pseudoInner ℝ v w =
      pseudoInnerSL ℝ
        (self := ‹∀ y : M, PseudoInnerProductSpace ℝ (TangentSpace I y)› x) v w :=
  rfl

example [IsContMDiffPseudoRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (fun x ↦ pseudoInnerSL ℝ
      (self := ‹∀ y : M, PseudoInnerProductSpace ℝ (TangentSpace I y)› x) (X x) (Y x)) :=
  hX.pseudoInner_bundle hY

end Auxiliary

end PseudoRiemannian

section Trivial

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]

/-- A trivial bundle whose model fiber has an inner product is Riemannian. -/
example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    IsContMDiffPseudoRiemannianBundle IB ω F (Bundle.Trivial B F) :=
  inferInstance

example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    IsContinuousPseudoRiemannianBundle F (Bundle.Trivial B F) :=
  inferInstance

set_option linter.deprecated false in
example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    IsContMDiffRiemannianBundle IB ω F (Bundle.Trivial B F) :=
  inferInstance

/-- With the opposite of the Euclidean form on `ℝ`, the trivial line bundle is pseudo-Riemannian. -/
example :
    letI := PseudoInnerProductSpace.neg ℝ ℝ
    IsContMDiffPseudoRiemannianBundle IB ω ℝ (Bundle.Trivial B ℝ) :=
  letI := PseudoInnerProductSpace.neg ℝ ℝ
  inferInstance

example :
    letI := PseudoInnerProductSpace.neg ℝ ℝ
    IsContinuousPseudoRiemannianBundle ℝ (Bundle.Trivial B ℝ) :=
  letI := PseudoInnerProductSpace.neg ℝ ℝ
  inferInstance

/-- The form of that bundle is negative definite. -/
example (x : B) (v : Bundle.Trivial B ℝ x) (hv : v ≠ 0) :
    letI := PseudoInnerProductSpace.neg ℝ ℝ
    pseudoInner ℝ v v < 0 :=
  (PseudoInnerProductSpace.pseudoInner_neg v v).trans_lt
    (neg_lt_zero.mpr (real_inner_self_pos.mpr hv))

noncomputable section

open ContinuousLinearMap

local instance : PseudoInnerProductSpace ℝ (ℝ × ℝ) where
  pseudoInnerSL := (fst ℝ ℝ ℝ).smulRight (fst ℝ ℝ ℝ) - (snd ℝ ℝ ℝ).smulRight (snd ℝ ℝ ℝ)
  pseudoInner_conj_symm v w :=
    (by simp [mul_comm] : star (w.1 * v.1 - w.2 * v.2) = v.1 * w.1 - v.2 * w.2)
  pseudoInner_nondegenerate v h := by
    have hv (w : ℝ × ℝ) : v.1 * w.1 - v.2 * w.2 = 0 := h w
    exact Prod.ext (by simpa using hv (1, 0)) (by simpa using hv (0, 1))

-- On a product fiber, instance search can pick the product bundle structures instead of the
-- trivial ones. This limitation is inherited from master. Select the trivial structures locally
-- so both the continuous and the analytic trivial-bundle instances apply.
attribute [local instance high] Bundle.Trivial.topologicalSpace Bundle.Trivial.fiberBundle
  Bundle.Trivial.vectorBundle

example : IsContinuousPseudoRiemannianBundle (ℝ × ℝ) (Bundle.Trivial B (ℝ × ℝ)) :=
  inferInstance

example : IsContMDiffPseudoRiemannianBundle IB ω (ℝ × ℝ) (Bundle.Trivial B (ℝ × ℝ)) :=
  inferInstance

/-- The diagonal of the form takes both signs on every fiber. -/
example (x : B) : ∃ v w : Bundle.Trivial B (ℝ × ℝ) x,
    0 < pseudoInner ℝ v v ∧ pseudoInner ℝ w w < 0 := by
  have h (v w : Bundle.Trivial B (ℝ × ℝ) x) :
      pseudoInner ℝ v w = v.1 * w.1 - v.2 * w.2 := rfl
  refine ⟨(1, 0), (0, 1), ?_⟩
  norm_num [h]

end

end Trivial

section Construction

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The bundle structure defined by a continuous metric is continuous. -/
example (g : ContinuousRiemannianMetric F E) :
    letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
    IsContinuousPseudoRiemannianBundle F E :=
  letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  inferInstance

/-- The bundle structure defined by a `C^n` metric is continuous. -/
example (g : ContMDiffRiemannianMetric IB n F E) :
    letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
    IsContinuousPseudoRiemannianBundle F E :=
  letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  inferInstance

end Construction

section VectorSpace

/-- On a vector space with an inner product, the pseudo-inner products
`pseudoInnerProductSpaceTangentSpaceVectorSpace` on its tangent spaces are the inner products of
its canonical Riemannian metric, but not at instance reducibility: they are not a global
instance. -/
example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : F) :
    pseudoInnerProductSpaceTangentSpaceVectorSpace x =
      InnerProductSpace.toPseudoInnerProductSpace := by
  fail_if_success with_reducible_and_instances rfl
  rfl

attribute [local instance] pseudoInnerProductSpaceTangentSpaceVectorSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [PseudoInnerProductSpace ℝ F]

/-- A vector space with a pseudo-inner product is a pseudo-Riemannian manifold. -/
example :
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, F) 1 F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
  inferInstance

local instance : IsContinuousPseudoRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
  (isContMDiffPseudoRiemannianBundle_tangentSpace (F := F)).isContinuousPseudoRiemannianBundle

example : IsContinuousPseudoRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
  inferInstance

end VectorSpace
