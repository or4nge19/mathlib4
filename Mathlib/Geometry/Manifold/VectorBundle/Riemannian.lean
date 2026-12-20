/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.PseudoRiemannian
public import Mathlib.Topology.VectorBundle.Riemannian

import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # Riemannian vector bundles

Given a vector bundle over a manifold whose fibers are all endowed with a scalar product, we
say that this bundle is Riemannian if the scalar product depends smoothly on the base point.

This property is `[IsContMDiffPseudoRiemannianBundle IB n F E]`, for the pseudo-inner products
`InnerProductSpace.toPseudoInnerProductSpace` on the fibers: see
`Mathlib.Geometry.Manifold.VectorBundle.PseudoRiemannian`. Under this assumption, we show that the
scalar product of two smooth maps into the same fibers of the bundle is a smooth function.

If the fibers of a bundle `E` have a preexisting topology (like the tangent bundle), one cannot
assume additionally `[∀ b, InnerProductSpace ℝ (E b)]` as this would create diamonds. Instead,
use `[RiemannianBundle E]`, which endows the fibers with a scalar product while ensuring that
there is no diamond (for this, the `Bundle` scope should be open). We provide a
constructor for `[RiemannianBundle E]` from a smooth family of metrics, which registers
automatically `[IsContMDiffPseudoRiemannianBundle IB n F E]`.

The following code block is the standard way to say "Let `E` be a smooth vector bundle equipped with
a `C^n` Riemannian structure over a `C^n` manifold `B`":

```
variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : WithTop ℕ∞}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsManifold IB n B] [ContMDiffVectorBundle n F E IB]
  [IsContMDiffPseudoRiemannianBundle IB n F E]
```
-/

@[expose] public section

open Bundle ContinuousLinearMap ENat Bornology

open scoped Manifold ContDiff Topology

section

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n n' : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable (IB n F E) in
/-- A `C^n` Riemannian bundle is a `C^n` pseudo-Riemannian bundle for the pseudo-inner products
supplied by `InnerProductSpace.toPseudoInnerProductSpace`. -/
@[deprecated IsContMDiffPseudoRiemannianBundle +typeChanged (since := "2026-12-19")]
abbrev IsContMDiffRiemannianBundle : Prop := IsContMDiffPseudoRiemannianBundle IB n F E

set_option linter.deprecated false in
@[deprecated IsContMDiffPseudoRiemannianBundle.exists_contMDiff +typeChanged
  (since := "2026-12-19")]
lemma IsContMDiffRiemannianBundle.exists_contMDiff [self : IsContMDiffRiemannianBundle IB n F E] :
    ∃ g : Π (x : B), E x →L[ℝ] E x →L[ℝ] ℝ,
      ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
        (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (g b))
      ∧ ∀ (x : B) (v w : E x), ⟪v, w⟫ = g x v w :=
  IsContMDiffPseudoRiemannianBundle.exists_contMDiff

set_option linter.deprecated false in
@[deprecated IsContMDiffPseudoRiemannianBundle.of_le +typeChanged (since := "2026-12-19")]
lemma IsContMDiffRiemannianBundle.of_le [h : IsContMDiffRiemannianBundle IB n F E] (h' : n' ≤ n) :
    IsContMDiffRiemannianBundle IB n' F E :=
  IsContMDiffPseudoRiemannianBundle.of_le h'

/-- A trivial vector bundle, in which the model fiber has a scalar product,
is a Riemannian bundle. -/
instance {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] :
    IsContMDiffPseudoRiemannianBundle IB n F₁ (Bundle.Trivial B F₁) :=
  Bundle.Trivial.isContMDiffPseudoRiemannianBundle (F₁ := F₁)

section ContMDiff

variable
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsContMDiffPseudoRiemannianBundle IB n F E]
  {b : M → B} {v w : ∀ x, E (b x)} {s : Set M} {x : M}

/-- Given two smooth maps into the same fibers of a Riemannian bundle,
their scalar product is smooth. -/
lemma ContMDiffWithinAt.inner_bundle
    (hv : CMDiffAt[s] n (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : CMDiffAt[s] n (fun m ↦ (w m : TotalSpace F E)) x) :
    CMDiffAt[s] n (fun m ↦ ⟪v m, w m⟫) x :=
  hv.pseudoInner_bundle hw

/-- Given two smooth maps into the same fibers of a Riemannian bundle,
their scalar product is smooth. -/
lemma ContMDiffAt.inner_bundle
    (hv : CMDiffAt n (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : CMDiffAt n (fun m ↦ (w m : TotalSpace F E)) x) :
    CMDiffAt n (fun b ↦ ⟪v b, w b⟫) x :=
  hv.pseudoInner_bundle hw

/-- Given two smooth maps into the same fibers of a Riemannian bundle,
their scalar product is smooth. -/
lemma ContMDiffOn.inner_bundle
    (hv : CMDiff[s] n (fun m ↦ (v m : TotalSpace F E)))
    (hw : CMDiff[s] n (fun m ↦ (w m : TotalSpace F E))) :
    CMDiff[s] n (fun b ↦ ⟪v b, w b⟫) :=
  hv.pseudoInner_bundle hw

/-- Given two smooth maps into the same fibers of a Riemannian bundle,
their scalar product is smooth. -/
lemma ContMDiff.inner_bundle
    (hv : CMDiff n (fun m ↦ (v m : TotalSpace F E)))
    (hw : CMDiff n (fun m ↦ (w m : TotalSpace F E))) :
    CMDiff n (fun b ↦ ⟪v b, w b⟫) :=
  hv.pseudoInner_bundle hw

end ContMDiff

section MDifferentiable

variable
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsContMDiffPseudoRiemannianBundle IB 1 F E]
  {b : M → B} {v w : ∀ x, E (b x)} {s : Set M} {x : M}

/-- Given two differentiable maps into the same fibers of a Riemannian bundle,
their scalar product is differentiable. -/
lemma MDifferentiableWithinAt.inner_bundle
    (hv : MDiffAt[s] (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : MDiffAt[s] (fun m ↦ (w m : TotalSpace F E)) x) :
    MDiffAt[s] (fun m ↦ ⟪v m, w m⟫) x :=
  hv.pseudoInner_bundle hw

/-- Given two differentiable maps into the same fibers of a Riemannian bundle,
their scalar product is differentiable. -/
lemma MDifferentiableAt.inner_bundle
    (hv : MDiffAt (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : MDiffAt (fun m ↦ (w m : TotalSpace F E)) x) :
    MDiffAt (fun b ↦ ⟪v b, w b⟫) x :=
  hv.pseudoInner_bundle hw

/-- Given two differentiable maps into the same fibers of a Riemannian bundle,
their scalar product is differentiable. -/
lemma MDifferentiableOn.inner_bundle
    (hv : MDiff[s] (fun m ↦ (v m : TotalSpace F E)))
    (hw : MDiff[s] (fun m ↦ (w m : TotalSpace F E))) :
    MDiff[s] (fun b ↦ ⟪v b, w b⟫) :=
  hv.pseudoInner_bundle hw

/-- Given two differentiable maps into the same fibers of a Riemannian bundle,
their scalar product is differentiable. -/
lemma MDifferentiable.inner_bundle
    (hv : MDiff (fun m ↦ (v m : TotalSpace F E)))
    (hw : MDiff (fun m ↦ (w m : TotalSpace F E))) :
    MDiff (fun b ↦ ⟪v b, w b⟫) :=
  hv.pseudoInner_bundle hw

end MDifferentiable

end

namespace Bundle

section Construction

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n n' : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

variable (IB n F E) in
/--
A family of inner product space structures on the fibers of a fiber bundle, defining the same
topology as the already existing one, and varying continuously with the base point. See also
`ContinuousRiemannianMetric` for a continuous version.

This structure is used through `RiemannianBundle` for typeclass inference, to register the inner
product space structure on the fibers without creating diamonds.
-/
structure ContMDiffRiemannianMetric where
  /-- The scalar product along the fibers of the bundle. -/
  inner (b : B) : E b →L[ℝ] E b →L[ℝ] ℝ
  symm (b : B) (v w : E b) : inner b v w = inner b w v
  pos (b : B) (v : E b) (hv : v ≠ 0) : 0 < inner b v v
  isVonNBounded (b : B) : IsVonNBounded ℝ {v : E b | inner b v v < 1}
  contMDiff : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
    (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (inner b))

/-- A smooth Riemannian metric defines in particular a continuous Riemannian metric. -/
def ContMDiffRiemannianMetric.toContinuousRiemannianMetric
    (g : ContMDiffRiemannianMetric IB n F E) : ContinuousRiemannianMetric F E :=
  { g with continuous := g.contMDiff.continuous }

/-- A smooth Riemannian metric defines in particular a Riemannian metric. -/
def ContMDiffRiemannianMetric.toRiemannianMetric
    (g : ContMDiffRiemannianMetric IB n F E) : RiemannianMetric E :=
  g.toContinuousRiemannianMetric.toRiemannianMetric

/-- The Riemannian bundle structure defined by a `C^n` metric `g` is `C^n`. -/
lemma ContMDiffRiemannianMetric.isContMDiffPseudoRiemannianBundle
    (g : ContMDiffRiemannianMetric IB n F E) :
    letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
    IsContMDiffPseudoRiemannianBundle IB n F E :=
  letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩

@[deprecated (since := "2026-12-19")]
alias ContMDiffRiemannianMetric.isContMDiffRiemannianBundle :=
  ContMDiffRiemannianMetric.isContMDiffPseudoRiemannianBundle

@[deprecated (since := "2026-12-10")]
alias instIsContMDiffRiemannianBundle := ContMDiffRiemannianMetric.isContMDiffPseudoRiemannianBundle

variable (IB n F) in
/-- The Riemannian bundle structure `h` is the one defined by the `C^n` metric `g`. This class lets
typeclass inference find `g` from `h`: see `isContMDiffPseudoRiemannianBundle_of_isContMDiffMetric`.
-/
class RiemannianBundle.IsContMDiffMetric (h : RiemannianBundle E)
    (g : outParam (ContMDiffRiemannianMetric IB n F E)) : Prop where
  g_eq : h.g = g.toRiemannianMetric

instance (g : ContMDiffRiemannianMetric IB n F E) :
    RiemannianBundle.IsContMDiffMetric IB n F (no_index ⟨g.toRiemannianMetric⟩) g := ⟨rfl⟩

/-- A Riemannian bundle structure defined by a `C^n` metric is `C^n`. -/
instance isContMDiffPseudoRiemannianBundle_of_isContMDiffMetric [h : RiemannianBundle E]
    {g : ContMDiffRiemannianMetric IB n F E} [hg : RiemannianBundle.IsContMDiffMetric IB n F h g] :
    IsContMDiffPseudoRiemannianBundle IB n F E := by
  obtain ⟨g'⟩ := h
  obtain rfl : g' = g.toRiemannianMetric := hg.g_eq
  exact g.isContMDiffPseudoRiemannianBundle

/-- The Riemannian bundle structure defined by a `C^n` metric `g` is the one defined by the
continuous metric underlying `g`, so that it is continuous. -/
instance (g : ContMDiffRiemannianMetric IB n F E) :
    RiemannianBundle.IsContinuousMetric F (no_index ⟨g.toRiemannianMetric⟩)
      g.toContinuousRiemannianMetric :=
  ⟨rfl⟩

end Construction

end Bundle

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

instance [CompleteSpace E] {x : M} : CompleteSpace (TangentSpace I x) :=
  VectorBundle.completeSpace ℝ E ..

end
