/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Pseudo.Basic
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom

/-! # Continuous pseudo-Riemannian vector bundles

Given a real vector bundle over a topological space whose fibers all carry a pseudo-inner product
(a continuous nondegenerate symmetric bilinear form, `PseudoInnerProductSpace ℝ`), we say that the
bundle is pseudo-Riemannian if the form depends continuously on the base point. The typeclass
`[IsContinuousPseudoRiemannianBundle F E]` registers this property. Under this assumption, the
pairing of two continuous maps into the same fibers of the bundle is continuous
(`Continuous.pseudoInner_bundle`), and the form itself is a continuous section of the bundle of
bilinear forms (`IsContinuousPseudoRiemannianBundle.continuous_pseudoInnerSL`).

On fibers with an inner product, the form is the inner product, through
`InnerProductSpace.toPseudoInnerProductSpace`. A continuous Riemannian bundle is therefore the case
`[∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
[IsContinuousPseudoRiemannianBundle F E]`, and `Continuous.inner_bundle` is
`Continuous.pseudoInner_bundle` in this case.

## Implementation notes

The following variable block is the standard way to say "let `E` be a continuous
pseudo-Riemannian bundle":
```
variable
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousPseudoRiemannianBundle F E]
```
The fibers carry no norm: `PseudoInnerProductSpace` takes the topology of the fibers as a
parameter, so a family `[∀ x, PseudoInnerProductSpace ℝ (E x)]` puts no second topology on fibers
with a preexisting one, such as the tangent spaces of a manifold.

The scalars are `ℝ`, as the form is compared with a section of the bundle of real bilinear forms.
Over a field with a nontrivial involution, a pseudo-inner product is conjugate-linear in its first
argument (`pseudoInner_smul_left`), so it agrees with a bilinear form only on zero fibers. Nothing
is lost for Hermitian metrics: a Hermitian form `h` is determined by its real part, a nondegenerate
symmetric real bilinear form, through `h v w = re (h v w) - I * re (h v (I • w))`.

## Tags

Vector bundle, pseudo-Riemannian metric, semi-Riemannian metric, indefinite metric
-/

@[expose] public section

open Bundle ContinuousLinearMap

variable
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

variable (F E) in
/-- Consider a real vector bundle in which each fiber carries a pseudo-inner product. We say that
the bundle is _pseudo-Riemannian_ if the form depends continuously on the base point. This
assumption is spelled `IsContinuousPseudoRiemannianBundle F E` where `F` is the model fiber, and
`E : B → Type*` is the bundle. On fibers with an inner product, it says that the bundle is a
continuous Riemannian bundle. -/
class IsContinuousPseudoRiemannianBundle : Prop where
  /-- There exists a bilinear form, depending continuously on the base point and defining the
  pseudo-inner product in the fibers. This is expressed as an existence statement so that it is
  Prop-valued in terms of existing data, the pseudo-inner product on the fibers and the fiber
  bundle structure. -/
  exists_continuous : ∃ g : Π x, E x →L[ℝ] E x →L[ℝ] ℝ,
    Continuous (fun x : B ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (g x)) ∧
      ∀ (x : B) (v w : E x), pseudoInner ℝ v w = g x v w

/-- A real vector bundle is continuous pseudo-Riemannian if and only if the forms on its fibers
are a continuous section of the bundle of bilinear forms. -/
lemma isContinuousPseudoRiemannianBundle_iff :
    IsContinuousPseudoRiemannianBundle F E ↔ Continuous (fun x : B ↦
      TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) x
        (pseudoInnerSL ℝ)) := by
  refine ⟨fun ⟨g, hg, hgE⟩ ↦ ?_, fun h ↦ ⟨_, h, fun _ _ _ ↦ rfl⟩⟩
  obtain rfl : g = fun x ↦ pseudoInnerSL ℝ :=
    funext fun x ↦ by ext v w; exact (hgE x v w).symm
  exact hg

/-- The forms on the fibers of a continuous pseudo-Riemannian bundle are a continuous section of
the bundle of bilinear forms. -/
lemma IsContinuousPseudoRiemannianBundle.continuous_pseudoInnerSL
    [h : IsContinuousPseudoRiemannianBundle F E] : Continuous (fun x : B ↦
      TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) x
        (pseudoInnerSL ℝ)) :=
  isContinuousPseudoRiemannianBundle_iff.mp h

/-- A trivial vector bundle, in which the model fiber has a pseudo-inner product, is a continuous
pseudo-Riemannian bundle. -/
instance Bundle.Trivial.isContinuousPseudoRiemannianBundle {F₁ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [PseudoInnerProductSpace ℝ F₁] :
    IsContinuousPseudoRiemannianBundle F₁ (Bundle.Trivial B F₁) := by
  refine ⟨fun _ ↦ pseudoInnerSL ℝ, ?_, fun _ _ _ ↦ rfl⟩
  rw [continuous_iff_continuousAt]
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  convert! continuousAt_const (y := (pseudoInnerSL ℝ : F₁ →L[ℝ] F₁ →L[ℝ] ℝ))
  ext v w
  simp [hom_trivializationAt_apply, inCoordinates]

variable {M : Type*} [TopologicalSpace M] [h : IsContinuousPseudoRiemannianBundle F E]
  {b : M → B} {v w : ∀ x, E (b x)} {s : Set M} {x : M}

/-- Given two continuous maps into the same fibers of a continuous pseudo-Riemannian bundle, their
pairing is continuous. Version with `ContinuousWithinAt`. -/
lemma ContinuousWithinAt.pseudoInner_bundle
    (hv : ContinuousWithinAt (fun m ↦ (v m : TotalSpace F E)) s x)
    (hw : ContinuousWithinAt (fun m ↦ (w m : TotalSpace F E)) s x) :
    ContinuousWithinAt (fun m ↦ _root_.pseudoInner ℝ (v m) (w m)) s x := by
  obtain ⟨g, hg, hgE⟩ := h.exists_continuous
  simp only [hgE]
  have hb : ContinuousWithinAt b s x := ((FiberBundle.continuousWithinAt_totalSpace F _).mp hv).1
  have hgvw : ContinuousWithinAt
      (fun m ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial B ℝ) (b m) (g (b m) (v m) (w m))) s x :=
    (hg.continuousAt.comp_continuousWithinAt hb).clm_bundle_apply₂ (F₁ := F) (F₂ := F) hv hw
  exact ((FiberBundle.continuousWithinAt_totalSpace ℝ _).mp hgvw).2

/-- Given two continuous maps into the same fibers of a continuous pseudo-Riemannian bundle, their
pairing is continuous. Version with `ContinuousAt`. -/
lemma ContinuousAt.pseudoInner_bundle
    (hv : ContinuousAt (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : ContinuousAt (fun m ↦ (w m : TotalSpace F E)) x) :
    ContinuousAt (fun m ↦ _root_.pseudoInner ℝ (v m) (w m)) x := by
  simp only [← continuousWithinAt_univ] at hv hw ⊢
  exact hv.pseudoInner_bundle hw

/-- Given two continuous maps into the same fibers of a continuous pseudo-Riemannian bundle, their
pairing is continuous. Version with `ContinuousOn`. -/
lemma ContinuousOn.pseudoInner_bundle
    (hv : ContinuousOn (fun m ↦ (v m : TotalSpace F E)) s)
    (hw : ContinuousOn (fun m ↦ (w m : TotalSpace F E)) s) :
    ContinuousOn (fun m ↦ _root_.pseudoInner ℝ (v m) (w m)) s :=
  fun x hx ↦ (hv x hx).pseudoInner_bundle (hw x hx)

/-- Given two continuous maps into the same fibers of a continuous pseudo-Riemannian bundle, their
pairing is continuous. -/
lemma Continuous.pseudoInner_bundle
    (hv : Continuous (fun m ↦ (v m : TotalSpace F E)))
    (hw : Continuous (fun m ↦ (w m : TotalSpace F E))) :
    Continuous (fun m ↦ _root_.pseudoInner ℝ (v m) (w m)) := by
  simp only [continuous_iff_continuousAt] at hv hw ⊢
  exact fun x ↦ (hv x).pseudoInner_bundle (hw x)
