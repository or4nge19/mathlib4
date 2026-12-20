/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Topology.VectorBundle.PseudoRiemannian

import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # Pseudo-Riemannian vector bundles

Given a real vector bundle over a manifold whose fibers all carry a pseudo-inner product (a
continuous nondegenerate symmetric bilinear form, `PseudoInnerProductSpace ℝ`), we say that the
bundle is pseudo-Riemannian if the form depends smoothly on the base point. The typeclass
`[IsContMDiffPseudoRiemannianBundle IB n F E]` registers this property. Under this assumption, the
pairing of two smooth maps into the same fibers of the bundle is smooth
(`ContMDiff.pseudoInner_bundle`), and the form itself is a smooth section of the bundle of
bilinear forms (`IsContMDiffPseudoRiemannianBundle.contMDiff_pseudoInnerSL`). A `C^n`
pseudo-Riemannian bundle is a continuous one
(`IsContMDiffPseudoRiemannianBundle.isContinuousPseudoRiemannianBundle`).

When the pseudo-inner products on the fibers are supplied by
`InnerProductSpace.toPseudoInnerProductSpace`, the pairing is the ordinary inner product and this
condition specializes to the `C^n` Riemannian condition.

The following code block is the standard way to say "Let `E` be a smooth vector bundle equipped
with a `C^n` pseudo-Riemannian structure over a `C^n` manifold `B`":
```
variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsManifold IB n B] [ContMDiffVectorBundle n F E IB]
  [IsContMDiffPseudoRiemannianBundle IB n F E]
```
A pseudo-Riemannian manifold `M` is the case of the tangent bundle:
```
variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
```
This is the semi-Riemannian manifold of {cite "oneill1983"}[O'Neill 1983], Chapter 3, Definitions 1
and 2, in greater generality: the base may have corners and need not be Hausdorff, the fibers need
not be finite-dimensional, and the index of the forms is not assumed to be constant.

## Implementation notes

To state a theorem, one assumes a family `[∀ x, PseudoInnerProductSpace ℝ (E x)]` as above, also
on fibers with a preexisting topology, such as tangent spaces: `PseudoInnerProductSpace` carries no
norm and takes the topology of the fibers as a parameter, so the family puts no second topology on
them. An inner product space carries a norm, which is why the inner products on such fibers are
built through `Bundle.RiemannianBundle`. On the tangent spaces of a vector space with a
pseudo-inner product, the family `pseudoInnerProductSpaceTangentSpaceVectorSpace` is smooth
(`isContMDiffPseudoRiemannianBundle_tangentSpace`). It is not a global instance: on an inner
product space, it would be a second instance, not equal at instance reducibility to the inner
products of the canonical Riemannian metric.

If the fibers also carry an inner product, as with an auxiliary Riemannian metric in general
relativity, typeclass inference prefers a local family of pseudo-inner products. Both
`pseudoInner ℝ` and the pseudo-Riemannian bundle predicates then use that family. The auxiliary
metric can be carried as data in `Bundle.ContMDiffRiemannianMetric`, whose smoothness is a field.

The deprecated Riemannian bundle abbreviations still refer to the ordinary inner products.
When migrating proofs, anonymous construction `⟨…⟩` can pick up an independent local family.
To construct the Riemannian condition, first select the canonical family locally with
```
let _ : ∀ x, PseudoInnerProductSpace ℝ (E x) :=
  fun x ↦ InnerProductSpace.toPseudoInnerProductSpace
```

The scalars are `ℝ`, for the reason explained in `Mathlib.Topology.VectorBundle.PseudoRiemannian`.

## TODO

Bundled smooth pseudo-Riemannian metrics on a vector bundle, which install the family of
pseudo-inner products on fibers with a preexisting topology.

## References

* {cite "oneill1983"}[B. O'Neill, _Semi-Riemannian Geometry: With Applications to Relativity_]

## Tags

Vector bundle, pseudo-Riemannian metric, semi-Riemannian metric, indefinite metric
-/

@[expose] public section

open Bundle ContinuousLinearMap ENat

open scoped Manifold ContDiff

section

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n n' : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

variable (IB n F E) in
/-- Consider a real vector bundle in which each fiber carries a pseudo-inner product. We say that
the bundle is _`C^n` pseudo-Riemannian_ if the form depends `C^n` on the base point: some `C^n`
section of the bundle of bilinear forms agrees with it on every fiber. This assumption is spelled
`IsContMDiffPseudoRiemannianBundle IB n F E` where `IB` is the model space of the base, `n` is the
smoothness, `F` is the model fiber, and `E : B → Type*` is the bundle. For the forms supplied by
`InnerProductSpace.toPseudoInnerProductSpace`, this is the `C^n` Riemannian condition. -/
class IsContMDiffPseudoRiemannianBundle : Prop where
  /-- There exists a bilinear form, depending `C^n` on the base point and defining the
  pseudo-inner product in the fibers. -/
  exists_contMDiff : ∃ g : Π x : B, E x →L[ℝ] E x →L[ℝ] ℝ,
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (g b)) ∧
      ∀ (x : B) (v w : E x), pseudoInner ℝ v w = g x v w

/-- A real vector bundle is `C^n` pseudo-Riemannian if and only if the forms on its fibers are a
`C^n` section of the bundle of bilinear forms. -/
lemma isContMDiffPseudoRiemannianBundle_iff :
    IsContMDiffPseudoRiemannianBundle IB n F E ↔
      ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n (fun b ↦
        TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ) b
          (pseudoInnerSL ℝ)) := by
  refine ⟨fun ⟨g, hg, hgE⟩ ↦ ?_, fun h ↦ ⟨_, h, fun _ _ _ ↦ rfl⟩⟩
  obtain rfl : g = fun x ↦ pseudoInnerSL ℝ :=
    funext fun x ↦ by ext v w; exact (hgE x v w).symm
  exact hg

/-- The forms on the fibers of a `C^n` pseudo-Riemannian bundle are a `C^n` section of the bundle
of bilinear forms. -/
lemma IsContMDiffPseudoRiemannianBundle.contMDiff_pseudoInnerSL
    [h : IsContMDiffPseudoRiemannianBundle IB n F E] :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n (fun b ↦
      TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ) b
        (pseudoInnerSL ℝ)) :=
  isContMDiffPseudoRiemannianBundle_iff.mp h

/-- A `C^n` pseudo-Riemannian bundle is a continuous pseudo-Riemannian bundle. This is not an
instance, as `IB` and `n` cannot be inferred from the conclusion. -/
lemma IsContMDiffPseudoRiemannianBundle.isContinuousPseudoRiemannianBundle
    (h : IsContMDiffPseudoRiemannianBundle IB n F E) : IsContinuousPseudoRiemannianBundle F E :=
  let ⟨g, hg, hgE⟩ := h.exists_contMDiff
  ⟨g, hg.continuous, hgE⟩

lemma IsContMDiffPseudoRiemannianBundle.of_le [h : IsContMDiffPseudoRiemannianBundle IB n F E]
    (h' : n' ≤ n) : IsContMDiffPseudoRiemannianBundle IB n' F E := by
  obtain ⟨g, hg, hgE⟩ := h.exists_contMDiff
  exact ⟨g, hg.of_le h', hgE⟩

instance {a : ℕ∞ω} [IsContMDiffPseudoRiemannianBundle IB ∞ F E] [h : LEInfty a] :
    IsContMDiffPseudoRiemannianBundle IB a F E :=
  IsContMDiffPseudoRiemannianBundle.of_le h.out

instance {a : ℕ∞ω} [IsContMDiffPseudoRiemannianBundle IB ω F E] :
    IsContMDiffPseudoRiemannianBundle IB a F E :=
  IsContMDiffPseudoRiemannianBundle.of_le le_top

instance [IsContMDiffPseudoRiemannianBundle IB 1 F E] :
    IsContMDiffPseudoRiemannianBundle IB 0 F E :=
  IsContMDiffPseudoRiemannianBundle.of_le zero_le_one

instance [IsContMDiffPseudoRiemannianBundle IB 2 F E] :
    IsContMDiffPseudoRiemannianBundle IB 1 F E :=
  IsContMDiffPseudoRiemannianBundle.of_le one_le_two

instance [IsContMDiffPseudoRiemannianBundle IB 3 F E] :
    IsContMDiffPseudoRiemannianBundle IB 2 F E :=
  IsContMDiffPseudoRiemannianBundle.of_le (n := 3) (by norm_cast)

/-- A trivial vector bundle, in which the model fiber has a pseudo-inner product, is a
pseudo-Riemannian bundle. -/
instance Bundle.Trivial.isContMDiffPseudoRiemannianBundle {F₁ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [PseudoInnerProductSpace ℝ F₁] :
    IsContMDiffPseudoRiemannianBundle IB n F₁ (Bundle.Trivial B F₁) := by
  refine ⟨fun _ ↦ pseudoInnerSL ℝ, fun x ↦ ?_, fun _ _ _ ↦ rfl⟩
  simp only [contMDiffAt_section_iff]
  convert! contMDiffAt_const (c := (pseudoInnerSL ℝ : F₁ →L[ℝ] F₁ →L[ℝ] ℝ))
  ext v w
  simp [hom_trivializationAt_apply, inCoordinates]

section ContMDiff

variable
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [h : IsContMDiffPseudoRiemannianBundle IB n F E]
  {b : M → B} {v w : ∀ x, E (b x)} {s : Set M} {x : M}

/-- Given two `C^n` maps into the same fibers of a `C^n` pseudo-Riemannian bundle, their pairing is
`C^n`. Version within a set at a point. -/
lemma ContMDiffWithinAt.pseudoInner_bundle
    (hv : CMDiffAt[s] n (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : CMDiffAt[s] n (fun m ↦ (w m : TotalSpace F E)) x) :
    CMDiffAt[s] n (fun m ↦ pseudoInner ℝ (v m) (w m)) x := by
  obtain ⟨g, hg, hgE⟩ := h.exists_contMDiff
  simp only [hgE]
  have hb : CMDiffAt[s] n b x := (contMDiffWithinAt_totalSpace_iff.mp hv).1
  have hgvw : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ)) n
      (fun m ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial B ℝ) (b m) (g (b m) (v m) (w m))) s x :=
    ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
      (ContMDiffAt.comp_contMDiffWithinAt x hg.contMDiffAt hb) hv hw
  exact (contMDiffWithinAt_totalSpace_iff.mp hgvw).2

/-- Given two `C^n` maps into the same fibers of a `C^n` pseudo-Riemannian bundle, their pairing is
`C^n`. Version at a point. -/
lemma ContMDiffAt.pseudoInner_bundle
    (hv : CMDiffAt n (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : CMDiffAt n (fun m ↦ (w m : TotalSpace F E)) x) :
    CMDiffAt n (fun m ↦ pseudoInner ℝ (v m) (w m)) x :=
  ContMDiffWithinAt.pseudoInner_bundle hv hw

/-- Given two `C^n` maps into the same fibers of a `C^n` pseudo-Riemannian bundle, their pairing is
`C^n`. Version on a set. -/
lemma ContMDiffOn.pseudoInner_bundle
    (hv : CMDiff[s] n (fun m ↦ (v m : TotalSpace F E)))
    (hw : CMDiff[s] n (fun m ↦ (w m : TotalSpace F E))) :
    CMDiff[s] n (fun m ↦ pseudoInner ℝ (v m) (w m)) :=
  fun x hx ↦ (hv x hx).pseudoInner_bundle (hw x hx)

/-- Given two `C^n` maps into the same fibers of a `C^n` pseudo-Riemannian bundle, their pairing is
`C^n`. -/
lemma ContMDiff.pseudoInner_bundle
    (hv : CMDiff n (fun m ↦ (v m : TotalSpace F E)))
    (hw : CMDiff n (fun m ↦ (w m : TotalSpace F E))) :
    CMDiff n (fun m ↦ pseudoInner ℝ (v m) (w m)) :=
  fun x ↦ (hv x).pseudoInner_bundle (hw x)

end ContMDiff

/-! ### Differentiability of the pairing

The lemmas below assume a `C¹` form, and a continuous one does not suffice. Over `ℝ`, the line
bundle with fibers `ℝ` and form `(1 + |x|) * v * w` at `x` has a continuous positive form, and it
pairs the constant section `1` with itself to `1 + |x|`, which is not differentiable at `0`. -/

section MDifferentiable

variable
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [h : IsContMDiffPseudoRiemannianBundle IB 1 F E]
  {b : M → B} {v w : ∀ x, E (b x)} {s : Set M} {x : M}

/-- Given two differentiable maps into the same fibers of a `C^1` pseudo-Riemannian bundle, their
pairing is differentiable. Version within a set at a point. -/
lemma MDifferentiableWithinAt.pseudoInner_bundle
    (hv : MDiffAt[s] (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : MDiffAt[s] (fun m ↦ (w m : TotalSpace F E)) x) :
    MDiffAt[s] (fun m ↦ pseudoInner ℝ (v m) (w m)) x := by
  obtain ⟨g, hg, hgE⟩ := h.exists_contMDiff
  simp only [hgE]
  have hb : MDiffAt[s] b x := ((mdifferentiableWithinAt_totalSpace_iff ..).mp hv).1
  have hgvw : MDifferentiableWithinAt IM (IB.prod 𝓘(ℝ))
      (fun m ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial B ℝ) (b m) (g (b m) (v m) (w m))) s x :=
    MDifferentiableWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
      (MDifferentiableAt.comp_mdifferentiableWithinAt x
        (hg.mdifferentiableAt one_ne_zero) hb) hv hw
  exact ((mdifferentiableWithinAt_totalSpace_iff ..).mp hgvw).2

/-- Given two differentiable maps into the same fibers of a `C^1` pseudo-Riemannian bundle, their
pairing is differentiable. Version at a point. -/
lemma MDifferentiableAt.pseudoInner_bundle
    (hv : MDiffAt (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : MDiffAt (fun m ↦ (w m : TotalSpace F E)) x) :
    MDiffAt (fun m ↦ pseudoInner ℝ (v m) (w m)) x :=
  MDifferentiableWithinAt.pseudoInner_bundle hv hw

/-- Given two differentiable maps into the same fibers of a `C^1` pseudo-Riemannian bundle, their
pairing is differentiable. Version on a set. -/
lemma MDifferentiableOn.pseudoInner_bundle
    (hv : MDiff[s] (fun m ↦ (v m : TotalSpace F E)))
    (hw : MDiff[s] (fun m ↦ (w m : TotalSpace F E))) :
    MDiff[s] (fun m ↦ pseudoInner ℝ (v m) (w m)) :=
  fun x hx ↦ (hv x hx).pseudoInner_bundle (hw x hx)

/-- Given two differentiable maps into the same fibers of a `C^1` pseudo-Riemannian bundle, their
pairing is differentiable. -/
lemma MDifferentiable.pseudoInner_bundle
    (hv : MDiff (fun m ↦ (v m : TotalSpace F E)))
    (hw : MDiff (fun m ↦ (w m : TotalSpace F E))) :
    MDiff (fun m ↦ pseudoInner ℝ (v m) (w m)) :=
  fun x ↦ (hv x).pseudoInner_bundle (hw x)

end MDifferentiable

end

/-! ### The tangent bundle of a vector space with a pseudo-inner product -/

section VectorSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [PseudoInnerProductSpace ℝ F]

/-- Register on the tangent spaces of a vector space with a pseudo-inner product the
pseudo-inner product of the vector space.

Should not be a global instance, as on an inner product space it does not coincide at instance
reducibility with the inner products of the canonical Riemannian metric
`riemannianMetricVectorSpace`, but can be activated locally. -/
@[instance_reducible]
def pseudoInnerProductSpaceTangentSpaceVectorSpace (x : F) :
    PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, F) x) :=
  inferInstanceAs (PseudoInnerProductSpace ℝ F)

attribute [local instance] pseudoInnerProductSpaceTangentSpaceVectorSpace

/-- A vector space with a pseudo-inner product is an analytic pseudo-Riemannian manifold, for the
pseudo-inner product of the vector space in each of its tangent spaces
(`pseudoInnerProductSpaceTangentSpaceVectorSpace`). -/
instance isContMDiffPseudoRiemannianBundle_tangentSpace :
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, F) ω F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) := by
  refine ⟨fun _ ↦ pseudoInnerSL ℝ, fun x ↦ ?_, fun _ _ _ ↦ rfl⟩
  rw [contMDiffAt_section_iff]
  convert! contMDiffAt_const (c := (pseudoInnerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ))
  ext v w
  simp [hom_trivializationAt_apply, inCoordinates]
  rfl

end VectorSpace
