/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Geometry.Manifold.Notation

/-!
# Regularity of families of linear maps on a finite-dimensional space

A family `f : M → E →L[𝕜] F` of continuous linear maps, parametrised by a manifold `M`, is `C^n`
as soon as each evaluation `fun y ↦ f y v` is `C^n`, provided `E` is finite-dimensional (over a
complete field). This is the manifold version of `contDiffWithinAt_clm_apply`.

## Main results

* `contMDiffWithinAt_clm_apply_iff`, `contMDiffAt_clm_apply_iff`, `contMDiffOn_clm_apply_iff`,
  `contMDiff_clm_apply_iff`: a family of continuous linear maps on a finite-dimensional space is
  `C^n` if and only if all its evaluations are.
-/

public section

open Module
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : M → E' →L[𝕜] F} {s : Set M} {x : M} {n : ℕ∞ω}

/-- A family of continuous linear maps on a finite-dimensional space is `C^n` within a set at a
point if and only if all its evaluations are. -/
theorem contMDiffWithinAt_clm_apply_iff :
    CMDiffAt[s] n f x ↔ ∀ v, CMDiffAt[s] n (fun y ↦ f y v) x := by
  refine ⟨fun h v ↦ h.clm_apply contMDiffWithinAt_const, fun h ↦ ?_⟩
  let d := finrank 𝕜 E'
  have hd : d = finrank 𝕜 (Fin d → 𝕜) := (finrank_fin_fun 𝕜).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[𝕜] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact (e₂.symm : (Fin d → F) →L[𝕜] E' →L[𝕜] F).contMDiff.contMDiffAt.comp_contMDiffWithinAt x
    (contMDiffWithinAt_pi_module_iff.mpr fun i ↦ h _)

/-- A family of continuous linear maps on a finite-dimensional space is `C^n` at a point if and
only if all its evaluations are. -/
theorem contMDiffAt_clm_apply_iff :
    CMDiffAt n f x ↔ ∀ v, CMDiffAt n (fun y ↦ f y v) x := by
  simp only [← contMDiffWithinAt_univ, contMDiffWithinAt_clm_apply_iff]

/-- A family of continuous linear maps on a finite-dimensional space is `C^n` on a set if and
only if all its evaluations are. -/
theorem contMDiffOn_clm_apply_iff :
    CMDiff[s] n f ↔ ∀ v, CMDiff[s] n (fun y ↦ f y v) := by
  simp only [ContMDiffOn, contMDiffWithinAt_clm_apply_iff]
  exact ⟨fun h v y hy ↦ h y hy v, fun h y hy v ↦ h v y hy⟩

/-- A family of continuous linear maps on a finite-dimensional space is `C^n` if and only if all
its evaluations are. -/
theorem contMDiff_clm_apply_iff :
    CMDiff n f ↔ ∀ v, CMDiff n (fun y ↦ f y v) := by
  simp only [← contMDiffOn_univ, contMDiffOn_clm_apply_iff]
