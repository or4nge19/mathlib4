/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace

/-!
# The trace acts on top-degree alternating maps

Let `M` be a finite free module of rank at most `card ι` over a commutative ring `R`. An
endomorphism `A` of `M` acts on an alternating map `f : M [⋀^ι]→ₗ[R] N`, with values in any
`R`-module `N`, as a derivation, by its trace:
`∑ i, f (update v i (A (v i))) = LinearMap.trace R M A • f v`.
The left-hand side is `f.toMultilinearMap.linearDeriv v (A ∘ v)`
(`MultilinearMap.linearDeriv_apply`). This is the infinitesimal form of
`f.compLinearMap L = LinearMap.det L • f` (`AlternatingMap.compLinearMap_eq_det_smul`), and the
algebraic content of Jacobi's formula for the derivative of the determinant.

## Main results

* `AlternatingMap.sum_map_update_eq_trace_smul_of_basis`: the trace identity when the degree is
  indexed like a basis.
* `AlternatingMap.sum_map_update_eq_trace_smul`: the trace identity on a finite free module of rank
  at most `card ι`.
* `AlternatingMap.sum_smul_map_update_eq_smul`: the trace identity at a rank-one endomorphism.
* `AlternatingMap.sum_map_update_smul_eq_smul`: for a scalar `f` and a linear map `ℓ` with values in
  any module, `∑ i, f (update v i u) • ℓ (v i) = f v • ℓ u`; at `ℓ = LinearMap.id` this is Cramer's
  rule (compare `Matrix.mulVec_cramer`).
* `AlternatingMap.alternatizeUncurryFin_curryLeft_comp_eq_trace_smul`: the trace identity with the
  slot moved to the front, `alternatizeUncurryFin (f.curryLeft ∘ₗ A) = trace A • f`, the form in
  which it meets `extDeriv`, which is defined through `alternatizeUncurryFin`.

## Implementation notes

The scalars form any commutative ring, the values any module, and no division enters. No
`StrongRankCondition` is assumed: over the zero ring both sides vanish, and every nontrivial
commutative ring has it. When the rank is smaller than `card ι`, `f = 0`. Each hypothesis is
needed, with `ι = Fin 1`:

* the rank bound: on `Fin 2 → ℚ`, with `f` the first coordinate and `A` the projection onto the
  second coordinate, the left side at the first basis vector is `f (A e₀) = 0`, while
  `trace A • f e₀ = 1`;
* freeness: on the finite `ℤ`-module `ZMod 2`, of `finrank` zero, with `f` and `A` the identity,
  the left side at `1` is `1`, while `trace A = 0` since there is no finite basis;
* finiteness: on the free `ℚ`-module `ℕ →₀ ℚ`, of `finrank` zero, with `f` the `0`-th coordinate
  and `A` the identity, the left side at `single 0 1` is `1`, while `trace A = 0`.

## References

* {cite "bourbaki1989"}[N. Bourbaki, _Algebra I_, Chapter III, §8.1 Definition 1 and §10.9
  Proposition 15]
-/

public section

open Function Module

namespace AlternatingMap

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Fintype ι] [DecidableEq ι]

/-- The trace identity when the degree is indexed like a basis `e`: an endomorphism `A` acts on
`f` as a derivation by `LinearMap.trace R M A`. -/
theorem sum_map_update_eq_trace_smul_of_basis (e : Basis ι R M) (f : M [⋀^ι]→ₗ[R] N)
    (A : M →ₗ[R] M) (v : ι → M) :
    ∑ i, f (update v i (A (v i))) = LinearMap.trace R M A • f v := by
  let G : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N :=
    ∑ i, f.toMultilinearMap.compLinearMap (update (fun _ ↦ LinearMap.id) i A)
  have hG : ∀ w, G w = ∑ i, f (update w i (A (w i))) := fun w ↦ by
    simp only [G, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg f (funext fun l ↦ ?_)
    rcases eq_or_ne l i with rfl | hl <;> simp [*]
  let g : M [⋀^ι]→ₗ[R] N :=
    { G with
      map_eq_zero_of_eq' := fun w j k hw hjk ↦ by
        refine (hG w).trans ?_
        rw [Finset.sum_eq_add j k hjk (fun c _ hc ↦ f.map_eq_zero_of_eq _ (i := j) (j := k)
          (by rw [update_of_ne hc.1.symm, update_of_ne hc.2.symm, hw]) hjk) (by simp) (by simp),
          (congrArg f (funext (f := update w k (A (w k))) fun l ↦ ?_)).trans
            (f.map_swap (update w j (A (w j))) hjk),
          add_neg_cancel]
        rcases eq_or_ne l j with rfl | hlj
        · simp [hjk, hjk.symm, hw]
        rcases eq_or_ne l k with rfl | hlk
        · simp [hw]
        · simp [Equiv.swap_apply_of_ne_of_ne hlj hlk, hlj, hlk] }
  refine (hG v).symm.trans ((DFunLike.congr_fun (g.eq_smulRight_basis_det e) v).trans ?_)
  rw [smulRight_apply, DFunLike.congr_fun (f.eq_smulRight_basis_det e) v, smulRight_apply,
    smul_comm]
  refine congrArg (e.det v • ·) ((hG e).trans ?_)
  rw [LinearMap.trace_eq_matrix_trace R e, Matrix.trace, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e.sum_repr (A (e i)), f.map_update_sum, Finset.sum_eq_single i
    (fun b _ hb ↦ by rw [f.map_update_smul, f.map_update_self _ hb.symm, smul_zero])
    (by simp), f.map_update_smul, update_eq_self, Matrix.diag_apply, LinearMap.toMatrix_apply]

/-- **The trace identity**: on a finite free module of rank at most `card ι`, an endomorphism `A`
acts on alternating maps of degree `ι` as a derivation by `LinearMap.trace R M A`. -/
theorem sum_map_update_eq_trace_smul [Module.Free R M] [Module.Finite R M]
    (h : finrank R M ≤ Fintype.card ι) (f : M [⋀^ι]→ₗ[R] N) (A : M →ₗ[R] M) (v : ι → M) :
    ∑ i, f (update v i (A (v i))) = LinearMap.trace R M A • f v := by
  cases subsingleton_or_nontrivial R
  · exact (Module.subsingleton R N).elim _ _
  rcases h.eq_or_lt with h | h
  · exact sum_map_update_eq_trace_smul_of_basis
      ((finBasisOfFinrankEq R M h).reindex (Fintype.equivFin ι).symm) f A v
  · obtain rfl : f = 0 := (finBasis R M).ext_alternating fun g hg ↦
      (((Fintype.card_le_of_injective g hg).trans_eq (Fintype.card_fin _)).not_gt h).elim
    simp

/-- The trace identity at the rank-one endomorphism `x ↦ φ x • u`. -/
theorem sum_smul_map_update_eq_smul [Module.Free R M] [Module.Finite R M]
    (h : finrank R M ≤ Fintype.card ι) (f : M [⋀^ι]→ₗ[R] N) (φ : Module.Dual R M) (u : M)
    (v : ι → M) :
    ∑ i, φ (v i) • f (update v i u) = φ u • f v := by
  simpa [f.map_update_smul] using sum_map_update_eq_trace_smul h f (φ.smulRight u) v

/-- For a scalar top-degree alternating map `f` and a linear map `ℓ` with values in any module,
`∑ i, f (update v i u) • ℓ (v i) = f v • ℓ u`. At `ℓ = LinearMap.id` this is Cramer's rule. -/
theorem sum_map_update_smul_eq_smul [Module.Free R M] [Module.Finite R M]
    (h : finrank R M ≤ Fintype.card ι) (f : M [⋀^ι]→ₗ[R] R) (ℓ : M →ₗ[R] N) (u : M)
    (v : ι → M) :
    ∑ i, f (update v i u) • ℓ (v i) = f v • ℓ u := by
  have hc : ∑ i, f (update v i u) • v i = f v • u :=
    sub_eq_zero.1 <| (forall_dual_apply_eq_zero_iff R _).1 fun φ ↦ by
      simpa [mul_comm, sub_eq_zero] using sum_smul_map_update_eq_smul h f φ u v
  simpa using congrArg ℓ hc

/-- The slot sum with the slot moved to the front, in every rank. -/
theorem alternatizeUncurryFin_curryLeft_comp_apply {n : ℕ} (f : M [⋀^Fin (n + 1)]→ₗ[R] N)
    (A : M →ₗ[R] M) (v : Fin (n + 1) → M) :
    alternatizeUncurryFin (f.curryLeft ∘ₗ A) v = ∑ i, f (update v i (A (v i))) := by
  simp [alternatizeUncurryFin_apply, ← Fin.insertNth_removeNth, map_insertNth]

/-- The trace identity with the slot moved to the front. At `A = LinearMap.id` and rank `n + 1` it
is `alternatizeUncurryFin_curryLeft`. -/
theorem alternatizeUncurryFin_curryLeft_comp_eq_trace_smul [Module.Free R M] [Module.Finite R M]
    {n : ℕ} (h : finrank R M ≤ n + 1) (f : M [⋀^Fin (n + 1)]→ₗ[R] N) (A : M →ₗ[R] M) :
    alternatizeUncurryFin (f.curryLeft ∘ₗ A) = LinearMap.trace R M A • f :=
  ext fun v ↦ by
    rw [alternatizeUncurryFin_curryLeft_comp_apply,
      sum_map_update_eq_trace_smul (by simpa using h), smul_apply]

end AlternatingMap
