/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace

/-!
# The trace acts on top-degree alternating maps

Let `M` be a finite free module of rank at most `card ι` over a commutative ring `R`, and `A` an
endomorphism of `M`. The derivation induced by `A` acts on an alternating map
`f : M [⋀^ι]→ₗ[R] N`, with values in any `R`-module `N`, as multiplication by the trace of `A`:
`∑ i, f (update v i (A (v i))) = LinearMap.trace R M A • f v`.
The left-hand side is `f.toMultilinearMap.linearDeriv v (A ∘ v)`
(`MultilinearMap.linearDeriv_apply`). In rank `card ι` this is Bourbaki's statement that the
derivation induced by `A` on the top exterior power is the homothety of ratio `trace A`, read on
alternating maps. Compare `AlternatingMap.compLinearMap_eq_det_smul`,
`f.compLinearMap L = LinearMap.det L • f`, of which it is the infinitesimal form.

## Main results

* `Module.Basis.sum_det_update_eq_trace_mul`: the trace identity for `e.det`.
* `AlternatingMap.sum_map_update_eq_trace_smul_of_basis`: the trace identity when the degree is
  indexed like a basis.
* `AlternatingMap.sum_map_update_eq_trace_smul`: the trace identity on a finite free module of rank
  at most `card ι`.
* `AlternatingMap.sum_map_update_smul_eq_smul`: Cramer's rule for a scalar alternating map `f`,
  `∑ i, f (update v i u) • v i = f v • u` (compare `Matrix.mulVec_cramer`).

## Implementation notes

The scalars form any commutative ring, the values any module, and no division enters. No
`StrongRankCondition` is assumed: over the zero ring both sides vanish, and every nontrivial
commutative ring has it. When the rank is smaller than `card ι`, `f = 0`
(`AlternatingMap.eq_zero_of_span_eq_top_of_card_lt`). Each hypothesis is needed, with `ι = Fin 1`:

* the rank bound: on `Fin 2 → ℚ`, with `f` the first coordinate and `A` the projection onto the
  second coordinate, the left side at the first basis vector is `f (A e₀) = 0`, while
  `trace A • f e₀ = 1`;
* freeness: the finite `ℤ`-module `ZMod 2` has `finrank` zero and is not projective, and every
  `ℤ`-linear functional on its endomorphisms vanishes; with `f` and `A` the identity, the left
  side at `1` is `1`, while the right side is `0` with `LinearMap.trace` or any functional in its
  place;
* finiteness: on the free `ℚ`-module `ℕ →₀ ℚ`, of `finrank` zero, with `f` the `0`-th coordinate
  and `A` the identity, the left side at `single 0 1` is `1`, while `trace A = 0`.

## References

* {cite "bourbaki1989"}[N. Bourbaki, _Algebra I_, Chapter III, §8.1 Definition 1 and §10.9
  Proposition 15]
-/

public section

open Function Module

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Fintype ι] [DecidableEq ι]

/-- The trace identity for the determinant with respect to a basis `e`: replacing each `v i` in
turn by `A (v i)` and summing multiplies `e.det v` by `LinearMap.trace R M A`. -/
theorem Module.Basis.sum_det_update_eq_trace_mul (e : Basis ι R M) (A : M →ₗ[R] M) (v : ι → M) :
    ∑ i, e.det (update v i (A (v i))) = LinearMap.trace R M A * e.det v := by
  simp_rw [e.det_apply, e.toMatrix_update, ← Matrix.cramer_apply,
    Matrix.cramer_eq_adjugate_mulVec, ← LinearMap.toMatrix_mulVec_repr e e,
    Matrix.mulVec_mulVec, LinearMap.trace_eq_matrix_trace R e]
  calc _ = Matrix.trace ((e.toMatrix v).adjugate * LinearMap.toMatrix e e A * e.toMatrix v) := by
        simp [Matrix.trace, Matrix.mul_apply, Matrix.mulVec, dotProduct, e.toMatrix_apply]
    _ = _ := by
        rw [Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
          Matrix.trace_smul, smul_eq_mul, mul_comm]

namespace AlternatingMap

/-- The trace identity when the degree is indexed like a basis `e`: the derivation induced by `A`
acts on `f` as multiplication by `LinearMap.trace R M A`. -/
theorem sum_map_update_eq_trace_smul_of_basis (e : Basis ι R M) (f : M [⋀^ι]→ₗ[R] N)
    (A : M →ₗ[R] M) (v : ι → M) :
    ∑ i, f (update v i (A (v i))) = LinearMap.trace R M A • f v := by
  rw [f.eq_smulRight_basis_det e]
  simp [← Finset.sum_smul, e.sum_det_update_eq_trace_mul, mul_smul]

/-- **The trace identity**: on a finite free module of rank at most `card ι`, the derivation
induced by an endomorphism `A` acts on alternating maps of degree `ι` as multiplication by
`LinearMap.trace R M A`. -/
theorem sum_map_update_eq_trace_smul [Module.Free R M] [Module.Finite R M]
    (h : finrank R M ≤ Fintype.card ι) (f : M [⋀^ι]→ₗ[R] N) (A : M →ₗ[R] M) (v : ι → M) :
    ∑ i, f (update v i (A (v i))) = LinearMap.trace R M A • f v := by
  cases subsingleton_or_nontrivial R
  · exact (Module.subsingleton R N).elim _ _
  rcases h.eq_or_lt with h | h
  · exact sum_map_update_eq_trace_smul_of_basis
      ((finBasisOfFinrankEq R M h).reindex (Fintype.equivFin ι).symm) f A v
  · obtain rfl := f.eq_zero_of_span_eq_top_of_card_lt (finBasis R M).span_eq (by simpa using h)
    simp

/-- **Cramer's rule**: on a finite free module of rank at most `card ι`, a scalar alternating map
`f` of degree `ι` satisfies `∑ i, f (update v i u) • v i = f v • u`. Compare
`Matrix.mulVec_cramer`. -/
theorem sum_map_update_smul_eq_smul [Module.Free R M] [Module.Finite R M]
    (h : finrank R M ≤ Fintype.card ι) (f : M [⋀^ι]→ₗ[R] R) (u : M) (v : ι → M) :
    ∑ i, f (update v i u) • v i = f v • u :=
  sub_eq_zero.1 <| (forall_dual_apply_eq_zero_iff R _).1 fun φ ↦ by
    simpa [map_update_smul, mul_comm, sub_eq_zero] using
      sum_map_update_eq_trace_smul h f (φ.smulRight u) v

end AlternatingMap
