/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitaryBall
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# Continuous gauge groups of unitaries

Let `X` be a compact space and `A` a unital C⋆-algebra. Then `C(X, A)` is a C⋆-algebra with the
supremum norm, and its unitary group is the group `C(X, U(A))` of continuous maps into the
unitary group of `A`, with pointwise operations and exponential `exp(v)(z) = e^{v(z)}`. Hence
the results on the unitary group of a C⋆-algebra apply: for the bi-invariant metric of the norm
`‖v‖ = max {‖v(z)‖ : z ∈ X}`, if `‖γ(z) - 1‖ < 2` for all `z`, there is a unique `v` with
`‖v‖ < π` and `γ = exp(v)`, and

  `d(1, γ) = max {‖v(z)‖ : z ∈ X}`.

For `X = S¹` this is the statement of [Lar19, Corollary 5.16] for the group of **continuous**
loops.

## Main results

* `UnitaryGroup.val_apply_mem_unitary`: the elements of `U(C(X, A))` are maps into `U(A)`.
* `UnitaryGroup.val_exp_apply`: `exp(v)(z) = e^{v(z)}`.
* `UnitaryGroup.existsUnique_exp_eq_of_forall_norm_lt`: the logarithm and the distance.

## Subtleties

* [Lar19, Corollary 5.16] is stated for the Fréchet–Lie group `C^∞(S¹, U(H))` of smooth loops.
  Here the loops are continuous and the group is a Banach–Lie group: the minimizing property
  is among piecewise `C¹` paths of continuous loops. The smooth case is not formalized.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.UnitaryGroup

universe u

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {A : Type u} [CStarAlgebra A]

/-- **The elements of `U(C(X, A))` are the continuous maps into `U(A)`.** -/
theorem val_apply_mem_unitary (γ : UnitaryGroup C(X, A)) (z : X) : val γ z ∈ unitary A := by
  have h := val_mem γ
  exact ⟨by simpa using congrArg (fun f : C(X, A) ↦ f z) h.1,
    by simpa using congrArg (fun f : C(X, A) ↦ f z) h.2⟩

/-- **The exponential of `U(C(X, A))` is pointwise**: `exp(v)(z) = e^{v(z)}`. -/
theorem val_exp_apply (v : skewAdjoint.submodule ℝ C(X, A)) (z : X) :
    val (exp v) z = NormedSpace.exp ((v : C(X, A)) z) := by
  rw [val_exp]
  let +nondep : NormedAlgebra ℚ C(X, A) := .restrictScalars ℚ ℝ C(X, A)
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact NormedSpace.map_exp
    ((Pi.evalRingHom (fun _ : X ↦ A) z).comp (ContinuousMap.coeFnRingHom (α := X) (β := A)))
    (continuous_eval_const z) (v : C(X, A))

/-- The norm of the Lie algebra of `U(C(X, A))` is the supremum norm. -/
theorem norm_eq_iSup (v : skewAdjoint.submodule ℝ C(X, A)) :
    ‖v‖ = ⨆ z : X, ‖(v : C(X, A)) z‖ :=
  ContinuousMap.norm_eq_iSup_norm (v : C(X, A))

/-- **Continuous gauge groups of unitaries** (cf. [Lar19, Corollary 5.16], for continuous maps):
if `‖γ(z) - 1‖ < 2` for all `z`, there is a unique `v` with `‖v‖ < π` and `exp v = γ`; the
segment `t ↦ exp(t v)` is minimizing and `d(1, γ) = ‖v‖ = sup {‖v(z)‖ : z ∈ X}`. -/
theorem existsUnique_exp_eq_of_forall_norm_lt {γ : UnitaryGroup C(X, A)}
    (hγ : ∀ z, ‖val γ z - 1‖ < 2) :
    ∃! v : skewAdjoint.submodule ℝ C(X, A), ‖v‖ < Real.pi ∧ exp v = γ ∧
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ C(X, A)))).dist
        1 γ = ENNReal.ofReal (⨆ z : X, ‖(v : C(X, A)) z‖) := by
  have hb : γ ∈ ballTwo := by
    change ‖val γ - 1‖ < 2
    rw [ContinuousMap.norm_lt_iff _ two_pos]
    exact hγ
  refine ⟨log γ, ⟨norm_log_lt hb, exp_log hb, ?_⟩, fun w hw ↦ ?_⟩
  · rw [← norm_eq_iSup]
    exact dist_one_eq_norm_log hb
  · rw [← hw.2.1]
    exact (log_exp hw.1).symm

end LocallyConvex.LieGroups.UnitaryGroup
