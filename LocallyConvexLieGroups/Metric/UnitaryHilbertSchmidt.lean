/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitaryIdeal
public import LocallyConvexLieGroups.ForMathlib.HilbertSchmidt

/-!
# The Hilbert–Schmidt unitary group

Let `H` be an infinite-dimensional complex Hilbert space. The Hilbert–Schmidt operators
`B₂(H)`, with the Hilbert–Schmidt norm `‖T‖₂² = ∑ ‖T bᵢ‖²`, are a symmetrically normed ideal of
`B(H)` (`isSymmetricNormIdeal_hilbertSchmidt`). Therefore [Lar19, §5.3.1] applies: in the
unitary group of `ℝ 1 + B₂(H)`, with the bi-invariant Finsler metric of the Hilbert–Schmidt
norm,

  `d₂(1, e^x) = ‖x‖₂` for `x ∈ B₂(H)` skew-adjoint with `‖x‖₂ < π`

(`HilbertSchmidt.dist_one_exp`).

## Subtleties

* In finite dimension `1 ∈ B₂(H)` and `B₂(H) = B(H)` is not a proper ideal; that case is
  covered by `UnitaryGroup.dist_one_exp_of_le`.
* The radius `π` is not optimal: every element of the Hilbert–Schmidt unitary group is reached
  by a short one-parameter group ([Lar19, §5.3.1] and the references there). This is not
  formalized.

## References

* [Lar19] G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their
  homogeneous spaces*, Forum Math. 31 (2019), §5.3.
-/

@[expose] public section

open Set Filter WithLp
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u v

variable {ι : Type v} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (b : HilbertBasis ι ℂ H)

/-- **The Hilbert–Schmidt operators of an infinite-dimensional Hilbert space are a
symmetrically normed ideal of `B(H)`** ([Lar19, §5.3]). -/
theorem isSymmetricNormIdeal_hilbertSchmidt [Infinite ι] :
    IsSymmetricNormIdeal (HilbertSchmidt.incl b) where
  injective := HilbertSchmidt.incl_injective
  ne_one x hx := by
    have h1 : IsHilbertSchmidt b 1 := by
      have h := x.isHilbertSchmidt
      rwa [← HilbertSchmidt.incl_apply, hx] at h
    have h2 := (isHilbertSchmidt_iff_summable b).1 h1
    simp only [one_apply_eq_self, b.orthonormal.1, one_pow] at h2
    exact one_ne_zero ((summable_const_iff (1 : ℝ)).1 h2)
  norm_le := HilbertSchmidt.opNorm_le
  mul_mem x a := by
    refine ⟨⟨x.toCLM * a, ?_⟩, rfl⟩
    change IsHilbertSchmidt b (x.toCLM * a)
    rw [isHilbertSchmidt_iff]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (by simp) ((isHilbertSchmidt_iff b).1 x.isHilbertSchmidt))
      (hsSq_mul_le' b x.toCLM a)
  norm_conj u hu x y hy := by
    refine HilbertSchmidt.norm_eq_of_hsSq_eq ?_
    have h : y.toCLM = u * x.toCLM * star u := hy
    rw [h, hsSq_unitary_conj b hu]

/-- **One-parameter groups are short in the Hilbert–Schmidt unitary group**
([Lar19, §5.3.1]): for `x` Hilbert–Schmidt and skew-adjoint with `‖x‖₂ < π`, the distance from
`1` to `e^x` for the bi-invariant Finsler metric of the Hilbert–Schmidt norm is `‖x‖₂`. -/
theorem HilbertSchmidt.dist_one_exp [Infinite ι] {x : HilbertSchmidt b} (hx : star x = -x)
    (hπ : ‖x‖ < Real.pi) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler
      (skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ (HilbertSchmidt b)))))).dist 1
        (UnitaryGroup.exp (A := WithLp 1 (Unitization ℝ (HilbertSchmidt b)))
          (skewOfIdeal x hx)) = ENNReal.ofReal ‖x‖ :=
  (isSymmetricNormIdeal_hilbertSchmidt b).dist_one_exp_skewOfIdeal hx hπ

end LocallyConvex.LieGroups
