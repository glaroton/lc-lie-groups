/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitaryIdeal
public import LocallyConvexLieGroups.ForMathlib.Schatten

/-!
# The `p`-Schatten unitary groups

Let `H` be an infinite-dimensional complex Hilbert space and `1 ≤ p < ∞`. The `p`-Schatten
operators `B_p(H)`, with the `p`-Schatten norm, are a symmetrically normed ideal of `B(H)`
(`isSymmetricNormIdeal_schatten`). Therefore [Lar19, §5.3.1] applies: in the unitary group of
`ℝ 1 + B_p(H)`, with the bi-invariant Finsler metric of the `p`-norm,

  `d_p(1, e^x) = ‖x‖_p` for `x ∈ B_p(H)` skew-adjoint with `‖x‖_p < π`

(`Schatten.dist_one_exp`).

## Subtleties

* For `p ≠ 2` the `p`-norm is not a Hilbert norm, and for `p = 1` it is not even smooth or
  strictly convex: the metric is Finsler, and the statement only says that the one-parameter
  group is *a* shortest curve.
* In finite dimension `1 ∈ B_p(H)` and `B_p(H) = B(H)` is not a proper ideal; that case is
  covered by `UnitaryGroup.dist_one_exp_of_le`.
* The condition `‖x‖_p < π` is not optimal: it can be replaced by `‖x‖ ≤ π` for the operator
  norm (`Schatten.dist_one_exp_of_opNorm_le`, `Metric/UnitarySchattenRadius.lean`).
* The case `p = 2` gives the Hilbert–Schmidt norm (`schattenENorm_two_rpow` in
  `ForMathlib/SchattenTwo.lean`); `schattenTwoEquiv b` identifies `Schatten H 2` with
  `HilbertSchmidt b`.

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

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {p : ℝ} [Fact (1 ≤ p)]

/-- **The `p`-Schatten operators of an infinite-dimensional Hilbert space are a symmetrically
normed ideal of `B(H)`** ([Lar19, §5.3]). -/
theorem isSymmetricNormIdeal_schatten (hH : ¬ FiniteDimensional ℂ H) :
    IsSymmetricNormIdeal (Schatten.incl H p) where
  injective := Schatten.incl_injective
  ne_one x hx := by
    have h := x.schattenENorm_lt_top
    rw [← Schatten.incl_apply, hx,
      schattenENorm_one (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) hH] at h
    exact lt_irrefl _ h
  norm_le := Schatten.opNorm_le
  mul_mem x a :=
    ⟨Schatten.mk (x.toCLM * a) ((schattenENorm_mul_le' (Fact.out : 1 ≤ p) x.toCLM a).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top x.schattenENorm_lt_top)), rfl⟩
  norm_conj u hu x y hy := by
    refine Schatten.norm_eq_of_eq ?_
    have h : y.toCLM = u * x.toCLM * star u := hy
    rw [h, schattenENorm_mul_unitary (Unitary.star_mem hu), schattenENorm_unitary_mul hu]

/-- **One-parameter groups are short in the `p`-Schatten unitary group** ([Lar19, §5.3.1]):
for `x` in `B_p(H)` skew-adjoint with `‖x‖_p < π`, the distance from `1` to `e^x` for the
bi-invariant Finsler metric of the `p`-Schatten norm is `‖x‖_p`. -/
theorem Schatten.dist_one_exp (hH : ¬ FiniteDimensional ℂ H) {x : Schatten H p}
    (hx : star x = -x) (hπ : ‖x‖ < Real.pi) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler
      (skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ (Schatten H p)))))).dist 1
        (UnitaryGroup.exp (A := WithLp 1 (Unitization ℝ (Schatten H p)))
          (skewOfIdeal x hx)) = ENNReal.ofReal ‖x‖ :=
  (isSymmetricNormIdeal_schatten hH).dist_one_exp_skewOfIdeal hx hπ

end LocallyConvex.LieGroups
