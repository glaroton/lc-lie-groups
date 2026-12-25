/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.Uniform
public import LocallyConvexLieGroups.Metric.LocalMinimalityBanach
public import LocallyConvexLieGroups.LieAlgebra.Adjoint

/-!
# The left invariant metric of the invertible group of a Banach algebra is R-uniform

Let `A` be a real Banach algebra with `‖1‖ = 1`. The left invariant metric of the norm in the
group `A^×`, `|v|_g = ‖g⁻¹ v‖`, is R-uniform with `R(g) = ‖g‖ ‖g⁻¹‖` ([Lar19, §5.4]), since
`Ad(g⁻¹) v = g⁻¹ v g`. Hence right translations are Lipschitz, and the group operations are
continuous for its distance ([Lar19, Proposition 2.10]).

## Main results

* `UnitGroup.norm_Ad_le`: `‖Ad(g) v‖ ≤ ‖g‖ ‖g⁻¹‖ ‖v‖`.
* `UnitGroup.isRUniform_normFinsler`: the left invariant metric of the norm is R-uniform.
* `UnitGroup.dist_mul_right_le`: `d(x g, y g) ≤ ‖g‖ ‖g⁻¹‖ d(x, y)`.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.UnitGroup

universe u

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **`‖Ad(g) v‖ ≤ ‖g‖ ‖g⁻¹‖ ‖v‖`** in the group of invertible elements of a Banach algebra. -/
theorem norm_Ad_le (g : UnitGroup A) (v : A) :
    MBLieGroup.normFinsler A (MBLieGroup.Ad A g v : A) ≤
      ‖val g‖ * ‖val g⁻¹‖ * MBLieGroup.normFinsler A v := by
  change ‖MBLieGroup.LieAlg.toModel (MBLieGroup.Ad A g v)‖ ≤ ‖val g‖ * ‖val g⁻¹‖ * ‖(v : A)‖
  have h := Ad_apply g (MBLieGroup.LieAlg.toModel.symm v)
  refine (congrArg norm h).le.trans ((norm_mul_le _ _).trans ?_)
  have h2 : ‖val g * MBLieGroup.LieAlg.toModel
      ((MBLieGroup.LieAlg.toModel (E := A) (G := UnitGroup A)).symm v)‖ ≤ ‖val g‖ * ‖(v : A)‖ :=
    norm_mul_le (val g) v
  calc _ ≤ ‖val g‖ * ‖(v : A)‖ * ‖val g⁻¹‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = ‖val g‖ * ‖val g⁻¹‖ * ‖(v : A)‖ := by ring

omit [NormedAlgebra ℝ A] in
/-- `g ↦ ‖g‖ ‖g⁻¹‖` is continuous on the group of invertible elements. -/
theorem continuous_norm_mul_norm_inv :
    Continuous fun g : UnitGroup A ↦ ‖val g‖ * ‖val g⁻¹‖ :=
  ((isOpenEmbedding_val A).continuous.norm).mul
    (((isOpenEmbedding_val A).continuous.comp continuous_inv).norm)

variable [NormOneClass A]

/-- **The left invariant metric of the norm in `A^×` is R-uniform**, with
`R(g) = ‖g‖ ‖g⁻¹‖` ([Lar19, §5.4]). -/
theorem isRUniform_normFinsler :
    MBLieGroup.IsRUniform (MBLieGroup.leftFinsler (G := UnitGroup A) (MBLieGroup.normFinsler A))
      (fun g ↦ ‖val g‖ * ‖val g⁻¹‖) :=
  MBLieGroup.isRUniform_leftFinsler _ continuous_norm_mul_norm_inv.upperSemicontinuous
    (by simp [val_one]) fun g v ↦ by
      have h := norm_Ad_le g⁻¹ v
      rwa [inv_inv, mul_comm ‖val g⁻¹‖] at h

/-- **Right translations of `A^×` are Lipschitz** for the left invariant distance of the norm:
`d(x g, y g) ≤ ‖g‖ ‖g⁻¹‖ d(x, y)` ([Lar19, Proposition 2.10(3)]). -/
theorem dist_mul_right_le (g x y : UnitGroup A) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler A)).dist (x * g) (y * g) ≤
      ENNReal.ofReal (‖val g‖ * ‖val g⁻¹‖) *
        (MBLieGroup.leftFinsler (MBLieGroup.normFinsler A)).dist x y := by
  refine (isRUniform_normFinsler (A := A)).dist_mul_right_le ?_ x y
  have h : (1 : ℝ) ≤ ‖val g‖ * ‖val g⁻¹‖ := by
    have := norm_mul_le (val g) (val g⁻¹)
    rwa [← val_mul, mul_inv_cancel, val_one, norm_one] at this
  exact lt_of_lt_of_le one_pos h

end LocallyConvex.LieGroups.UnitGroup
