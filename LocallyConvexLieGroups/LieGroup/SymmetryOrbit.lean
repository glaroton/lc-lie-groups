/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.SymmetricSubgroup
public import LocallyConvexLieGroups.LieGroup.UnitaryExp

/-!
# Centralizers of symmetries in `A^×` and `U(A)`

Two instances of `MBLieGroup.isSplitLieSubgroup_centralizer`, for a real Banach algebra `A`:

* in the group of units `A^×`, the centralizer of a symmetry `s` (`s² = 1`) is a split Lie
  subgroup, with Lie algebra the commutant `{v : s v s⁻¹ = v}` and complement
  `{v : s v s⁻¹ = -v}`;
* in the unitary group `U(A)` of a Banach `*`-algebra, the centralizer of a unitary symmetry is a
  split Lie subgroup.

Hence the conjugacy class of `s` (the orbit `{g s g⁻¹}`, a Grassmannian when `s = 2p - 1` for an
idempotent `p`) is a manifold `G / Z(s)`, and `MBLieGroup.IsSlice.dist_quotientMetric_of_split`
gives the distance of its quotient metrics.

## Main results

* `UnitGroup.isSplitLieSubgroup_centralizer`, `UnitGroup.mem_fixedSpace_conj`,
  `UnitGroup.mem_antiFixedSpace_conj`.
* `UnitaryGroup.isSplitLieSubgroup_centralizer`.

## References

* [H. Upmeier, *Symmetric Banach Manifolds and Jordan C\*-Algebras*][Upm85]
-/

@[expose] public section

open Set
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups

universe u

namespace UnitGroup

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **The centralizer of a symmetry of `A^×` is a split Lie subgroup.** -/
theorem isSplitLieSubgroup_centralizer {s : UnitGroup A} (hs : s * s = 1) :
    MBLieGroup.IsSplitLieSubgroup (expUnit (A := A)) (Subgroup.centralizer {s})
      (MBLieGroup.isHom_conjHom A s).fixedSpace (MBLieGroup.isHom_conjHom A s).antiFixedSpace :=
  MBLieGroup.isSplitLieSubgroup_centralizer isExp_exp hs

theorem lieEnd_conjHom (s : UnitGroup A) (v : A) :
    (MBLieGroup.isHom_conjHom A s).lieEnd v = val s * v * val s⁻¹ :=
  Ad_apply s (MBLieGroup.LieAlg.toModel.symm v)

/-- The Lie algebra of the centralizer of `s` is the commutant of `s`. -/
theorem mem_fixedSpace_conj {s : UnitGroup A} {v : A} :
    v ∈ (MBLieGroup.isHom_conjHom A s).fixedSpace ↔ val s * v * val s⁻¹ = v := by
  rw [MBLieGroup.IsHom.mem_fixedSpace, lieEnd_conjHom]

/-- The complement: the elements that anticommute with `s`. -/
theorem mem_antiFixedSpace_conj {s : UnitGroup A} {v : A} :
    v ∈ (MBLieGroup.isHom_conjHom A s).antiFixedSpace ↔ val s * v * val s⁻¹ = -v := by
  rw [MBLieGroup.IsHom.mem_antiFixedSpace, lieEnd_conjHom]

end UnitGroup

namespace UnitaryGroup

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [NormedStarGroup A] [StarModule ℝ A]

/-- **The centralizer of a unitary symmetry is a split Lie subgroup of `U(A)`.** -/
theorem isSplitLieSubgroup_centralizer {s : UnitaryGroup A} (hs : s * s = 1) :
    MBLieGroup.IsSplitLieSubgroup (exp (A := A)) (Subgroup.centralizer {s})
      (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).fixedSpace
      (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).antiFixedSpace := by
  have hcl : IsClosed ((skewAdjoint.submodule ℝ A : Submodule ℝ A) : Set A) :=
    isClosed_eq continuous_star continuous_neg
  have : CompleteSpace (skewAdjoint.submodule ℝ A) := hcl.completeSpace_coe
  exact MBLieGroup.isSplitLieSubgroup_centralizer isExp_exp hs

end UnitaryGroup

end LocallyConvex.LieGroups
