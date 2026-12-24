/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.SymmetricSubgroup
public import LocallyConvexLieGroups.LieAlgebra.Adjoint

/-!
# The involution `g ↦ (g*)⁻¹` of `A^×`, and `GL(A) / U(A)`

Let `A` be a real Banach `*`-algebra. On the group of units `A^×`, the map `σ(g) = (g*)⁻¹` is an
involutive automorphism of Lie groups, with `L(σ) v = -v*`. Its fixed points are the unitary
elements, so by `MBLieGroup.isSplitLieSubgroup_eqLocus` **the unitary group is a split Lie
subgroup of `A^×`**, with Lie algebra the skew-adjoint elements and complement the self-adjoint
elements. Hence `A^× / U(A)` is a manifold modeled on the self-adjoint elements: for a
C⋆-algebra, the cone of positive invertible elements `{g g* : g ∈ A^×}`
([Lar19, §5.5]).

## Main definitions

* `UnitGroup.starInv`: the automorphism `g ↦ (g*)⁻¹`.

## Main results

* `UnitGroup.isHom_starInv`, `UnitGroup.lieEnd_starInv`: `σ` is a morphism of Lie groups, with
  `L(σ) v = -v*`.
* `UnitGroup.isSplitLieSubgroup_unitary`: the unitary elements are a split Lie subgroup of `A^×`.
* `UnitGroup.inv_mul_mem_eqLocus_starInv_iff`: `g U(A) = h U(A)` iff `g g* = h h*`.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [H. Upmeier, *Symmetric Banach Manifolds and Jordan C\*-Algebras*][Upm85]
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.UnitGroup

universe u

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [StarModule ℝ A] [ContinuousStar A]

/-- The automorphism `g ↦ (g*)⁻¹` of `Aˣ`. -/
def starInvUnits : Aˣ →* Aˣ where
  toFun g := (star g)⁻¹
  map_one' := by rw [star_one, inv_one]
  map_mul' g h := by rw [star_mul, mul_inv_rev]

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
theorem starInvUnits_starInvUnits (g : Aˣ) : starInvUnits (starInvUnits g) = g := by
  change (star (star g)⁻¹)⁻¹ = g
  rw [star_inv, star_star, inv_inv]

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
theorem starInvUnits_eq_iff (g : Aˣ) : starInvUnits g = g ↔ star (g : A) * g = 1 := by
  change (star g)⁻¹ = g ↔ _
  rw [inv_eq_iff_eq_inv, eq_inv_iff_mul_eq_one, Units.ext_iff]
  rfl

/-- **The automorphism `g ↦ (g*)⁻¹`** of the group of units. -/
def starInv : UnitGroup A →* UnitGroup A := starInvUnits (A := A)

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
theorem val_starInv (g : UnitGroup A) : val (starInv g) = star (val g⁻¹) := rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
/-- `σ` is an involution. -/
theorem starInv_starInv (g : UnitGroup A) : starInv (starInv g) = g :=
  starInvUnits_starInvUnits (A := A) g

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
/-- The fixed points of `σ` are the unitary elements. -/
theorem mem_eqLocus_starInv {g : UnitGroup A} :
    g ∈ (starInv (A := A)).eqLocus (MonoidHom.id _) ↔ star (val g) * val g = 1 :=
  starInvUnits_eq_iff (A := A) g

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
/-- `g` and `h` are in the same class modulo the unitary elements iff `g g* = h h*`. -/
theorem inv_mul_mem_eqLocus_starInv_iff (g h : UnitGroup A) :
    g⁻¹ * h ∈ (starInv (A := A)).eqLocus (MonoidHom.id _) ↔
      val g * star (val g) = val h * star (val h) := by
  have key : ∀ g h : Aˣ, starInvUnits (g⁻¹ * h) = g⁻¹ * h ↔ g * star g = h * star h := by
    intro g h
    change (star (g⁻¹ * h))⁻¹ = g⁻¹ * h ↔ _
    rw [star_mul, mul_inv_rev, star_inv, inv_inv, mul_inv_eq_iff_eq_mul, mul_assoc,
      eq_inv_mul_iff_mul_eq]
  exact (key g h).trans Units.ext_iff

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem continuous_starInv : Continuous (starInv (A := A)) := by
  have h : Continuous fun g : UnitGroup A ↦ star (val g⁻¹) :=
    continuous_star.comp ((isOpenEmbedding_val A).continuous.comp continuous_inv)
  exact (isOpenEmbedding_val A).isInducing.continuous_iff.2 h

/-- **`g ↦ (g*)⁻¹` is a morphism of Lie groups.** -/
theorem isHom_starInv : MBLieGroup.IsHom A A (starInv (A := A)) := fun k ↦ by
  refine ⟨continuous_starInv.continuousOn, fun x _ ↦ ?_⟩
  have hs : ContDiffMBOn k
      (fun a : A ↦ ((starL' ℝ : A ≃L[ℝ] A) : A →L[ℝ] A) (Ring.inverse (a + 1) - 1))
      {a : A | IsUnit (a + 1)} :=
    ContDiffMBOn.comp isOpen_unitsShift isOpen_univ
      (((starL' ℝ : A ≃L[ℝ] A) : A →L[ℝ] A).contDiffMBOn k univ) (smoothMBOn_invChart k)
      (mapsTo_univ _ _)
  refine ContDiffMBOn.congr_of_isOpen
    (isOpen_chartDomain isOpen_univ continuous_starInv.continuousOn _ _) (fun a ha ↦ ?_)
    (hs.mono fun a ha ↦ (mem_target_iff x).1 ha.1)
  change star (Ring.inverse (a + 1) - 1) = unitChart A (starInv ((chartAt A x).symm a))
  rw [unitChart, val_starInv, val_inv, val_chartAt_symm _ ha.1, star_sub, star_one]

/-- **`L(σ) v = -v*`.** -/
theorem lieEnd_starInv (v : A) : (isHom_starInv (A := A)).lieEnd v = -star v := by
  change dMB (MBLieGroup.IsHom.localRep (E := A) (F := A) (starInv (A := A)))
    (chartAt A (1 : UnitGroup A) 1, v) = _
  have h0 : chartAt A (1 : UnitGroup A) 1 = 0 := by
    change unitChart A 1 = 0; simp [unitChart]
  have hev : MBLieGroup.IsHom.localRep (E := A) (F := A) (starInv (A := A)) =ᶠ[𝓝 (0 : A)]
      fun z ↦ ((starL' ℝ : A ≃L[ℝ] A) : A →L[ℝ] A) (Ring.inverse (z + 1)) - 1 := by
    have ht : (chartAt A (1 : UnitGroup A)).target ∈ 𝓝 (0 : A) := by
      rw [← h0]
      exact (chartAt A (1 : UnitGroup A)).open_target.mem_nhds
        ((chartAt A (1 : UnitGroup A)).map_source (mem_chart_source A 1))
    filter_upwards [ht] with z hz
    change unitChart A (starInv ((chartAt A (1 : UnitGroup A)).symm z)) =
      star (Ring.inverse (z + 1)) - 1
    rw [unitChart, val_starInv, val_inv, val_chartAt_symm _ hz]
  rw [h0, dMB_congr_of_eventuallyEq hev]
  have h1 : HasFDerivAt (fun z : A ↦ z + 1) (ContinuousLinearMap.id ℝ A) 0 :=
    (hasFDerivAt_id (0 : A)).add_const 1
  have h2 : HasFDerivAt (Ring.inverse : A → A)
      (-ContinuousLinearMap.mulLeftRight ℝ A ↑(1 : Aˣ)⁻¹ ↑(1 : Aˣ)⁻¹) ((0 : A) + 1) := by
    rw [zero_add]; exact hasFDerivAt_ringInverse (1 : Aˣ)
  have h3 := (((starL' ℝ : A ≃L[ℝ] A) : A →L[ℝ] A).hasFDerivAt.comp (0 : A)
    (h2.comp (0 : A) h1)).sub_const 1
  refine ((h3.hasDirDerivAt v).dMB_eq).trans ?_
  simp

/-- **The unitary elements are a split Lie subgroup of `A^×`**, with Lie algebra the
skew-adjoint elements and complement the self-adjoint elements. Hence `A^× / U(A)` is a manifold
modeled on the self-adjoint elements. -/
theorem isSplitLieSubgroup_unitary :
    MBLieGroup.IsSplitLieSubgroup (expUnit (A := A))
      ((starInv (A := A)).eqLocus (MonoidHom.id _)) (isHom_starInv (A := A)).fixedSpace
      (isHom_starInv (A := A)).antiFixedSpace :=
  MBLieGroup.isSplitLieSubgroup_eqLocus isExp_exp isHom_starInv starInv_starInv

/-- The Lie algebra of the unitary elements: the skew-adjoint elements. -/
theorem mem_fixedSpace_starInv {v : A} :
    v ∈ (isHom_starInv (A := A)).fixedSpace ↔ star v = -v := by
  rw [MBLieGroup.IsHom.mem_fixedSpace, lieEnd_starInv, neg_eq_iff_eq_neg]

/-- The complement: the self-adjoint elements. -/
theorem mem_antiFixedSpace_starInv {v : A} :
    v ∈ (isHom_starInv (A := A)).antiFixedSpace ↔ star v = v := by
  rw [MBLieGroup.IsHom.mem_antiFixedSpace, lieEnd_starInv, neg_inj]

end LocallyConvex.LieGroups.UnitGroup
