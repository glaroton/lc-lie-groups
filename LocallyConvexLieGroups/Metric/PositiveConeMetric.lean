/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.PositiveCone
public import LocallyConvexLieGroups.Metric.UnitGroupFlat
public import LocallyConvexLieGroups.ForMathlib.PolarDecomposition
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The quotient metric of `A^× / U(A)` at `p = g g*`

Let `A` be a unital C⋆-algebra, `G = A^×` with the left-invariant metric of the operator norm
and `π(g) = g g*` the projection onto the positive invertible elements. For a `C¹` curve `g_t`
in `A^×` and `p_t = g_t g_t*`, the speed of `π ∘ g` for the quotient metric is

  `μ = ‖Re (g⁻¹ g')‖ = (1/2) ‖p^{-1/2} p' p^{-1/2}‖`,

which is [Lar19, Theorem 5.5, (5.5)] for the uniform norm.

## Main results

* `CStarAlgebra.norm_inverse_sqrt_conj`: `‖p^{-1/2} (g y g*) p^{-1/2}‖ = ‖y‖` for `p = g g*`.
* `UnitGroup.hasDerivAt_val_mul_star`: `(g g*)' = g (x + x*) g*` with `x = g⁻¹ g'`.
* `UnitGroup.quotientMetric_velocity_proj`: `μ = ‖Re (g⁻¹ g')‖`.
* `UnitGroup.quotientMetric_velocity_proj_eq`: `μ = (1/2) ‖p^{-1/2} p' p^{-1/2}‖`.

## Subtleties

* The statements are for the speed of the curves `π ∘ g`, with `p'` the derivative in `A` of
  `t ↦ g_t g_t*`; each `C¹` curve of the quotient is locally of this form. The tangent bundle of
  the cone is not used.
* The slice is assumed to have `ker π_{*1}` equal to the skew-adjoint elements, as the one of
  `UnitGroup.exists_isSlice_unitary`.
* Only the uniform norm is considered; for the symmetric norms of [Lar19, Theorem 5.5] one
  needs the inequality of Thompson used in [Lar19, Lemma 5.4]. The geodesics and their
  minimality in that theorem are not formalized here.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- `‖p^{-1/2} (g y g*) p^{-1/2}‖ = ‖y‖` for `g` invertible and `p = g g*`: the element
`p^{-1/2} g` is unitary. -/
theorem norm_inverse_sqrt_conj {g : A} (hg : IsUnit g) (y : A) :
    ‖Ring.inverse (CFC.sqrt (g * star g)) * (g * y * star g) *
      Ring.inverse (CFC.sqrt (g * star g))‖ = ‖y‖ := by
  set ri : A := Ring.inverse (CFC.sqrt (g * star g)) with hri
  have hw : polarUnitary (star g) ∈ unitary A := polarUnitary_mem_unitary hg.star
  have hw' : polarUnitary (star g) = star g * ri := by rw [polarUnitary, star_star]
  have hrs : star ri = ri := by
    rw [hri, ← Ring.inverse_star, (CFC.sqrt_nonneg (g * star g)).isSelfAdjoint.star_eq]
  have hsw : star (polarUnitary (star g)) = ri * g := by
    rw [hw', star_mul, star_star, hrs]
  have e : ri * (g * y * star g) * ri =
      star (polarUnitary (star g)) * y * polarUnitary (star g) := by
    rw [hsw, hw']
    simp only [mul_assoc]
  rw [e, CStarRing.norm_mul_mem_unitary _ hw,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hw)]

end CStarAlgebra

namespace LocallyConvex.LieGroups.UnitGroup

universe u

variable {A : Type u} [CStarAlgebra A] {F : Type u} [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
  [T2Space F]

omit [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- `(g g*)' = g (x + x*) g*`, with `x = g⁻¹ g'`. -/
theorem hasDerivAt_val_mul_star {γ : ℝ → UnitGroup A} (hγ : IsCkCurve A 1 γ) (t : ℝ) :
    HasDerivAt (fun s ↦ val (γ s) * star (val (γ s)))
      (val (γ t) * (MBLieGroup.leftTriv A (velocity A γ t) +
        star (MBLieGroup.leftTriv A (velocity A γ t))) * star (val (γ t))) t := by
  have h := hasDerivAt_val_velocity hγ t
  refine (h.mul h.star).congr_deriv ?_
  rw [star_mul]
  noncomm_ring

/-- **[Lar19, Theorem 5.5, (5.5)]**, first equality, for the uniform norm: the speed of
`π ∘ g` for the quotient metric is `‖Re (g⁻¹ g')‖`. -/
theorem quotientMetric_velocity_proj {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    (hker : hS.lieKer = (isHom_starInv (A := A)).fixedSpace)
    {γ : ℝ → UnitGroup A} (hγ : IsCkCurve A 1 γ) (t : ℝ) :
    (hS.quotientMetric isAdInvariantOn_unitary).toFun (velocity F (hS.proj ∘ γ) t) =
      ‖(1 / 2 : ℝ) • (MBLieGroup.leftTriv A (velocity A γ t) +
        star (MBLieGroup.leftTriv A (velocity A γ t)))‖ := by
  rw [hS.quotientMetric_velocity_proj isAdInvariantOn_unitary hγ t, hker]
  exact quotSeminorm_skewAdjoint _

/-- **[Lar19, Theorem 5.5, (5.5)]** for the uniform norm: if `p_t = g_t g_t*`, the speed of
`π ∘ g` for the quotient metric is `(1/2) ‖p^{-1/2} p' p^{-1/2}‖`. -/
theorem quotientMetric_velocity_proj_eq [PartialOrder A] [StarOrderedRing A] {V : Set F}
    {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    (hker : hS.lieKer = (isHom_starInv (A := A)).fixedSpace)
    {γ : ℝ → UnitGroup A} (hγ : IsCkCurve A 1 γ) (t : ℝ) {p' : A}
    (hp : HasDerivAt (fun s ↦ val (γ s) * star (val (γ s))) p' t) :
    (hS.quotientMetric isAdInvariantOn_unitary).toFun (velocity F (hS.proj ∘ γ) t) =
      (1 / 2 : ℝ) * ‖Ring.inverse (CFC.sqrt (val (γ t) * star (val (γ t)))) * p' *
        Ring.inverse (CFC.sqrt (val (γ t) * star (val (γ t))))‖ := by
  rw [quotientMetric_velocity_proj hS hker hγ t, hp.unique (hasDerivAt_val_mul_star hγ t),
    CStarAlgebra.norm_inverse_sqrt_conj (isUnit_val (γ t)), norm_smul,
    Real.norm_of_nonneg (by norm_num)]

end LocallyConvex.LieGroups.UnitGroup
