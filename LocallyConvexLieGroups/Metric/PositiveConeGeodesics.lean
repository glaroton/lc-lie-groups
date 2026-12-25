/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.PositiveCone
public import LocallyConvexLieGroups.Metric.UnitGroupNorm
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Segments `g e^{tv}` with `v* = v` are minimizing in the invertible group of a C⋆-algebra

Let `A` be a unital C⋆-algebra, `d` the distance of the left invariant metric of the operator
norm in `A^×`, and `v* = v`. Then ([Lar19, Proposition 5.11(1)], and [Lar19, Theorem 5.6] for
operators)

  `‖v‖ = d(1, e^v) = d(e^v, U(A))`,

so `t ↦ g e^{tv}` is shorter than any other path joining its endpoints, and it is an isometric
lift of a minimizing path of `A^× / U(A)` (the positive invertible elements).

The proof here is elementary: `log ‖g‖` and `log ‖g⁻¹‖` are `1`-Lipschitz for `d`
(`UnitGroup.norm_val_le_of_reach`), they do not change when `g` is multiplied by a unitary, and
for `v* = v` one of `‖e^v‖`, `‖e^{-v}‖` is `e^{‖v‖}`, since `‖v‖` or `-‖v‖` is in the spectrum
of `v`. In [Lar19] the result follows from the geometry of the cone of positive invertible
elements (the exponential metric increasing property).

## Main results

* `UnitGroup.le_dist_expUnit_mul`: `‖v‖ ≤ d(1, e^v k)` for `v* = v` and `k` unitary.
* `UnitGroup.dist_one_expUnit`: `d(1, e^v) = ‖v‖`.
* `UnitGroup.iInf_dist_expUnit_mul`: `inf {d(g, g e^v k) : k ∈ U(A)} = ‖v‖`.
* `UnitGroup.exists_isSlice_unitary_dist_expUnit`: on the manifold `A^× / U(A)`, the distance
  of the quotient metric between `π(g)` and `π(g e^v)` is `‖v‖`.

## Subtleties

* Only the operator norm is treated: the argument uses `‖e^v‖`, not a symmetric norm of an
  ideal ([Lar19, Theorem 5.6] is for symmetric norms).
* There is no bound on `‖v‖`: the segments are minimizing for all time. Uniqueness of the
  minimizing path fails for the operator norm and is not discussed.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.UnitGroup

universe u

variable {A : Type u} [CStarAlgebra A]

/-- For `v* = v`, one of `‖e^v‖`, `‖e^{-v}‖` is at least `e^{‖v‖}`. -/
theorem exp_norm_le_max [Nontrivial A] {v : A} (hv : IsSelfAdjoint v) :
    Real.exp ‖v‖ ≤ max ‖NormedSpace.exp v‖ ‖NormedSpace.exp (-v)‖ := by
  have key : ∀ {w : A} {r : ℝ}, r ∈ spectrum ℝ w → Real.exp r ≤ ‖NormedSpace.exp w‖ :=
    fun {w r} hr ↦ by
      have h := spectrum.norm_le_norm_of_mem (spectrum.exp_mem_exp w hr)
      rwa [← Real.exp_eq_exp_ℝ, Real.norm_of_nonneg (Real.exp_pos r).le] at h
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum v hv with h | h
  · exact (key h).trans (le_max_left _ _)
  · have h' : ‖v‖ ∈ spectrum ℝ (-v) := by
      rw [← spectrum.neg_eq]
      exact Set.mem_neg.2 h
    exact (key h').trans (le_max_right _ _)

/-- The elements fixed by `g ↦ (g*)⁻¹` are unitary. -/
theorem val_mem_unitary {k : UnitGroup A}
    (hk : k ∈ (starInv (A := A)).eqLocus (MonoidHom.id _)) : val k ∈ unitary A := by
  have h1 : star (val k) * val k = 1 := mem_eqLocus_starInv.1 hk
  have h2 : val k * val k⁻¹ = 1 := by rw [← val_mul, mul_inv_cancel, val_one]
  have h3 : val k⁻¹ = star (val k) := by
    calc val k⁻¹ = (star (val k) * val k) * val k⁻¹ := by rw [h1, one_mul]
      _ = star (val k) := by rw [mul_assoc, h2, mul_one]
  exact ⟨h1, by rw [← h3]; exact h2⟩

/-- **`‖v‖ ≤ d(1, e^v k)`** for `v* = v` and `k` unitary ([Lar19, Proposition 5.11(1)]). -/
theorem le_dist_expUnit_mul {v : A} (hv : IsSelfAdjoint v) {k : UnitGroup A}
    (hk : k ∈ (starInv (A := A)).eqLocus (MonoidHom.id _)) :
    ENNReal.ofReal ‖v‖ ≤
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler A)).dist 1 (expUnit v * k) := by
  refine le_iInf fun L ↦ ENNReal.ofReal_le_ofReal ?_
  obtain ⟨L, hL⟩ := L
  change ‖v‖ ≤ L
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim v 0, norm_zero]
    exact hL.nonneg
  obtain ⟨h1, h2⟩ := norm_val_le_of_reach hL
  have hku := val_mem_unitary hk
  have hku' := val_mem_unitary (inv_mem hk)
  rw [val_mul, val_expUnit, CStarRing.norm_mul_mem_unitary _ hku, val_one, norm_one,
    one_mul] at h1
  rw [mul_inv_rev, ← (isExp_exp (A := A)).exp_neg, val_mul, val_expUnit,
    CStarRing.norm_mem_unitary_mul _ hku', inv_one, val_one, norm_one, one_mul] at h2
  exact Real.exp_le_exp.1 ((exp_norm_le_max hv).trans (max_le h1 h2))

/-- **`d(1, e^v) = ‖v‖` for `v* = v`**: the segment `t ↦ e^{tv}` is minimizing for the left
invariant metric of the operator norm ([Lar19, Proposition 5.11(1)]). -/
theorem dist_one_expUnit {v : A} (hv : IsSelfAdjoint v) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler A)).dist 1 (expUnit v) =
      ENNReal.ofReal ‖v‖ := by
  refine le_antisymm ?_ ?_
  · have hexp := isExp_exp (A := A)
    have hseg : IsCkCurve A 1 (fun t : ℝ ↦ expUnit (t • v)) :=
      (isCkCurve_self (by simpa using contDiffMBOn_affine (0 : A) v)).comp (hexp.smooth 1)
    have hd := (MBLieGroup.leftFinsler (G := UnitGroup A)
      (MBLieGroup.normFinsler A)).toFinslerLengthStructure.dist_le hseg zero_le_one
    have hlen := MBLieGroup.length_eq_integral (MBLieGroup.normFinsler A) hseg
      (fun t ↦ hexp.hasLogDerivAt_smul v t) 0 1
    simp only [zero_smul, one_smul, hexp.exp_zero] at hd
    refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
    change (MBLieGroup.leftFinsler (MBLieGroup.normFinsler A)).length _ 0 1 ≤ ‖v‖
    rw [hlen, intervalIntegral.integral_const, sub_zero, one_smul]
    exact le_rfl
  · have h := le_dist_expUnit_mul hv (one_mem ((starInv (A := A)).eqLocus (MonoidHom.id _)))
    rwa [mul_one] at h

/-- **The distance from `g e^v` to the coset `g U(A)` is `‖v‖`**, for `v* = v`
([Lar19, Proposition 5.11(1)]). -/
theorem iInf_dist_expUnit_mul {v : A} (hv : IsSelfAdjoint v) (g : UnitGroup A) :
    ⨅ k : (starInv (A := A)).eqLocus (MonoidHom.id _),
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler A)).dist g (g * expUnit v * k) =
      ENNReal.ofReal ‖v‖ := by
  have e : ∀ k : (starInv (A := A)).eqLocus (MonoidHom.id _),
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler A)).dist g (g * expUnit v * k) =
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler A)).dist 1 (expUnit v * k) := fun k ↦ by
    have h := MBLieGroup.dist_mul_left (ν := MBLieGroup.normFinsler A) g 1 (expUnit v * k)
    rwa [mul_one, ← mul_assoc] at h
  simp only [e]
  refine le_antisymm ?_ (le_iInf fun k ↦ le_dist_expUnit_mul hv k.2)
  refine (iInf_le _ (1 : (starInv (A := A)).eqLocus (MonoidHom.id _))).trans ?_
  rw [Subgroup.coe_one, mul_one, dist_one_expUnit hv]

/-- **The curves `t ↦ π(g e^{tv})`, `v* = v`, are minimizing in `A^× / U(A)`**
([Lar19, Proposition 5.11(1)]): on the manifold of `UnitGroup.exists_isSlice_unitary`, the
distance of the quotient metric between `π(g)` and `π(g e^v)` is `‖v‖`. -/
theorem exists_isSlice_unitary_dist_expUnit :
    ∃ (V : Set (isHom_starInv (A := A)).antiFixedSpace)
      (τ : UnitGroup A → (isHom_starInv (A := A)).antiFixedSpace)
      (hS : MBLieGroup.IsSlice A (isHom_starInv (A := A)).antiFixedSpace
        ((starInv (A := A)).eqLocus (MonoidHom.id _)) V (fun x ↦ expUnit (x : A)) τ),
      ∀ (g : UnitGroup A) (v : A), IsSelfAdjoint v →
        (hS.quotientMetric isAdInvariantOn_unitary).dist (hS.proj g)
          (hS.proj (g * expUnit v)) = ENNReal.ofReal ‖v‖ := by
  obtain ⟨V, τ, hS, -, hd, -⟩ := exists_isSlice_unitary (A := A)
  exact ⟨V, τ, hS, fun g v hv ↦ by
    rw [hd g (g * expUnit v)]
    exact iInf_dist_expUnit_mul hv g⟩

end LocallyConvex.LieGroups.UnitGroup
