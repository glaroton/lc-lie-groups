/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.SymmetryOrbit
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Close symmetries of a C⋆-algebra are unitarily conjugate

Let `s`, `r` be symmetries (self-adjoint, with square `1`) of a unital C⋆-algebra `A`, with
`‖r - s‖ < 2`. Then `a = (1 + r s) / 2` is invertible, `a s = r a`, and `a* a` commutes with
`s`; hence the unitary part `u = a |a|⁻¹` of its polar decomposition satisfies `u s u* = r`
([H. Porta, L. Recht, *Minimality of geodesics in Grassmann manifolds*][PR87], statement (2)).

Therefore the classes of `U(A) / Z(s)` are the fibers of `g ↦ g s g*`, and the image of this
map (the unitary orbit of `s`) contains each symmetry at distance `< 2` from one of its points:
the orbit is open and closed in the set of symmetries.

## Main results

* `exists_mem_unitary_mul_eq_mul`: the unitary `u` with `u s = r u`.
* `exists_mem_unitary_mul_eq_mul_of_isStarProjection`: projections at distance `< 1` are
  unitarily equivalent.
* `UnitaryGroup.mk_eq_mk_centralizer_iff`: `g Z(s) = h Z(s)` if and only if
  `g s g⁻¹ = h s h⁻¹`.
* `UnitaryGroup.exists_conj_eq_of_norm_sub_lt`: symmetries of `U(A)` at distance `< 2` are
  conjugate.

## Subtleties

* The bound `2` is sharp: `s` and `-s` are at distance `2` and are not conjugate in general
  (take `s = 1`).
* The topology of the quotient `U(A) / Z(s)` is not compared here with the norm topology of the
  orbit; only the bijection of sets is stated.

## References

* [H. Porta, L. Recht, *Minimality of geodesics in Grassmann manifolds*][PR87]
-/

@[expose] public section

namespace LocallyConvex.LieGroups

universe u

variable {A : Type u} [CStarAlgebra A]

/-- **Close symmetries are unitarily conjugate** ([PR87], (2)): if `s`, `r` are self-adjoint
with square `1` and `‖r - s‖ < 2`, there is a unitary `u` with `u s = r u`. -/
theorem exists_mem_unitary_mul_eq_mul {s r : A} (hs : IsSelfAdjoint s) (hs2 : s * s = 1)
    (hr : IsSelfAdjoint r) (hr2 : r * r = 1) (hd : ‖r - s‖ < 2) :
    ∃ u ∈ unitary A, u * s = r * u := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  set a : A := (1 / 2 : ℝ) • (1 + r * s) with ha
  -- `a s = r a`
  have h1 : a * s = r * a := by
    rw [ha, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, mul_assoc, hs2,
      mul_one, ← mul_assoc, hr2, one_mul, add_comm]
  -- `a` is invertible
  have hru : r ∈ unitary A := ⟨by rw [hr.star_eq, hr2], by rw [hr.star_eq, hr2]⟩
  have h2 : 1 - a = (1 / 2 : ℝ) • (r * (r - s)) := by
    rw [ha, mul_sub, hr2, smul_add, smul_sub]
    have : (1 : A) = (1 / 2 : ℝ) • (1 : A) + (1 / 2 : ℝ) • (1 : A) := by
      rw [← add_smul]; norm_num
    nth_rewrite 1 [this]
    abel
  have h3 : ‖1 - a‖ < 1 := by
    rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num), CStarRing.norm_mem_unitary_mul _ hru]
    linarith
  have hau : IsUnit a := by
    have h := isUnit_one_sub_of_norm_lt_one h3
    rwa [sub_sub_cancel] at h
  -- `a* a` is positive, invertible, and commutes with `s`
  set p : A := star a * a with hp
  have hp0 : 0 ≤ p := star_mul_self_nonneg a
  have hpu : IsUnit p := hau.star.mul hau
  have h4 : star a * r = s * star a := by
    have h := congrArg star h1
    rw [star_mul, star_mul, hs.star_eq, hr.star_eq] at h
    exact h.symm
  have hps : Commute p s := by
    change p * s = s * p
    rw [hp, mul_assoc, h1, ← mul_assoc, h4, mul_assoc]
  -- its square root
  set q : A := CFC.sqrt p with hq
  have hqs : Commute q s := hps.cfcₙ_nnreal _
  have hqq : q * q = p := CFC.sqrt_mul_sqrt_self p hp0
  have hqsa : star q = q := (CFC.sqrt_nonneg p).isSelfAdjoint.star_eq
  obtain ⟨w, hw⟩ := (CFC.isUnit_sqrt_iff p hp0).2 hpu
  have hw' : (w : A) = q := hw
  have hwsa : star (↑w⁻¹ : A) = ↑w⁻¹ := by
    have e : star w = w := Units.ext (by rw [Units.coe_star, hw', hqsa])
    rw [← Units.coe_star, star_inv, e]
  have hws : Commute (↑w⁻¹ : A) s := by
    have h : Commute (w : A) s := by rw [hw']; exact hqs
    exact h.units_inv_left
  obtain ⟨v, hv⟩ := hau
  refine ⟨a * ↑w⁻¹, ?_, ?_⟩
  · have hl : star (a * ↑w⁻¹) * (a * ↑w⁻¹) = 1 := by
      rw [star_mul, hwsa, mul_assoc, ← mul_assoc (star a), ← hp, ← hqq, ← hw', mul_assoc,
        Units.mul_inv, mul_one, Units.inv_mul]
    refine ⟨hl, ?_⟩
    have e : star (a * ↑w⁻¹) = ↑(v * w⁻¹)⁻¹ := by
      refine Units.eq_inv_of_mul_eq_one_right ?_
      rw [Units.val_mul, hv]
      exact hl
    rw [e, ← hv, ← Units.val_mul, Units.mul_inv]
  · rw [mul_assoc, hws.eq, ← mul_assoc, h1, mul_assoc]

/-- **Close projections are unitarily equivalent**: if `p`, `q` are self-adjoint idempotents
with `‖q - p‖ < 1`, there is a unitary `u` with `u p = q u`, that is `u p u* = q`. The
symmetries `2p - 1`, `2q - 1` are at distance `2 ‖q - p‖ < 2`. -/
theorem exists_mem_unitary_mul_eq_mul_of_isStarProjection {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hd : ‖q - p‖ < 1) : ∃ u ∈ unitary A, u * p = q * u := by
  have sym : ∀ {e : A}, IsStarProjection e → IsSelfAdjoint ((2 : ℝ) • e - 1) ∧
      ((2 : ℝ) • e - 1) * ((2 : ℝ) • e - 1) = 1 := fun {e} he ↦ by
    refine ⟨((IsSelfAdjoint.all (2 : ℝ)).smul he.isSelfAdjoint).sub (.one A), ?_⟩
    have h : ((2 : ℝ) • e - 1) * ((2 : ℝ) • e - 1) = (4 : ℝ) • (e * e) - (4 : ℝ) • e + 1 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [h, he.isIdempotentElem.eq, sub_self, zero_add]
  have hd' : ‖(2 : ℝ) • q - 1 - ((2 : ℝ) • p - 1)‖ < 2 := by
    have h : (2 : ℝ) • q - 1 - ((2 : ℝ) • p - 1) = (2 : ℝ) • (q - p) := by module
    rw [h, norm_smul, Real.norm_ofNat]
    linarith
  obtain ⟨u, hu, e⟩ := exists_mem_unitary_mul_eq_mul (sym hp).1 (sym hp).2 (sym hq).1
    (sym hq).2 hd'
  refine ⟨u, hu, ?_⟩
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at e
  exact smul_right_injective A (two_ne_zero (α := ℝ)) (sub_left_injective e)

namespace UnitaryGroup

/-- The classes of `U(A) / Z(s)` are the fibers of `g ↦ g s g⁻¹`. -/
theorem mk_eq_mk_centralizer_iff (s g h : UnitaryGroup A) :
    (QuotientGroup.mk g : UnitaryGroup A ⧸ Subgroup.centralizer {s}) = QuotientGroup.mk h ↔
      g * s * g⁻¹ = h * s * h⁻¹ := by
  rw [QuotientGroup.eq, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro e
    have : h * s * h⁻¹ = g * (g⁻¹ * h * s) * h⁻¹ := by group
    rw [this, e]
    group
  · intro e
    have : g⁻¹ * h * s = g⁻¹ * (h * s * h⁻¹) * h := by group
    rw [this, ← e]
    group

/-- **Symmetries of `U(A)` at distance `< 2` are conjugate** ([PR87], (2)): the unitary orbit of
a symmetry contains each symmetry at distance `< 2` from it. -/
theorem exists_conj_eq_of_norm_sub_lt {s r : UnitaryGroup A} (hs : s * s = 1) (hr : r * r = 1)
    (hd : ‖val r - val s‖ < 2) : ∃ u : UnitaryGroup A, u * s * u⁻¹ = r := by
  have hsa : ∀ {t : UnitaryGroup A}, t * t = 1 → IsSelfAdjoint (val t) ∧ val t * val t = 1 :=
    fun {t} ht ↦ by
      have h2 : val t * val t = 1 := by rw [← val_mul, ht, val_one]
      refine ⟨?_, h2⟩
      have h3 : star (val t) * val t = 1 := (val_mem t).1
      change star (val t) = val t
      calc star (val t) = star (val t) * (val t * val t) := by rw [h2, mul_one]
        _ = val t := by rw [← mul_assoc, h3, one_mul]
  obtain ⟨u, hu, e⟩ := exists_mem_unitary_mul_eq_mul (hsa hs).1 (hsa hs).2 (hsa hr).1
    (hsa hr).2 hd
  let U : UnitaryGroup A := (⟨u, hu⟩ : unitary A)
  have e' : U * s = r * U := Subtype.ext e
  exact ⟨U, by rw [e', mul_inv_cancel_right]⟩

end UnitaryGroup

end LocallyConvex.LieGroups
