/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Polar decomposition of the invertible elements of a C⋆-algebra

Let `A` be a unital C⋆-algebra and `a ∈ A` invertible. Then `|a| = (a* a)^{1/2}` is positive
and invertible, `u = a |a|⁻¹` is unitary, and `a = u |a|`. This is the only decomposition of
`a` as a product of a unitary and a positive element, and both factors depend continuously on
`a`. Hence

  `A^× ≃ U(A) × {p : p ≥ 0, p invertible}`, `a ↦ (a |a|⁻¹, |a|)`

is a homeomorphism (`CStarAlgebra.polarHomeomorph`).

The file depends on Mathlib only.

## Main definitions and results

* `CStarAlgebra.polarUnitary a = a * Ring.inverse (CFC.sqrt (star a * a))`.
* `CStarAlgebra.polarUnitary_mem_unitary`, `CStarAlgebra.polarUnitary_mul_sqrt`: existence.
* `CStarAlgebra.eq_sqrt_of_unitary_mul_eq`, `CStarAlgebra.eq_polarUnitary_of_mul_eq`:
  uniqueness.
* `CStarAlgebra.polarUnitary_mul_eq_mul`: if `a s = r a` with `s`, `r` self-adjoint, then
  `u s = r u`.
* `CStarAlgebra.continuousOn_polarUnitary`: continuity on the invertible elements.
* `CStarAlgebra.polarHomeomorph`: the homeomorphism.

## Subtleties

* For a non invertible element of a C⋆-algebra there is no polar decomposition inside the
  algebra in general (the partial isometry lives in the enveloping von Neumann algebra); only
  invertible elements are treated.
* `polarUnitary a` is defined for every `a` with the junk value of `Ring.inverse`; the
  statements assume `IsUnit a`.
-/

@[expose] public section

open scoped Topology

namespace CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **The unitary factor of the polar decomposition**, `a (a* a)^{-1/2}`. -/
noncomputable def polarUnitary (a : A) : A := a * Ring.inverse (CFC.sqrt (star a * a))

/-- `|a| = (a* a)^{1/2}` is invertible if `a` is. -/
theorem isUnit_sqrt_star_mul_self {a : A} (ha : IsUnit a) : IsUnit (CFC.sqrt (star a * a)) :=
  (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg a)).2 (ha.star.mul ha)

/-- **`a = u |a|`.** -/
theorem polarUnitary_mul_sqrt {a : A} (ha : IsUnit a) :
    polarUnitary a * CFC.sqrt (star a * a) = a := by
  obtain ⟨w, hw⟩ := isUnit_sqrt_star_mul_self ha
  rw [polarUnitary, ← hw, Ring.inverse_unit, mul_assoc, Units.inv_mul, mul_one]

/-- **The unitary factor is unitary.** -/
theorem polarUnitary_mem_unitary {a : A} (ha : IsUnit a) : polarUnitary a ∈ unitary A := by
  set p : A := star a * a with hp
  have hp0 : 0 ≤ p := star_mul_self_nonneg a
  set q : A := CFC.sqrt p with hq
  have hqq : q * q = p := CFC.sqrt_mul_sqrt_self p hp0
  have hqsa : star q = q := (CFC.sqrt_nonneg p).isSelfAdjoint.star_eq
  obtain ⟨w, hw⟩ := isUnit_sqrt_star_mul_self ha
  have hw' : (w : A) = q := hw
  have hwsa : star (↑w⁻¹ : A) = ↑w⁻¹ := by
    have e : star w = w := Units.ext (by rw [Units.coe_star, hw', hqsa])
    rw [← Units.coe_star, star_inv, e]
  obtain ⟨v, hv⟩ := ha
  rw [polarUnitary, ← hq, ← hw', Ring.inverse_unit]
  have hl : star (a * ↑w⁻¹) * (a * ↑w⁻¹) = 1 := by
    rw [star_mul, hwsa, mul_assoc, ← mul_assoc (star a), ← hp, ← hqq, ← hw', mul_assoc,
      Units.mul_inv, mul_one, Units.inv_mul]
  refine ⟨hl, ?_⟩
  have e : star (a * ↑w⁻¹) = ↑(v * w⁻¹)⁻¹ := by
    refine Units.eq_inv_of_mul_eq_one_right ?_
    rw [Units.val_mul, hv]
    exact hl
  rw [e, ← hv, ← Units.val_mul, Units.mul_inv]

omit [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] in
/-- If `a = u p` with `u` unitary, then `a* a = p* p`. -/
theorem star_mul_self_of_unitary_mul {A : Type*} [Monoid A] [StarMul A] {a u p : A}
    (hu : u ∈ unitary A) (h : u * p = a) : star a * a = star p * p := by
  rw [← h, star_mul, mul_assoc, ← mul_assoc (star u), hu.1, one_mul]

/-- **Uniqueness of the positive factor**: if `a = u p` with `u` unitary and `p ≥ 0`, then
`p = (a* a)^{1/2}`. -/
theorem eq_sqrt_of_unitary_mul_eq {a u p : A} (hu : u ∈ unitary A) (hp : 0 ≤ p)
    (h : u * p = a) : p = CFC.sqrt (star a * a) := by
  rw [star_mul_self_of_unitary_mul hu h, hp.isSelfAdjoint.star_eq, CFC.sqrt_mul_self p hp]

/-- **Uniqueness of the unitary factor**: if `a = u p` is invertible with `u` unitary and
`p ≥ 0`, then `u = a (a* a)^{-1/2}`. -/
theorem eq_polarUnitary_of_mul_eq {a u p : A} (ha : IsUnit a) (hu : u ∈ unitary A)
    (hp : 0 ≤ p) (h : u * p = a) : u = polarUnitary a := by
  have hp' := eq_sqrt_of_unitary_mul_eq hu hp h
  obtain ⟨w, hw⟩ := isUnit_sqrt_star_mul_self ha
  rw [polarUnitary, ← hw, Ring.inverse_unit]
  have hpw : p = (w : A) := hp'.trans hw.symm
  rw [← h, hpw, mul_assoc, Units.mul_inv, mul_one]

/-- **The unitary factor intertwines what `a` intertwines**: if `a s = r a` with `s`, `r`
self-adjoint and `a` invertible, then `u s = r u`. -/
theorem polarUnitary_mul_eq_mul {a s r : A} (ha : IsUnit a) (hs : IsSelfAdjoint s)
    (hr : IsSelfAdjoint r) (h : a * s = r * a) : polarUnitary a * s = r * polarUnitary a := by
  have h4 : star a * r = s * star a := by
    have h' := congrArg star h
    rw [star_mul, star_mul, hs.star_eq, hr.star_eq] at h'
    exact h'.symm
  have hps : Commute (star a * a) s := by
    change star a * a * s = s * (star a * a)
    rw [mul_assoc, h, ← mul_assoc, h4, mul_assoc]
  have hqs : Commute (CFC.sqrt (star a * a)) s := hps.cfcₙ_nnreal _
  obtain ⟨w, hw⟩ := isUnit_sqrt_star_mul_self ha
  have hws : Commute (↑w⁻¹ : A) s := by
    have h' : Commute (w : A) s := by rw [hw]; exact hqs
    exact h'.units_inv_left
  rw [polarUnitary, ← hw, Ring.inverse_unit, mul_assoc, hws.eq, ← mul_assoc, h, mul_assoc]

/-- `|a| = (a* a)^{1/2}` depends continuously on `a`. -/
theorem continuous_sqrt_star_mul_self : Continuous fun a : A ↦ CFC.sqrt (star a * a) :=
  CFC.continuousOn_sqrt.comp_continuous (continuous_star.mul continuous_id)
    fun a ↦ star_mul_self_nonneg a

/-- **The unitary factor depends continuously on `a`**, on the invertible elements. -/
theorem continuousOn_polarUnitary : ContinuousOn (polarUnitary (A := A)) {a | IsUnit a} := by
  intro a ha
  obtain ⟨w, hw⟩ := isUnit_sqrt_star_mul_self ha
  have hinv : ContinuousAt Ring.inverse (CFC.sqrt (star a * a)) := by
    rw [← hw]
    exact NormedRing.inverse_continuousAt w
  exact (continuousAt_id.mul (ContinuousAt.comp (f := fun a : A ↦ CFC.sqrt (star a * a))
    hinv continuous_sqrt_star_mul_self.continuousAt)).continuousWithinAt

/-- **The polar decomposition as a homeomorphism** `A^× ≃ U(A) × {p ≥ 0 invertible}`,
`a ↦ (a |a|⁻¹, |a|)`, with inverse `(u, p) ↦ u p`. -/
noncomputable def polarHomeomorph :
    {a : A // IsUnit a} ≃ₜ unitary A × {p : A // 0 ≤ p ∧ IsUnit p} where
  toFun a := (⟨polarUnitary a.1, polarUnitary_mem_unitary a.2⟩,
    ⟨CFC.sqrt (star a.1 * a.1), CFC.sqrt_nonneg _, isUnit_sqrt_star_mul_self a.2⟩)
  invFun x := ⟨x.1.1 * x.2.1,
    (IsUnit.mul ⟨⟨x.1.1, star x.1.1, x.1.2.2, x.1.2.1⟩, rfl⟩ x.2.2.2)⟩
  left_inv a := Subtype.ext (polarUnitary_mul_sqrt a.2)
  right_inv x := by
    have hx : IsUnit (x.1.1 * x.2.1) :=
      IsUnit.mul ⟨⟨x.1.1, star x.1.1, x.1.2.2, x.1.2.1⟩, rfl⟩ x.2.2.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (eq_polarUnitary_of_mul_eq hx x.1.2 x.2.2.1 rfl).symm
    · exact (eq_sqrt_of_unitary_mul_eq x.1.2 x.2.2.1 rfl).symm
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact continuousOn_iff_continuous_domRestrict.1 continuousOn_polarUnitary
    · exact continuous_sqrt_star_mul_self.comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) _

end CStarAlgebra
