/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Smooth square roots in Banach algebras and C⋆-algebras

Let `A` be a real Banach algebra and `κ > 0`. On the open convex set

  `B_κ = {a : ‖1 - κ a‖ < 1}`

the derivative `h ↦ a h + h a` of `a ↦ a²` (the Sylvester operator) is invertible, since

  `κ (a h + h a) / 2 = h - (x h + h x) / 2`,  `x = 1 - κ a`,

is a perturbation of the identity by an operator of norm `≤ ‖x‖ < 1`. Moreover
`a² - b² = m h + h m` with `m = (a + b) / 2 ∈ B_κ` and `h = a - b`, so `a ↦ a²` is injective on
`B_κ`. By the inverse function theorem, `a ↦ a²` maps `B_κ` onto an open set, and its inverse
`sqrtOn κ` is smooth there.

If `A` is a unital C⋆-algebra and `p ≥ 0` is invertible, then `r = p^{1/2}` is in `B_κ` for
`κ = 1 / (‖r‖ + 1)`, and `sqrtOn κ` agrees with `CFC.sqrt` on the positive elements near `p`:
the square root is smooth at the positive invertible elements.

The file depends on Mathlib only.

## Main definitions and results

* `Sylvester.exists_equiv`: the Sylvester operator of `a ∈ B_κ` is invertible.
* `Sylvester.injOn_mul_self`: `a ↦ a²` is injective on `B_κ`.
* `Sylvester.sqrtOn`, `Sylvester.sqrtOn_mul_self`, `Sylvester.isOpen_image`,
  `Sylvester.contDiffOn_sqrtOn`: the smooth inverse.
* `CStarAlgebra.norm_one_sub_smul_lt_one`: `‖1 - r / c‖ < 1` for `r ≥ 0` invertible, `c > ‖r‖`.
* `CStarAlgebra.exists_contDiffAt_eq_sqrt`: for `p ≥ 0` invertible there is a map `g`, smooth
  at `p` (over `ℝ`), with `g q = CFC.sqrt q` for all `q ≥ 0` near `p`.

## Subtleties

* The positive elements are not a neighborhood of `p` in `A` (only in the self-adjoint part),
  and `CFC.sqrt` has junk values off the positive elements. So the statement gives a smooth
  extension of the square root to a neighborhood of `p` in `A`, instead of `ContDiffAt` of
  `CFC.sqrt` itself.
* `sqrtOn κ` is defined by choice, with value `0` off the image of `B_κ`.
-/

@[expose] public section

open scoped Topology ContDiff

namespace Sylvester

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **The Sylvester operator `h ↦ a h + h a` is invertible** if `‖1 - κ a‖ < 1`. -/
theorem exists_equiv {κ : ℝ} {a : A} (ha : ‖1 - κ • a‖ < 1) :
    ∃ e : A ≃L[ℝ] A, ∀ h, e h = (κ / 2) • (a * h + h * a) := by
  set x : A := 1 - κ • a with hx
  set T : A →L[ℝ] A :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.mul ℝ A x + (ContinuousLinearMap.mul ℝ A).flip x) with hT
  have hTn : ‖T‖ ≤ ‖x‖ := by
    refine T.opNorm_le_bound (norm_nonneg x) fun h ↦ ?_
    have e : T h = (1 / 2 : ℝ) • (x * h + h * x) := rfl
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 := norm_add_le (x * h) (h * x)
    have h2 := norm_mul_le x h
    have h3 := norm_mul_le h x
    nlinarith [norm_nonneg x, norm_nonneg h]
  have hu : IsUnit (1 - T) := isUnit_one_sub_of_norm_lt_one (hTn.trans_lt ha)
  refine ⟨ContinuousLinearEquiv.ofUnit hu.unit, fun h ↦ ?_⟩
  change h - (1 / 2 : ℝ) • (x * h + h * x) = (κ / 2) • (a * h + h * a)
  simp only [hx, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  module

/-- **`a ↦ a²` is injective on `{a : ‖1 - κ a‖ < 1}`.** -/
theorem injOn_mul_self (κ : ℝ) :
    Set.InjOn (fun a : A ↦ a * a) {a | ‖1 - κ • a‖ < 1} := by
  intro a ha b hb hab
  have hab' : a * a = b * b := hab
  have hm : ‖1 - κ • ((1 / 2 : ℝ) • (a + b))‖ < 1 := by
    have e : 1 - κ • ((1 / 2 : ℝ) • (a + b)) =
        (1 / 2 : ℝ) • (1 - κ • a) + (1 / 2 : ℝ) • (1 - κ • b) := by module
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 : ‖1 - κ • a‖ < 1 := ha
    have h2 : ‖1 - κ • b‖ < 1 := hb
    linarith
  obtain ⟨e, he⟩ := exists_equiv hm
  have h0 : e (a - b) = 0 := by
    rw [he]
    have e2 : (1 / 2 : ℝ) • (a + b) * (a - b) + (a - b) * ((1 / 2 : ℝ) • (a + b)) =
        a * a - b * b := by
      simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
      module
    rw [e2, hab', sub_self, smul_zero]
  exact sub_eq_zero.1 (e.map_eq_zero_iff.1 h0)

open Classical in
/-- **The inverse of `a ↦ a²` on `{a : ‖1 - κ a‖ < 1}`**, with value `0` off its image. -/
noncomputable def sqrtOn (κ : ℝ) (q : A) : A :=
  if h : ∃ a : A, ‖1 - κ • a‖ < 1 ∧ a * a = q then h.choose else 0

omit [CompleteSpace A] in
/-- On the image of `{a : ‖1 - κ a‖ < 1}`, `sqrtOn κ q` is a square root of `q` in that set. -/
theorem sqrtOn_mem {κ : ℝ} {q : A} (h : ∃ a : A, ‖1 - κ • a‖ < 1 ∧ a * a = q) :
    ‖1 - κ • sqrtOn κ q‖ < 1 ∧ sqrtOn κ q * sqrtOn κ q = q := by
  unfold sqrtOn
  split_ifs
  exact h.choose_spec

/-- `sqrtOn κ (a²) = a` for `a` in `{a : ‖1 - κ a‖ < 1}`. -/
theorem sqrtOn_mul_self {κ : ℝ} {a : A} (ha : ‖1 - κ • a‖ < 1) :
    sqrtOn κ (a * a) = a := by
  have h := sqrtOn_mem (κ := κ) ⟨a, ha, rfl⟩
  exact injOn_mul_self κ h.1 ha h.2

/-- Near `a²`, `sqrtOn κ` is a smooth local inverse of `a ↦ a²` with values in
`{a : ‖1 - κ a‖ < 1}`. -/
theorem contDiffAt_sqrtOn {κ : ℝ} (hκ : κ ≠ 0) {a : A} (ha : ‖1 - κ • a‖ < 1) :
    ContDiffAt ℝ ∞ (sqrtOn κ) (a * a) ∧
      ∀ᶠ q in 𝓝 (a * a), ∃ b : A, ‖1 - κ • b‖ < 1 ∧ b * b = q := by
  obtain ⟨e, he⟩ := exists_equiv ha
  have hκ2 : κ / 2 ≠ 0 := div_ne_zero hκ two_ne_zero
  set f : A → A := fun y ↦ (κ / 2) • (y * y) with hf
  have hfC : ContDiffAt ℝ ∞ f a := ((contDiff_id.mul contDiff_id).const_smul _).contDiffAt
  have hfD : HasFDerivAt f (e : A →L[ℝ] A) a := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) a).mul' (hasFDerivAt_id (𝕜 := ℝ) a)).const_smul (κ / 2)
    refine h1.congr_fderiv ?_
    ext h
    exact (he h).symm
  set g : A → A := hfC.localInverse hfD (by simp) with hg
  have hgC : ContDiffAt ℝ ∞ g (f a) := hfC.to_localInverse hfD (by simp)
  have hga : g (f a) = a := hfC.localInverse_apply_image hfD (by simp)
  have hB : IsOpen {b : A | ‖1 - κ • b‖ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have h1 : ∀ᶠ z in 𝓝 (f a), ‖1 - κ • g z‖ < 1 :=
    hgC.continuousAt.eventually (hB.mem_nhds (by rw [hga]; exact ha))
  have h2 : ∀ᶠ z in 𝓝 (f a), f (g z) = z :=
    (hfC.hasStrictFDerivAt' hfD (by simp)).eventually_right_inverse
  have hsc : ContinuousAt (fun q : A ↦ (κ / 2) • q) (a * a) := by fun_prop
  have h3 : ∀ᶠ q in 𝓝 (a * a), ‖1 - κ • g ((κ / 2) • q)‖ < 1 ∧
      g ((κ / 2) • q) * g ((κ / 2) • q) = q := by
    filter_upwards [hsc.eventually (h1.and h2)] with q hq
    exact ⟨hq.1, smul_right_injective A hκ2 hq.2⟩
  have h4 : sqrtOn κ =ᶠ[𝓝 (a * a)] fun q ↦ g ((κ / 2) • q) := by
    filter_upwards [h3] with q hq
    rw [← hq.2, sqrtOn_mul_self hq.1, hq.2]
  refine ⟨?_, h3.mono fun q hq ↦ ⟨_, hq.1, hq.2⟩⟩
  have h5 : ContDiffAt ℝ ∞ (fun q ↦ g ((κ / 2) • q)) (a * a) :=
    hgC.comp (a * a) ((contDiff_id.const_smul (κ / 2)).contDiffAt)
  exact h5.congr_of_eventuallyEq h4

/-- **The image of `{a : ‖1 - κ a‖ < 1}` under `a ↦ a²` is open.** -/
theorem isOpen_image {κ : ℝ} (hκ : κ ≠ 0) :
    IsOpen {q : A | ∃ a : A, ‖1 - κ • a‖ < 1 ∧ a * a = q} := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  exact (contDiffAt_sqrtOn hκ ha).2

/-- **`sqrtOn κ` is smooth on the image of `{a : ‖1 - κ a‖ < 1}`.** -/
theorem contDiffOn_sqrtOn {κ : ℝ} (hκ : κ ≠ 0) :
    ContDiffOn ℝ ∞ (sqrtOn (A := A) κ) {q : A | ∃ a : A, ‖1 - κ • a‖ < 1 ∧ a * a = q} := by
  rintro _ ⟨a, ha, rfl⟩
  exact (contDiffAt_sqrtOn hκ ha).1.contDiffWithinAt

end Sylvester

namespace CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- `‖1 - r / c‖ < 1` for `r` positive and invertible and `c > ‖r‖`. -/
theorem norm_one_sub_smul_lt_one {r : A} (hr : 0 ≤ r) (hru : IsUnit r) {c : ℝ}
    (hc : ‖r‖ < c) : ‖1 - c⁻¹ • r‖ < 1 := by
  obtain (_ | _) := subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (1 - c⁻¹ • r) 0, norm_zero]
    exact one_pos
  have hcpos : 0 < c := (norm_nonneg r).trans_lt hc
  have e : cfc (fun t : ℝ ↦ 1 - c⁻¹ * t) r = 1 - c⁻¹ • r := by
    rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ c⁻¹ * t) r, cfc_const_one ℝ r,
      cfc_const_mul_id c⁻¹ r]
  rw [← e]
  refine norm_cfc_lt one_pos fun t ht ↦ ?_
  have h0 : 0 ≤ t := spectrum_nonneg_of_nonneg hr ht
  have hne : t ≠ 0 := fun h ↦ (spectrum.zero_notMem_iff ℝ).2 hru (h ▸ ht)
  have hle : t ≤ ‖r‖ := (Real.le_norm_self t).trans (spectrum.norm_le_norm_of_mem ht)
  have h1 : 0 < c⁻¹ * t := mul_pos (inv_pos.2 hcpos) (lt_of_le_of_ne h0 (Ne.symm hne))
  have h2 : c⁻¹ * t < 1 := by
    rw [inv_mul_lt_iff₀ hcpos, mul_one]
    exact hle.trans_lt hc
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- The square root of a positive invertible element is in `{a : ‖1 - κ a‖ < 1}` for
`κ = 1 / (‖p^{1/2}‖ + 1)`. -/
theorem norm_one_sub_smul_sqrt_lt_one {p : A} (hp : 0 ≤ p) (hpu : IsUnit p) :
    ‖1 - (‖CFC.sqrt p‖ + 1)⁻¹ • CFC.sqrt p‖ < 1 :=
  norm_one_sub_smul_lt_one (CFC.sqrt_nonneg p) ((CFC.isUnit_sqrt_iff p hp).2 hpu)
    (lt_add_one _)

/-- **The square root is smooth at the positive invertible elements**: for `p ≥ 0` invertible
there is a map `g : A → A`, smooth at `p`, which is `CFC.sqrt` on the positive elements near
`p`. -/
theorem exists_contDiffAt_eq_sqrt {p : A} (hp : 0 ≤ p) (hpu : IsUnit p) :
    ∃ g : A → A, ContDiffAt ℝ ∞ g p ∧ ∀ᶠ q in 𝓝 p, 0 ≤ q → g q = CFC.sqrt q := by
  set κ : ℝ := (‖CFC.sqrt p‖ + 1)⁻¹ with hκdef
  have hκ : κ ≠ 0 := inv_ne_zero (by positivity)
  have hr := norm_one_sub_smul_sqrt_lt_one hp hpu
  have hrr : CFC.sqrt p * CFC.sqrt p = p := CFC.sqrt_mul_sqrt_self p hp
  refine ⟨Sylvester.sqrtOn κ, ?_, ?_⟩
  · have h := (Sylvester.contDiffAt_sqrtOn hκ hr).1
    rwa [hrr] at h
  · have hB : IsOpen {b : A | ‖1 - κ • b‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    have hsq : ContinuousWithinAt CFC.sqrt {a : A | 0 ≤ a} p := CFC.continuousOn_sqrt p hp
    have h2 := hsq.eventually (hB.mem_nhds hr)
    filter_upwards [eventually_nhdsWithin_iff.1 h2] with q hq hq0
    have h3 := Sylvester.sqrtOn_mul_self (hq hq0)
    rwa [CFC.sqrt_mul_sqrt_self q hq0] at h3

end CStarAlgebra
