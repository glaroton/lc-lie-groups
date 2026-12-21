/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The derivative of the exponential in a noncommutative Banach algebra

Let `A` be a real Banach algebra. Mathlib computes the Fréchet derivative of
`NormedSpace.exp : A → A` when `A` is commutative, and the derivative of `t ↦ exp (t • x)` in
general. This file proves the general formula

`d exp(x) y = ∫₀¹ e^{(1 - s) x} y e^{s x} ds`,

which is listed as a TODO in `Mathlib/Analysis/SpecialFunctions/Exponential.lean`. This file
depends on Mathlib only, and is written as a candidate for it.

## Main results

* `NormedSpace.exp_sub_exp_eq_integral` (**Duhamel's formula**):
  `e^z - e^x = ∫₀¹ e^{(1 - s) x} (z - x) e^{s z} ds`.
* `NormedSpace.hasFDerivAt_exp_integral`: `exp` has Fréchet derivative
  `y ↦ ∫₀¹ e^{(1 - s) x} y e^{s x} ds` at `x`.
* `NormedSpace.fderiv_exp_apply`: the same formula for `fderiv`, applied to a vector.
* `NormedSpace.fderiv_exp_apply'`: `d exp(x) y = e^x ∫₀¹ e^{-s x} y e^{s x} ds`.

## Implementation notes

* **The proof.** Duhamel's formula follows from the fundamental theorem of calculus applied to
  `s ↦ e^{(1 - s) x} e^{s z}`, whose derivative Mathlib knows
  (`hasDerivAt_exp_smul_const`). With `z = x + h`, the remainder of the derivative is
  `∫₀¹ e^{(1 - s) x} h (e^{s (x + h)} - e^{s x}) ds`, which is `o(‖h‖)` because
  `e^{s (x + h)} → e^{s x}` uniformly in `s ∈ [0, 1]` as `h → 0`. No power series and no
  symmetry of second derivatives are used.
* **No bound `‖e^a‖ ≤ e^{‖a‖}`.** In a normed ring `‖1‖` may be larger than `1`, and Mathlib has
  no such bound in this generality. The estimates use compactness of `[0, 1]` instead.
* **The scalar field.** The algebra is over `ℝ` because the integral is a Bochner integral over
  a real interval. For a complex Banach algebra the derivative is the same map, which is
  complex linear.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem continuous_exp_real : Continuous (exp : A → A) :=
  continuous_iff_continuousAt.2 fun x ↦ (exp_analytic (𝕂 := ℝ) x).continuousAt

theorem exp_add_of_commute_real {x y : A} (hxy : Commute x y) : exp (x + y) = exp x * exp y :=
  exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hxy
    ((expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)

theorem continuous_exp_smul_const (x : A) : Continuous fun s : ℝ ↦ exp (s • x) :=
  continuous_exp_real.comp (continuous_id.smul continuous_const)

theorem continuous_exp_one_sub_smul_const (x : A) : Continuous fun s : ℝ ↦ exp ((1 - s) • x) :=
  continuous_exp_real.comp ((continuous_const.sub continuous_id).smul continuous_const)

/-- **Duhamel's formula**: `e^z - e^x = ∫₀¹ e^{(1 - s) x} (z - x) e^{s z} ds`. -/
theorem exp_sub_exp_eq_integral (x z : A) :
    exp z - exp x = ∫ s in (0 : ℝ)..1, exp ((1 - s) • x) * (z - x) * exp (s • z) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ exp ((1 - s) • x) * exp (s • z))
      (exp ((1 - s) • x) * (z - x) * exp (s • z)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ ↦ exp ((1 - s) • x)) (-(exp ((1 - s) • x) * x)) s := by
      have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) x (1 - s)).scomp s
        ((hasDerivAt_id s).const_sub 1)
      simpa [Function.comp_def] using h
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) z s
    convert HasDerivAt.mul h1 h2 using 1
    noncomm_ring
  have hcont : Continuous fun s : ℝ ↦ exp ((1 - s) • x) * (z - x) * exp (s • z) :=
    ((continuous_exp_one_sub_smul_const x).mul continuous_const).mul (continuous_exp_smul_const z)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hcont.intervalIntegrable _ _)]
  simp

/-- The derivative of `exp` at `x`: the map `y ↦ ∫₀¹ e^{(1 - s) x} y e^{s x} ds`. -/
def expDeriv (x : A) : A →L[ℝ] A :=
  ∫ s in (0 : ℝ)..1, ContinuousLinearMap.mulLeftRight ℝ A (exp ((1 - s) • x)) (exp (s • x))

theorem continuous_mulLeftRight_exp (x : A) : Continuous fun s : ℝ ↦
    ContinuousLinearMap.mulLeftRight ℝ A (exp ((1 - s) • x)) (exp (s • x)) :=
  (((ContinuousLinearMap.mulLeftRight ℝ A).continuous.comp
    (continuous_exp_one_sub_smul_const x)).clm_apply (continuous_exp_smul_const x))

theorem expDeriv_apply (x y : A) :
    expDeriv x y = ∫ s in (0 : ℝ)..1, exp ((1 - s) • x) * y * exp (s • x) := by
  rw [expDeriv, ContinuousLinearMap.intervalIntegral_apply
    ((continuous_mulLeftRight_exp x).intervalIntegrable _ _)]
  rfl

/-- **The derivative of the exponential** in a Banach algebra, not necessarily commutative:
`d exp(x) y = ∫₀¹ e^{(1 - s) x} y e^{s x} ds`. -/
theorem hasFDerivAt_exp_integral (x : A) : HasFDerivAt (exp : A → A) (expDeriv x) x := by
  -- a bound for `e^{(1 - s) x}` on `[0, 1]`
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_exp_one_sub_smul_const x).continuousOn (s := Icc (0 : ℝ) 1)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  -- `e^{s (x + h)}` is uniformly close to `e^{s x}` for `s ∈ [0, 1]` and `h` small
  have hunif : ∀ᶠ h in 𝓝 (0 : A), ∀ s ∈ Icc (0 : ℝ) 1,
      ‖exp (s • (x + h)) - exp (s • x)‖ ≤ ε / (M + 1) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ ↦ ?_
    have hc : Continuous fun p : A × ℝ ↦ exp (p.2 • (x + p.1)) - exp (p.2 • x) :=
      (continuous_exp_real.comp (continuous_snd.smul (continuous_const.add continuous_fst))).sub
        (continuous_exp_real.comp (continuous_snd.smul continuous_const))
    have := (hc.tendsto (0, s)).norm
    simp only [add_zero, sub_self, norm_zero] at this
    exact this.eventually (eventually_le_nhds (by positivity))
  filter_upwards [hunif] with h hh
  -- the remainder is `∫₀¹ e^{(1 - s) x} h (e^{s (x + h)} - e^{s x}) ds`
  have hrem : exp (x + h) - exp x - expDeriv x h =
      ∫ s in (0 : ℝ)..1, exp ((1 - s) • x) * h * (exp (s • (x + h)) - exp (s • x)) := by
    rw [exp_sub_exp_eq_integral x (x + h), expDeriv_apply, add_sub_cancel_left,
      ← intervalIntegral.integral_sub]
    · simp only [mul_sub]
    · exact (((continuous_exp_one_sub_smul_const x).mul continuous_const).mul
        (continuous_exp_smul_const (x + h))).intervalIntegrable _ _
    · exact (((continuous_exp_one_sub_smul_const x).mul continuous_const).mul
        (continuous_exp_smul_const x)).intervalIntegrable _ _
  rw [hrem]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M * ‖h‖ * (ε / (M + 1)))
    (f := fun s ↦ exp ((1 - s) • x) * h * (exp (s • (x + h)) - exp (s • x))) fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      calc ‖exp ((1 - s) • x) * h * (exp (s • (x + h)) - exp (s • x))‖
          ≤ ‖exp ((1 - s) • x)‖ * ‖h‖ * ‖exp (s • (x + h)) - exp (s • x)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ M * ‖h‖ * (ε / (M + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hM s hs') (norm_nonneg _)) (hh s hs')
              (norm_nonneg _) (by positivity)
  refine hb.trans ?_
  have : M * ‖h‖ * (ε / (M + 1)) * |(1 : ℝ) - 0| = (M / (M + 1)) * (ε * ‖h‖) := by
    simp; field_simp
  rw [this]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

theorem fderiv_exp_apply (x y : A) :
    fderiv ℝ (exp : A → A) x y = ∫ s in (0 : ℝ)..1, exp ((1 - s) • x) * y * exp (s • x) := by
  rw [(hasFDerivAt_exp_integral x).fderiv, expDeriv_apply]

/-- `d exp(x) y = e^x ∫₀¹ e^{-s x} y e^{s x} ds`. -/
theorem fderiv_exp_apply' (x y : A) :
    fderiv ℝ (exp : A → A) x y = exp x * ∫ s in (0 : ℝ)..1, exp (-(s • x)) * y * exp (s • x) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ exp (-(s • x)) * y * exp (s • x)) volume 0 1 :=
    (((continuous_exp_real.comp (continuous_id.smul continuous_const).neg).mul
      continuous_const).mul (continuous_exp_smul_const x)).intervalIntegrable _ _
  rw [fderiv_exp_apply, ← ContinuousLinearMap.mul_apply' ℝ A,
    ← (ContinuousLinearMap.mul ℝ A (exp x)).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [ContinuousLinearMap.mul_apply']
  have hc : Commute x (-(s • x)) := ((Commute.refl x).smul_right s).neg_right
  have : exp ((1 - s) • x) = exp x * exp (-(s • x)) := by
    rw [← exp_add_of_commute_real hc, sub_smul, one_smul, sub_eq_add_neg]
  simp only [this, mul_assoc]

end NormedSpace
