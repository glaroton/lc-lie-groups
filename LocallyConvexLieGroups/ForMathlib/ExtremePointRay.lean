/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Ray

/-!
# Equality in the triangle inequality at an extreme point

In a real normed space, if `‖x + y‖ = ‖x‖ + ‖y‖` and the normalization of `x + y` is an extreme
point of the closed unit ball, then `x` and `y` lie in the same ray; more precisely, both are
nonnegative multiples of `x + y`.

In a strictly convex space every unit vector is an extreme point of the unit ball, and this is
`sameRay_iff_norm_add`. The statement here is pointwise: it asks nothing of the rest of the
sphere. This file depends on Mathlib only.

## Main results

* `eq_smul_add_of_norm_add_of_mem_extremePoints`: `‖x + y‖ • x = ‖x‖ • (x + y)`.
* `sameRay_of_norm_add_of_mem_extremePoints`: `SameRay ℝ x y`.

Consequently a path from `0` to `z` whose length is `‖z‖` stays in the ray of `z` when `z / ‖z‖`
is an extreme point of the unit ball: apply the first statement to `x = Γ t` and `y = z - Γ t`.
-/

@[expose] public section

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E}

/-- If `‖x + y‖ = ‖x‖ + ‖y‖` and `(x + y) / ‖x + y‖` is an extreme point of the closed unit ball,
then `x` is the multiple `‖x‖ / ‖x + y‖` of `x + y`. -/
theorem eq_smul_add_of_norm_add_of_mem_extremePoints (h : ‖x + y‖ = ‖x‖ + ‖y‖)
    (hext : ‖x + y‖⁻¹ • (x + y) ∈ (closedBall (0 : E) 1).extremePoints ℝ) :
    ‖x + y‖ • x = ‖x‖ • (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hspos : 0 < ‖x + y‖ := by rw [h]; positivity
  -- the unit vectors of `x` and `y` lie in the ball, and `(x + y) / ‖x + y‖` is between them
  have hu : ‖x‖⁻¹ • x ∈ closedBall (0 : E) 1 := by
    simp [norm_smul, inv_mul_cancel₀ hxpos.ne']
  have hv : ‖y‖⁻¹ • y ∈ closedBall (0 : E) 1 := by
    simp [norm_smul, inv_mul_cancel₀ hypos.ne']
  have hseg : ‖x + y‖⁻¹ • (x + y) ∈ openSegment ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) := by
    refine ⟨‖x‖ / ‖x + y‖, ‖y‖ / ‖x + y‖, by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, ← h, div_self hspos.ne']
    · have h1 : ‖x‖ / ‖x + y‖ * ‖x‖⁻¹ = ‖x + y‖⁻¹ := by field_simp
      have h2 : ‖y‖ / ‖x + y‖ * ‖y‖⁻¹ = ‖x + y‖⁻¹ := by field_simp
      rw [smul_smul, smul_smul, h1, h2, smul_add]
  have key : ‖x‖⁻¹ • x = ‖x + y‖⁻¹ • (x + y) := hext.2 hu hv hseg
  calc ‖x + y‖ • x = (‖x + y‖ * ‖x‖) • (‖x‖⁻¹ • x) := by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hxpos.ne', mul_one]
    _ = (‖x + y‖ * ‖x‖) • (‖x + y‖⁻¹ • (x + y)) := by rw [key]
    _ = ‖x‖ • (x + y) := by
        rw [smul_smul, mul_comm ‖x + y‖, mul_assoc, mul_inv_cancel₀ hspos.ne', mul_one]

/-- **Equality in the triangle inequality at an extreme point.** If `‖x + y‖ = ‖x‖ + ‖y‖` and
`(x + y) / ‖x + y‖` is an extreme point of the closed unit ball, then `x` and `y` lie in the same
ray. In a strictly convex space the second hypothesis always holds: see `sameRay_iff_norm_add`. -/
theorem sameRay_of_norm_add_of_mem_extremePoints (h : ‖x + y‖ = ‖x‖ + ‖y‖)
    (hext : ‖x + y‖⁻¹ • (x + y) ∈ (closedBall (0 : E) 1).extremePoints ℝ) : SameRay ℝ x y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact SameRay.zero_left y
  rcases eq_or_ne y 0 with rfl | hy
  · exact SameRay.zero_right x
  have hspos : 0 < ‖x + y‖ := by
    rw [h]; exact add_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy)
  have hx' := eq_smul_add_of_norm_add_of_mem_extremePoints h hext
  have hy' : ‖y + x‖ • y = ‖y‖ • (y + x) :=
    eq_smul_add_of_norm_add_of_mem_extremePoints (by rw [add_comm y x, h, add_comm])
      (by rwa [add_comm y x])
  rw [add_comm y x] at hy'
  -- both are positive multiples of `x + y`
  have hxs : x = (‖x‖ / ‖x + y‖) • (x + y) := by
    rw [div_eq_inv_mul, ← smul_smul, ← hx', smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
  have hys : y = (‖y‖ / ‖x + y‖) • (x + y) := by
    rw [div_eq_inv_mul, ← smul_smul, ← hy', smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
  have ha : 0 ≤ ‖x‖ / ‖x + y‖ := by positivity
  have hb : 0 ≤ ‖y‖ / ‖x + y‖ := by positivity
  have hray := ((SameRay.refl (R := ℝ) (x + y)).nonneg_smul_left ha).nonneg_smul_right hb
  rwa [← hxs, ← hys] at hray
