/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Curves in the unit sphere of an inner product space

For a `C¹` curve `c` in the unit sphere of a real inner product space,

  `∠(c(a), c(b)) ≤ ∫ₐᵇ ‖c'(t)‖ dt`

(`InnerProductGeometry.angle_le_integral_norm_deriv`): the arcs of great circles of length at
most `π` are minimizing. No completeness or dimension hypothesis is needed.

## Proof

Let `Λ(t) = ∫ₐᵗ ‖c'‖` and `f(t) = ⟪c(a), c(t)⟫`. Since `c'(t) ⊥ c(t)`,
`|f'(t)| ≤ √(1 - f(t)²) ‖c'(t)‖` (`abs_inner_le_sqrt_mul_norm`). For `η > 0` small, the function
`cos(Λ(t) + η (t - a) + η)` is then a strict subsolution, so `f(t) ≥ cos(Λ(t) + η (t - a) + η)`
by the comparison principle `image_le_of_deriv_right_lt_deriv_boundary'`; let `η → 0`.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `e`, `u` are unit vectors and `v ⊥ u`, then `|⟪e, v⟫| ≤ √(1 - ⟪e, u⟫²) ‖v‖`. -/
theorem abs_inner_le_sqrt_mul_norm {e u v : E} (he : ‖e‖ = 1) (hu : ‖u‖ = 1)
    (huv : ⟪u, v⟫ = 0) : |⟪e, v⟫| ≤ √(1 - ⟪e, u⟫ ^ 2) * ‖v‖ := by
  have h1 : ⟪e, v⟫ = ⟪e - ⟪e, u⟫ • u, v⟫ := by
    rw [inner_sub_left, inner_smul_left, huv]
    simp
  have h2 : ‖e - ⟪e, u⟫ • u‖ ^ 2 = 1 - ⟪e, u⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hu, he, inner_smul_right, Real.norm_eq_abs, mul_one,
      sq_abs]
    ring
  have h3 : ‖e - ⟪e, u⟫ • u‖ = √(1 - ⟪e, u⟫ ^ 2) := by
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  rw [h1, ← h3]
  exact abs_real_inner_le_norm _ _

/-- **Arcs of great circles are minimizing**: for a `C¹` curve `c` in the unit sphere,
`∠(c(a), c(b)) ≤ ∫ₐᵇ ‖c'‖`. -/
theorem angle_le_integral_norm_deriv {c c' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ t, HasDerivAt c (c' t) t) (hc' : Continuous c') (h1 : ∀ t, ‖c t‖ = 1) :
    angle (c a) (c b) ≤ ∫ t in a..b, ‖c' t‖ := by
  have hn : Continuous fun t ↦ ‖c' t‖ := hc'.norm
  set Λ : ℝ → ℝ := fun t ↦ ∫ s in a..t, ‖c' s‖ with hΛ
  have hΛd : ∀ t, HasDerivAt Λ ‖c' t‖ t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hn.intervalIntegrable _ _)
      (hn.stronglyMeasurableAtFilter _ _) hn.continuousAt
  have hΛ0 : Λ a = 0 := intervalIntegral.integral_same
  have hΛmono : ∀ t ∈ Icc a b, 0 ≤ Λ t ∧ Λ t ≤ Λ b := fun t ht ↦ by
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun s _ ↦ norm_nonneg _, ?_⟩
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hn.intervalIntegrable (μ := volume) a t) (hn.intervalIntegrable (μ := volume) t b)
    have h' : 0 ≤ ∫ s in t..b, ‖c' s‖ :=
      intervalIntegral.integral_nonneg ht.2 fun s _ ↦ norm_nonneg _
    simp only [hΛ]
    linarith
  have hL0 : 0 ≤ Λ b := (hΛmono b (right_mem_Icc.2 hab)).1
  -- orthogonality of the velocity
  have horth : ∀ t, ⟪c t, c' t⟫ = 0 := fun t ↦ by
    have h := (hc t).inner ℝ (hc t)
    have hconst : (fun t ↦ ⟪c t, c t⟫) = fun _ ↦ (1 : ℝ) := by
      funext s
      rw [real_inner_self_eq_norm_sq, h1, one_pow]
    rw [hconst] at h
    have h0 := h.unique (hasDerivAt_const t (1 : ℝ))
    rw [real_inner_comm (c t) (c' t)] at h0
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hπ : Real.pi ≤ Λ b + ε
  · exact (angle_le_pi _ _).trans hπ
  rw [not_le] at hπ
  set η : ℝ := ε / (b - a + 1) with hη
  have hba : 0 < b - a + 1 := by linarith
  have hη0 : 0 < η := div_pos hε hba
  have hηb : η * (b - a) + η = ε := by
    rw [hη]
    field_simp
  set φ : ℝ → ℝ := fun t ↦ Λ t + η * (t - a) + η with hφ
  have hφd : ∀ t, HasDerivAt φ (‖c' t‖ + η) t := fun t ↦ by
    have := ((hΛd t).add (((hasDerivAt_id t).sub_const a).const_mul η)).add_const η
    rw [mul_one] at this
    exact this
  have hφr : ∀ t ∈ Icc a b, 0 < φ t ∧ φ t < Real.pi := fun t ht ↦ by
    have h := hΛmono t ht
    have h2 : 0 ≤ η * (t - a) := mul_nonneg hη0.le (sub_nonneg.2 ht.1)
    have h3 : η * (t - a) ≤ η * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) hη0.le
    refine ⟨by simp only [hφ]; linarith, ?_⟩
    simp only [hφ]
    linarith
  have key : ∀ t ∈ Icc a b, -⟪c a, c t⟫ ≤ -Real.cos (φ t) := by
    refine image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun t ↦ -⟪c a, c t⟫) (f' := fun t ↦ -⟪c a, c' t⟫)
      (B := fun t ↦ -Real.cos (φ t)) (B' := fun t ↦ Real.sin (φ t) * (‖c' t‖ + η))
      ?_ (fun t _ ↦ ?_) ?_ ?_ (fun t _ ↦ ?_) fun t ht heq ↦ ?_
    · exact (continuous_const.inner
        (continuous_iff_continuousAt.2 fun t ↦ (hc t).continuousAt)).neg.continuousOn
    · exact (((hasDerivAt_const t (c a)).inner ℝ (hc t)).neg.congr_deriv
        (by simp)).hasDerivWithinAt
    · simp only [hφ, hΛ0, sub_self, mul_zero, add_zero, zero_add]
      have h := Real.cos_le_one η
      have h' : ⟪c a, c a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
      rw [h']
      linarith
    · exact (Real.continuous_cos.comp
        (continuous_iff_continuousAt.2 fun t ↦ (hφd t).continuousAt)).neg.continuousOn
    · have := ((Real.hasDerivAt_cos (φ t)).comp t (hφd t)).neg
      exact (this.congr_deriv (by ring)).hasDerivWithinAt
    · have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
      have hin : ⟪c a, c t⟫ = Real.cos (φ t) := neg_injective heq
      have hsin : 0 < Real.sin (φ t) := Real.sin_pos_of_pos_of_lt_pi (hφr t ht').1 (hφr t ht').2
      have hb := abs_inner_le_sqrt_mul_norm (h1 a) (h1 t) (horth t)
      rw [hin, ← Real.sin_sq, Real.sqrt_sq hsin.le] at hb
      have hb' := (abs_le.1 hb).1
      have : 0 < Real.sin (φ t) * η := mul_pos hsin hη0
      change -⟪c a, c' t⟫ < Real.sin (φ t) * (‖c' t‖ + η)
      nlinarith
  have hb := key b (right_mem_Icc.2 hab)
  have hφb : φ b = Λ b + ε := by
    simp only [hφ]
    linarith
  rw [hφb] at hb
  have h2 : Real.cos (Λ b + ε) ≤ ⟪c a, c b⟫ := by linarith
  have h3 := Real.arccos_le_arccos h2
  rw [Real.arccos_cos (by linarith) hπ.le] at h3
  have h4 : angle (c a) (c b) = Real.arccos ⟪c a, c b⟫ := by
    rw [angle, h1, h1, mul_one, div_one]
  rw [h4]
  exact h3

end InnerProductGeometry
