/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientLift
public import LocallyConvexLieGroups.Metric.LocalMinimalityBanach
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The norm along a curve of invertible elements

Let `A` be a real Banach algebra, and `d` the distance of the left invariant metric of the norm
in its group of invertible elements `A^×`. For a `C¹` curve `γ` in `A^×` with logarithmic
derivative `X = γ⁻¹ γ̇`, both `γ` and `γ⁻¹` satisfy linear equations with coefficient `X`,
`γ̇ = γ X` and `(γ⁻¹)˙ = -X γ⁻¹`; by Gronwall's inequality

  `‖γ(b)‖ ≤ ‖γ(a)‖ e^{L(γ)}`,   `‖γ(b)⁻¹‖ ≤ ‖γ(a)⁻¹‖ e^{L(γ)}`.

Hence `log ‖g‖` and `log ‖g⁻¹‖` are `1`-Lipschitz functions for `d`.

## Main results

* `norm_le_mul_exp_integral`: Gronwall's inequality with a continuous coefficient.
* `UnitGroup.hasDerivAt_val`, `UnitGroup.hasDerivAt_val_inv`: the equations of `γ` and `γ⁻¹`.
* `UnitGroup.norm_val_le_of_reach`: `‖h‖ ≤ ‖g‖ e^L` and `‖h⁻¹‖ ≤ ‖g⁻¹‖ e^L` if `g`, `h` are
  joined by a piecewise `C¹` path of length `L`.
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups

/-- **Gronwall's inequality with a continuous coefficient**: if `‖w'(s)‖ ≤ k(s) ‖w(s)‖`, then
`‖w(b)‖ ≤ ‖w(a)‖ exp(∫ₐᵇ k)`. -/
theorem norm_le_mul_exp_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w w' : ℝ → F} {k : ℝ → ℝ} (hk : Continuous k) (hw : ∀ s, HasDerivAt w (w' s) s)
    (hb : ∀ s, ‖w' s‖ ≤ k s * ‖w s‖) {a b : ℝ} (hab : a ≤ b) :
    ‖w b‖ ≤ ‖w a‖ * Real.exp (∫ s in a..b, k s) := by
  have key : ∀ ε > 0, ‖w b‖ ≤ (‖w a‖ + ε) * Real.exp ((∫ s in a..b, k s) + ε * (b - a)) := by
    intro ε hε
    set B : ℝ → ℝ := fun s ↦ (‖w a‖ + ε) * Real.exp ((∫ u in a..s, k u) + ε * (s - a)) with hBdef
    have hB : ∀ s, HasDerivAt B ((k s + ε) * B s) s := by
      intro s
      have h1 : HasDerivAt (fun s ↦ ∫ u in a..s, k u) (k s) s :=
        intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
          (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt
      have h2 : HasDerivAt (fun s : ℝ ↦ ε * (s - a)) ε s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul ε
      have h3 := ((h1.add h2).exp).const_mul (‖w a‖ + ε)
      have h4 : (k s + ε) * B s = (‖w a‖ + ε) *
          (Real.exp (((fun s ↦ ∫ u in a..s, k u) + fun s ↦ ε * (s - a)) s) * (k s + ε)) := by
        simp only [hBdef, Pi.add_apply]
        ring
      rw [h4]
      exact h3
    have hBpos : ∀ s, 0 < B s := fun s ↦
      mul_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) hε) (Real.exp_pos _)
    have hBa : ‖w a‖ ≤ B a := by
      simp only [hBdef, intervalIntegral.integral_same, sub_self, mul_zero, add_zero,
        Real.exp_zero, mul_one]
      linarith
    exact image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := w) (f' := w') (B := B)
      (B' := fun s ↦ (k s + ε) * B s)
      (fun s _ ↦ (hw s).continuousAt.continuousWithinAt) (fun s _ ↦ (hw s).hasDerivWithinAt)
      hBa (fun s _ ↦ (hB s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hB s).hasDerivWithinAt)
      (fun s _ hs ↦ by
        calc ‖w' s‖ ≤ k s * ‖w s‖ := hb s
          _ = k s * B s := by rw [hs]
          _ < (k s + ε) * B s := by nlinarith [hBpos s]) (right_mem_Icc.2 hab)
  have hc : Continuous fun ε : ℝ ↦
      (‖w a‖ + ε) * Real.exp ((∫ s in a..b, k s) + ε * (b - a)) := by fun_prop
  have ht := hc.tendsto 0
  simp only [add_zero, zero_mul] at ht
  exact ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_mem_nhdsWithin.mono fun ε hε ↦ key ε (mem_Ioi.1 hε))

namespace UnitGroup

universe u

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **A curve of invertible elements with logarithmic derivative `x` satisfies `γ̇ = γ x`.** -/
theorem hasDerivAt_val {γ : ℝ → UnitGroup A} {x : A} {t : ℝ}
    (h : MBLieGroup.HasLogDerivAt A γ x t) :
    HasDerivAt (fun s ↦ val (γ s)) (val (γ t) * x) t := by
  have h1 : HasDerivAt (fun s ↦ val ((γ t)⁻¹ * γ s) - 1) x t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h2 := h.2
    unfold HasDirDerivAt at h2
    simpa only [smul_eq_mul, mul_one, coe_chartAt, unitChart] using h2
  have h3 := (h1.add_const 1).const_mul (val (γ t))
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  simp only [sub_add_cancel, ← val_mul, mul_inv_cancel_left]

/-- **The inverse of a curve with logarithmic derivative `x` satisfies `(γ⁻¹)˙ = -x γ⁻¹`.** -/
theorem hasDerivAt_val_inv {γ : ℝ → UnitGroup A} {x : A} {t : ℝ}
    (h : MBLieGroup.HasLogDerivAt A γ x t) :
    HasDerivAt (fun s ↦ val (γ s)⁻¹) (-(x * val (γ t)⁻¹)) t := by
  have h1 := (hasFDerivAt_ringInverse (𝕜 := ℝ) (show Aˣ from γ t)).comp_hasDerivAt t
    (hasDerivAt_val h)
  have e : (fun s ↦ val (γ s)⁻¹) = Ring.inverse ∘ fun s ↦ val (γ s) := by
    funext s
    exact val_inv (γ s)
  rw [e]
  convert h1 using 1
  change -(x * val (γ t)⁻¹) = -(val (γ t)⁻¹ * (val (γ t) * x) * val (γ t)⁻¹)
  rw [← mul_assoc, ← val_mul, inv_mul_cancel, val_one, one_mul]

/-- **Along a `C¹` curve of invertible elements**, `‖γ(b)‖ ≤ ‖γ(a)‖ e^{L(γ)}` and
`‖γ(b)⁻¹‖ ≤ ‖γ(a)⁻¹‖ e^{L(γ)}`, for the length `L` of the left invariant metric of the norm. -/
theorem norm_val_le_of_isCkCurve {γ : ℝ → UnitGroup A} (hγ : IsCkCurve A 1 γ) {a b : ℝ}
    (hab : a ≤ b) :
    ‖val (γ b)‖ ≤ ‖val (γ a)‖ * Real.exp
        ((MBLieGroup.leftFinsler (MBLieGroup.normFinsler A)).length γ a b) ∧
      ‖val (γ b)⁻¹‖ ≤ ‖val (γ a)⁻¹‖ * Real.exp
        ((MBLieGroup.leftFinsler (MBLieGroup.normFinsler A)).length γ a b) := by
  set X : ℝ → A := fun t ↦ MBLieGroup.leftTriv A (velocity A γ t) with hX
  have hlog : ∀ t, MBLieGroup.HasLogDerivAt A γ (X t) t :=
    fun t ↦ MBLieGroup.hasLogDerivAt_leftTriv_velocity hγ t
  have hk : Continuous fun t ↦ ‖X t‖ := (MBLieGroup.continuous_leftTriv_velocity hγ).norm
  have hlen : (MBLieGroup.leftFinsler (MBLieGroup.normFinsler A)).length γ a b =
      ∫ t in a..b, ‖X t‖ := MBLieGroup.length_eq_integral _ hγ hlog a b
  rw [hlen]
  refine ⟨norm_le_mul_exp_integral hk (fun s ↦ hasDerivAt_val (hlog s)) (fun s ↦ ?_) hab,
    norm_le_mul_exp_integral hk (fun s ↦ hasDerivAt_val_inv (hlog s)) (fun s ↦ ?_) hab⟩
  · rw [mul_comm]
    exact norm_mul_le _ _
  · rw [norm_neg]
    exact norm_mul_le _ _

/-- **`log ‖g‖` and `log ‖g⁻¹‖` are `1`-Lipschitz for the left invariant distance**, in
multiplicative form: `‖h‖ ≤ ‖g‖ e^L` and `‖h⁻¹‖ ≤ ‖g⁻¹‖ e^L` if `g`, `h` are joined by a
piecewise `C¹` path of length `L`. -/
theorem norm_val_le_of_reach {g h : UnitGroup A} {L : ℝ}
    (hr : (MBLieGroup.leftFinsler (G := UnitGroup A)
      (MBLieGroup.normFinsler A)).toFinslerLengthStructure.Reach g h L) :
    ‖val h‖ ≤ ‖val g‖ * Real.exp L ∧ ‖val h⁻¹‖ ≤ ‖val g⁻¹‖ * Real.exp L := by
  induction hr with
  | refl x => simp
  | @cons γ a b y L hγ hab hrest ih =>
    obtain ⟨h1, h2⟩ := norm_val_le_of_isCkCurve hγ hab
    have hL := Real.exp_pos L
    rw [Real.exp_add, ← mul_assoc, ← mul_assoc]
    exact ⟨ih.1.trans (mul_le_mul_of_nonneg_right h1 hL.le),
      ih.2.trans (mul_le_mul_of_nonneg_right h2 hL.le)⟩

end UnitGroup

end LocallyConvex.LieGroups
