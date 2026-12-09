/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Exponential.Derivative
public import LocallyConvexLieGroups.Metric.Uniform
public import LocallyConvexManifolds.Metric.FinslerIntegral

/-!
# Invariant metrics and the exponential function

For a left invariant Finsler metric `|v|_g = |g⁻¹ v|` the length of a `C¹` curve is
`∫ |δ(γ)|`, the integral of the norm of its logarithmic derivative
(`MBLieGroup.length_eq_integral`). With the derivative of the exponential function
(`Exponential/Derivative.lean`) this gives the local structure of [Lar19, Lemma 2.13]: if the
metric is R-uniform with `C_w = ∫₀¹ R(e^{t w}) dt`, then

  `d(e^v, e^w) ≤ C_w |w - v|`  and  `|e^{-w} exp_{*w}(v)| ≤ C_w |v|`,

and for an `Ad`-invariant seminorm (a bi-invariant metric, `R ≡ 1`) both constants are `1`:
`d(e^v, e^w) ≤ |w - v|` is the first assertion of the EMD property [Lar19, Theorem 4.17] (see
also [Lar19, Remark 3.8]).

**The order of `v` and `w`.** [Lar19, Lemma 2.13] states `C_w |v - w|`; its proof gives
`C_w |w - v|`, which is what is proved here. For a non-reversible seminorm the two differ, and
the statement with `|v - w|` fails: on `ℝ` with `ν(x) = 2 x⁺ + x⁻`, `d(0, 1) = 2 > ν(0 - 1) = 1`.
In the proof of the second bound in [Lar19], `R(e^{-s w})` should read `R(e^{s w})`.

## Main results

* `MBLieGroup.leftTriv_velocity`: `γ(t)⁻¹ γ̇(t) = δ(γ)(t)`.
* `MBLieGroup.length_eq_integral`: `L(γ) = ∫ |δ(γ)|` for left invariant metrics.
* `MBLieGroup.IsExp.hasLogDerivAt_smul`: `δ(t ↦ exp(t v)) = v`.
* `MBLieGroup.IsExp.AdAction_exp_self`: `Ad(exp(s w)) w = w`.
* `MBLieGroup.IsExp.le_integral_dexp`: `|δ(exp)_x y| ≤ ∫₀¹ |Ad(exp(-s x)) y| ds`, for any Finsler
  seminorm (Hahn–Banach).
* `MBLieGroup.IsExp.dexp_le_of_isAdInvariant`, `MBLieGroup.IsExp.dexp_le_of_isRUniform`:
  [Lar19, Lemma 2.13], second bound.
* `MBLieGroup.IsExp.dist_exp_le_of_isAdInvariant`, `MBLieGroup.IsExp.dist_exp_le_of_isRUniform`:
  [Lar19, Lemma 2.13], first bound, along the path `α(t) = e^v e^{-t v} e^{t w}`.

## References

* [G. Larotonda, *The metric geometry of infinite dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [H. Glöckner, K.-H. Neeb, *Infinite-Dimensional Lie Groups*][GN26]
-/

@[expose] public section

open Set Filter Function Bundle MeasureTheory
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-! ### Velocities and logarithmic derivatives -/

/-- **`γ(t)⁻¹ γ̇(t) = δ(γ)(t)`**: the left trivialization of the velocity of a `C¹` curve is its
logarithmic derivative. -/
theorem leftTriv_velocity {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {x : E} {t : ℝ}
    (h : HasLogDerivAt E γ x t) : leftTriv E (velocity E γ t) = x := by
  have h1 := tangentMap_inv_mul (E := E) (velocity E γ t)
  change tangentMap E E (fun k ↦ (γ t)⁻¹ * k) (velocity E γ t) = _ at h1
  rw [tangentMap_velocity (smoothMBM_mul_left (E := E) (γ t)⁻¹ 1) hγ t] at h1
  have key : ∀ a : G, a = 1 → (⟨a, (dMB (chartAt E a ∘ ((fun k ↦ (γ t)⁻¹ * k) ∘ γ)) (t, 1) :
      E)⟩ : TangentBundle E G) = (⟨1, x⟩ : TangentBundle E G) := by
    rintro a rfl
    exact congrArg (Bundle.TotalSpace.mk (F := E) (1 : G)) h.2.dMB_eq
  rw [show velocity E ((fun k ↦ (γ t)⁻¹ * k) ∘ γ) t = (⟨1, x⟩ : TangentBundle E G) from
    key _ (inv_mul_cancel _)] at h1
  exact (TotalSpace.mk_inj.mp h1).symm

/-- **The length of a curve for a left invariant metric is `∫ |δ(γ)|`.** -/
theorem length_eq_integral (ν : FinslerSeminorm E) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ)
    {ξ : ℝ → E} (hξ : ∀ t, HasLogDerivAt E γ (ξ t) t) (a b : ℝ) :
    (leftFinsler ν).length γ a b = ∫ t in a..b, ν (ξ t) := by
  simp only [FinslerMetric.length, FinslerLengthStructure.length]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change ν (leftTriv E (velocity E γ t)) = ν (ξ t)
  rw [leftTriv_velocity hγ (hξ t)]

/-- R-uniformity bounds the adjoint representation: `|Ad(g⁻¹) u| ≤ R(g) |u|`. -/
theorem IsRUniform.Ad_le {ν : FinslerSeminorm E} {R : G → ℝ}
    (hR : IsRUniform (leftFinsler (G := G) ν) R) (g : G) (u : E) :
    ν (AdAction (g⁻¹, u)) ≤ R g * ν u := by
  have := hR.le g (⟨1, u⟩ : TangentBundle E G)
  rw [leftFinsler_tangentMap_mul_right, leftFinsler_apply, leftTriv_one] at this
  exact this

theorem AdAction_add (g : G) (a b : E) :
    AdAction (g, a + b) = AdAction (g, a) + AdAction (g, b) := by
  simp only [AdAction, map_add]

namespace IsExp

variable {exp : E → G} (h : IsExp E exp)

include h in
omit [MBLieGroup E G] in
/-- **`δ(t ↦ exp(t v))(t) = v`.** -/
theorem hasLogDerivAt_smul (v : E) (t : ℝ) : HasLogDerivAt E (fun s ↦ exp (s • v)) v t := by
  have hexp := h.continuous
  refine ⟨(hexp.comp (continuous_id.smul continuous_const)).continuousAt, ?_⟩
  set φ := chartAt E (1 : G)
  have hfun : (fun s : ℝ ↦ φ ((exp (t • v))⁻¹ * exp (s • v))) =
      (fun z ↦ φ (exp z)) ∘ fun s : ℝ ↦ -(t • v) + s • v := by
    funext s
    have : exp (s • v) = exp (t • v) * exp ((s - t) • v) := by
      rw [← h.map_add_smul, add_sub_cancel]
    simp only [Function.comp_apply, this, inv_mul_cancel_left, sub_smul]
    congr 2
    abel
  rw [hfun]
  have hd := (h.contDiffMBOn_chart 1).hasDirDerivAt_comp
    (h.continuous.isOpen_preimage _ φ.open_source) (hasDirDerivAt_affine (-(t • v)) v t 1)
    (show exp (-(t • v) + t • v) ∈ φ.source by
      rw [neg_add_cancel, h.exp_zero]; exact mem_chart_source E (1 : G))
  simpa [h.dMB_chart] using hd

include h in
/-- **`Ad(exp(s w)) w = w`**: `exp(s w)` commutes with the one-parameter group `exp(r w)`. -/
theorem AdAction_exp_self (w : E) (s : ℝ) : AdAction (exp (s • w), w) = w := by
  have := isTopologicalGroup E G
  set g := exp (s • w)
  have hA : HasDirDerivAt (fun r : ℝ ↦ chartAt E (1 : G) (exp (r • w))) 0 1 w := by
    have := (h.hasLogDerivAt_smul w 0).2
    simpa [h.exp_zero] using this
  have hAc : ContinuousAt (fun r : ℝ ↦ exp (r • w)) 0 :=
    (h.continuous.comp (continuous_id.smul continuous_const)).continuousAt
  have hd := hasDirDerivAt_chart_conj_mul g hAc continuousAt_const (by simp [h.exp_zero]) rfl hA
    (hasDirDerivAt_const_curve (chartAt E (1 : G) 1) 0)
  have hcomm : ∀ r : ℝ, g * exp (r • w) * g⁻¹ * 1 = exp (r • w) := by
    intro r
    have : g * exp (r • w) = exp (r • w) * g := by
      simp only [g]
      rw [← h.map_add_smul, ← h.map_add_smul, add_comm]
    rw [this]; group
  simp only [hcomm] at hd
  rw [add_zero] at hd
  exact tendsto_nhds_unique hd hA

include h in
/-- **`|δ(exp)_x y| ≤ ∫₀¹ |Ad(exp(-s x)) y| ds`** for any Finsler seminorm. -/
theorem le_integral_dexp (ν : FinslerSeminorm E) (x y : E) :
    ν (dexp exp x y) ≤ ∫ s in (0 : ℝ)..1, ν (AdAction (exp (-(s • x)), y)) := by
  have hcont : Continuous fun s : ℝ ↦ AdAction (exp (-(s • x)), y) := by
    have hp : Continuous fun s : ℝ ↦ (exp (-(s • x)), y) :=
      (h.continuous.comp (by fun_prop)).prodMk continuous_const
    exact continuous_AdAction.comp hp
  exact ν.le_integral zero_le_one hcont.continuousOn (h.hasWeakIntegral_dexp x y)

include h in
/-- **`|e^{-x} exp_{*x}(y)| ≤ |y|` for an `Ad`-invariant seminorm** ([Lar19, Lemma 2.13]). -/
theorem dexp_le_of_isAdInvariant {ν : FinslerSeminorm E} (hν : IsAdInvariant G ν) (x y : E) :
    ν (dexp exp x y) ≤ ν y := by
  have := h.le_integral_dexp ν x y
  simp only [show ∀ s : ℝ, ν (AdAction (exp (-(s • x)), y)) = ν y from
    fun s ↦ hν _ y] at this
  simpa using this

include h in
/-- **`|e^{-x} exp_{*x}(y)| ≤ C_x |y|`** with `C_x = ∫₀¹ R(e^{s x}) ds`, for an R-uniform left
invariant metric ([Lar19, Lemma 2.13]). -/
theorem dexp_le_of_isRUniform {ν : FinslerSeminorm E} {R : G → ℝ}
    (hR : IsRUniform (leftFinsler (G := G) ν) R) (x y : E)
    (hint : IntervalIntegrable (fun s : ℝ ↦ R (exp (s • x))) volume 0 1) :
    ν (dexp exp x y) ≤ (∫ s in (0 : ℝ)..1, R (exp (s • x))) * ν y := by
  have hcont : Continuous fun s : ℝ ↦ ν (AdAction (exp (-(s • x)), y)) := by
    have hp : Continuous fun s : ℝ ↦ (exp (-(s • x)), y) :=
      (h.continuous.comp (by fun_prop)).prodMk continuous_const
    exact ν.continuous.comp (continuous_AdAction.comp hp)
  refine (h.le_integral_dexp ν x y).trans ?_
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable _ _)
    (hint.mul_const _) fun s _ ↦ ?_
  rw [h.exp_neg]
  exact hR.Ad_le _ y

/-! ### The path `α(t) = e^v e^{-t v} e^{t w}` ([Lar19, proof of Lemma 2.13]) -/

include h in
/-- The path `α(t) = e^v e^{-t v} e^{t w}` is `C¹`. -/
theorem isCkCurve_expPath (v w : E) :
    IsCkCurve E 1 (fun t : ℝ ↦ exp v * (exp (t • -v) * exp (t • w))) := by
  have h1 : SmoothMBM (ModelProd E E) E (fun q : E × E ↦ exp q.1) := h.smooth.comp smoothMBM_fst
  have h2 : SmoothMBM (ModelProd E E) E (fun q : E × E ↦ exp q.2) := h.smooth.comp smoothMBM_snd
  have h3 : SmoothMBM (ModelProd E E) E (fun q : E × E ↦ exp q.1 * exp q.2) :=
    (smoothMBM_mul (E := E) (G := G)).comp fun k ↦ ContMDiffMBOn.prodMk isOpen_univ (h1 k) (h2 k)
  have hF : SmoothMBM (ModelProd E E) E (fun q : E × E ↦ exp v * (exp q.1 * exp q.2)) :=
    (smoothMBM_mul_left (E := E) (exp v)).comp h3
  have hc₁ : IsCkCurve E 1 (fun t : ℝ ↦ t • -v) :=
    isCkCurve_self (by simpa using contDiffMBOn_affine (0 : E) (-v))
  have hc₂ : IsCkCurve E 1 (fun t : ℝ ↦ t • w) :=
    isCkCurve_self (by simpa using contDiffMBOn_affine (0 : E) w)
  exact (hc₁.prodMk hc₂).comp (hF 1)

include h in
/-- **`δ(α)(t) = Ad(e^{-t w})(w - v)`** for `α(t) = e^v e^{-t v} e^{t w}`. -/
theorem hasLogDerivAt_expPath (v w : E) (t : ℝ) :
    HasLogDerivAt E (fun s : ℝ ↦ exp v * (exp (s • -v) * exp (s • w)))
      (AdAction ((exp (t • w))⁻¹, w - v)) t := by
  have := isTopologicalGroup E G
  have h1 := ((h.hasLogDerivAt_smul (-v) t).mul (h.hasLogDerivAt_smul w t)).mul_left (exp v)
  have hg : (exp (t • w))⁻¹ = exp ((-t) • w) := by rw [neg_smul, h.exp_neg]
  have hw : AdAction ((exp (t • w))⁻¹, w) = w := by rw [hg]; exact h.AdAction_exp_self w (-t)
  have key : AdAction ((exp (t • w))⁻¹, -v) + w = AdAction ((exp (t • w))⁻¹, w - v) := by
    rw [sub_eq_neg_add, AdAction_add, hw]
  rwa [key] at h1

include h in
omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [MBLieGroup E G] in
/-- The two ends of the path `α(t) = e^v e^{-t v} e^{t w}`. -/
theorem expPath_ends (v w : E) :
    exp v * (exp ((0 : ℝ) • -v) * exp ((0 : ℝ) • w)) = exp v ∧
      exp v * (exp ((1 : ℝ) • -v) * exp ((1 : ℝ) • w)) = exp w := by
  constructor
  · simp [h.exp_zero]
  · simp [h.exp_neg]

include h in
/-- **[Lar19, Lemma 2.13], first bound, for bi-invariant metrics**: if the seminorm is
`Ad`-invariant, `d(e^v, e^w) ≤ |w - v|`. -/
theorem dist_exp_le_of_isAdInvariant {ν : FinslerSeminorm E} (hν : IsAdInvariant G ν)
    (v w : E) : (leftFinsler ν).dist (exp v) (exp w) ≤ ENNReal.ofReal (ν (w - v)) := by
  have hα := h.isCkCurve_expPath v w
  have hd := (leftFinsler ν).toFinslerLengthStructure.dist_le hα zero_le_one
  have hlen := length_eq_integral ν hα (fun t ↦ h.hasLogDerivAt_expPath v w t) 0 1
  simp only [show ∀ t : ℝ, ν (AdAction ((exp (t • w))⁻¹, w - v)) = ν (w - v) from
    fun t ↦ hν _ _, intervalIntegral.integral_const, sub_zero, one_smul,
    FinslerMetric.length] at hlen
  obtain ⟨e0, e1⟩ := h.expPath_ends v w
  rw [e0, e1, hlen] at hd
  exact hd

include h in
/-- **[Lar19, Lemma 2.13], first bound**: for an R-uniform left invariant metric,
`d(e^v, e^w) ≤ C_w |w - v|` with `C_w = ∫₀¹ R(e^{t w}) dt`. -/
theorem dist_exp_le_of_isRUniform {ν : FinslerSeminorm E} {R : G → ℝ}
    (hR : IsRUniform (leftFinsler (G := G) ν) R) (v w : E)
    (hint : IntervalIntegrable (fun t : ℝ ↦ R (exp (t • w))) volume 0 1) :
    (leftFinsler ν).dist (exp v) (exp w) ≤
      ENNReal.ofReal ((∫ t in (0 : ℝ)..1, R (exp (t • w))) * ν (w - v)) := by
  have hα := h.isCkCurve_expPath v w
  have hd := (leftFinsler ν).toFinslerLengthStructure.dist_le hα zero_le_one
  have hlen := length_eq_integral ν hα (fun t ↦ h.hasLogDerivAt_expPath v w t) 0 1
  simp only [FinslerMetric.length] at hlen
  obtain ⟨e0, e1⟩ := h.expPath_ends v w
  rw [e0, e1, hlen] at hd
  refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
  have := isTopologicalGroup E G
  have hcont : Continuous fun t : ℝ ↦ ν (AdAction ((exp (t • w))⁻¹, w - v)) := by
    have hp : Continuous fun t : ℝ ↦ ((exp (t • w))⁻¹, w - v) :=
      ((h.continuous.comp (by fun_prop)).inv).prodMk continuous_const
    exact ν.continuous.comp (continuous_AdAction.comp hp)
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable _ _)
    (hint.mul_const _) fun t _ ↦ hR.Ad_le _ _

end IsExp

end LocallyConvex.LieGroups.MBLieGroup
