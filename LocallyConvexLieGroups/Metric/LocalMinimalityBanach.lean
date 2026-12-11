/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.LocalMinimality

/-!
# The limit hypothesis of `IsExpBall` for Banach–Lie groups ([Lar19, Remark 4.10])

`MBLieGroup.IsExpBall` asks, besides [Lar19, Def. 4.8] in the form of Remark 4.9, that a `C¹`
curve which stays in `exp({ν ≤ r})`, `r < R`, on `[a, t)` lies in `V_R = exp({ν < R})` at time
`t` (`IsExpBall.curve_limit`). This is the step of the proof of [Lar19, Theorem 4.11(1)] where the
lift `Γ = log ∘ γ` is assumed to have a limit at the exit time.

Here we prove it when `𝔤` is a **Banach space** and the inverses of `δ(exp)_w = e^{-w} exp_{*w}` are
uniformly bounded on the smaller balls: for every `r < R` there is `C` with
`‖y‖ ≤ C |δ(exp)_w y|` whenever `|w| ≤ r`. Then the lift is Lipschitz with respect to arc length,
`‖Γ_s - Γ_{s'}‖ ≤ C L(γ|[s, s'])`, hence Cauchy as `s → t⁻`; its limit `w` satisfies `|w| ≤ r`, and
`γ(t) = e^w ∈ V_R`.

For the unitary group of a Hilbert space with the operator norm and `R = π`, the bound should
follow from `δ(exp)_w = (1 - e^{-ad w}) / ad w`, whose spectrum stays away from `0` for
`‖w‖ ≤ r < π`; this is not formalized.

## Main results

* `MBLieGroup.IsExp.norm_sub_le_length_of_lift`: `‖c(b) - c(a)‖ ≤ C L(γ|[a, b])` for a `C¹` lift
  `c` of `γ` along which `‖y‖ ≤ C |δ(exp)_{c(t)} y|`.
* `MBLieGroup.IsExp.isExpBall_of_norm_le`: in a Banach–Lie group, the hypotheses of [Lar19,
  Def. 4.8] and the uniform bound give `IsExpBall`, so [Lar19, Theorem 4.11] applies.

## References

* [G. Larotonda, *The metric geometry of infinite dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter Function MeasureTheory
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

variable (E) in
/-- The norm of a normed space, as a Finsler seminorm. -/
def normFinsler : FinslerSeminorm E where
  toFun := norm
  nonneg' := norm_nonneg
  add_le' := norm_add_le
  smul_eq' c hc v := by rw [norm_smul, Real.norm_of_nonneg hc]
  continuous' := continuous_norm

namespace IsExp

variable {exp : E → G} (h : IsExp E exp)

include h in
/-- **The lift is Lipschitz with respect to arc length**: if `c` is a `C¹` lift of the `C¹` curve
`γ` on an open set `U ⊇ [a, b]` and `‖y‖ ≤ C |δ(exp)_{c(t)} y|` for `t ∈ [a, b]`, then
`‖c(b) - c(a)‖ ≤ C L(γ|[a, b])`. -/
theorem norm_sub_le_length_of_lift {ν : FinslerSeminorm E} {C : ℝ} {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {c : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hc : ContDiffMBOn 1 c U)
    (hcγ : ∀ t ∈ U, exp (c t) = γ t) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ U)
    (hbd : ∀ t ∈ Icc a b, ∀ y, ‖y‖ ≤ C * ν (dexp exp (c t) y)) :
    ‖c b - c a‖ ≤ C * (leftFinsler ν).length γ a b := by
  set c' : ℝ → E := fun t ↦ dMB c (t, 1)
  have hc'c : ContinuousOn c' U :=
    (show ContinuousOn (dMB c) (U ×ˢ univ) from hc.2.2).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hI : ContinuousOn c' (Icc a b) := hc'c.mono hsub
  have hw : HasWeakIntegral c' a b (c b - c a) :=
    hasWeakIntegral_sub_of_hasDirDerivAt
      (fun t ht ↦ hc.2.1 t (hsub (by rwa [uIcc_of_le hab] at ht)) 1) (by rwa [uIcc_of_le hab])
  have h1 : ‖c b - c a‖ ≤ ∫ t in a..b, ‖c' t‖ := (normFinsler E).le_integral hab hI hw
  rw [h.length_eq_integral_of_lift ν hγ hU hc hcγ hab hsub, ← intervalIntegral.integral_const_mul]
  refine h1.trans (intervalIntegral.integral_mono_on hab ?_ ?_ fun t ht ↦ hbd t ht _)
  · exact (continuous_norm.comp_continuousOn hI).intervalIntegrable_of_Icc hab
  · exact ContinuousOn.intervalIntegrable_of_Icc hab
      (continuousOn_const.mul ((h.continuousOn_dexp_lift ν hc).mono hsub))

variable [CompleteSpace E] {log : G → E}

include h in
/-- **The limit hypothesis along curves in the Banach case**: if `𝔤` is complete and
`‖y‖ ≤ C |δ(exp)_w y|` for `|w| ≤ r < R`, a `C¹` curve that stays in `exp({ν ≤ r})` on `[a, t)`
is in `V_R` at time `t`. -/
theorem curve_limit_of_norm_le {ν : FinslerSeminorm E} {R : ℝ}
    (hopen : IsOpen (exp '' {v | ν v < R})) (hlog : ∀ v, ν v < R → log (exp v) = v)
    (hlift : ∀ γ : ℝ → G, IsCkCurve E 1 γ →
      ContDiffMBOn 1 (fun t ↦ log (γ t)) (γ ⁻¹' (exp '' {v | ν v < R})))
    {r C : ℝ} (hr : r < R) (hbd : ∀ w, ν w ≤ r → ∀ y, ‖y‖ ≤ C * ν (dexp exp w y))
    {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a t : ℝ} (hat : a < t)
    (hin : ∀ u ∈ Ico a t, γ u ∈ exp '' {v | ν v < R} ∧ ν (log (γ u)) ≤ r) :
    γ t ∈ exp '' {v | ν v < R} := by
  have := ChartedSpace.t1Space E G
  have := isTopologicalGroup E G
  set V := exp '' {v | ν v < R}
  set U := γ ⁻¹' V
  set c : ℝ → E := fun s ↦ log (γ s)
  have hU : IsOpen U := hopen.preimage hγ.1
  have hc : ContDiffMBOn 1 c U := hlift γ hγ
  have hcγ : ∀ s ∈ U, exp (c s) = γ s := fun s hs ↦ by
    obtain ⟨v, hv, hvs⟩ := hs
    simp only [c]
    rw [← hvs, hlog v hv]
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hbd' : ∀ w, ν w ≤ r → ∀ y, ‖y‖ ≤ C' * ν (dexp exp w y) := fun w hw y ↦
    (hbd w hw y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (ν.nonneg _))
  set F : ℝ → ℝ := fun s ↦ (leftFinsler ν).length γ a s
  -- the lift is Lipschitz with respect to arc length
  have hlip : ∀ x ∈ Ico a t, ∀ y ∈ Ico a t, x ≤ y → ‖c y - c x‖ ≤ C' * (F y - F x) := by
    intro x hx y hy hxy
    have hmem : ∀ s ∈ Icc x y, s ∈ Ico a t := fun s hs ↦ ⟨hx.1.trans hs.1, hs.2.trans_lt hy.2⟩
    have hle := h.norm_sub_le_length_of_lift hγ hU hc hcγ hxy (fun s hs ↦ (hin s (hmem s hs)).1)
      (fun s hs ↦ hbd' (c s) (hin s (hmem s hs)).2)
    have hadd := (leftFinsler ν).toFinslerLengthStructure.length_add hγ a x y
    have e : F y - F x = (leftFinsler ν).length γ x y := by
      simp only [F, FinslerMetric.length] at hadd ⊢
      linarith
    rw [e]
    exact hle
  -- arc length is continuous
  have hFc : Continuous F := by
    have hg := (leftFinsler ν).toFinslerLengthStructure.continuous_velocity hγ
    simp only [F, FinslerMetric.length, FinslerLengthStructure.length]
    exact continuous_iff_continuousAt.2 fun x ↦
      (hg.integral_hasStrictDerivAt a x).hasDerivAt.continuousAt
  have hFt : Tendsto F (𝓝[<] t) (𝓝 (F t)) :=
    hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  -- hence the lift is Cauchy as `s → t⁻`
  have hcau : Cauchy (map c (𝓝[<] t)) := by
    have hF := hFt.cauchy_map
    rw [Metric.cauchy_iff] at hF ⊢
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    have hC1 : 0 < C' + 1 := by linarith
    obtain ⟨S, hS, hSε⟩ := hF.2 (ε / (C' + 1)) (div_pos hε hC1)
    refine ⟨c '' (F ⁻¹' S ∩ Ioo a t),
      image_mem_map (inter_mem (mem_map.1 hS) (Ioo_mem_nhdsLT hat)), ?_⟩
    rintro _ ⟨x, ⟨hxS, hx⟩, rfl⟩ _ ⟨y, ⟨hyS, hy⟩, rfl⟩
    have hd := hSε (F x) hxS (F y) hyS
    have key : dist (c x) (c y) ≤ C' * dist (F x) (F y) := by
      rcases le_total x y with hxy | hyx
      · rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_sub_comm]
        exact (hlip x (Ioo_subset_Ico_self hx) y (Ioo_subset_Ico_self hy) hxy).trans
          (mul_le_mul_of_nonneg_left (le_abs_self _) hC')
      · rw [dist_eq_norm, Real.dist_eq]
        exact (hlip y (Ioo_subset_Ico_self hy) x (Ioo_subset_Ico_self hx) hyx).trans
          (mul_le_mul_of_nonneg_left (le_abs_self _) hC')
    calc dist (c x) (c y) ≤ C' * dist (F x) (F y) := key
      _ ≤ (C' + 1) * dist (F x) (F y) := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (C' + 1) * (ε / (C' + 1)) := mul_lt_mul_of_pos_left hd hC1
      _ = ε := by field_simp
  -- its limit `w` has `|w| ≤ r` and `e^w = γ(t)`
  obtain ⟨w, hw⟩ := CompleteSpace.complete hcau
  have hev : ∀ᶠ s in 𝓝[<] t, s ∈ Ico a t := Ico_mem_nhdsLT hat
  have hνw : ν w ≤ r :=
    le_of_tendsto ((ν.continuous.tendsto w).comp hw) (hev.mono fun s hs ↦ (hin s hs).2)
  have h1 : Tendsto (fun s ↦ exp (c s)) (𝓝[<] t) (𝓝 (exp w)) := (h.continuous.tendsto w).comp hw
  have h2 : Tendsto γ (𝓝[<] t) (𝓝 (γ t)) := (hγ.1.tendsto t).mono_left nhdsWithin_le_nhds
  have heq : exp w = γ t :=
    tendsto_nhds_unique (h1.congr' (hev.mono fun s hs ↦ hcγ s (hin s hs).1)) h2
  exact ⟨w, hνw.trans_lt hr, heq⟩

include h in
/-- **[Lar19, Def. 4.8] in a Banach–Lie group** ([Lar19, Remark 4.10]): if `𝔤` is complete, `exp`
is injective on `B_R` with inverse `log`, `V_R = exp(B_R)` is open, `C¹` curves in `V_R` have
`C¹` lifts, and the inverses of `δ(exp)_w` are uniformly bounded on `{ν ≤ r}` for every `r < R`,
then `IsExpBall` holds, and [Lar19, Theorem 4.11] applies. -/
theorem isExpBall_of_norm_le {ν : FinslerSeminorm E} {R : ℝ} (hR : 0 < R)
    (hopen : IsOpen (exp '' {v | ν v < R})) (hlog : ∀ v, ν v < R → log (exp v) = v)
    (hlift : ∀ γ : ℝ → G, IsCkCurve E 1 γ →
      ContDiffMBOn 1 (fun t ↦ log (γ t)) (γ ⁻¹' (exp '' {v | ν v < R})))
    (hbd : ∀ r < R, ∃ C, ∀ w, ν w ≤ r → ∀ y, ‖y‖ ≤ C * ν (dexp exp w y)) :
    IsExpBall E ν exp log R where
  pos := hR
  isOpen := hopen
  log_exp := hlog
  lift := hlift
  curve_limit γ hγ a t r hat hr hin := by
    obtain ⟨C, hC⟩ := hbd r hr
    exact h.curve_limit_of_norm_le hopen hlog hlift hr hC hγ hat hin

end IsExp

end LocallyConvex.LieGroups.MBLieGroup
