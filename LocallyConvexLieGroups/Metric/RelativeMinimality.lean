/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.GlobalUniqueness

/-!
# Short paths in the Lie algebra and relative minimality ([Lar19, §4.1.1, §4.2])

Let `ν` be an `Ad`-invariant Finsler seminorm on `𝔤 = L(G)` and `exp` an exponential function.

## Short paths in a semi-normed space

A `C¹` path `Γ` in `𝔤` is **short** for the translation-invariant metric of `ν` when
`∫ₐᵇ |Γ̇| = |Γ_b - Γ_a|`. [Lar19, Lemma 4.21] characterizes short paths through a norming
functional `φ` of `Γ_b - Γ_a` (`tfae_short_of_isNorming`): `φ(Γ̇_t) = |Γ̇_t|` for all `t`, or
`φ(Γ_t - Γ_s) = |Γ_t - Γ_s|` for all `s ≤ t`. The paper states it for rectifiable paths and
almost every `t`; we take `C¹` paths and every `t`.

**[Lar19, Corollary 4.23]**: if `Γ` is short with `Γ_a = 0` and `γ = e^Γ`, then
`|δ(γ)_t| = |Γ̇_t|` (`IsExp.seminorm_dexp_eq_of_short`), `γ` has the length `|Γ_b|` of `Γ`
(`IsExp.length_exp_comp_eq_of_short`, equation (4.2)), `γ` is short in `G` when `exp` is a chart on
`B_R` and `|Γ_b| ≤ R` (`IsExpBall.dist_exp_comp_of_short`), and a norming functional of `Γ_b`
norms `Γ̇_t` and `δ(γ)_t` (`IsExp.apply_dexp_of_short`).

**[Lar19, Theorem 4.28]** (exponential variations, `IsExp.length_exp_comp_le_of_short`): a
fixed-endpoints variation `e^X` of `e^Γ` is not shorter than `e^Γ`. No injectivity of `exp` is
needed.

## Locally exponential groups

`MBLieGroup.IsExpChart`: `exp` is a chart on a set `U ∋ 0` ([Lar19, Def. 4.29], with the lifting
property of Remark 4.9 in place of `C¹` diffeomorphism). Unlike `IsExpBall`, `U` need not be a
ball of `ν`; it is not assumed open or balanced, as it is in [Lar19], only `exp(U)` is open.

* **[Lar19, Theorem 4.30]** (`IsExpChart.le_length`): a `C¹` path from `1` that stays in
  `V = exp(U)` has length at least `|log γ(b)|`; so `e^Γ`, for `Γ` short from `0` to `z ∈ U`, is
  shortest among paths in `V` (`IsExpChart.length_exp_comp_le_of_short`).
* **[Lar19, Theorem 4.31]** (`IsExpChart.exists_exp_of_short`): if `ν` is strictly convex and `γ`
  is short among all paths in `G`, then `γ(b) = γ(a) e^z` with `|z| = L(γ)`. The paper partitions
  `γ` into pieces inside translates of `V` and aligns their logarithms; we argue by real induction
  along `[a, b]` (`forall_mem_Icc_of_local`), aligning one piece at a time with
  `IsExp.sameRay_of_dist_le`.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter Function MeasureTheory
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

/-- A continuous function, nonnegative on `[a, b]` with zero integral, vanishes on `[a, b]`. -/
theorem eqOn_zero_of_integral_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hint : ∫ x in a..b, f x = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  intro c hc
  by_contra hne
  have := intervalIntegral.integral_pos hab hf (fun x hx ↦ h0 x (Ioc_subset_Icc_self hx))
    ⟨c, hc, lt_of_le_of_ne (h0 c hc) (Ne.symm hne)⟩
  linarith

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-! ### Short paths in a semi-normed space -/

section Linear

variable {ν : FinslerSeminorm E} {Γ : ℝ → E}

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
theorem continuous_dMB_of_contDiffMBOn (hΓ : ContDiffMBOn 1 Γ univ) :
    Continuous fun t ↦ dMB Γ (t, 1) :=
  continuousOn_univ.mp ((show ContinuousOn (dMB Γ) (univ ×ˢ univ) from hΓ.2.2).comp
    (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
theorem hasWeakIntegral_dMB (hΓ : ContDiffMBOn 1 Γ univ) (s t : ℝ) :
    HasWeakIntegral (fun u ↦ dMB Γ (u, 1)) s t (Γ t - Γ s) :=
  hasWeakIntegral_sub_of_hasDirDerivAt (fun u _ ↦ hΓ.2.1 u (mem_univ u) 1)
    (continuous_dMB_of_contDiffMBOn hΓ).continuousOn

omit [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- **[Lar19, Lemma 4.21], (1 ⇒ 2)**: if `φ ≤ ν` and `φ(Γ̇_u) = |Γ̇_u|` on `[a, b]`, then `φ`
norms every `Γ_t - Γ_s`, `a ≤ s ≤ t ≤ b`, and `|Γ_t - Γ_s| = ∫ₛᵗ |Γ̇|`. -/
theorem apply_sub_of_apply_deriv (hΓ : ContDiffMBOn 1 Γ univ) {φ : E →L[ℝ] ℝ}
    (hφ : ∀ v, φ v ≤ ν v) {a b : ℝ} (h1 : ∀ u ∈ Icc a b, φ (dMB Γ (u, 1)) = ν (dMB Γ (u, 1)))
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    φ (Γ t - Γ s) = ν (Γ t - Γ s) ∧ ν (Γ t - Γ s) = ∫ u in s..t, ν (dMB Γ (u, 1)) := by
  have hφi : φ (Γ t - Γ s) = ∫ u in s..t, ν (dMB Γ (u, 1)) := by
    rw [hasWeakIntegral_dMB hΓ s t φ]
    refine intervalIntegral.integral_congr fun u hu ↦ h1 u ?_
    rw [uIcc_of_le hst] at hu
    exact ⟨hs.trans hu.1, hu.2.trans ht⟩
  have hle := ν.le_integral hst (continuous_dMB_of_contDiffMBOn hΓ).continuousOn
    (hasWeakIntegral_dMB hΓ s t)
  have := hφ (Γ t - Γ s)
  exact ⟨by linarith, by linarith⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- **[Lar19, Lemma 4.21], (2 ⇒ 1)**: if `φ` norms every `Γ_t - Γ_s`, `a ≤ s ≤ t ≤ b`, with
`a < b`, then `φ(Γ̇_u) = |Γ̇_u|` on `[a, b]`. -/
theorem apply_deriv_of_apply_sub (hΓ : ContDiffMBOn 1 Γ univ) {φ : E →L[ℝ] ℝ} {a b : ℝ}
    (hab : a < b)
    (h2 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → φ (Γ t - Γ s) = ν (Γ t - Γ s)) :
    ∀ u ∈ Icc a b, φ (dMB Γ (u, 1)) = ν (dMB Γ (u, 1)) := by
  have hc := continuous_dMB_of_contDiffMBOn hΓ
  have hIco : EqOn (fun u ↦ φ (dMB Γ (u, 1))) (fun u ↦ ν (dMB Γ (u, 1))) (Ico a b) := by
    intro x hx
    have hτ : Tendsto (fun z : ℝ ↦ z - x) (𝓝[>] x) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((continuous_id.sub continuous_const).tendsto' x 0 (sub_self x)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact (sub_pos.mpr hz).ne'
    have hq : Tendsto (fun z ↦ (z - x)⁻¹ • (Γ z - Γ x)) (𝓝[>] x) (𝓝 (dMB Γ (x, 1))) := by
      refine ((hΓ.2.1 x (mem_univ x) 1).comp hτ).congr fun z ↦ ?_
      simp [smul_eq_mul, mul_one]
    have h1 := ((φ.continuous.tendsto _).comp hq)
    have h3 := ((ν.continuous.tendsto _).comp hq)
    refine tendsto_nhds_unique (h1.congr' ?_) h3
    filter_upwards [Ioo_mem_nhdsGT hx.2] with z hz
    have hpos : 0 ≤ (z - x)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hz.1).le
    simp only [comp_apply, map_smul, smul_eq_mul, ν.smul_eq hpos]
    rw [h2 x ⟨hx.1, hx.2.le⟩ z ⟨hx.1.trans hz.1.le, hz.2.le⟩ hz.1.le]
  exact Set.EqOn.of_subset_closure hIco (φ.continuous.comp hc).continuousOn
    (ν.continuous.comp hc).continuousOn Ico_subset_Icc_self (by rw [closure_Ico hab.ne])

omit [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- **[Lar19, Lemma 4.21], (1 ⇒ 3)**: if `φ` norms `Γ_b - Γ_a` and `φ(Γ̇_u) = |Γ̇_u|` on `[a, b]`,
then `Γ` is short: `∫ₐᵇ |Γ̇| = |Γ_b - Γ_a|`. -/
theorem integral_eq_of_apply_deriv (hΓ : ContDiffMBOn 1 Γ univ) {φ : E →L[ℝ] ℝ} {a b : ℝ}
    (hab : a ≤ b) (hφ : IsNorming ν φ (Γ b - Γ a))
    (h1 : ∀ u ∈ Icc a b, φ (dMB Γ (u, 1)) = ν (dMB Γ (u, 1))) :
    ∫ u in a..b, ν (dMB Γ (u, 1)) = ν (Γ b - Γ a) :=
  (apply_sub_of_apply_deriv hΓ hφ.1 h1 le_rfl hab le_rfl).2.symm

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- **[Lar19, Lemma 4.21], (3 ⇒ 1)**: if `Γ` is short and `φ` norms `Γ_b - Γ_a`, `a < b`, then
`φ(Γ̇_u) = |Γ̇_u|` on `[a, b]`. -/
theorem apply_deriv_of_integral_eq (hΓ : ContDiffMBOn 1 Γ univ) {φ : E →L[ℝ] ℝ} {a b : ℝ}
    (hab : a < b) (hφ : IsNorming ν φ (Γ b - Γ a))
    (h3 : ∫ u in a..b, ν (dMB Γ (u, 1)) = ν (Γ b - Γ a)) :
    ∀ u ∈ Icc a b, φ (dMB Γ (u, 1)) = ν (dMB Γ (u, 1)) := by
  have hc := continuous_dMB_of_contDiffMBOn hΓ
  have hc1 : Continuous fun u ↦ ν (dMB Γ (u, 1)) := ν.continuous.comp hc
  have hc2 : Continuous fun u ↦ φ (dMB Γ (u, 1)) := φ.continuous.comp hc
  have hz := eqOn_zero_of_integral_eq_zero (f := fun u ↦ ν (dMB Γ (u, 1)) - φ (dMB Γ (u, 1))) hab
    (hc1.sub hc2).continuousOn (fun u _ ↦ sub_nonneg.mpr (hφ.1 _)) (by
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        h3, ← hasWeakIntegral_dMB hΓ a b φ, hφ.2, sub_self])
  intro u hu
  have := hz u hu
  linarith

omit [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- **[Lar19, Lemma 4.21]**: for a `C¹` path `Γ` in `𝔤`, `a < b`, and a norming functional `φ` of
`Γ_b - Γ_a`, the following are equivalent: `φ(Γ̇_u) = |Γ̇_u|` on `[a, b]`; `φ` norms every
`Γ_t - Γ_s`, `a ≤ s ≤ t ≤ b`; `Γ` is short, `∫ₐᵇ |Γ̇| = |Γ_b - Γ_a|`. -/
theorem tfae_short_of_isNorming (hΓ : ContDiffMBOn 1 Γ univ) {φ : E →L[ℝ] ℝ} {a b : ℝ}
    (hab : a < b) (hφ : IsNorming ν φ (Γ b - Γ a)) :
    List.TFAE [∀ u ∈ Icc a b, φ (dMB Γ (u, 1)) = ν (dMB Γ (u, 1)),
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → φ (Γ t - Γ s) = ν (Γ t - Γ s),
      ∫ u in a..b, ν (dMB Γ (u, 1)) = ν (Γ b - Γ a)] := by
  tfae_have 1 → 2 := fun h1 s hs t ht hst ↦
    (apply_sub_of_apply_deriv hΓ hφ.1 h1 hs.1 hst ht.2).1
  tfae_have 2 → 1 := apply_deriv_of_apply_sub hΓ hab
  tfae_have 1 → 3 := integral_eq_of_apply_deriv hΓ hab.le hφ
  tfae_have 3 → 1 := apply_deriv_of_integral_eq hΓ hab hφ
  tfae_finish

end Linear

/-! ### Exponentials of short paths -/

namespace IsExp

variable {exp : E → G} (hexp : IsExp E exp) {ν : FinslerSeminorm E} {Γ : ℝ → E}

include hexp in
theorem isCkCurve_exp_comp (hΓ : ContDiffMBOn 1 Γ univ) : IsCkCurve E 1 (fun t ↦ exp (Γ t)) :=
  (isCkCurve_self hΓ).comp (hexp.smooth 1)

include hexp in
/-- The length of `e^Γ` is `∫ₐᵇ |e^{-Γ} exp_{*Γ} Γ̇|`. -/
theorem length_exp_comp (hΓ : ContDiffMBOn 1 Γ univ) (a b : ℝ) :
    (leftFinsler ν).length (fun t ↦ exp (Γ t)) a b =
      ∫ t in a..b, ν (dexp exp (Γ t) (dMB Γ (t, 1))) :=
  length_eq_integral ν (hexp.isCkCurve_exp_comp hΓ) (fun t ↦ hexp.hasLogDerivAt_comp
    (hΓ.continuousOn.continuousAt (univ_mem' fun _ ↦ mem_univ _)) (hΓ.2.1 t (mem_univ t) 1)) a b

include hexp in
/-- **[Lar19, equation (4.2)]**: if `Γ` is short in `𝔤` with `Γ_a = 0`, then `e^Γ` has length
`|Γ_b|`, the length of `Γ`. -/
theorem length_exp_comp_eq_of_short (hν : IsAdInvariant G ν) (hΓ : ContDiffMBOn 1 Γ univ)
    {a b : ℝ} (hab : a ≤ b) (ha : Γ a = 0)
    (hshort : ∫ t in a..b, ν (dMB Γ (t, 1)) = ν (Γ b)) :
    (leftFinsler ν).length (fun t ↦ exp (Γ t)) a b = ν (Γ b) := by
  refine le_antisymm ?_ ?_
  · rw [hexp.length_exp_comp hΓ, ← hshort]
    refine intervalIntegral.integral_mono_on hab ?_ ?_ fun t _ ↦
      hexp.dexp_le_of_isAdInvariant hν _ _
    · exact (hexp.continuousOn_dexp_lift ν hΓ).mono (subset_univ _) |>.intervalIntegrable_of_Icc hab
    · exact (ν.continuous.comp (continuous_dMB_of_contDiffMBOn hΓ)).intervalIntegrable _ _
  · have := hexp.sub_le_length hν hΓ hab
    rw [ha, FinslerSeminorm.map_zero, sub_zero] at this
    exact this

include hexp in
/-- **[Lar19, Theorem 4.28] (exponential variations)**: if `Γ` is short in `𝔤` with `Γ_a = 0` and
`X` is any `C¹` path with the same endpoints, then `L(e^Γ) ≤ L(e^X)`. -/
theorem length_exp_comp_le_of_short (hν : IsAdInvariant G ν) (hΓ : ContDiffMBOn 1 Γ univ)
    {a b : ℝ} (hab : a ≤ b) (ha : Γ a = 0)
    (hshort : ∫ t in a..b, ν (dMB Γ (t, 1)) = ν (Γ b)) {X : ℝ → E}
    (hX : ContDiffMBOn 1 X univ) (hXa : X a = 0) (hXb : X b = Γ b) :
    (leftFinsler ν).length (fun t ↦ exp (Γ t)) a b ≤
      (leftFinsler ν).length (fun t ↦ exp (X t)) a b := by
  rw [hexp.length_exp_comp_eq_of_short hν hΓ hab ha hshort]
  have := hexp.sub_le_length hν hX hab
  rwa [hXa, hXb, FinslerSeminorm.map_zero, sub_zero] at this

include hexp in
/-- **[Lar19, Corollary 4.23]**: if `Γ` is short in `𝔤` with `Γ_a = 0`, `a < b`, then
`|δ(e^Γ)_t| = |e^{-Γ_t} exp_{*Γ_t} Γ̇_t| = |Γ̇_t|` on `[a, b]`. -/
theorem seminorm_dexp_eq_of_short (hν : IsAdInvariant G ν) (hΓ : ContDiffMBOn 1 Γ univ)
    {a b : ℝ} (hab : a < b) (ha : Γ a = 0)
    (hshort : ∫ t in a..b, ν (dMB Γ (t, 1)) = ν (Γ b)) :
    ∀ t ∈ Icc a b, ν (dexp exp (Γ t) (dMB Γ (t, 1))) = ν (dMB Γ (t, 1)) := by
  have hc1 : Continuous fun t ↦ ν (dMB Γ (t, 1)) :=
    ν.continuous.comp (continuous_dMB_of_contDiffMBOn hΓ)
  have hc2 : Continuous fun t ↦ ν (dexp exp (Γ t) (dMB Γ (t, 1))) :=
    continuousOn_univ.mp (hexp.continuousOn_dexp_lift ν hΓ)
  have hlen := hexp.length_exp_comp_eq_of_short hν hΓ hab.le ha hshort
  rw [hexp.length_exp_comp hΓ] at hlen
  have hz := eqOn_zero_of_integral_eq_zero
    (f := fun t ↦ ν (dMB Γ (t, 1)) - ν (dexp exp (Γ t) (dMB Γ (t, 1)))) hab
    (hc1.sub hc2).continuousOn (fun t _ ↦ sub_nonneg.mpr (hexp.dexp_le_of_isAdInvariant hν _ _))
    (by rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), hshort, hlen, sub_self])
  intro t ht
  have := hz t ht
  linarith

include hexp in
/-- **[Lar19, Corollary 4.23]**: if `Γ` is short in `𝔤` with `Γ_a = 0`, `a < b`, and `φ` norms
`Γ_b`, then `φ(δ(e^Γ)_t) = |δ(e^Γ)_t| = |Γ̇_t| = φ(Γ̇_t)` on `[a, b]`: `Γ_b`, `Γ̇_t` and
`δ(e^Γ)_t` lie in a common face of the unit sphere of `ν`. -/
theorem apply_dexp_of_short (hν : IsAdInvariant G ν) (hΓ : ContDiffMBOn 1 Γ univ)
    {a b : ℝ} (hab : a < b) (ha : Γ a = 0)
    (hshort : ∫ t in a..b, ν (dMB Γ (t, 1)) = ν (Γ b)) {φ : E →L[ℝ] ℝ} (hφ : IsNorming ν φ (Γ b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    φ (dexp exp (Γ t) (dMB Γ (t, 1))) = ν (dexp exp (Γ t) (dMB Γ (t, 1))) ∧
      ν (dexp exp (Γ t) (dMB Γ (t, 1))) = ν (dMB Γ (t, 1)) ∧
      ν (dMB Γ (t, 1)) = φ (dMB Γ (t, 1)) := by
  have hφ' : IsNorming ν φ (Γ b - Γ a) := by rwa [ha, sub_zero]
  have h3 : ∫ u in a..b, ν (dMB Γ (u, 1)) = ν (Γ b - Γ a) := by rwa [ha, sub_zero]
  have h1 := apply_deriv_of_integral_eq hΓ hab hφ' h3
  have hn : IsNorming ν φ (Γ t) := by
    refine ⟨hφ.1, ?_⟩
    have := (apply_sub_of_apply_deriv hΓ hφ.1 h1 le_rfl ht.1 ht.2).1
    rwa [ha, sub_zero] at this
  have he := hexp.seminorm_dexp_eq_of_short hν hΓ hab ha hshort t ht
  rw [hexp.apply_dexp hν hn, he, h1 t ht]
  exact ⟨rfl, rfl, rfl⟩

end IsExp

namespace IsExpBall

variable {ν : FinslerSeminorm E} {exp : E → G} {log : G → E} {R : ℝ}
  (hB : IsExpBall E ν exp log R)

include hB in
/-- **[Lar19, Corollary 4.23]**: if `Γ` is short in `𝔤` with `Γ_a = 0` and `|Γ_b| ≤ R`, then
`e^Γ` is short in `G`: `d(1, e^{Γ_b}) = L(e^Γ) = |Γ_b|`. -/
theorem dist_exp_comp_of_short (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {Γ : ℝ → E}
    (hΓ : ContDiffMBOn 1 Γ univ) {a b : ℝ} (hab : a ≤ b) (ha : Γ a = 0)
    (hshort : ∫ t in a..b, ν (dMB Γ (t, 1)) = ν (Γ b)) (hR : ν (Γ b) ≤ R) :
    (leftFinsler ν).dist 1 (exp (Γ b)) =
      ENNReal.ofReal ((leftFinsler ν).length (fun t ↦ exp (Γ t)) a b) := by
  rw [hexp.length_exp_comp_eq_of_short hν hΓ hab ha hshort, hB.dist_exp_of_le hexp hν hR]

end IsExpBall

/-! ### Locally exponential groups -/

variable (E) in
/-- **`exp` is a chart on a set `U ∋ 0`** ([Lar19, Def. 4.29]): `exp` is injective on
`U` with inverse `log`, `V = exp(U)` is open, and `C¹` curves in `V` have `C¹` lifts `log ∘ γ`
(the form of Remark 4.9). In [Lar19] `U` is a balanced open neighborhood of `0`; this is not
assumed here, and the statements that need it say so. -/
structure IsExpChart (exp : E → G) (log : G → E) (U : Set E) : Prop where
  zero_mem : (0 : E) ∈ U
  isOpen : IsOpen (exp '' U)
  log_exp : ∀ v ∈ U, log (exp v) = v
  lift : ∀ γ : ℝ → G, IsCkCurve E 1 γ → ContDiffMBOn 1 (fun t ↦ log (γ t)) (γ ⁻¹' (exp '' U))

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [Group G] [MBLieGroup E G] in
/-- A chart on the ball `B_R` is a chart on a neighborhood of `0`. -/
theorem IsExpBall.isExpChart {ν : FinslerSeminorm E} {exp : E → G} {log : G → E} {R : ℝ}
    (hB : IsExpBall E ν exp log R) : IsExpChart E exp log {v | ν v < R} where
  zero_mem := by rw [mem_ofPred_eq, FinslerSeminorm.map_zero]; exact hB.pos
  isOpen := hB.isOpen
  log_exp v hv := hB.log_exp v hv
  lift := hB.lift

namespace IsExpChart

variable {exp : E → G} {log : G → E} {U : Set E} (hC : IsExpChart E exp log U)

include hC in
omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [Group G] [MBLieGroup E G] in
theorem exp_log {g : G} (hg : g ∈ exp '' U) : exp (log g) = g := by
  obtain ⟨v, hv, rfl⟩ := hg
  rw [hC.log_exp v hv]

include hC in
omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [MBLieGroup E G] in
theorem log_one (hexp : IsExp E exp) : log (1 : G) = 0 := by
  rw [← hexp.exp_zero, hC.log_exp 0 hC.zero_mem]

include hC in
/-- **[Lar19, Theorem 4.30]**: a `C¹` path from `1` that stays in `V = exp(U)` on `[a, b]` has
length at least `|log γ(b)|`. -/
theorem le_length (hexp : IsExp E exp) {ν : FinslerSeminorm E} (hν : IsAdInvariant G ν)
    {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b) (ha : γ a = 1)
    (hsub : ∀ t ∈ Icc a b, γ t ∈ exp '' U) : ν (log (γ b)) ≤ (leftFinsler ν).length γ a b := by
  have h := hexp.sub_le_length_of_lift hν hγ (hC.isOpen.preimage hγ.1) (hC.lift γ hγ)
    (fun t ht ↦ hC.exp_log ht) hab hsub
  rwa [ha, hC.log_one hexp, FinslerSeminorm.map_zero, sub_zero] at h

include hC in
/-- **[Lar19, Theorem 4.30]**: if `Γ` is short in `𝔤` from `0` to `z = Γ_b ∈ U`, then `e^Γ` is
shortest among the `C¹` paths from `1` to `e^z` that stay in `V = exp(U)`. -/
theorem length_exp_comp_le_of_short (hexp : IsExp E exp) {ν : FinslerSeminorm E}
    (hν : IsAdInvariant G ν) {Γ : ℝ → E} (hΓ : ContDiffMBOn 1 Γ univ) {a b : ℝ} (hab : a ≤ b)
    (ha : Γ a = 0) (hshort : ∫ t in a..b, ν (dMB Γ (t, 1)) = ν (Γ b)) (hU : Γ b ∈ U)
    {β : ℝ → G} (hβ : IsCkCurve E 1 β) {c d : ℝ} (hcd : c ≤ d) (hc : β c = 1)
    (hd : β d = exp (Γ b)) (hsub : ∀ t ∈ Icc c d, β t ∈ exp '' U) :
    (leftFinsler ν).length (fun t ↦ exp (Γ t)) a b ≤ (leftFinsler ν).length β c d := by
  rw [hexp.length_exp_comp_eq_of_short hν hΓ hab ha hshort]
  have := hC.le_length hexp hν hβ hcd hc hsub
  rwa [hd, hC.log_exp _ hU] at this

include hC in
/-- **[Lar19, Theorem 4.31]**: if `G` is locally exponential, `ν` is strictly convex and the `C¹`
path `γ` is short among all paths in `G`, then `γ(b) = γ(a) e^z` with `|z| = L(γ)`; the segment
`t ↦ γ(a) e^{t z}` is then also short. -/
theorem exists_exp_of_short (hexp : IsExp E exp) {ν : FinslerSeminorm E} (hν : IsAdInvariant G ν)
    (hsc : IsStrictlyConvex ν) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b)
    (hshort : (leftFinsler ν).dist (γ a) (γ b) = ENNReal.ofReal ((leftFinsler ν).length γ a b)) :
    ∃ z : E, γ b = γ a * exp z ∧ ν z = (leftFinsler ν).length γ a b := by
  have := isTopologicalGroup E G
  set μ := (leftFinsler (G := G) ν).toFinslerLengthStructure
  refine forall_mem_Icc_of_local (P := fun t ↦ ∃ z : E, γ t = γ a * exp z ∧
    ν z = (leftFinsler ν).length γ a t) ⟨0, by rw [hexp.exp_zero, mul_one],
      by rw [FinslerSeminorm.map_zero]; exact intervalIntegral.integral_same.symm⟩
    (fun t ht ↦ ?_) b (right_mem_Icc.mpr hab)
  -- a neighborhood of `t` on which `γ(s)⁻¹ γ(r) ∈ V`
  set f : ℝ × ℝ → G := fun p ↦ (γ p.1)⁻¹ * γ p.2
  have hf : Continuous f := (hγ.1.comp continuous_fst).inv.mul (hγ.1.comp continuous_snd)
  have hO : IsOpen (f ⁻¹' (exp '' U)) := hC.isOpen.preimage hf
  have htO : (t, t) ∈ f ⁻¹' (exp '' U) := by
    simp only [f, mem_preimage, inv_mul_cancel]
    exact ⟨0, hC.zero_mem, hexp.exp_zero⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (t, t) htO
  have hmem : ∀ s r, |s - t| < ε → |r - t| < ε → (γ s)⁻¹ * γ r ∈ exp '' U := by
    intro s r hs hr
    exact hball (show (s, r) ∈ Metric.ball (t, t) ε by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hs hr)
  refine ⟨ε, hε, fun s hs u hu hts hsu hut ⟨z, hz, hνz⟩ ↦ ?_⟩
  -- the piece `[s, u]`: `γ(u) = γ(s) e^x` with `|x| ≤ L(γ|[s, u])`
  set β : ℝ → G := fun r ↦ (γ s)⁻¹ * γ r
  have hβ : IsCkCurve E 1 β := hγ.comp (smoothMBM_mul_left (E := E) (γ s)⁻¹ 1)
  have hβsub : ∀ r ∈ Icc s u, β r ∈ exp '' U := fun r hr ↦
    hmem s r (by rw [abs_lt]; constructor <;> linarith [hs.2, ht.2, hr.1])
      (by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hsu' : |s - t| < ε := by rw [abs_lt]; constructor <;> linarith
  have hxle := hC.le_length hexp hν hβ hsu (inv_mul_cancel _) hβsub
  rw [length_mul_left ν _ hγ] at hxle
  set x := log (β u)
  have hxu : γ u = γ s * exp x := by
    rw [hC.exp_log (hβsub u ⟨hsu, le_rfl⟩), mul_inv_cancel_left]
  -- aligning `z` and `x`
  have hadd := μ.length_add hγ a s u
  simp only [FinslerMetric.length] at hadd hνz hxle
  have hshort_au : (leftFinsler ν).dist (γ a) (γ u) = ENNReal.ofReal (μ.length γ a u) :=
    dist_eq_of_short hγ le_rfl (hs.1.trans hsu) hu.2 hshort
  have hal := hexp.sameRay_of_dist_le hν hsc (γ a) (z := z) (x := x) (by
    rw [← hz, ← hxu, hshort_au]
    exact ENNReal.ofReal_le_ofReal (by linarith))
  refine ⟨z + x, by rw [hxu, hz, mul_assoc, hal.2.1], le_antisymm (by linarith [hal.2.2]) ?_⟩
  have hd := hexp.dist_exp_le_of_isAdInvariant hν 0 (z + x)
  rw [hexp.exp_zero, sub_zero, ← dist_mul_left ν (γ a), mul_one, ← hal.2.1, ← mul_assoc, ← hz,
    ← hxu, hshort_au] at hd
  exact (ENNReal.ofReal_le_ofReal_iff (ν.nonneg _)).mp hd

end IsExpChart

end LocallyConvex.LieGroups.MBLieGroup
