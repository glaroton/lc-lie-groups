/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.RelativeMinimality
public import LocallyConvexLieGroups.Metric.ShortPaths
public import LocallyConvexLieGroups.Regular.FundamentalGlobal

/-!
# Equality cases, null elements and small subgroups ([Lar19, §3, §4.1.1, §4.2])

Let `ν` be an `Ad`-invariant Finsler seminorm on `𝔤 = L(G)` and `exp` an exponential function.

* **[Lar19, Remark 3.13]** (`nullSubgroup`): for a reversible `ν`, the metrically null elements
  `K_μ = {u : d(1, u) = 0}` form a closed normal subgroup, and `d(g, h) = 0` iff `g⁻¹ h ∈ K_μ`.
  With `exp` a chart on `B_R`, `K_μ = exp(N)`, `N = {|z| = 0}` ([Lar19, Lemma 4.27(1)],
  `IsExpBall.coe_nullSubgroup`). For an asymmetric `ν` the set `K_μ` need not be a subgroup
  (`max(t, 0)` on `ℝ`: `d(0, -1) = 0` but `d(0, 1) = 1`).
* **[Lar19, Corollary 4.25]**, without the BCH series (`IsExpBall.dist_exp_exp_eq_iff`): for
  `|w - v| < R`, `d(e^v, e^w) = |w - v|` iff some norming functional `φ` of `w - v` has
  `φ(log(e^{-t v} e^{t w})) = t |w - v|` for `t ∈ [0, 1]`; then
  `d(e^{s v}, e^{s w}) = s |w - v|` (`IsExp.dist_exp_smul_exp_smul`). In a BCH group,
  `log(e^{-t v} e^{t w}) = t (w - v) + ∑_{n ≥ 2} t^n P_n(v, w)`, so the condition says that `φ`
  vanishes on every term `P_n` of the BCH expansion, as in the paper.
* **[Lar19, Corollary 4.26]** (`IsExpBall.eq_exp_of_short_of_exposed`): if the norming faces of `z`
  meet only in the ray of `z`, the only short `C¹` path from `1` to `e^z`, `0 < |z| < R`, is the
  segment `t ↦ e^{(L(γ|[a, t]) / |z|) z}`. The paper states this for `z / |z|` an extreme point of
  the unit sphere, arguing that extreme points are the intersections of the faces given by their
  norming functionals. That holds for exposed points, but not for every extreme point: in the
  plane with a "stadium" unit ball, an endpoint of a flat side is extreme, its only norming
  functional is that of the flat side, and the corresponding face is the whole side. We therefore
  state the hypothesis that the proof uses.
* **[Lar19, Remark 4.32]** (`IsExpChart.eq_bot_of_subset`, `IsExpChart.exists_noSmallSubgroups`):
  if `exp` is a chart on a neighborhood `U` of `0` and `ν` is non-degenerate, a subgroup contained
  in `exp(W)`, with `W ⊆ U`, `2W ⊆ U` and `W ⊆ B_R`, is trivial.

Lemma 4.27(2)–(5) (`K_μ` is a locally exponential Lie subgroup and `K/K_μ` a Lie group) need Lie
subgroups and quotients by non-discrete normal subgroups, which are not available here.

## References

* [G. Larotonda, *The metric geometry of infinite dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter Function MeasureTheory
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-! ### The metrically null elements -/

section Null

variable (ν : FinslerSeminorm E)

/-- **[Lar19, Remark 3.13]**: for an `Ad`-invariant reversible seminorm, the metrically null
elements `K_μ = {u : d(1, u) = 0}` form a subgroup. -/
def nullSubgroup (hrev : ν.IsReversible) : Subgroup G where
  carrier := {u | (leftFinsler ν).dist 1 u = 0}
  one_mem' := (leftFinsler (G := G) ν).toFinslerLengthStructure.dist_self 1
  mul_mem' {u v} hu hv := by
    change (leftFinsler ν).dist 1 (u * v) = 0
    have e : (leftFinsler ν).dist u (u * v) = (leftFinsler ν).dist 1 v := by
      rw [← dist_mul_left ν u 1 v, mul_one]
    have h := (leftFinsler ν).toFinslerLengthStructure.dist_triangle 1 u (u * v)
    change (leftFinsler ν).dist 1 (u * v) ≤ (leftFinsler ν).dist 1 u +
      (leftFinsler ν).dist u (u * v) at h
    rw [e] at h
    change (leftFinsler ν).dist 1 u = 0 at hu
    change (leftFinsler ν).dist 1 v = 0 at hv
    rw [hu, hv, add_zero] at h
    exact le_antisymm h bot_le
  inv_mem' {u} hu := by
    change (leftFinsler ν).dist 1 u⁻¹ = 0
    change (leftFinsler ν).dist 1 u = 0 at hu
    have hrev' : (leftFinsler (G := G) ν).IsReversible :=
      (leftFinsler_isReversible_iff (G := G) (ν := ν)).mpr hrev
    have e : (leftFinsler ν).dist 1 u⁻¹ = (leftFinsler ν).dist u 1 := by
      rw [← dist_mul_left ν u⁻¹ u 1, inv_mul_cancel, mul_one]
    rw [e]
    exact ((leftFinsler ν).toFinslerLengthStructure.dist_comm hrev' u 1).trans hu

variable {ν}

theorem mem_nullSubgroup {hrev : ν.IsReversible} {u : G} :
    u ∈ nullSubgroup (G := G) ν hrev ↔ (leftFinsler ν).dist 1 u = 0 := Iff.rfl

/-- **[Lar19, Remark 3.13]**: `K_μ` is closed. -/
theorem isClosed_nullSubgroup (hrev : ν.IsReversible) :
    IsClosed (nullSubgroup (G := G) ν hrev : Set G) :=
  show IsClosed {u : G | (leftFinsler ν).dist 1 u = 0} from
    isClosed_eq ((leftFinsler ν).continuous_dist.comp (continuous_const.prodMk continuous_id))
      continuous_const

/-- **[Lar19, Remark 3.13]**: for an `Ad`-invariant seminorm, `K_μ` is normal. -/
theorem nullSubgroup_normal (hν : IsAdInvariant G ν) (hrev : ν.IsReversible) :
    (nullSubgroup (G := G) ν hrev).Normal where
  conj_mem u hu g := by
    rw [mem_nullSubgroup] at hu ⊢
    calc (leftFinsler ν).dist 1 (g * u * g⁻¹)
        = (leftFinsler ν).dist (g * g⁻¹) (g * u * g⁻¹) := by rw [mul_inv_cancel]
      _ = (leftFinsler ν).dist g (g * u) := dist_mul_right hν g⁻¹ g (g * u)
      _ = (leftFinsler ν).dist 1 u := by rw [← dist_mul_left ν g 1 u, mul_one]
      _ = 0 := hu

/-- **[Lar19, Remark 3.13(3)]**: `d(g, h) = 0` iff `g⁻¹ h ∈ K_μ`. -/
theorem dist_eq_zero_iff_inv_mul_mem (hrev : ν.IsReversible) (g h : G) :
    (leftFinsler ν).dist g h = 0 ↔ g⁻¹ * h ∈ nullSubgroup (G := G) ν hrev := by
  rw [mem_nullSubgroup, ← dist_mul_left ν g⁻¹ g h, inv_mul_cancel]

end Null

/-! ### Exponentials along directions -/

namespace IsExp

variable {exp : E → G} (hexp : IsExp E exp)

include hexp in
/-- `e^{-x} exp_{*x}` fixes `x`: `δ(exp)_{s z}(z) = z`. -/
theorem dexp_smul_self (s : ℝ) (z : E) : dexp exp (s • z) z = z := by
  refine (hexp.hasWeakIntegral_dexp (s • z) z).unique fun φ ↦ ?_
  simp only [smul_smul, ← neg_smul, hexp.AdAction_exp_self, intervalIntegral.integral_const,
    sub_zero, one_smul]

omit [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- A real `C¹` function times a fixed vector. -/
theorem _root_.LocallyConvex.LieGroups.MBLieGroup.hasDirDerivAt_smul_const {f : ℝ → ℝ}
    {f' t : ℝ} (hf : HasDerivAt f f' t) (z : E) :
    HasDirDerivAt (fun s ↦ f s • z) t 1 (f' • z) := by
  unfold HasDirDerivAt
  refine (hf.tendsto_slope_zero.smul_const z).congr fun s ↦ ?_
  simp only [smul_eq_mul, mul_one, smul_smul, sub_smul, smul_sub, mul_sub]

include hexp in
/-- **Reparametrized one-parameter groups**: `t ↦ exp(f(t) z)` has logarithmic derivative
`f'(t) z`. -/
theorem hasLogDerivAt_exp_smul {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (z : E) :
    HasLogDerivAt E (fun s ↦ exp (f s • z)) (f' • z) t := by
  have h := hexp.hasLogDerivAt_comp (c := fun s ↦ f s • z)
    (hf.continuousAt.smul continuousAt_const) (hasDirDerivAt_smul_const hf z)
  rwa [hexp.dexp_smul, hexp.dexp_smul_self] at h

end IsExp

namespace IsExpBall

variable {ν : FinslerSeminorm E} {exp : E → G} {log : G → E} {R : ℝ}
  (hB : IsExpBall E ν exp log R)

include hB in
/-- **[Lar19, Lemma 4.27(1)]**: `K_μ = exp(N)`. -/
theorem coe_nullSubgroup (hexp : IsExp E exp) (hν : IsAdInvariant G ν) (hrev : ν.IsReversible) :
    (nullSubgroup (G := G) ν hrev : Set G) = exp '' {z | ν z = 0} := by
  ext u
  rw [SetLike.mem_coe, mem_nullSubgroup]
  exact hB.dist_eq_zero_iff hexp hν

/-! ### Equality in the EMD inequality -/

include hB in
/-- **[Lar19, Corollary 4.25]**, without the BCH series: for `|w - v| < R`,
`d(e^v, e^w) = |w - v|` iff some norming functional `φ` of `w - v` satisfies
`φ(log(e^{-t v} e^{t w})) = t |w - v|` for all `t ∈ [0, 1]`. -/
theorem dist_exp_exp_eq_iff (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {v w : E}
    (hR : ν (w - v) < R) :
    (leftFinsler ν).dist (exp v) (exp w) = ENNReal.ofReal (ν (w - v)) ↔
      ∃ φ : E →L[ℝ] ℝ, IsNorming ν φ (w - v) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, φ (log (exp (t • -v) * exp (t • w))) = t * ν (w - v) := by
  have hdist : ∀ g : G, (leftFinsler ν).dist (exp v) (exp v * g) = (leftFinsler ν).dist 1 g :=
    fun g ↦ by rw [← dist_mul_left ν (exp v) 1 g, mul_one]
  have hg1 : exp ((1 : ℝ) • -v) * exp ((1 : ℝ) • w) = (exp v)⁻¹ * exp w := by
    rw [one_smul, one_smul, hexp.exp_neg]
  have := isTopologicalGroup E G
  constructor
  · intro heq
    set β : ℝ → G := fun t ↦ (exp v)⁻¹ * (exp v * (exp (t • -v) * exp (t • w)))
    have hβt : ∀ t, β t = exp (t • -v) * exp (t • w) := fun t ↦ inv_mul_cancel_left _ _
    have hβ : IsCkCurve E 1 β :=
      (hexp.isCkCurve_expPath v w).comp (smoothMBM_mul_left (E := E) (exp v)⁻¹ 1)
    have hβd : ∀ t, HasLogDerivAt E β (AdAction ((exp (t • w))⁻¹, w - v)) t := fun t ↦
      (hexp.hasLogDerivAt_expPath v w t).mul_left _
    have hlen : ∀ t, (leftFinsler ν).length β 0 t = t * ν (w - v) := by
      intro t
      rw [length_eq_integral ν hβ hβd 0 t]
      simp only [show ∀ s : ℝ, ν (AdAction ((exp (s • w))⁻¹, w - v)) = ν (w - v) from
        fun s ↦ hν _ _, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hβ0 : β 0 = 1 := by rw [hβt]; simp [hexp.exp_zero]
    have hβ1 : β 1 = (exp v)⁻¹ * exp w := by rw [hβt, hg1]
    have hd1 : (leftFinsler ν).dist 1 (β 1) = ENNReal.ofReal (ν (w - v)) := by
      rw [← heq, hβ1, ← hdist, mul_inv_cancel_left]
    have hmem : β 1 ∈ exp '' {u | ν u < R} := hB.mem_of_dist_lt hexp hν (by
      rw [hd1]; exact (ENNReal.ofReal_lt_ofReal_iff (hB.pos)).mpr hR)
    set z := log (β 1)
    have hz : ν z < R := hB.log_lt hmem
    have hb : β 1 = exp z := (hB.exp_log hmem).symm
    have hνz : ν z = ν (w - v) := by
      have := hB.dist_exp hexp hν hz
      rw [← hb, hd1] at this
      exact (ENNReal.ofReal_eq_ofReal_iff (ν.nonneg _) (ν.nonneg _)).mp this.symm
    have hshort : (leftFinsler ν).length β 0 1 = ν z := by rw [hlen, one_mul, hνz]
    obtain ⟨φ, hφ⟩ := exists_isNorming ν z
    refine ⟨φ, ⟨hφ.1, ?_⟩, fun t ht ↦ ?_⟩
    · have h0 := (hB.apply_logDeriv_of_short hexp hν hβ zero_lt_one hβ0 hz hb hshort hφ
        (left_mem_Icc.mpr zero_le_one) (hβd 0)).2
      simpa [hexp.exp_zero, AdAction_one] using h0
    · have hn := hB.isNorming_log_of_short hexp hν hβ hβ0 hz hb hshort hφ ht
      have hl := (hB.log_eq_length_of_short hexp hν hβ hβ0 hz hb hshort ht).2.1
      rw [← hβt, hn.2, hl, hlen]
  · rintro ⟨φ, hφ, hlog⟩
    refine le_antisymm (hexp.dist_exp_le_of_isAdInvariant hν v w) ?_
    set g := (exp v)⁻¹ * exp w
    have hdg : (leftFinsler ν).dist (exp v) (exp w) = (leftFinsler ν).dist 1 g := by
      rw [← hdist, mul_inv_cancel_left]
    have hmem : g ∈ exp '' {u | ν u < R} := hB.mem_of_dist_lt hexp hν (by
      rw [← hdg]
      exact (hexp.dist_exp_le_of_isAdInvariant hν v w).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hB.pos).mpr hR))
    have h1 := hlog 1 (right_mem_Icc.mpr zero_le_one)
    rw [hg1, one_mul] at h1
    rw [hdg, ← hB.exp_log hmem, hB.dist_exp hexp hν (hB.log_lt hmem)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← h1]
    exact hφ.1 _

/-- **[Lar19, Corollary 4.25]**: if `d(e^v, e^w) = |w - v|`, then
`d(e^{s v}, e^{s w}) = s |w - v|` for `s ∈ [0, 1]`. -/
theorem _root_.LocallyConvex.LieGroups.MBLieGroup.IsExp.dist_exp_smul_exp_smul
    (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {v w : E}
    (heq : (leftFinsler ν).dist (exp v) (exp w) = ENNReal.ofReal (ν (w - v))) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (leftFinsler ν).dist (exp (s • v)) (exp (s • w)) = ENNReal.ofReal (s * ν (w - v)) := by
  have := isTopologicalGroup E G
  set β : ℝ → G := fun t ↦ (exp v)⁻¹ * (exp v * (exp (t • -v) * exp (t • w)))
  have hβt : ∀ t, β t = exp (t • -v) * exp (t • w) := fun t ↦ inv_mul_cancel_left _ _
  have hβ : IsCkCurve E 1 β :=
    (hexp.isCkCurve_expPath v w).comp (smoothMBM_mul_left (E := E) (exp v)⁻¹ 1)
  have hβd : ∀ t, HasLogDerivAt E β (AdAction ((exp (t • w))⁻¹, w - v)) t := fun t ↦
    (hexp.hasLogDerivAt_expPath v w t).mul_left _
  have hlen : ∀ t, (leftFinsler ν).length β 0 t = t * ν (w - v) := by
    intro t
    rw [length_eq_integral ν hβ hβd 0 t]
    simp only [show ∀ s : ℝ, ν (AdAction ((exp (s • w))⁻¹, w - v)) = ν (w - v) from
      fun s ↦ hν _ _, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hdist : ∀ (x : E) (g : G),
      (leftFinsler ν).dist (exp x) (exp x * g) = (leftFinsler ν).dist 1 g :=
    fun x g ↦ by rw [← dist_mul_left ν (exp x) 1 g, mul_one]
  have hβ0 : β 0 = 1 := by rw [hβt]; simp [hexp.exp_zero]
  have hshort : (leftFinsler ν).dist (β 0) (β 1) =
      ENNReal.ofReal ((leftFinsler ν).length β 0 1) := by
    rw [hlen, one_mul, ← heq, hβ0, hβt, one_smul, one_smul, hexp.exp_neg, ← hdist v,
      mul_inv_cancel_left]
  have h := dist_eq_of_short hβ le_rfl hs.1 hs.2 hshort
  rw [hβ0, hlen, hβt, smul_neg, hexp.exp_neg, ← hdist (s • v), mul_inv_cancel_left] at h
  exact h

/-! ### Extreme directions -/

include hB in
/-- **[Lar19, Corollary 4.26]**, for directions where the norming faces meet in a ray: if every
`v` normed by all norming functionals of `z` is a nonnegative multiple of `z`, and
`0 < |z| < R`, then a short `C¹` path `γ` from `1` to `e^z` is the segment
`γ(t) = exp((L(γ|[a, t]) / |z|) z)`. -/
theorem eq_exp_of_short_of_exposed (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a < b) (h1 : γ a = 1) {z : E} (hz : ν z < R)
    (hzpos : 0 < ν z) (hb : γ b = exp z) (hshort : (leftFinsler ν).length γ a b = ν z)
    (hexposed : ∀ v, (∀ φ, IsNorming ν φ z → φ v = ν v) → ∃ c : ℝ, 0 ≤ c ∧ v = c • z) :
    ∀ t ∈ Icc a b, γ t = exp (((leftFinsler ν).length γ a t / ν z) • z) := by
  have := ChartedSpace.t1Space E G
  have := isTopologicalGroup E G
  set U := γ ⁻¹' (exp '' {v | ν v < R})
  have hU : IsOpen U := hB.isOpen.preimage hγ.1
  set c : ℝ → E := fun s ↦ log (γ s)
  have hc : ContDiffMBOn 1 c U := hB.lift γ hγ
  have hcγ : ∀ s ∈ U, exp (c s) = γ s := fun s hs ↦ hB.exp_log hs
  have hsub : Icc a b ⊆ U := fun s hs ↦
    (hB.log_eq_length_of_short hexp hν hγ h1 hz hb hshort hs).1
  set x : ℝ → E := fun s ↦ IsExp.dexp exp (c s) (dMB c (s, 1))
  have hx : ∀ s ∈ U, HasLogDerivAt E γ (x s) s := fun s hs ↦
    hexp.hasLogDerivAt_of_lift hU hc hcγ hs
  -- the velocities lie on the ray of `z`
  have hray : ∀ s ∈ Icc a b, x s = (ν (x s) / ν z) • z := by
    intro s hs
    obtain ⟨k, hk, hks⟩ := hexposed (x s) fun φ hφ ↦
      (hB.apply_logDeriv_of_short hexp hν hγ hab h1 hz hb hshort hφ hs (hx s (hsub hs))).2
    have : ν (x s) = k * ν z := by rw [hks, ν.smul_eq hk]
    rw [this, mul_div_cancel_right₀ _ hzpos.ne', ← hks]
  -- the length has derivative `|δ(γ)|`
  set F : ℝ → ℝ := fun t ↦ (leftFinsler ν).length γ a t
  have hvel := (leftFinsler ν).toFinslerLengthStructure.continuous_velocity hγ
  have hF : ∀ s ∈ U, HasDerivAt F (ν (x s)) s := by
    intro s hs
    have h := intervalIntegral.integral_hasDerivAt_right (hvel.intervalIntegrable a s)
      (hvel.stronglyMeasurableAtFilter _ _) hvel.continuousAt
    change HasDerivAt F ((leftFinsler ν).toFinslerLengthStructure.toFun (velocity E γ s)) s at h
    change HasDerivAt F (ν (leftTriv E (velocity E γ s))) s at h
    rwa [leftTriv_velocity hγ (hx s hs)] at h
  -- comparison with the segment on `(a, b)`
  set β : ℝ → G := fun t ↦ exp ((F t / ν z) • z)
  have hβd : ∀ s ∈ Ioo a b, HasLogDerivAt E β (x s) s := by
    intro s hs
    have h := hexp.hasLogDerivAt_exp_smul ((hF s (hsub (Ioo_subset_Icc_self hs))).div_const (ν z)) z
    rwa [← hray s (Ioo_subset_Icc_self hs)] at h
  set P : ℝ → G := fun t ↦ β t * (γ t)⁻¹
  have hP0 : ∀ s ∈ Ioo a b, HasLogDerivAt E P 0 s := by
    intro s hs
    exact (hx s (hsub (Ioo_subset_Icc_self hs))).mul_inv (hβd s hs)
  have hFc : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hvel.intervalIntegrable _ _) a
  have hβc : Continuous β := hexp.continuous.comp ((hFc.div_const _).smul continuous_const)
  have hPc : Continuous P := hβc.mul hγ.1.inv
  have hPa : P a = 1 := by
    simp only [P, β, F, h1, intervalIntegral.integral_same, FinslerMetric.length,
      FinslerLengthStructure.length, zero_div, zero_smul, hexp.exp_zero, inv_one, mul_one]
  have hPconst : ∀ s ∈ Ioo a b, P s = 1 := by
    intro s hs
    have hlim1 : Tendsto P (𝓝[>] a) (𝓝 (P a)) := hPc.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
    have hlim2 : Tendsto P (𝓝[>] a) (𝓝 (P s)) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hab] with r hr
      exact eqOn_of_hasLogDerivAt_zero isOpen_Ioo isPreconnected_Ioo hP0 hs hr)
    rw [← hPa]
    exact tendsto_nhds_unique hlim2 hlim1
  have hEq : EqOn P (fun _ ↦ 1) (Icc a b) :=
    Set.EqOn.of_subset_closure hPconst hPc.continuousOn continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
  intro t ht
  have := hEq ht
  simp only [P, mul_inv_eq_one] at this
  exact this.symm

end IsExpBall

/-! ### No small subgroups -/

namespace IsExpChart

variable {exp : E → G} {log : G → E} {U : Set E} (hC : IsExpChart E exp log U)

include hC in
omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [MBLieGroup E G] in
/-- **[Lar19, Remark 4.32]**: if `ν` is non-degenerate, `W ⊆ U`, `2 W ⊆ U` and `W ⊆ B_R`, then
`exp(W)` contains no non-trivial subgroup. -/
theorem eq_bot_of_subset (hexp : IsExp E exp) {ν : FinslerSeminorm E}
    (hnd : ∀ v, ν v = 0 → v = 0) {R : ℝ} {W : Set E} (hWU : W ⊆ U)
    (h2W : ∀ w ∈ W, (2 : ℝ) • w ∈ U) (hWR : ∀ w ∈ W, ν w < R) {H : Subgroup G}
    (hH : (H : Set G) ⊆ exp '' W) : H = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro k hk
  obtain ⟨w, hw, rfl⟩ := hH hk
  -- `2^n w ∈ W` and `exp(2^n w) ∈ H` for all `n`
  have key : ∀ n : ℕ, ((2 : ℝ) ^ n) • w ∈ W ∧ exp (((2 : ℝ) ^ n) • w) ∈ H := by
    intro n
    induction n with
    | zero => simpa using ⟨hw, hk⟩
    | succ n ih =>
      set u := ((2 : ℝ) ^ n) • w
      have h2u : ((2 : ℝ) ^ (n + 1)) • w = (2 : ℝ) • u := by
        simp only [u, smul_smul, pow_succ, mul_comm]
      have hsq : exp ((2 : ℝ) • u) = exp u * exp u := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, hexp.map_add_smul, one_smul]
      have hmemH : exp ((2 : ℝ) • u) ∈ H := by rw [hsq]; exact H.mul_mem ih.2 ih.2
      obtain ⟨w', hw', hw'e⟩ := hH hmemH
      have : w' = (2 : ℝ) • u := by
        rw [← hC.log_exp w' (hWU hw'), hw'e, hC.log_exp _ (h2W u ih.1)]
      rw [h2u]
      exact ⟨this ▸ hw', hmemH⟩
  -- so `2^n |w| < R` for all `n`, and `w = 0`
  have hν0 : ν w = 0 := by
    by_contra hne
    have hpos : 0 < ν w := lt_of_le_of_ne (ν.nonneg w) (Ne.symm hne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / ν w) (by norm_num : (1 : ℝ) < 2)
    have h := hWR _ (key n).1
    rw [ν.smul_eq (by positivity)] at h
    rw [div_lt_iff₀ hpos] at hn
    linarith
  rw [hnd w hν0, hexp.exp_zero]

include hC in
omit [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E] [T2Space E] [MBLieGroup E G] in
/-- **[Lar19, Remark 4.32]**: if `U` is open and `½ U ⊆ U`, and `ν` is non-degenerate, there is
an open neighborhood `W` of `0` such that `exp(W)` contains no non-trivial subgroup. -/
theorem exists_noSmallSubgroups (hexp : IsExp E exp) {ν : FinslerSeminorm E}
    (hnd : ∀ v, ν v = 0 → v = 0) (hU : IsOpen U) (hhalf : ∀ u ∈ U, (1 / 2 : ℝ) • u ∈ U) :
    ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧
      ∀ H : Subgroup G, (H : Set G) ⊆ exp '' W → H = ⊥ := by
  refine ⟨{w | (2 : ℝ) • w ∈ U} ∩ {w | ν w < 1}, ?_, ?_, fun H hH ↦ ?_⟩
  · exact (hU.preimage (continuous_const_smul _)).inter
      (isOpen_lt ν.continuous continuous_const)
  · refine ⟨?_, ?_⟩
    · simpa using hC.zero_mem
    · simp
  · refine hC.eq_bot_of_subset hexp hnd (R := 1)
      (W := {w | (2 : ℝ) • w ∈ U} ∩ {w | ν w < 1}) (fun w hw ↦ ?_) (fun w hw ↦ hw.1)
      (fun w hw ↦ hw.2) hH
    have := hhalf _ hw.1
    rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this

end IsExpChart

end LocallyConvex.LieGroups.MBLieGroup
