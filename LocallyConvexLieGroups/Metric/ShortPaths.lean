/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.Uniqueness

/-!
# Short paths for non-strictly convex seminorms ([Lar19, Theorem 4.22])

Let `ν` be an `Ad`-invariant Finsler seminorm on `𝔤 = L(G)`, `exp` an exponential function and
`exp` a chart on `B_R = {ν < R}` (`MBLieGroup.IsExpBall`). Let `γ : [a, b] → G` be a `C¹` path
from `1` to `e^z` with `|z| < R`. By [Lar19, Theorem 4.11], `d(1, e^z) = |z|`, so `γ` is **short**
when its length is `|z|`. Write `Γ = log ∘ γ` and `δ(γ) = γ⁻¹ γ̇ = e^{-Γ} exp_{*Γ} Γ̇`.

[Lar19, Theorem 4.22] characterizes short paths through norming functionals (`φ ≤ ν`,
`φ(z) = ν(z)`):

* (1 ⇒ 2, 3) if `γ` is short, `γ` stays in `V_R`, every norming functional `φ` of `z` norms every
  `Γ_t` (`IsExpBall.isNorming_log_of_short`), and `φ(Γ̇_t) = φ(δ(γ)_t) = |δ(γ)_t|` for all `t`
  (`IsExpBall.apply_deriv_log_of_short`, `IsExpBall.apply_logDeriv_of_short`): `z` and the
  velocities `δ(γ)_t` lie in a common face of the unit sphere of `ν`.
* (2 ⇒ 1, 3 ⇒ 1) if `γ` stays in `V_R` and some `φ ≤ ν` has `φ(Γ̇_t) = |δ(γ)_t|` for all `t`, then
  `γ` is short (`IsExpBall.length_eq_of_apply_deriv_log`); by the Gauss lemma this holds if `φ`
  norms every `Γ_t` and `φ(δ(γ)_t) = |δ(γ)_t|` (`IsExpBall.length_eq_of_apply_logDeriv`).

The first step of the proof ([Lar19], the claim in the proof of Theorem 4.22) is
`IsExpBall.apply_logDeriv_start_of_short`: a norming functional of `z` norms the initial velocity
`δ(γ)_a`. It compares `Γ` with `y_t = log(γ_t⁻¹ e^z)`, whose seminorm is the distance to the
endpoint, and differentiates `γ_t e^{y_t} = e^z` at `t = a` with the product rule.

Lemma 4.21 (the same characterization in a semi-normed space) and Corollary 4.23 are in
`LocallyConvexLieGroups.Metric.RelativeMinimality`.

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

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [MBLieGroup E G] in
/-- A constant curve has logarithmic derivative `0`. -/
theorem hasLogDerivAt_const (g : G) (t : ℝ) : HasLogDerivAt E (fun _ : ℝ ↦ g) 0 t :=
  ⟨continuousAt_const, by simpa using hasDirDerivAt_const_curve (chartAt E (1 : G) 1) t⟩

namespace IsExpBall

variable {ν : FinslerSeminorm E} {exp : E → G} {log : G → E} {R : ℝ}
  (hB : IsExpBall E ν exp log R)

include hB in
/-- Along a short path `γ` from `1` to `e^z`, `|z| < R`, each `γ(t)` lies in `V_R` and
`|log γ(t)| = L(γ|[a, t])`, `d(γ(t), e^z) = L(γ|[t, b])`. -/
theorem log_eq_length_of_short (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {a b : ℝ} (h1 : γ a = 1) {z : E} (hz : ν z < R) (hb : γ b = exp z)
    (hshort : (leftFinsler ν).length γ a b = ν z) {t : ℝ} (ht : t ∈ Icc a b) :
    γ t ∈ exp '' {v | ν v < R} ∧ ν (log (γ t)) = (leftFinsler ν).length γ a t ∧
      (leftFinsler ν).dist (γ t) (exp z) = ENNReal.ofReal ((leftFinsler ν).length γ t b) := by
  set Lat := (leftFinsler ν).length γ a t
  set Ltb := (leftFinsler ν).length γ t b
  have hadd : ν z = Lat + Ltb := by
    have := (leftFinsler ν).toFinslerLengthStructure.length_add hγ a t b
    simp only [Lat, Ltb, FinslerMetric.length] at this ⊢
    rw [← hshort]
    simp only [FinslerMetric.length]
    linarith
  have hLat0 : 0 ≤ Lat := (leftFinsler ν).toFinslerLengthStructure.length_nonneg γ ht.1
  have hLtb0 : 0 ≤ Ltb := (leftFinsler ν).toFinslerLengthStructure.length_nonneg γ ht.2
  obtain ⟨hγt, hx⟩ := hB.arc_mem hexp hν hγ ht.1 (by rw [h1]; exact hB.one_mem hexp) (by
    rw [h1, hB.log_one hexp, FinslerSeminorm.map_zero, zero_add]; linarith)
  rw [h1, hB.log_one hexp, FinslerSeminorm.map_zero, zero_add] at hx
  have hdx : (leftFinsler ν).dist 1 (γ t) = ENNReal.ofReal (ν (log (γ t))) := by
    rw [← hB.dist_exp hexp hν (hB.log_lt hγt), hB.exp_log hγt]
  have hdtb : (leftFinsler ν).dist (γ t) (exp z) ≤ ENNReal.ofReal Ltb := by
    rw [← hb]; exact (leftFinsler ν).toFinslerLengthStructure.dist_le hγ ht.2
  have htri := (leftFinsler ν).toFinslerLengthStructure.dist_triangle 1 (γ t) (exp z)
  change (leftFinsler ν).dist 1 (exp z) ≤ (leftFinsler ν).dist 1 (γ t) +
    (leftFinsler ν).dist (γ t) (exp z) at htri
  rw [hB.dist_exp hexp hν hz, hdx] at htri
  -- `d(γ(t), e^z)` is finite, and the triangle inequality forces equalities
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ (leftFinsler ν).dist (γ t) (exp z) = ENNReal.ofReal D :=
    ⟨((leftFinsler ν).dist (γ t) (exp z)).toReal, ENNReal.toReal_nonneg,
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdtb)).symm⟩
  rw [hD] at htri hdtb
  rw [← ENNReal.ofReal_add (ν.nonneg _) hD0,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (ν.nonneg _) hD0)] at htri
  rw [ENNReal.ofReal_le_ofReal_iff hLtb0] at hdtb
  refine ⟨hγt, by linarith, ?_⟩
  rw [hD]
  congr 1
  linarith

include hB in
/-- **The claim in the proof of [Lar19, Theorem 4.22]**: if `γ` is a short `C¹` path from `1` to
`e^z`, `|z| < R`, and `φ` is a norming functional of `z`, then `φ` norms the initial velocity
`δ(γ)_a`. -/
theorem apply_logDeriv_start_of_short (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a < b) (h1 : γ a = 1) {z : E}
    (hz : ν z < R) (hb : γ b = exp z) (hshort : (leftFinsler ν).length γ a b = ν z)
    {φ : E →L[ℝ] ℝ} (hφ : IsNorming ν φ z) {xa : E} (hxa : HasLogDerivAt E γ xa a) :
    φ xa = ν xa := by
  have := isTopologicalGroup E G
  set V := exp '' {v | ν v < R}
  -- `p(t) = γ(t)⁻¹ e^z` and its lift `y = log ∘ p`
  set p : ℝ → G := fun t ↦ (γ t)⁻¹ * exp z
  have hp : IsCkCurve E 1 p :=
    (hγ.comp ((MBLieGroup.smoothMBM_inv (E := E) (G := G)) 1)).comp
      (smoothMBM_mul_right (E := E) (exp z) 1)
  set U := p ⁻¹' V
  have hU : IsOpen U := hB.isOpen.preimage hp.1
  have hzV : exp z ∈ V := ⟨z, hz, rfl⟩
  have hpa : p a = exp z := by simp [p, h1]
  have haU : a ∈ U := by change p a ∈ V; rw [hpa]; exact hzV
  set y : ℝ → E := fun t ↦ log (p t)
  have hy : ContDiffMBOn 1 y U := hB.lift p hp
  have hya : y a = z := by simp only [y, hpa, hB.log_exp z hz]
  set y' := dMB y (a, 1)
  have hyd : HasDirDerivAt y a 1 y' := hy.2.1 a haU 1
  -- `|y(t)| = d(γ(t), e^z) = |z| - L(γ|[a, t])`
  have hbound : ∀ t ∈ Icc a b ∩ U, φ (y t) - φ z + (leftFinsler ν).length γ a t ≤ 0 := by
    rintro t ⟨ht, htU⟩
    obtain ⟨-, hlog, hd⟩ := hB.log_eq_length_of_short hexp hν hγ h1 hz hb hshort ht
    have hpt : (leftFinsler ν).dist 1 (p t) = ENNReal.ofReal (ν (y t)) := by
      rw [← hB.dist_exp hexp hν (hB.log_lt htU), hB.exp_log htU]
    have hpt' : (leftFinsler ν).dist 1 (p t) = (leftFinsler ν).dist (γ t) (exp z) := by
      rw [← dist_mul_left ν (γ t) 1 (p t), mul_one, mul_inv_cancel_left]
    rw [hpt', hd] at hpt
    have hLtb0 := (leftFinsler ν).toFinslerLengthStructure.length_nonneg γ ht.2
    have hyt : ν (y t) = (leftFinsler ν).length γ t b :=
      ((ENNReal.ofReal_eq_ofReal_iff (ν.nonneg _) hLtb0).mp hpt.symm)
    have hadd := (leftFinsler ν).toFinslerLengthStructure.length_add hγ a t b
    simp only [FinslerMetric.length] at hshort hyt hadd ⊢
    linarith [hφ.1 (y t), hφ.2]
  -- the derivative of `t ↦ φ(y(t)) - φ(z) + L(γ|[a, t])` at `a` is `φ(ẏ_a) + |δ(γ)_a|`
  have hspeed := (leftFinsler ν).toFinslerLengthStructure.continuous_velocity hγ
  have hLd : HasDerivAt (fun t ↦ (leftFinsler ν).length γ a t) (ν xa) a := by
    have := (hspeed.integral_hasStrictDerivAt a a).hasDerivAt
    simp only [FinslerMetric.length, FinslerLengthStructure.length]
    convert this using 1
    change ν xa = ν (leftTriv E (velocity E γ a))
    rw [leftTriv_velocity hγ hxa]
  have hφy : HasDerivAt (fun t ↦ φ (y t)) (φ y') a := by
    have hd' : HasDirDerivAt y (0 + a • (1 : ℝ)) 1 y' := by simpa using hyd
    simpa using hd'.hasDerivAt_clm φ
  have hg := (hφy.sub_const (φ z)).add hLd
  have hle : φ y' + ν xa ≤ 0 := by
    have hlim := hg.tendsto_slope_zero_right
    refine le_of_tendsto hlim ?_
    have hU' : ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t ∈ U :=
      nhdsWithin_le_nhds (((continuous_const.add continuous_id).tendsto' 0 a (by simp)).eventually
        (hU.mem_nhds haU))
    filter_upwards [hU', Ioo_mem_nhdsGT (sub_pos.mpr hab)] with t htU ht
    have h0 : φ (y a) - φ z + (leftFinsler ν).length γ a a = 0 := by
      simp [hya, FinslerMetric.length, FinslerLengthStructure.length]
    have hb' := hbound (a + t) ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, htU⟩
    simp only [Pi.add_apply]
    rw [h0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) hb'
  -- differentiating `γ(t) e^{y(t)} = e^z` at `a`
  have hprod := hxa.mul (hexp.hasLogDerivAt_comp (hy.continuousOn.continuousAt (hU.mem_nhds haU))
    hyd)
  have hconst : (fun t ↦ γ t * exp (y t)) =ᶠ[𝓝 a] fun _ ↦ exp z := by
    filter_upwards [hU.mem_nhds haU] with t ht
    change γ t * exp (log (p t)) = exp z
    rw [hB.exp_log ht, mul_inv_cancel_left]
  have h0 := hprod.unique ((hasLogDerivAt_const (E := E) (exp z) a).congr_of_eventuallyEq hconst)
  rw [hya, ← hexp.exp_neg, ← neg_one_smul ℝ z] at h0
  have h2 := congrArg φ h0
  rw [map_add, hexp.apply_AdAction_exp hν hφ, hexp.apply_dexp hν hφ, map_zero] at h2
  -- `φ(δ(γ)_a) = -φ(ẏ_a) ≥ |δ(γ)_a|`
  linarith [hφ.1 xa]

include hB in
/-- **[Lar19, Theorem 4.22], (1 ⇒ 3), first part**: if `γ` is a short `C¹` path from `1` to
`e^z`, `|z| < R`, every norming functional of `z` norms every `log γ(t)`. The path
`s ↦ e^{s x} e^{s y}`, with `γ(t) = e^x` and `γ(t)⁻¹ γ(b) = e^y`, is short with initial velocity
`x + y`. -/
theorem isNorming_log_of_short (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {a b : ℝ} (h1 : γ a = 1) {z : E} (hz : ν z < R) (hb : γ b = exp z)
    (hshort : (leftFinsler ν).length γ a b = ν z) {φ : E →L[ℝ] ℝ} (hφ : IsNorming ν φ z)
    {t : ℝ} (ht : t ∈ Icc a b) : IsNorming ν φ (log (γ t)) := by
  have := isTopologicalGroup E G
  obtain ⟨hγt, hx, hdt⟩ := hB.log_eq_length_of_short hexp hν hγ h1 hz hb hshort ht
  set x := log (γ t)
  set g := (γ t)⁻¹ * exp z
  have hdg : (leftFinsler ν).dist 1 g = (leftFinsler ν).dist (γ t) (exp z) := by
    rw [← dist_mul_left ν (γ t) 1 g, mul_one, mul_inv_cancel_left]
  have hLtb0 := (leftFinsler ν).toFinslerLengthStructure.length_nonneg γ ht.2
  have hadd := (leftFinsler ν).toFinslerLengthStructure.length_add hγ a t b
  have hLtb : (leftFinsler ν).length γ t b < R := by
    simp only [FinslerMetric.length] at hshort hx hadd ⊢
    linarith [ν.nonneg x]
  have hgV : g ∈ exp '' {v | ν v < R} := hB.mem_of_dist_lt hexp hν (by
    rw [hdg, hdt]; exact (ENNReal.ofReal_lt_ofReal_iff hB.pos).mpr hLtb)
  set y := log g
  have hy : ν y = (leftFinsler ν).length γ t b := by
    have h := hB.dist_exp hexp hν (hB.log_lt hgV)
    rw [hB.exp_log hgV, hdg, hdt] at h
    exact (ENNReal.ofReal_eq_ofReal_iff hLtb0 (ν.nonneg _)).mp h |>.symm
  have hxy : exp x * exp y = exp z := by
    rw [hB.exp_log hγt, hB.exp_log hgV, mul_inv_cancel_left]
  have hxyz : ν x + ν y = ν z := by
    rw [hx, hy, ← hshort]
    simp only [FinslerMetric.length] at hadd ⊢
    linarith
  -- the path `β(s) = e^{s x} e^{s y}`
  set β : ℝ → G := fun s ↦ exp x * (exp (-x) * (exp (s • -(-x)) * exp (s • y)))
  have hβ : IsCkCurve E 1 β :=
    (hexp.isCkCurve_expPath (-x) y).comp (smoothMBM_mul_left (E := E) (exp x) 1)
  have hβd : ∀ s, HasLogDerivAt E β (AdAction ((exp (s • y))⁻¹, y - -x)) s := fun s ↦
    (hexp.hasLogDerivAt_expPath (-x) y s).mul_left _
  have hlen : (leftFinsler ν).length β 0 1 = ν (y - -x) := by
    rw [length_eq_integral ν hβ hβd 0 1]
    simp only [show ∀ s : ℝ, ν (AdAction ((exp (s • y))⁻¹, y - -x)) = ν (y - -x) from
      fun s ↦ hν _ _, intervalIntegral.integral_const, sub_zero, one_smul]
  have hβ0 : β 0 = 1 := by simp [β, hexp.exp_zero, hexp.exp_neg]
  have hβ1 : β 1 = exp z := by
    simp only [β, one_smul, neg_neg, hexp.exp_neg, mul_inv_cancel_left, hxy]
  have hsum : ν (y - -x) = ν z := by
    refine le_antisymm ?_ ?_
    · rw [sub_neg_eq_add, add_comm, ← hxyz]; exact ν.add_le x y
    · have hd := (leftFinsler ν).toFinslerLengthStructure.dist_le hβ zero_le_one
      change (leftFinsler ν).dist (β 0) (β 1) ≤ ENNReal.ofReal ((leftFinsler ν).length β 0 1)
        at hd
      rw [hβ0, hβ1, hB.dist_exp hexp hν hz, hlen] at hd
      exact (ENNReal.ofReal_le_ofReal_iff (ν.nonneg _)).mp hd
  have hclaim := hB.apply_logDeriv_start_of_short hexp hν hβ zero_lt_one hβ0 hz hβ1
    (hlen.trans hsum) hφ (hβd 0)
  simp only [zero_smul, hexp.exp_zero, inv_one, AdAction_one, sub_neg_eq_add, map_add] at hclaim
  refine ⟨hφ.1, ?_⟩
  linarith [hφ.1 x, hφ.1 y, ν.add_le y x, hsum, show ν (y + x) = ν (y - -x) by
    rw [sub_neg_eq_add]]

include hB in
/-- **[Lar19, Theorem 4.22], (1 ⇒ 2)**: along a short `C¹` path `γ` from `1` to `e^z`,
`|z| < R`, with `a < b`, every norming functional `φ` of `z` satisfies
`φ(Γ̇_t) = |e^{-Γ_t} exp_{*Γ_t} Γ̇_t| = |δ(γ)_t|` for `t ∈ [a, b]`, where `Γ = log ∘ γ`. -/
theorem apply_deriv_log_of_short (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a < b) (h1 : γ a = 1) {z : E} (hz : ν z < R)
    (hb : γ b = exp z) (hshort : (leftFinsler ν).length γ a b = ν z) {φ : E →L[ℝ] ℝ}
    (hφ : IsNorming ν φ z) {t : ℝ} (ht : t ∈ Icc a b) :
    φ (dMB (fun s ↦ log (γ s)) (t, 1)) =
      ν (IsExp.dexp exp (log (γ t)) (dMB (fun s ↦ log (γ s)) (t, 1))) := by
  set U := γ ⁻¹' (exp '' {v | ν v < R})
  have hU : IsOpen U := hB.isOpen.preimage hγ.1
  set c : ℝ → E := fun s ↦ log (γ s)
  have hc : ContDiffMBOn 1 c U := hB.lift γ hγ
  have hcγ : ∀ s ∈ U, exp (c s) = γ s := fun s hs ↦ hB.exp_log hs
  have hsub : Icc a b ⊆ U := fun s hs ↦
    (hB.log_eq_length_of_short hexp hν hγ h1 hz hb hshort hs).1
  set c' : ℝ → E := fun s ↦ dMB c (s, 1)
  have hc'c : ContinuousOn c' U :=
    (show ContinuousOn (dMB c) (U ×ˢ univ) from hc.2.2).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨hs, mem_univ _⟩
  set m : ℝ → ℝ := fun s ↦ ν (IsExp.dexp exp (c s) (c' s))
  have hm : ContinuousOn m U := hexp.continuousOn_dexp_lift ν hc
  -- `φ(Γ_s) = |Γ_s| = L(γ|[a, s]) = ∫ₐˢ m`
  have hval : ∀ s ∈ Icc a b, φ (c s) = ∫ u in a..s, m u := by
    intro s hs
    rw [(hB.isNorming_log_of_short hexp hν hγ h1 hz hb hshort hφ hs).2,
      (hB.log_eq_length_of_short hexp hν hγ h1 hz hb hshort hs).2.1,
      hexp.length_eq_integral_of_lift ν hγ hU hc hcγ hs.1
        ((Icc_subset_Icc_right hs.2).trans hsub)]
  -- equality of derivatives on `(a, b)`
  have hIoo : ∀ s ∈ Ioo a b, φ (c' s) = m s := by
    intro s hs
    have hsU : s ∈ U := hsub (Ioo_subset_Icc_self hs)
    have h1' : HasDerivAt (fun u ↦ φ (c u)) (φ (c' s)) s := by
      have hd' : HasDirDerivAt c (0 + s • (1 : ℝ)) 1 (c' s) := by simpa using hc.2.1 s hsU 1
      simpa using hd'.hasDerivAt_clm φ
    have h2' : HasDerivAt (fun u ↦ ∫ v in a..u, m v) (m s) s := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · exact (hm.mono fun v hv ↦ hsub (by
          rw [uIcc_of_le hs.1.le] at hv; exact ⟨hv.1, hv.2.trans hs.2.le⟩)).intervalIntegrable
      · exact hm.stronglyMeasurableAtFilter hU s hsU
      · exact hm.continuousAt (hU.mem_nhds hsU)
    refine h1'.unique (h2'.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact hval u (Ioo_subset_Icc_self hu)
  -- and on `[a, b]` by continuity
  have hEq : EqOn (fun s ↦ φ (c' s)) m (Icc a b) :=
    Set.EqOn.of_subset_closure hIoo ((φ.continuous.comp_continuousOn hc'c).mono hsub)
      (hm.mono hsub) Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  exact hEq ht

include hB in
/-- **[Lar19, Theorem 4.22], (1 ⇒ 3)**: along a short `C¹` path `γ` from `1` to `e^z`, `|z| < R`,
every norming functional `φ` of `z` norms `log γ(t)` and `δ(γ)_t` for `t ∈ [a, b]`. -/
theorem apply_logDeriv_of_short (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a < b) (h1 : γ a = 1) {z : E} (hz : ν z < R)
    (hb : γ b = exp z) (hshort : (leftFinsler ν).length γ a b = ν z) {φ : E →L[ℝ] ℝ}
    (hφ : IsNorming ν φ z) {t : ℝ} (ht : t ∈ Icc a b) {x : E} (hx : HasLogDerivAt E γ x t) :
    IsNorming ν φ (log (γ t)) ∧ φ x = ν x := by
  have hn := hB.isNorming_log_of_short hexp hν hγ h1 hz hb hshort hφ ht
  refine ⟨hn, ?_⟩
  set U := γ ⁻¹' (exp '' {v | ν v < R})
  have hU : IsOpen U := hB.isOpen.preimage hγ.1
  have htU : t ∈ U := (hB.log_eq_length_of_short hexp hν hγ h1 hz hb hshort ht).1
  have hlog := hexp.hasLogDerivAt_of_lift hU (hB.lift γ hγ) (fun s hs ↦ hB.exp_log hs) htU
  rw [hx.unique hlog, hexp.apply_dexp hν hn]
  exact hB.apply_deriv_log_of_short hexp hν hγ hab h1 hz hb hshort hφ ht

include hB in
/-- **[Lar19, Theorem 4.22], (2 ⇒ 1)**: if a `C¹` path `γ` from `1` to `e^z`, `|z| < R`, stays in
`V_R` on `[a, b]` and some `φ ≤ ν` has `φ(Γ̇_t) = |δ(γ)_t|` for `t ∈ [a, b]`, then `γ` is short,
and `φ` norms `z`. -/
theorem length_eq_of_apply_deriv_log (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b) (h1 : γ a = 1) {z : E}
    (hz : ν z < R) (hb : γ b = exp z) (hsub : Icc a b ⊆ γ ⁻¹' (exp '' {v | ν v < R}))
    {φ : E →L[ℝ] ℝ} (hφ : ∀ v, φ v ≤ ν v)
    (hd : ∀ t ∈ Icc a b, φ (dMB (fun s ↦ log (γ s)) (t, 1)) =
      ν (IsExp.dexp exp (log (γ t)) (dMB (fun s ↦ log (γ s)) (t, 1)))) :
    (leftFinsler ν).length γ a b = ν z ∧ φ z = ν z := by
  set U := γ ⁻¹' (exp '' {v | ν v < R})
  have hU : IsOpen U := hB.isOpen.preimage hγ.1
  set c : ℝ → E := fun s ↦ log (γ s)
  have hc : ContDiffMBOn 1 c U := hB.lift γ hγ
  have hcγ : ∀ s ∈ U, exp (c s) = γ s := fun s hs ↦ hB.exp_log hs
  set c' : ℝ → E := fun s ↦ dMB c (s, 1)
  have hc'c : ContinuousOn c' U :=
    (show ContinuousOn (dMB c) (U ×ˢ univ) from hc.2.2).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨hs, mem_univ _⟩
  have hca : c a = 0 := by simp only [c, h1, hB.log_one hexp]
  have hcb : c b = z := by simp only [c, hb, hB.log_exp z hz]
  -- `φ(z) = ∫ φ(Γ̇) = ∫ |δ(γ)| = L(γ)`
  have hw : HasWeakIntegral c' a b (c b - c a) :=
    hasWeakIntegral_sub_of_hasDirDerivAt
      (fun t ht ↦ hc.2.1 t (hsub (by rwa [uIcc_of_le hab] at ht)) 1)
      (hc'c.mono (by rw [uIcc_of_le hab]; exact hsub))
  have hφz : φ z = (leftFinsler ν).length γ a b := by
    have := hw φ
    rw [hca, hcb, sub_zero] at this
    rw [this, hexp.length_eq_integral_of_lift ν hγ hU hc hcγ hab hsub]
    exact intervalIntegral.integral_congr fun t ht ↦ hd t (by rwa [uIcc_of_le hab] at ht)
  -- and `|z| ≤ L(γ)` by Lemma 4.7
  have hle := hexp.sub_le_length_of_lift hν hγ hU hc hcγ hab hsub
  rw [hca, hcb, FinslerSeminorm.map_zero, sub_zero] at hle
  have := hφ z
  exact ⟨by linarith, by linarith⟩

include hB in
/-- **[Lar19, Theorem 4.22], (3 ⇒ 1)**: if a `C¹` path `γ` from `1` to `e^z`, `|z| < R`, stays in
`V_R` on `[a, b]` and some `φ ≤ ν` norms `log γ(t)` and `δ(γ)_t` for `t ∈ [a, b]`, then `γ` is
short. -/
theorem length_eq_of_apply_logDeriv (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b) (h1 : γ a = 1) {z : E}
    (hz : ν z < R) (hb : γ b = exp z) (hsub : Icc a b ⊆ γ ⁻¹' (exp '' {v | ν v < R}))
    {φ : E →L[ℝ] ℝ} (hφ : ∀ v, φ v ≤ ν v)
    (hn : ∀ t ∈ Icc a b, φ (log (γ t)) = ν (log (γ t)))
    (hd : ∀ t ∈ Icc a b, ∀ x, HasLogDerivAt E γ x t → φ x = ν x) :
    (leftFinsler ν).length γ a b = ν z := by
  have hU : IsOpen (γ ⁻¹' (exp '' {v | ν v < R})) := hB.isOpen.preimage hγ.1
  refine (hB.length_eq_of_apply_deriv_log hexp hν hγ hab h1 hz hb hsub hφ fun t ht ↦ ?_).1
  have hlog := hexp.hasLogDerivAt_of_lift hU (hB.lift γ hγ) (fun s hs ↦ hB.exp_log hs) (hsub ht)
  rw [← hexp.apply_dexp hν ⟨hφ, hn t ht⟩]
  exact hd t ht _ hlog

end IsExpBall

end LocallyConvex.LieGroups.MBLieGroup
