/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.Uniqueness

/-!
# Global uniqueness of segments and polygonal paths ([Lar19, §4.1])

Let `ν` be an `Ad`-invariant Finsler seminorm on `𝔤 = L(G)`, `exp` an exponential function and
`exp` a chart on `B_R = {ν < R}` (`MBLieGroup.IsExpBall`).

* **[Lar19, Theorem 4.15], global form** (`IsExpBall.exists_eq_exp_smul_of_short`): if `ν` is
  strictly convex, every short `C¹` path `γ` of positive length `L` (of any size) is the
  reparametrization `γ(t) = γ(a) exp(L(γ|[a, t]) w)`, `|w| = 1`, of a segment. The paper glues
  the local form at the vertices of a polygonal path. We argue instead by real induction on
  `[a, b]` (`forall_mem_Icc_of_local`): if `γ(s) = γ(a) e^{L(a, s) w}` with `L(a, s) > 0`, and
  `γ(u) = γ(s) e^x` for a short arc `[s, u]` of length `< R`, then the triangle inequality and the
  EMD inequality `d(e^{-z}, e^x) ≤ |z + x|` force `|z + x| = |z| + |x|` for `z = L(a, s) w`
  (`IsExp.sameRay_of_dist_le`), so `x` lies on the ray of `w`.
* As a consequence, the rigidity part of the EMD property ([Lar19, Theorem 4.17(2)]) holds
  without the bound `|w - v| < R` (`IsExpBall.lieE_eq_zero_of_dist_eq`).
* **[Lar19, Corollary 4.13]** (`IsExpBall.exists_polygonal_of_reach`): a piecewise `C¹` path from
  `x` to `y` of length `L` gives `y = x e^{v_1} ⋯ e^{v_n}` with `|v_i| < R` and
  `∑ |v_i| ≤ L`.
* **[Lar19, Lemma 4.27(1)]** (`IsExpBall.dist_eq_zero_iff`): `d(1, u) = 0` if and only if
  `u = e^z` with `|z| = 0`.

## Infinite-dimensional and asymmetric subtleties

The paper notes that a strictly convex norm is non-degenerate. For an asymmetric seminorm this
fails (`max(t, 0)` on `ℝ`), so the global theorem assumes that the length is positive.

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

/-- **Real induction on an interval.** If `P a` holds, and every `t ∈ [a, b]` has a neighborhood
`(t - ε, t + ε)` in which `P s` implies `P u` for `s ≤ u`, then `P` holds on `[a, b]`. -/
theorem forall_mem_Icc_of_local {P : ℝ → Prop} {a b : ℝ} (ha : P a)
    (hloc : ∀ t ∈ Icc a b, ∃ ε > 0, ∀ s ∈ Icc a b, ∀ u ∈ Icc a b, t - ε < s → s ≤ u →
      u < t + ε → P s → P u) :
    ∀ t ∈ Icc a b, P t := by
  set S : Set ℝ := {t | ∀ u ∈ Icc a t, P u}
  suffices h : Icc a b ⊆ S from fun t ht ↦ h ht t ⟨ht.1, le_rfl⟩
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
  · refine isClosed_of_closure_subset fun t ht ↦ ?_
    have htI : t ∈ Icc a b := closure_minimal inter_subset_right isClosed_Icc ht
    obtain ⟨ε, hε, hP⟩ := hloc t htI
    obtain ⟨s, hs, hsS, hsI⟩ := mem_closure_iff_nhds.mp ht (Ioo (t - ε) (t + ε))
      (Ioo_mem_nhds (by linarith) (by linarith))
    refine ⟨fun u hu ↦ ?_, htI⟩
    rcases le_or_gt u s with hus | hsu
    · exact hsS u ⟨hu.1, hus⟩
    · exact hP s hsI u ⟨hu.1, hu.2.trans htI.2⟩ hs.1 hsu.le (by linarith [hu.2, hs.2])
        (hsS s ⟨hsI.1, le_rfl⟩)
  · intro u hu
    obtain rfl : u = a := le_antisymm hu.2 hu.1
    exact ha
  · rintro x ⟨hxS, hxa, hxb⟩
    obtain ⟨ε, hε, hP⟩ := hloc x ⟨hxa, hxb.le⟩
    filter_upwards [Ioo_mem_nhdsGT (show x < min (x + ε) b from lt_min (by linarith) hxb)] with
      u hu v hv
    rcases le_or_gt v x with hvx | hxv
    · exact hxS v ⟨hv.1, hvx⟩
    · have hub : u ≤ b := hu.2.le.trans (min_le_right _ _)
      exact hP x ⟨hxa, hxb.le⟩ v ⟨hv.1, hv.2.trans hub⟩ (by linarith) hxv.le
        (by linarith [hv.2, hu.2.trans_le (min_le_left _ _)]) (hxS x ⟨hxa, le_rfl⟩)

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-- **Subarcs of short arcs are short.** -/
theorem dist_eq_of_short {ν : FinslerSeminorm E} {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hshort : (leftFinsler ν).dist (γ a) (γ b) = ENNReal.ofReal ((leftFinsler ν).length γ a b)) :
    (leftFinsler ν).dist (γ s) (γ t) = ENNReal.ofReal ((leftFinsler ν).length γ s t) := by
  set μ := (leftFinsler (G := G) ν).toFinslerLengthStructure
  have h1 : (leftFinsler ν).dist (γ s) (γ t) ≤ ENNReal.ofReal ((leftFinsler ν).length γ s t) :=
    μ.dist_le hγ hst
  have h2 : (leftFinsler ν).dist (γ a) (γ s) ≤ ENNReal.ofReal ((leftFinsler ν).length γ a s) :=
    μ.dist_le hγ has
  have h3 : (leftFinsler ν).dist (γ t) (γ b) ≤ ENNReal.ofReal ((leftFinsler ν).length γ t b) :=
    μ.dist_le hγ htb
  have htri : (leftFinsler ν).dist (γ a) (γ b) ≤ (leftFinsler ν).dist (γ a) (γ s) +
      (leftFinsler ν).dist (γ s) (γ t) + (leftFinsler ν).dist (γ t) (γ b) :=
    (μ.dist_triangle (γ a) (γ t) (γ b)).trans
      (add_le_add (μ.dist_triangle (γ a) (γ s) (γ t)) le_rfl)
  have hadd1 := μ.length_add hγ a s t
  have hadd2 := μ.length_add hγ a t b
  have hn1 := μ.length_nonneg γ has
  have hn2 := μ.length_nonneg γ hst
  have hn3 := μ.length_nonneg γ htb
  simp only [FinslerMetric.length] at *
  set D := (leftFinsler ν).dist (γ s) (γ t)
  have hD : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have hDr : D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
  have h1' : D.toReal ≤ μ.length γ s t := by
    rw [hDr] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hn2).mp h1
  have key : ENNReal.ofReal (μ.length γ a b) ≤
      ENNReal.ofReal (μ.length γ a s + D.toReal + μ.length γ t b) := by
    rw [← hshort]
    refine htri.trans ?_
    rw [ENNReal.ofReal_add (add_nonneg hn1 ENNReal.toReal_nonneg) hn3,
      ENNReal.ofReal_add hn1 ENNReal.toReal_nonneg, ← hDr]
    gcongr
  have key' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp key
  rw [hDr]
  congr 1
  linarith

namespace IsExp

variable {exp : E → G} (hexp : IsExp E exp)

include hexp in
omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [MBLieGroup E G] in
/-- **Commuting exponentials of elements on a common ray**: if `x` and `y` lie on the same ray,
`e^x e^y = e^{x + y}`. -/
theorem exp_mul_exp_of_sameRay {x y : E} (h : SameRay ℝ x y) : exp x * exp y = exp (x + y) := by
  obtain ⟨c, d, -, -, hcd, hxc, hyd⟩ := h.exists_eq_smul_add
  calc exp x * exp y = exp (c • (x + y)) * exp (d • (x + y)) := by rw [← hxc, ← hyd]
    _ = exp (x + y) := by rw [← hexp.map_add_smul, hcd, one_smul]

include hexp in
/-- **Equality in the triangle inequality aligns the steps** ([Lar19], proof of Theorem 4.15): if
`ν` is strictly convex and `|z| + |x| ≤ d(g, g e^z e^x)`, then `z` and `x` lie on the same ray,
`e^z e^x = e^{z + x}` and `|z + x| = |z| + |x|`. The EMD inequality gives
`d(g, g e^z e^x) = d(e^{-z}, e^x) ≤ |z + x|`. -/
theorem sameRay_of_dist_le {ν : FinslerSeminorm E} (hν : IsAdInvariant G ν)
    (hsc : IsStrictlyConvex ν) (g : G) {z x : E}
    (h : ENNReal.ofReal (ν z + ν x) ≤ (leftFinsler ν).dist g (g * exp z * exp x)) :
    SameRay ℝ z x ∧ exp z * exp x = exp (z + x) ∧ ν (z + x) = ν z + ν x := by
  have hd : (leftFinsler ν).dist g (g * exp z * exp x) =
      (leftFinsler ν).dist (exp (-z)) (exp x) := by
    rw [← dist_mul_left ν (g * exp z) (exp (-z)) (exp x), hexp.exp_neg, mul_inv_cancel_right]
  have hle := hexp.dist_exp_le_of_isAdInvariant hν (-z) x
  rw [← hd, sub_neg_eq_add] at hle
  have h2 := (ENNReal.ofReal_le_ofReal_iff (ν.nonneg _)).mp (h.trans hle)
  have hsum : ν (z + x) = ν z + ν x :=
    le_antisymm (ν.add_le z x) (by rwa [add_comm x z] at h2)
  have hray := hsc z x hsum
  exact ⟨hray, hexp.exp_mul_exp_of_sameRay hray, hsum⟩

end IsExp

namespace IsExpBall

variable {ν : FinslerSeminorm E} {exp : E → G} {log : G → E} {R : ℝ}
  (hB : IsExpBall E ν exp log R)

/-- The length from `a` is continuous in the endpoint. -/
theorem continuous_length {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) (a : ℝ) :
    Continuous fun t ↦ (leftFinsler ν).length γ a t :=
  intervalIntegral.continuous_primitive
    (fun _ _ ↦ ((leftFinsler ν).toFinslerLengthStructure.continuous_velocity hγ).intervalIntegrable
      _ _) a

include hB in
/-- **Short arcs of length `< R` from `γ(s)`**: `γ(u) = γ(s) e^x` with `|x| = L(γ|[s, u])`. -/
theorem exists_log_of_short (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {γ : ℝ → G}
    {s u : ℝ} (hsu : s ≤ u)
    (hshort : (leftFinsler ν).dist (γ s) (γ u) = ENNReal.ofReal ((leftFinsler ν).length γ s u))
    (hlt : (leftFinsler ν).length γ s u < R) :
    ∃ x, ν x < R ∧ γ u = γ s * exp x ∧ ν x = (leftFinsler ν).length γ s u := by
  set g := (γ s)⁻¹ * γ u
  have hdg : (leftFinsler ν).dist 1 g = ENNReal.ofReal ((leftFinsler ν).length γ s u) := by
    rw [← hshort, ← dist_mul_left ν (γ s) 1 g, mul_one, mul_inv_cancel_left]
  have hgV : g ∈ exp '' {v | ν v < R} := hB.mem_of_dist_lt hexp hν (by
    rw [hdg]; exact (ENNReal.ofReal_lt_ofReal_iff hB.pos).mpr hlt)
  refine ⟨log g, hB.log_lt hgV, by rw [hB.exp_log hgV, mul_inv_cancel_left], ?_⟩
  have h := hB.dist_exp hexp hν (hB.log_lt hgV)
  rw [hB.exp_log hgV, hdg] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (ν.nonneg _)
    ((leftFinsler ν).toFinslerLengthStructure.length_nonneg γ hsu)).mp h.symm

include hB in
/-- **[Lar19, Theorem 4.15], global form**: if `ν` is strictly convex, a short `C¹` path `γ` of
positive length is a reparametrization of a segment: there is `w` with `|w| = 1` and
`γ(t) = γ(a) exp(L(γ|[a, t]) w)` for `t ∈ [a, b]`. -/
theorem exists_eq_exp_smul_of_short (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hsc : IsStrictlyConvex ν) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b)
    (hshort : (leftFinsler ν).dist (γ a) (γ b) = ENNReal.ofReal ((leftFinsler ν).length γ a b))
    (hpos : 0 < (leftFinsler ν).length γ a b) :
    ∃ w : E, ν w = 1 ∧ ∀ t ∈ Icc a b, γ t = γ a * exp ((leftFinsler ν).length γ a t • w) := by
  set μ := (leftFinsler (G := G) ν).toFinslerLengthStructure
  set F : ℝ → ℝ := fun t ↦ (leftFinsler ν).length γ a t
  have hFc : Continuous F := continuous_length hγ a
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hF0 : ∀ t, a ≤ t → 0 ≤ F t := fun t ht ↦ μ.length_nonneg γ ht
  have hFsub : ∀ s t, F t - F s = (leftFinsler ν).length γ s t := by
    intro s t
    have := μ.length_add hγ a s t
    simp only [F, FinslerMetric.length] at this ⊢
    linarith
  have hR := hB.pos
  -- the first piece, of length `r = min L (R / 2)`
  set r := min (F b) (R / 2)
  have hr0 : 0 < r := lt_min hpos (by linarith)
  have hrR : r < R := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨t₁, ht₁, hFt₁⟩ : ∃ t₁ ∈ Icc a b, F t₁ = r :=
    intermediate_value_Icc hab hFc.continuousOn ⟨by rw [hFa]; exact hr0.le, min_le_left _ _⟩
  have hLt₁ : (leftFinsler ν).length γ a t₁ = r := hFt₁
  set γ' : ℝ → G := fun t ↦ (γ a)⁻¹ * γ t
  have hγ' : IsCkCurve E 1 γ' := hγ.comp (smoothMBM_mul_left (E := E) (γ a)⁻¹ 1)
  have hlen' : ∀ s t, (leftFinsler ν).length γ' s t = (leftFinsler ν).length γ s t :=
    fun s t ↦ length_mul_left ν _ hγ s t
  have hd' : ∀ s t, (leftFinsler ν).dist (γ' s) (γ' t) = (leftFinsler ν).dist (γ s) (γ t) :=
    fun s t ↦ dist_mul_left ν _ _ _
  have hγ'a : γ' a = 1 := inv_mul_cancel _
  have hshort₁ : (leftFinsler ν).dist (γ a) (γ t₁) = ENNReal.ofReal (F t₁) :=
    dist_eq_of_short hγ le_rfl ht₁.1 ht₁.2 hshort
  have hloc := hB.eq_exp_smul_of_short hexp hν hsc hγ' (b := t₁) hγ'a
    (by rw [hlen', ← hγ'a, hd']; exact hshort₁) (by rw [hlen', hLt₁]; exact hrR)
    (by rw [hlen', hLt₁]; exact hr0)
  obtain ⟨x₁, -, hx₁, hνx₁⟩ := hB.exists_log_of_short hexp hν ht₁.1 hshort₁
    (by rw [hLt₁]; exact hrR)
  set w := r⁻¹ • log (γ' t₁)
  have hlogx₁ : log (γ' t₁) = x₁ := by
    simp only [γ', hx₁, inv_mul_cancel_left]
    exact hB.log_exp x₁ (by rw [hνx₁, hLt₁]; exact hrR)
  have hνw : ν w = 1 := by
    simp only [w, ν.smul_eq (inv_nonneg.mpr hr0.le), hlogx₁, hνx₁]
    change r⁻¹ * F t₁ = 1
    rw [hFt₁, inv_mul_cancel₀ hr0.ne']
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, FinslerSeminorm.map_zero] at hνw
    exact zero_ne_one hνw
  refine ⟨w, hνw, ?_⟩
  -- the formula on the first piece
  have hbase : ∀ t ∈ Icc a t₁, γ t = γ a * exp (F t • w) := by
    intro t ht
    have := hloc t ht
    rw [hlen', hlen'] at this
    change γ' t = exp ((F t / F t₁) • log (γ' t₁)) at this
    rw [show F t • w = (F t / F t₁) • log (γ' t₁) by
      simp only [w, smul_smul, hFt₁, div_eq_mul_inv]]
    rw [← this, mul_inv_cancel_left]
  -- real induction on `[t₁, b]`
  have hind : ∀ t ∈ Icc t₁ b, γ t = γ a * exp (F t • w) := by
    refine forall_mem_Icc_of_local (hbase t₁ ⟨ht₁.1, le_rfl⟩) fun t ht ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.continuous_iff.mp hFc t (R / 2) (by linarith)
    refine ⟨ε, hε, fun s hs u hu hts hsu hut hPs ↦ ?_⟩
    have hFs : r ≤ F s := hFt₁ ▸ (by
      have := hFsub t₁ s
      linarith [μ.length_nonneg γ hs.1])
    have hlt : (leftFinsler ν).length γ s u < R := by
      rw [← hFsub]
      have h1 := hball s (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, ht.2])
      have h2 := hball u (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at h1 h2
      linarith [h1.1, h2.2]
    have hshort_su := dist_eq_of_short hγ (ht₁.1.trans hs.1) hsu hu.2 hshort
    obtain ⟨x, -, hxu, hνx⟩ := hB.exists_log_of_short hexp hν hsu hshort_su hlt
    have hFs0 : 0 < F s := hr0.trans_le hFs
    have hshort_au : (leftFinsler ν).dist (γ a) (γ u) = ENNReal.ofReal (F u) :=
      dist_eq_of_short hγ le_rfl (ht₁.1.trans (hs.1.trans hsu)) hu.2 hshort
    have hνz : ν (F s • w) = F s := by rw [ν.smul_eq hFs0.le, hνw, mul_one]
    have hal := hexp.sameRay_of_dist_le hν hsc (γ a) (z := F s • w) (x := x) (by
      rw [← hPs, ← hxu, hshort_au, hνz, hνx, ← hFsub, add_sub_cancel])
    obtain ⟨c, hc, hcx⟩ := hal.1.exists_nonneg_left (smul_ne_zero hFs0.ne' hw0)
    have hxw : x = (F u - F s) • w := by
      have h1 : ν x = c * F s := by rw [← hcx, ν.smul_eq hc, hνz]
      rw [← hcx, smul_smul]
      congr 1
      rw [hFsub, ← hνx, h1]
    rw [hxu, hPs, mul_assoc, hxw, ← hexp.map_add_smul, add_sub_cancel]
  intro t ht
  rcases le_total t t₁ with htt | htt
  · exact hbase t ⟨ht.1, htt⟩
  · exact hind t ⟨htt, ht.2⟩

include hB in
/-- **[Lar19, Theorem 4.15], global form, with the endpoint**: if `ν` is strictly convex and `γ`
is a short `C¹` path of positive length `L`, then `γ(b) = γ(a) e^z` with `|z| = L`, and
`γ(t) = γ(a) exp((L(γ|[a, t]) / L) z)` for `t ∈ [a, b]`. -/
theorem exists_eq_exp_div_smul_of_short (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hsc : IsStrictlyConvex ν) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b)
    (hshort : (leftFinsler ν).dist (γ a) (γ b) = ENNReal.ofReal ((leftFinsler ν).length γ a b))
    (hpos : 0 < (leftFinsler ν).length γ a b) :
    ∃ z : E, ν z = (leftFinsler ν).length γ a b ∧ γ b = γ a * exp z ∧
      ∀ t ∈ Icc a b, γ t = γ a * exp (((leftFinsler ν).length γ a t /
        (leftFinsler ν).length γ a b) • z) := by
  obtain ⟨w, hw, hγw⟩ := hB.exists_eq_exp_smul_of_short hexp hν hsc hγ hab hshort hpos
  refine ⟨(leftFinsler ν).length γ a b • w, by rw [ν.smul_eq hpos.le, hw, mul_one],
    hγw b (right_mem_Icc.mpr hab), fun t ht ↦ ?_⟩
  rw [hγw t ht, smul_smul, div_mul_cancel₀ _ hpos.ne']

include hB in
/-- **The EMD property, rigidity** ([Lar19, Theorem 4.17(2)]), without a bound on `|w - v|`: if
`ν` is strictly convex, `0 < |w - v|` and `d(e^v, e^w) = |w - v|`, then `[v, w] = 0`. The path
`β(t) = e^{-t v} e^{t w}` is short, hence equal to `t ↦ e^{t z}` by the global form of
Theorem 4.15; comparing logarithmic derivatives, `Ad(e^{-t w})(w - v) = z` for `0 < t < 1`, so
`z = w - v` and `[w, w - v] = 0`. -/
theorem lieE_eq_zero_of_dist_eq (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hsc : IsStrictlyConvex ν) {v w : E} (hpos : 0 < ν (w - v))
    (heq : (leftFinsler ν).dist (exp v) (exp w) = ENNReal.ofReal (ν (w - v))) :
    lieE G v w = 0 := by
  have := isTopologicalGroup E G
  set β : ℝ → G := fun t ↦ (exp v)⁻¹ * (exp v * (exp (t • -v) * exp (t • w)))
  have hβ : IsCkCurve E 1 β :=
    (hexp.isCkCurve_expPath v w).comp (smoothMBM_mul_left (E := E) (exp v)⁻¹ 1)
  have hβd : ∀ t, HasLogDerivAt E β (AdAction ((exp (t • w))⁻¹, w - v)) t := fun t ↦
    (hexp.hasLogDerivAt_expPath v w t).mul_left _
  have hlen : ∀ t, (leftFinsler ν).length β 0 t = t * ν (w - v) := by
    intro t
    rw [length_eq_integral ν hβ hβd 0 t]
    simp only [show ∀ s : ℝ, ν (AdAction ((exp (s • w))⁻¹, w - v)) = ν (w - v) from
      fun s ↦ hν _ _, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hβ0 : β 0 = 1 := by simp [β, hexp.exp_zero]
  have hβ1 : β 1 = (exp v)⁻¹ * exp w := by
    simp only [β, (hexp.expPath_ends v w).2]
  have hshort : (leftFinsler ν).dist (β 0) (β 1) =
      ENNReal.ofReal ((leftFinsler ν).length β 0 1) := by
    rw [hlen, one_mul, ← heq, hβ0, hβ1, ← dist_mul_left ν (exp v) 1, mul_one, mul_inv_cancel_left]
  obtain ⟨z, -, -, hseg⟩ := hB.exists_eq_exp_div_smul_of_short hexp hν hsc hβ zero_le_one hshort
    (by rw [hlen, one_mul]; exact hpos)
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1, β t = exp (t • z) := by
    intro t ht
    rw [hseg t ht, hlen, hlen, one_mul, mul_div_cancel_right₀ _ hpos.ne', hβ0, one_mul]
  -- comparing logarithmic derivatives on `(0, 1)`
  set F : ℝ → E := fun s ↦ AdAction (exp (s • -w), w - v)
  have hF : ∀ t ∈ Ioo (0 : ℝ) 1, F t = z := by
    intro t ht
    have hev : (fun s ↦ exp (s • z)) =ᶠ[𝓝 t] β := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (hseg' s (Ioo_subset_Icc_self hs)).symm
    have h2 := (hexp.hasLogDerivAt_smul z t).congr_of_eventuallyEq hev.symm
    have := (hβd t).unique h2
    simpa only [F, smul_neg, hexp.exp_neg] using this
  have hFc : Continuous F :=
    continuous_AdAction.comp ((hexp.continuous.comp (by fun_prop)).prodMk continuous_const)
  have hF0 : F 0 = z := by
    have h1 : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto F (𝓝[>] 0) (𝓝 z) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact (hF s hs).symm)
    exact tendsto_nhds_unique h1 h2
  have hz : z = w - v := by
    rw [← hF0]
    simp [F, hexp.exp_zero, AdAction_one]
  -- `F` is constant near `1/2`, so `[-w, z] = 0`
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hd := hexp.hasDirDerivAt_AdAction_exp (-w) (w - v) (1 / 2)
  have h0 := eq_zero_of_hasDirDerivAt_of_eventuallyEq hd (c := z) (by
    filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with s hs
    exact hF s hs)
  change lieE G (-w) (F (1 / 2)) = 0 at h0
  rw [hF _ hmid, hz, lieE_neg_left, neg_eq_zero, lieE_sub_right, lieE_self, zero_sub,
    neg_eq_zero] at h0
  rw [lieE_swap, h0, neg_zero]

/-! ### Polygonal paths -/

include hB in
/-- A `C¹` arc on `[a, b]` gives `γ(b) = γ(a) e^{v_1} ⋯ e^{v_n}` with `|v_i| < R` and
`∑ |v_i| ≤ L(γ|[a, b])`. -/
theorem exists_polygonal_of_arc (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b) :
    ∃ l : List E, (∀ v ∈ l, ν v < R) ∧ γ a * (l.map exp).prod = γ b ∧
      (l.map ν).sum ≤ (leftFinsler ν).length γ a b := by
  set μ := (leftFinsler (G := G) ν).toFinslerLengthStructure
  have hR := hB.pos
  -- one piece of length `< R`
  have hone : ∀ s t, s ≤ t → (leftFinsler ν).length γ s t < R →
      ∃ v, ν v < R ∧ γ s * exp v = γ t ∧ ν v ≤ (leftFinsler ν).length γ s t := by
    intro s t hst hlt
    set g := (γ s)⁻¹ * γ t
    have hdg : (leftFinsler ν).dist 1 g ≤ ENNReal.ofReal ((leftFinsler ν).length γ s t) := by
      rw [← dist_mul_left ν (γ s) 1 g, mul_one, mul_inv_cancel_left]
      exact μ.dist_le hγ hst
    have hgV : g ∈ exp '' {v | ν v < R} := hB.mem_of_dist_lt hexp hν
      (hdg.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hlt))
    refine ⟨log g, hB.log_lt hgV, by rw [hB.exp_log hgV, mul_inv_cancel_left], ?_⟩
    have h := hB.dist_exp hexp hν (hB.log_lt hgV)
    rw [hB.exp_log hgV] at h
    rw [h] at hdg
    exact (ENNReal.ofReal_le_ofReal_iff (μ.length_nonneg γ hst)).mp hdg
  -- induction on the number of pieces of length `R / 2`
  suffices H : ∀ n : ℕ, ∀ s, s ≤ b → (leftFinsler ν).length γ s b < n * (R / 2) →
      ∃ l : List E, (∀ v ∈ l, ν v < R) ∧ γ s * (l.map exp).prod = γ b ∧
        (l.map ν).sum ≤ (leftFinsler ν).length γ s b by
    obtain ⟨n, hn⟩ := exists_nat_gt ((leftFinsler ν).length γ a b / (R / 2))
    exact H n a hab (by rwa [div_lt_iff₀ (by linarith)] at hn)
  intro n
  induction n with
  | zero =>
    intro s hs hlt
    have := μ.length_nonneg γ hs
    simp only [FinslerMetric.length, Nat.cast_zero, zero_mul] at hlt this
    linarith
  | succ n ih =>
    intro s hs hlt
    by_cases hsmall : (leftFinsler ν).length γ s b < R
    · obtain ⟨v, hv, hvs, hνv⟩ := hone s b hs hsmall
      exact ⟨[v], by simpa using hv, by simpa using hvs, by simpa using hνv⟩
    · rw [not_lt] at hsmall
      obtain ⟨t, ht, hFt⟩ : ∃ t ∈ Icc s b, (leftFinsler ν).length γ s t = R / 2 :=
        intermediate_value_Icc hs (continuous_length hγ s).continuousOn
          ⟨by simp only [FinslerMetric.length, FinslerLengthStructure.length,
            intervalIntegral.integral_same]; linarith, by linarith⟩
      have hadd := μ.length_add hγ s t b
      simp only [FinslerMetric.length] at hadd hFt hlt hsmall
      obtain ⟨l, hl, hlp, hls⟩ := ih t ht.2 (by
        simp only [FinslerMetric.length]; push_cast at hlt; linarith)
      obtain ⟨v, hv, hvs, hνv⟩ := hone s t ht.1 (by
        simp only [FinslerMetric.length]; linarith)
      refine ⟨v :: l, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hv
        · exact hl u hu
      · rw [List.map_cons, List.prod_cons, ← mul_assoc, hvs, hlp]
      · simp only [List.map_cons, List.sum_cons, FinslerMetric.length] at hls hνv ⊢
        linarith

include hB in
/-- **[Lar19, Corollary 4.13]**: a piecewise `C¹` path from `x` to `y` of length `L` gives
`y = x e^{v_1} ⋯ e^{v_n}` with `|v_i| < R` and `∑ |v_i| ≤ L`: the length of a path is at least
the length of a polygonal path with the same endpoints. -/
theorem exists_polygonal_of_reach (hexp : IsExp E exp) (hν : IsAdInvariant G ν) :
    ∀ {x y : G} {L : ℝ}, (leftFinsler ν).toFinslerLengthStructure.Reach x y L →
      ∃ l : List E, (∀ v ∈ l, ν v < R) ∧ x * (l.map exp).prod = y ∧ (l.map ν).sum ≤ L := by
  intro x y L hxy
  induction hxy with
  | refl x => exact ⟨[], by simp, by simp, by simp⟩
  | @cons γ a b y L hγ hab hrest ih =>
    obtain ⟨l₁, hl₁, hp₁, hs₁⟩ := hB.exists_polygonal_of_arc hexp hν hγ hab
    obtain ⟨l₂, hl₂, hp₂, hs₂⟩ := ih
    refine ⟨l₁ ++ l₂, fun v hv ↦ ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hv with hv | hv
      · exact hl₁ v hv
      · exact hl₂ v hv
    · rw [List.map_append, List.prod_append, ← mul_assoc, hp₁, hp₂]
    · simp only [List.map_append, List.sum_append, FinslerMetric.length] at hs₁ ⊢
      linarith

/-! ### The nil-elements of the distance -/

include hB in
/-- **[Lar19, Lemma 4.27(1)]**: `d(1, u) = 0` if and only if `u = e^z` with `|z| = 0`. Thus
`K_μ = {u : d(1, u) = 0} = exp(N)` for `N = {z : |z| = 0}`. -/
theorem dist_eq_zero_iff (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {u : G} :
    (leftFinsler ν).dist 1 u = 0 ↔ u ∈ exp '' {z | ν z = 0} := by
  constructor
  · intro h
    have hu : u ∈ exp '' {v | ν v < R} := hB.mem_of_dist_lt hexp hν (by
      rw [h]; exact ENNReal.ofReal_pos.mpr hB.pos)
    refine ⟨log u, ?_, hB.exp_log hu⟩
    have h' := hB.dist_exp hexp hν (hB.log_lt hu)
    rw [hB.exp_log hu, h] at h'
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp h'.symm) (ν.nonneg _)
  · rintro ⟨z, hz, rfl⟩
    rw [hB.dist_exp hexp hν (by rw [mem_ofPred_eq] at hz; rw [hz]; exact hB.pos)]
    rw [mem_ofPred_eq] at hz
    rw [hz, ENNReal.ofReal_zero]

end IsExpBall

end LocallyConvex.LieGroups.MBLieGroup
