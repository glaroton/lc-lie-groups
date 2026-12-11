/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.LocalMinimality
public import LocallyConvexLieGroups.Regular.Fundamental

/-!
# Uniqueness of segments and the EMD property ([Lar19, §4.1.1])

Let `ν` be an `Ad`-invariant Finsler seminorm on `𝔤 = L(G)`, `exp` an exponential function of `G`,
and `exp` a chart on `B_R = {ν < R}` (`MBLieGroup.IsExpBall`).

## Commuting elements

The statements of [Lar19, §4.1.1] about commuting `v, w ∈ 𝔤` use `e^{v + w} = e^v e^w`. We prove it
from `[v, w] = 0` for any Lie group with an exponential function: `Ad(e^{s v}) w = w` by the
uniqueness of solutions of `η' = [η, ξ]` ([GN26, Lemma 6.1.7]), so `t ↦ e^{t v} e^{t w}` has
logarithmic derivative `v + w`, and the Uniqueness Lemma ([GN26, Lemma 5.5.4]) concludes.

## Strict convexity

We call `ν` **strictly convex** when `ν(x + y) = ν(x) + ν(y)` forces `x` and `y` to lie on the
same ray. For a symmetric seminorm this is the usual notion (the unit sphere contains no segments),
and it forces `ν` to be a norm, as [Lar19] remarks before Theorem 4.15. For an asymmetric seminorm
it does not: `max(t, 0)` on `ℝ` is strictly convex in this sense. This is why
`IsExpBall.eq_exp_smul_of_short` asks for a path of positive length and
`IsExpBall.lieE_eq_zero_of_dist_eq` asks for `ν(w - v) > 0`.

## Main results

* `MBLieGroup.IsExp.exp_add_of_lieE_eq_zero`: `[x, y] = 0 → e^{x + y} = e^x e^y`.
* `MBLieGroup.IsExpBall.dist_exp_of_le`: `d(1, e^z) = |z|` for `|z| ≤ R`
  ([Lar19, Corollary 4.12], by continuity of the distance).
* `MBLieGroup.IsExpBall.eq_exp_smul_of_short`: **[Lar19, Theorem 4.15]**, local form. For a
  strictly convex `ν`, a short `C¹` path from `1` of length `< R` is a reparametrization of the
  segment `t ↦ e^{t z}`, `z = log γ(b)`.
* `MBLieGroup.IsExpBall.dist_exp_exp_of_lieE_eq_zero`,
  `MBLieGroup.IsExpBall.lieE_eq_zero_of_dist_eq`: **the EMD property** ([Lar19, Theorem 4.17]).
  `d(e^v, e^w) ≤ |w - v|` holds in general (`MBLieGroup.IsExp.dist_exp_le_of_isAdInvariant`);
  equality holds if `[v, w] = 0` and `|w - v| ≤ R`; conversely, for a strictly convex `ν`,
  equality with `0 < |w - v| < R` forces `[v, w] = 0`.
* `MBLieGroup.IsExpBall.log_mul_le`: **the BCH contraction property** ([Lar19, Corollary 4.19]),
  `|log(e^v e^w)| ≤ |v + w|` when `e^v e^w ∈ V_R`.

The global part of [Lar19, Theorem 4.15] (a short path of any length is a segment, by gluing
the local result at the vertices of a polygonal path) is not formalized.

## References

* [G. Larotonda, *The metric geometry of infinite dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [H. Glöckner, K.-H. Neeb, *Infinite-dimensional Lie groups*][GN26]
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

/-! ### The bracket on `E` -/

variable (G) in
theorem lieE_self (x : E) : lieE G x x = 0 := by
  simp only [lieE, lie_self, map_zero]

variable (G) in
theorem lieE_sub_right (x y z : E) : lieE G x (y - z) = lieE G x y - lieE G x z := by
  simp only [lieE, map_sub, lie_sub]

variable (G) in
theorem lieE_neg_left (x y : E) : lieE G (-x) y = -lieE G x y := by
  simp only [lieE, map_neg, neg_lie]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [MBLieGroup E G] in
/-- Logarithmic derivatives are unique. -/
theorem HasLogDerivAt.unique {γ : ℝ → G} {x y : E} {t : ℝ} (h₁ : HasLogDerivAt E γ x t)
    (h₂ : HasLogDerivAt E γ y t) : x = y :=
  tendsto_nhds_unique h₁.2 h₂.2

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
/-- A function constant near `t` has directional derivative `0` at `t`. -/
theorem eq_zero_of_hasDirDerivAt_of_eventuallyEq {f : ℝ → E} {t : ℝ} {d c : E}
    (hf : HasDirDerivAt f t 1 d) (hc : f =ᶠ[𝓝 t] fun _ ↦ c) : d = 0 :=
  tendsto_nhds_unique hf ((hasDirDerivAt_const_curve c t).congr_of_eventuallyEq hc.symm)

namespace IsExp

variable {exp : E → G} (h : IsExp E exp)

include h in
private theorem AdAction_exp_of_lieE_eq_zero_aux {x y : E} (hxy : lieE G x y = 0) {s : ℝ}
    (hs : 0 ≤ s) : AdAction (exp (s • x), y) = y := by
  set η : ℝ → E := fun t ↦ AdAction (exp (t • x), y) - y
  have hcurve : Continuous fun t : ℝ ↦ exp (t • x) := h.continuous.comp (by fun_prop)
  have hηc : Continuous η :=
    (continuous_AdAction.comp (hcurve.prodMk continuous_const)).sub continuous_const
  have key := eq_zero_of_hasDirDerivAt_bracket (γ := fun t : ℝ ↦ exp (t • -x))
    (ξ := fun _ ↦ -x) (η := η) (a := 0) (b := s)
    (h.continuous.comp (by fun_prop)).continuousOn (fun t _ ↦ h.hasLogDerivAt_smul (-x) t)
    hηc.continuousOn (fun t _ ↦ ?_) (by simp [η, h.exp_zero, AdAction_one]) s ⟨hs, le_rfl⟩
  · exact sub_eq_zero.mp key
  · have hd := (h.hasDirDerivAt_AdAction_exp x y t).sub (hasDirDerivAt_const_curve y t)
    rw [sub_zero] at hd
    convert hd using 1
    change lieE G (η t) (-x) = _
    rw [lieE_swap, lieE_neg_left, neg_neg, lieE_sub_right, hxy, sub_zero]

include h in
/-- **`Ad(e^{s x}) y = y` when `[x, y] = 0`**, by the uniqueness of solutions of `η' = [η, ξ]`
([GN26, Lemma 6.1.7]). -/
theorem AdAction_exp_of_lieE_eq_zero {x y : E} (hxy : lieE G x y = 0) (s : ℝ) :
    AdAction (exp (s • x), y) = y := by
  rcases le_total 0 s with hs | hs
  · exact h.AdAction_exp_of_lieE_eq_zero_aux hxy hs
  · have := h.AdAction_exp_of_lieE_eq_zero_aux (x := -x) (y := y)
      (by rw [lieE_neg_left, hxy, neg_zero]) (neg_nonneg.mpr hs)
    rwa [neg_smul_neg] at this

include h in
/-- **`e^{x + y} = e^x e^y` when `[x, y] = 0`**: both `t ↦ e^{t(x + y)}` and `t ↦ e^{t x} e^{t y}`
have logarithmic derivative `x + y`. -/
theorem exp_add_of_lieE_eq_zero {x y : E} (hxy : lieE G x y = 0) :
    exp (x + y) = exp x * exp y := by
  have := isTopologicalGroup E G
  have hyx : lieE G y x = 0 := by rw [lieE_swap, hxy, neg_zero]
  have h2 : ∀ t : ℝ, HasLogDerivAt E (fun s : ℝ ↦ exp (s • x) * exp (s • y)) (x + y) t := by
    intro t
    have := (h.hasLogDerivAt_smul x t).mul (h.hasLogDerivAt_smul y t)
    rwa [← h.exp_neg, ← neg_smul, h.AdAction_exp_of_lieE_eq_zero hyx] at this
  have key := eq_of_hasLogDerivAt (fun t ↦ h.hasLogDerivAt_smul (x + y) t) h2 (t₀ := 0)
    (by simp [h.exp_zero])
  simpa using congrFun key 1

end IsExp

/-! ### Strict convexity -/

/-- A Finsler seminorm is **strictly convex** if `ν(x + y) = ν(x) + ν(y)` only when `x` and `y`
lie on the same ray. -/
def IsStrictlyConvex (ν : FinslerSeminorm E) : Prop :=
  ∀ x y : E, ν (x + y) = ν x + ν y → SameRay ℝ x y

namespace IsExpBall

variable {ν : FinslerSeminorm E} {exp : E → G} {log : G → E} {R : ℝ}
  (hB : IsExpBall E ν exp log R)

include hB in
/-- **[Lar19, Corollary 4.12]**: `d(1, e^z) = |z|` for `|z| ≤ R`. The case `|z| = R` follows from
`d(1, e^{t z}) = t |z|` for `t < 1` and the continuity of the distance. -/
theorem dist_exp_of_le (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {z : E} (hz : ν z ≤ R) :
    (leftFinsler ν).dist 1 (exp z) = ENNReal.ofReal (ν z) := by
  rcases hz.lt_or_eq with hlt | heq
  · exact hB.dist_exp hexp hν hlt
  set f : ℝ → ℝ≥0∞ := fun t ↦ (leftFinsler ν).dist 1 (exp (t • z))
  have hf : Continuous f := (leftFinsler ν).continuous_dist.comp
    (continuous_const.prodMk (hexp.continuous.comp (by fun_prop)))
  have h1 : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (t * ν z)) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (1 * ν z))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_id.mul continuous_const)).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have hR := hB.pos
  have h3 : f =ᶠ[𝓝[<] 1] fun t ↦ ENNReal.ofReal (t * ν z) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    simp only [f]
    rw [hB.dist_exp hexp hν (by rw [ν.smul_eq ht.1.le, heq]; nlinarith [ht.2]),
      ν.smul_eq ht.1.le]
  have := tendsto_nhds_unique h1 (h2.congr' h3.symm)
  simpa [f] using this

include hB in
/-- **[Lar19, Theorem 4.15], local form**: if `ν` is strictly convex, a short `C¹` path `γ` from
`1`, of length `0 < L < R`, is the reparametrization `γ(t) = exp((L(γ|[a, t]) / L) z)` of the
segment generated by `z = log γ(b)`. -/
theorem eq_exp_smul_of_short (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hsc : IsStrictlyConvex ν) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (h1 : γ a = 1)
    (hshort : (leftFinsler ν).dist 1 (γ b) = ENNReal.ofReal ((leftFinsler ν).length γ a b))
    (hlt : (leftFinsler ν).length γ a b < R) (hpos : 0 < (leftFinsler ν).length γ a b) :
    ∀ t ∈ Icc a b, γ t = exp (((leftFinsler ν).length γ a t / (leftFinsler ν).length γ a b) •
      log (γ b)) := by
  intro t ht
  set L := (leftFinsler ν).length γ a b
  set Lat := (leftFinsler ν).length γ a t
  set Ltb := (leftFinsler ν).length γ t b
  have hadd : L = Lat + Ltb := by
    have := (leftFinsler ν).toFinslerLengthStructure.length_add hγ a t b
    simp only [L, Lat, Ltb, FinslerMetric.length]
    linarith
  have hLat0 : 0 ≤ Lat := (leftFinsler ν).toFinslerLengthStructure.length_nonneg γ ht.1
  have hLtb0 : 0 ≤ Ltb := (leftFinsler ν).toFinslerLengthStructure.length_nonneg γ ht.2
  -- `γ(t) = e^x` with `|x| ≤ L(γ|[a, t])`
  obtain ⟨hγt, hx⟩ := hB.arc_mem hexp hν hγ ht.1 (by rw [h1]; exact hB.one_mem hexp) (by
    rw [h1, hB.log_one hexp, FinslerSeminorm.map_zero, zero_add]; linarith)
  rw [h1, hB.log_one hexp, FinslerSeminorm.map_zero, zero_add] at hx
  set x := log (γ t)
  have hdx : (leftFinsler ν).dist 1 (γ t) = ENNReal.ofReal (ν x) := by
    rw [← hB.dist_exp hexp hν (hB.log_lt hγt), hB.exp_log hγt]
  -- `γ(t)⁻¹ γ(b) = e^y` with `|y| ≤ L(γ|[t, b])`
  set g := (γ t)⁻¹ * γ b
  have hdist_g : (leftFinsler ν).dist (γ t) (γ b) = (leftFinsler ν).dist 1 g := by
    rw [← dist_mul_left ν (γ t) 1 g, mul_one, mul_inv_cancel_left]
  have hdg : (leftFinsler ν).dist 1 g ≤ ENNReal.ofReal Ltb := by
    rw [← hdist_g]
    exact (leftFinsler ν).toFinslerLengthStructure.dist_le hγ ht.2
  have hgV : g ∈ exp '' {v | ν v < R} := hB.mem_of_dist_lt hexp hν
    (hdg.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hB.pos).mpr (by linarith)))
  set y := log g
  have hdy : (leftFinsler ν).dist 1 g = ENNReal.ofReal (ν y) := by
    rw [← hB.dist_exp hexp hν (hB.log_lt hgV), hB.exp_log hgV]
  have hy : ν y ≤ Ltb := by
    rw [hdy] at hdg
    exact (ENNReal.ofReal_le_ofReal_iff hLtb0).mp hdg
  have hxy : exp x * exp y = γ b := by
    rw [hB.exp_log hγt, hB.exp_log hgV, mul_inv_cancel_left]
  -- the triangle inequality is an equality
  have hL1 : L ≤ ν x + ν y := by
    have htri := (leftFinsler ν).toFinslerLengthStructure.dist_triangle 1 (γ t) (γ b)
    change (leftFinsler ν).dist 1 (γ b) ≤ (leftFinsler ν).dist 1 (γ t) +
      (leftFinsler ν).dist (γ t) (γ b) at htri
    rw [hshort, hdx, hdist_g, hdy, ← ENNReal.ofReal_add (ν.nonneg _) (ν.nonneg _)] at htri
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (ν.nonneg _) (ν.nonneg _))).mp htri
  have hxL : ν x = Lat := by linarith
  -- the path `s ↦ e^{-x} e^{s x} e^{s y}` gives `L ≤ |x + y|`
  have hL2 : L ≤ ν (x + y) := by
    have hd := hexp.dist_exp_le_of_isAdInvariant hν (-x) y
    rw [← dist_mul_left ν (exp x), hexp.exp_neg, mul_inv_cancel, hxy, hshort, sub_neg_eq_add,
      add_comm] at hd
    exact (ENNReal.ofReal_le_ofReal_iff (ν.nonneg _)).mp hd
  have hsum : ν (x + y) = ν x + ν y := le_antisymm (ν.add_le x y) (by linarith)
  obtain ⟨c, d, hc, hd, hcd, hxc, hyd⟩ := (hsc x y hsum).exists_eq_smul_add
  -- so `γ(b) = e^{x + y}` and `x = (L(γ|[a, t]) / L) (x + y)`
  have hb : γ b = exp (x + y) := by
    calc γ b = exp x * exp y := hxy.symm
      _ = exp (c • (x + y)) * exp (d • (x + y)) := by rw [← hxc, ← hyd]
      _ = exp (x + y) := by rw [← hexp.map_add_smul, hcd, one_smul]
  have hlogb : log (γ b) = x + y := by
    rw [hb, hB.log_exp _ (by linarith)]
  have hc' : c = Lat / L := by
    have : ν x = c * ν (x + y) := by
      conv_lhs => rw [hxc]
      exact ν.smul_eq hc _
    have hL : ν (x + y) = L := by linarith
    rw [eq_div_iff hpos.ne', ← hxL, this, hL]
  rw [hlogb, ← hc', ← hxc, hB.exp_log hγt]

include hB in
/-- **The EMD property, equality for commuting elements** ([Lar19, Theorem 4.17(1)]): if
`[v, w] = 0` and `|w - v| ≤ R`, then `d(e^v, e^w) = |w - v|`. -/
theorem dist_exp_exp_of_lieE_eq_zero (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {v w : E}
    (hvw : lieE G v w = 0) (hR : ν (w - v) ≤ R) :
    (leftFinsler ν).dist (exp v) (exp w) = ENNReal.ofReal (ν (w - v)) := by
  have hw : exp w = exp v * exp (w - v) := by
    rw [← hexp.exp_add_of_lieE_eq_zero (by rw [lieE_sub_right, hvw, lieE_self, sub_zero]),
      add_sub_cancel]
  rw [hw, ← hB.dist_exp_of_le hexp hν hR, ← dist_mul_left ν (exp v) 1, mul_one]

include hB in
/-- **The EMD property, rigidity** ([Lar19, Theorem 4.17(2)]): if `ν` is strictly convex,
`0 < |w - v| < R` and `d(e^v, e^w) = |w - v|`, then `[v, w] = 0`. The path
`β(t) = e^{-t v} e^{t w}` is short, hence equal to `t ↦ e^{t z}` by Theorem 4.15; comparing
logarithmic derivatives, `Ad(e^{-t w})(w - v) = z` for `0 < t < 1`, so `z = w - v` and
`[w, w - v] = 0`. -/
theorem lieE_eq_zero_of_dist_eq (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hsc : IsStrictlyConvex ν) {v w : E} (hpos : 0 < ν (w - v)) (hR : ν (w - v) < R)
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
  have hshort : (leftFinsler ν).dist 1 (β 1) = ENNReal.ofReal ((leftFinsler ν).length β 0 1) := by
    rw [hlen, one_mul, ← heq, hβ1, ← dist_mul_left ν (exp v) 1, mul_one, mul_inv_cancel_left]
  set z := log (β 1)
  have hseg := hB.eq_exp_smul_of_short hexp hν hsc hβ hβ0 hshort (by rw [hlen, one_mul]; exact hR)
    (by rw [hlen, one_mul]; exact hpos)
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1, β t = exp (t • z) := by
    intro t ht
    rw [hseg t ht, hlen, hlen, one_mul, mul_div_cancel_right₀ _ hpos.ne']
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

include hB in
/-- **The BCH contraction property** ([Lar19, Corollary 4.19]): if `e^v e^w ∈ V_R`, then
`|log(e^v e^w)| ≤ |v + w|`. -/
theorem log_mul_le (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {v w : E}
    (hmem : exp v * exp w ∈ exp '' {u | ν u < R}) : ν (log (exp v * exp w)) ≤ ν (v + w) := by
  obtain ⟨z, hz, hzeq⟩ := hmem
  have h1 := hB.dist_exp hexp hν hz
  rw [hzeq, ← dist_mul_left ν (exp (-v)), mul_one, ← mul_assoc, hexp.exp_neg, inv_mul_cancel,
    one_mul] at h1
  have h3 := hexp.dist_exp_le_of_isAdInvariant hν (-v) w
  rw [hexp.exp_neg, h1, sub_neg_eq_add, add_comm] at h3
  rw [← hzeq, hB.log_exp z hz]
  exact (ENNReal.ofReal_le_ofReal_iff (ν.nonneg _)).mp h3

end IsExpBall

end LocallyConvex.LieGroups.MBLieGroup
