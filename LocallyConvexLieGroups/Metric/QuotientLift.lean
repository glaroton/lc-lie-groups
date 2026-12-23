/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientSeminorm
public import LocallyConvexLieGroups.Metric.GlobalUniqueness

/-!
# Almost isometric lifts and the equality of the quotient distances ([Lar19, §3.4])

Let `G` be a Lie group with an exponential map, `K` a subgroup, `𝔨 ⊆ L(G)` a subspace with
`exp(𝔨) ⊆ K`, and `ν` an `Ad(K)`-invariant Finsler seminorm on `L(G)`. On `M = G ⧸ K` we have the
quotient distance `ḋ` of the distance of `ν` (`coDist`), and the distance `d_M` of the quotient
Finsler metric (`pathDist`), which is the quotient distance of the distance of the quotient
seminorm `q(v) = inf {ν(v - z) : z ∈ 𝔨}`; see `LocallyConvexLieGroups.Metric.QuotientSeminorm`.

## Main results

* `MBLieGroup.exists_mem_dist_le_of_reach`: **[Lar19, Theorem 3.25]**, almost isometric lifts:
  a piecewise `C¹` path of `G` from `x` to `y` of `q`-length `L` can be corrected by elements of
  `K` to a path of `ν`-length at most `L + ε`; in terms of distances, `d_ν(x, y k) ≤ L + ε` for
  some `k ∈ K`.
* `MBLieGroup.pathDist_eq_coDist`: **[Lar19, Theorem 3.26(1), (2)]**: `d_M = ḋ`, that is,
  `d_M(gK, hK) = inf_k d_ν(g, h k)`.

## Implementation notes

* [Lar19, Theorem 3.25] corrects a lift `Λ` by a curve `u` of `K` with `u̇ u⁻¹ = -w`, where
  `w` is a polygonal path in `𝔨`, and uses that `K` is a regular Lie group to integrate `w`.
  Here the correction is piecewise: on a short arc, `Λ(t)` is replaced by `Λ(t) exp(-t z)`
  with `z ∈ 𝔨` fixed, whose logarithmic derivative is `Ad(e^{t z})(Λ⁻¹ Λ̇ - z)`. Since paths are
  chains of `C¹` arcs, the pieces need not match at the junctions: the mismatch is an element of
  `K`, absorbed by the right invariance of the distance. Hence the only hypothesis on `K` is
  `exp(𝔨) ⊆ K`; regularity of `K` is not used, and `K` need not be a Lie subgroup.
* The arcs are glued by real induction on the interval (`forall_mem_Icc_of_local`).
* `Ad(K) 𝔨 ⊆ 𝔨` is not needed for the equality of the distances.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-- **A `C¹` curve has a logarithmic derivative**, the left trivialization of its velocity. -/
theorem hasLogDerivAt_leftTriv_velocity {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) (t : ℝ) :
    HasLogDerivAt E γ (leftTriv E (velocity E γ t)) t := by
  have hc : IsCkCurve E 1 ((fun g ↦ (γ t)⁻¹ * g) ∘ γ) :=
    hγ.comp (smoothMBM_mul_left (E := E) (γ t)⁻¹ 1)
  have ht : t ∈ ((fun g ↦ (γ t)⁻¹ * g) ∘ γ) ⁻¹' (chartAt E (1 : G)).source := by
    simp [mem_preimage, mem_chart_source]
  have h := (hc.2 ⟨chartAt E (1 : G), chart_mem_atlas E _⟩).hasDirDerivAt (k := 0) ht (1 : ℝ)
  have h' : HasLogDerivAt E γ _ t := ⟨hγ.1.continuousAt, h⟩
  rw [leftTriv_velocity hγ h']
  exact h'

/-- The logarithmic derivative of a `C¹` curve is continuous. -/
theorem continuous_leftTriv_velocity {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) :
    Continuous fun t ↦ leftTriv E (velocity E γ t) :=
  (continuous_leftTriv (E := E) (G := G)).comp (continuous_velocity hγ)

variable {exp : E → G} {ν : FinslerSeminorm E} {𝔨 : Submodule ℝ E} {K : Subgroup G}

/-- **Correction of an arc by a one-parameter group of `K`.** For `z ∈ 𝔨`, the curve
`t ↦ γ(t) exp(-t z)` has speed `ν(γ⁻¹ γ̇ - z)`; hence `γ(u)` can be moved inside its coset to
distance at most `∫ₛᵘ ν(γ⁻¹ γ̇ - z)` from `γ(s)`. -/
theorem exists_mem_dist_le_integral_sub (hexp : IsExp E exp) (hν : IsAdInvariantOn K ν)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {z : E} (hz : z ∈ 𝔨)
    {s u : ℝ} (hsu : s ≤ u) :
    ∃ k ∈ K, (leftFinsler ν).dist (γ s) (γ u * k) ≤
      ENNReal.ofReal (∫ r in s..u, ν (leftTriv E (velocity E γ r) - z)) := by
  have hc₂ : IsCkCurve E 1 (fun r : ℝ ↦ exp (r • -z)) :=
    (isCkCurve_self (by simpa using contDiffMBOn_affine (0 : E) (-z))).comp (hexp.smooth 1)
  have hc : IsCkCurve E 1 (fun r : ℝ ↦ γ r * exp (r • -z)) :=
    (hγ.prodMk hc₂).comp (smoothMBM_mul (E := E) (G := G) 1)
  have hmem : ∀ r : ℝ, exp (r • -z) ∈ K := fun r ↦ hK _ (𝔨.smul_mem r (𝔨.neg_mem hz))
  have hδ : ∀ r, HasLogDerivAt E (fun r : ℝ ↦ γ r * exp (r • -z))
      (AdAction ((exp (r • -z))⁻¹, leftTriv E (velocity E γ r)) + -z) r := fun r ↦
    (hasLogDerivAt_leftTriv_velocity hγ r).mul (hexp.hasLogDerivAt_smul (-z) r)
  have hval : ∀ r, ν (AdAction ((exp (r • -z))⁻¹, leftTriv E (velocity E γ r)) + -z) =
      ν (leftTriv E (velocity E γ r) - z) := fun r ↦ by
    have hg : (exp (r • -z))⁻¹ = exp (r • z) := by rw [smul_neg, hexp.exp_neg, inv_inv]
    have hw : AdAction (exp (r • z), z) = z := hexp.AdAction_exp_self z r
    have hadd := AdAction_add (exp (r • z)) (leftTriv E (velocity E γ r) - z) z
    rw [sub_add_cancel, hw] at hadd
    rw [hg, hadd, add_neg_cancel_right]
    exact hν _ (hK _ (𝔨.smul_mem r hz)) _
  have hlen : (leftFinsler ν).length (fun r : ℝ ↦ γ r * exp (r • -z)) s u =
      ∫ r in s..u, ν (leftTriv E (velocity E γ r) - z) := by
    rw [length_eq_integral ν hc hδ s u]
    exact intervalIntegral.integral_congr fun r _ ↦ hval r
  have hd : (leftFinsler ν).dist (γ s * exp (s • -z)) (γ u * exp (u • -z)) ≤
      ENNReal.ofReal ((leftFinsler ν).length (fun r : ℝ ↦ γ r * exp (r • -z)) s u) :=
    FinslerLengthStructure.dist_le _ hc hsu
  refine ⟨exp (u • -z) * (exp (s • -z))⁻¹, K.mul_mem (hmem u) (K.inv_mem (hmem s)), ?_⟩
  rw [← hν.dist_mul_right (hmem s), ← hlen]
  simpa [mul_assoc] using hd

/-- **[Lar19, Theorem 3.25] on a `C¹` arc**: `γ(b)` can be moved inside its coset to distance at
most `∫ₐᵇ (q(γ⁻¹ γ̇) + ε)` from `γ(a)`, where `q` is the quotient seminorm. -/
theorem exists_mem_dist_le_integral_quotSeminorm (hexp : IsExp E exp)
    (hν : IsAdInvariantOn K ν) (hK : ∀ z ∈ 𝔨, exp z ∈ K) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ)
    {a b : ℝ} (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ∈ K, (leftFinsler ν).dist (γ a) (γ b * k) ≤
      ENNReal.ofReal (∫ r in a..b, (quotSeminorm ν 𝔨 (leftTriv E (velocity E γ r)) + ε)) := by
  set ξ : ℝ → E := fun r ↦ leftTriv E (velocity E γ r) with hξdef
  have hξ : Continuous ξ := continuous_leftTriv_velocity hγ
  set g : ℝ → ℝ := fun r ↦ quotSeminorm ν 𝔨 (ξ r) + ε with hgdef
  have hg : Continuous g := ((quotSeminorm ν 𝔨).continuous.comp hξ).add continuous_const
  have hg0 : ∀ r, 0 ≤ g r := fun r ↦ add_nonneg ((quotSeminorm ν 𝔨).nonneg _) hε.le
  have hI0 : ∀ {s u : ℝ}, s ≤ u → 0 ≤ ∫ r in s..u, g r := fun hsu ↦
    intervalIntegral.integral_nonneg hsu fun r _ ↦ hg0 r
  let P : ℝ → Prop := fun u ↦ ∃ k ∈ K, (leftFinsler ν).dist (γ a) (γ u * k) ≤
    ENNReal.ofReal (∫ r in a..u, g r)
  have ha : P a := ⟨1, K.one_mem, by
    rw [mul_one]
    exact ((leftFinsler (G := G) ν).toFinslerLengthStructure.dist_self _).trans_le bot_le⟩
  refine forall_mem_Icc_of_local (P := P) ha (fun t _ ↦ ?_) b ⟨hab, le_rfl⟩
  -- a vector of `𝔨` almost realizing the quotient seminorm at `t`
  obtain ⟨z, hzlt⟩ := exists_lt_of_ciInf_lt
    (show (⨅ z : 𝔨, ν (ξ t - z)) < quotSeminorm ν 𝔨 (ξ t) + ε from lt_add_of_pos_right _ hε)
  have hf : Continuous fun r ↦ g r - ν (ξ r - z) :=
    hg.sub (ν.continuous.comp (hξ.sub continuous_const))
  have hpos : ∀ᶠ r in 𝓝 t, 0 < g r - ν (ξ r - z) :=
    hf.continuousAt.eventually (lt_mem_nhds (by simpa [hgdef] using sub_pos.2 hzlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpos
  refine ⟨δ, hδ, fun s hs u _ hts hsu hut ⟨k, hk, hkd⟩ ↦ ?_⟩
  obtain ⟨k', hk', hk'd⟩ := exists_mem_dist_le_integral_sub hexp hν hK hγ z.2 hsu
  have hmono : ∫ r in s..u, ν (ξ r - z) ≤ ∫ r in s..u, g r :=
    intervalIntegral.integral_mono_on hsu
      ((ν.continuous.comp (hξ.sub continuous_const)).intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) fun r hr ↦ by
        have := hball (y := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
        linarith
  refine ⟨k' * k, K.mul_mem hk' hk, ?_⟩
  calc (leftFinsler ν).dist (γ a) (γ u * (k' * k))
      ≤ (leftFinsler ν).dist (γ a) (γ s * k) + (leftFinsler ν).dist (γ s * k) (γ u * (k' * k)) :=
        (leftFinsler (G := G) ν).toFinslerLengthStructure.dist_triangle _ _ _
    _ = (leftFinsler ν).dist (γ a) (γ s * k) + (leftFinsler ν).dist (γ s) (γ u * k') := by
        rw [← mul_assoc, hν.dist_mul_right hk]
    _ ≤ ENNReal.ofReal (∫ r in a..s, g r) + ENNReal.ofReal (∫ r in s..u, g r) :=
        add_le_add hkd (hk'd.trans (ENNReal.ofReal_le_ofReal hmono))
    _ = ENNReal.ofReal (∫ r in a..u, g r) := by
        rw [← ENNReal.ofReal_add (hI0 hs.1) (hI0 hsu),
          intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
            (hg.intervalIntegrable _ _)]

/-- **[Lar19, Theorem 3.25], almost isometric lifts**: if `y` is reached from `x` by a piecewise
`C¹` path of length `L` for the quotient seminorm, then for every `ε > 0` there is `k ∈ K` with
`d_ν(x, y k) ≤ L + ε`. -/
theorem exists_mem_dist_le_of_reach (hexp : IsExp E exp) (hν : IsAdInvariantOn K ν)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) {x y : G} {L : ℝ}
    (h : (leftFinsler (G := G) (quotSeminorm ν 𝔨)).toFinslerLengthStructure.Reach x y L) :
    ∀ {ε : ℝ}, 0 < ε → ∃ k ∈ K, (leftFinsler ν).dist x (y * k) ≤ ENNReal.ofReal (L + ε) := by
  induction h with
  | refl x =>
    intro ε hε
    exact ⟨1, K.one_mem, by
      rw [mul_one]
      exact ((leftFinsler (G := G) ν).toFinslerLengthStructure.dist_self _).trans_le bot_le⟩
  | @cons γ a b y L hγ hab hreach ih =>
    intro ε hε
    obtain ⟨k₂, hk₂, hd₂⟩ := ih (half_pos hε)
    have hε' : 0 < ε / (2 * (b - a + 1)) := div_pos hε (by nlinarith)
    obtain ⟨k₁, hk₁, hd₁⟩ :=
      exists_mem_dist_le_integral_quotSeminorm (𝔨 := 𝔨) hexp hν hK hγ hab hε'
    have hq : Continuous fun r ↦ quotSeminorm ν 𝔨 (leftTriv E (velocity E γ r)) :=
      (quotSeminorm ν 𝔨).continuous.comp (continuous_leftTriv_velocity hγ)
    have hint : ∫ r in a..b, (quotSeminorm ν 𝔨 (leftTriv E (velocity E γ r)) +
        ε / (2 * (b - a + 1))) =
        (leftFinsler (quotSeminorm ν 𝔨)).length γ a b + (b - a) * (ε / (2 * (b - a + 1))) := by
      rw [intervalIntegral.integral_add (hq.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
        length_eq_integral (quotSeminorm ν 𝔨) hγ
          (fun r ↦ hasLogDerivAt_leftTriv_velocity hγ r) a b]
    have hsmall : (b - a) * (ε / (2 * (b - a + 1))) ≤ ε / 2 := by
      have hpos : 0 < 2 * (b - a + 1) := by nlinarith
      rw [mul_div_assoc', div_le_div_iff₀ hpos two_pos]
      nlinarith
    have hLq := (leftFinsler (G := G) (quotSeminorm ν 𝔨)).toFinslerLengthStructure.length_nonneg
      γ hab
    have hL := hreach.nonneg
    refine ⟨k₂ * k₁, K.mul_mem hk₂ hk₁, ?_⟩
    calc (leftFinsler ν).dist (γ a) (y * (k₂ * k₁))
        ≤ (leftFinsler ν).dist (γ a) (γ b * k₁) +
            (leftFinsler ν).dist (γ b * k₁) (y * (k₂ * k₁)) :=
          (leftFinsler (G := G) ν).toFinslerLengthStructure.dist_triangle _ _ _
      _ = (leftFinsler ν).dist (γ a) (γ b * k₁) + (leftFinsler ν).dist (γ b) (y * k₂) := by
          rw [← mul_assoc, hν.dist_mul_right hk₁]
      _ ≤ ENNReal.ofReal ((leftFinsler (quotSeminorm ν 𝔨)).length γ a b + ε / 2) +
            ENNReal.ofReal (L + ε / 2) := by
          refine add_le_add (hd₁.trans (ENNReal.ofReal_le_ofReal ?_)) hd₂
          rw [hint]; linarith
      _ = ENNReal.ofReal ((leftFinsler (quotSeminorm ν 𝔨)).length γ a b + L + ε) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

/-- **[Lar19, Theorem 3.26(1), (2)]**: the distance of the quotient Finsler metric on
`M = G ⧸ K` is the quotient distance, `d_M = ḋ`. -/
theorem pathDist_eq_coDist (hexp : IsExp E exp) (hν : IsAdInvariantOn K ν)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) (x y : G ⧸ K) : pathDist ν 𝔨 K x y = coDist ν K x y := by
  refine le_antisymm (pathDist_le_coDist x y) ?_
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H h => ?_
  rw [pathDist, quotDist_mk]
  refine le_iInf₂ fun k₁ k₂ ↦ le_iInf fun L ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨k, hk, hd⟩ := exists_mem_dist_le_of_reach hexp hν hK L.2 (ε := ε) (by exact_mod_cast hε)
  have e₁ : ((g * k₁ : G) : G ⧸ K) = g := QuotientGroup.mk_mul_of_mem g k₁.2
  have e₂ : ((h * k₂ * k : G) : G ⧸ K) = h := by
    rw [mul_assoc]; exact QuotientGroup.mk_mul_of_mem h (K.mul_mem k₂.2 hk)
  calc coDist ν K (g : G ⧸ K) (h : G ⧸ K)
      = quotDist (leftFinsler (G := G) ν).dist K ((g * k₁ : G) : G ⧸ K)
          ((h * k₂ * k : G) : G ⧸ K) := by rw [e₁, e₂]; rfl
    _ ≤ (leftFinsler ν).dist (g * k₁) (h * k₂ * k) := hν.isRightInvariantDist.quotDist_mk_le _ _
    _ ≤ ENNReal.ofReal (L.1 + ε) := hd
    _ = ENNReal.ofReal L.1 + ε := by
        rw [ENNReal.ofReal_add L.2.nonneg ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **[Lar19, Theorem 3.26(2)]**: `d_M(gK, hK) = inf_k d_ν(g, h k)`. -/
theorem pathDist_mk (hexp : IsExp E exp) (hν : IsAdInvariantOn K ν)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) (g h : G) :
    pathDist ν 𝔨 K (g : G ⧸ K) (h : G ⧸ K) = ⨅ k : K, (leftFinsler ν).dist g (h * k) := by
  rw [pathDist_eq_coDist hexp hν hK]
  exact hν.isRightInvariantDist.quotDist_mk_eq_iInf_right g h

end LocallyConvex.LieGroups.MBLieGroup
