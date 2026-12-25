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
`exp(𝔨) ⊆ K`, and `μ` an L-uniform Finsler metric on `G` that is right invariant for `K`
([Lar19, Definition 3.6]). On `M = G ⧸ K` we have the quotient distance `ḋ` of the distance of
`μ`, and the distance `d_M` of the quotient Finsler metric, which is the quotient distance of
the distance of the quotient length structure of `μ`; see
`LocallyConvexLieGroups.Metric.QuotientSeminorm`.

Each result is proved for `μ`, and then stated for the left invariant metric of an
`Ad(K)`-invariant Finsler seminorm `ν` on `L(G)`, where `ḋ` is `coDist ν K`, `d_M` is
`pathDist ν 𝔨 K` and the quotient Finsler metric is the left invariant metric of the quotient
seminorm `q(v) = inf {ν(v - z) : z ∈ 𝔨}`.

## Main results

* `MBLieGroup.IsRightInvariantOn.exists_mem_dist_le_of_reach`: **[Lar19, Theorem 3.25]**, almost
  isometric lifts: a piecewise `C¹` path of `G` from `x` to `y` of length `ℓ` for the quotient
  Finsler metric can be corrected by elements of `K` to a path of `μ`-length at most `ℓ + ε`; in
  terms of distances, `d_μ(x, y k) ≤ ℓ + ε` for some `k ∈ K`.
  Left invariant case: `MBLieGroup.exists_mem_dist_le_of_reach`.
* `MBLieGroup.IsRightInvariantOn.quotDist_quotLengthStructure_eq`,
  `quotDist_quotLengthStructure_mk`: **[Lar19, Theorem 3.26(1), (2)]**: `d_M = ḋ`, that is,
  `d_M(gK, hK) = inf_k d_μ(g, h k)`. Left invariant case: `MBLieGroup.pathDist_eq_coDist`,
  `MBLieGroup.pathDist_mk`.
* `MBLieGroup.IsRightInvariantOn.eq_of_quotDist_quotLengthStructure_eq_zero`,
  `isForwardComplete_quotDist_quotLengthStructure`: **[Lar19, Theorem 3.26(3), (4)]**: `d_M`
  separates points if the cosets of `K` are closed for `d_μ`, and `(M, d_M)` is forward complete
  if `(G, d_μ)` is. Left invariant case: `MBLieGroup.eq_of_pathDist_eq_zero`,
  `MBLieGroup.isForwardComplete_pathDist`, and `MBLieGroup.completeSpace_pathDist` for a
  reversible `ν`.
* `MBLieGroup.IsLUniform.quotDist_quotLengthStructure_smul_le`: **[Lar19, Remark 3.21]**:
  `d_M(h x, h y) ≤ L(h) d_M(x, y)`.
* `MBLieGroup.IsMinimalTangent`, `MBLieGroup.IsMinimalVector`: **[Lar19, Definition 3.27]**,
  minimal vectors, in `TG` and in `L(G)`.
* `MBLieGroup.IsRightInvariantOn.length_eq_iInf_dist_iff`: **[Lar19, Theorem 3.29]**: a `C¹` arc
  `Γ` of `G` realizes the distance to the coset of its endpoint if and only if its projection is
  short in `M` and `Γ` is an isometric lift. Left invariant case:
  `MBLieGroup.length_eq_iInf_dist_iff`.
* `MBLieGroup.ChainLengths.eq_iInf_dist_iff`: **[Lar19, Theorem 3.29]** for piecewise `C¹` paths.
* `MBLieGroup.IsMinimalVector.length_exp_eq`: `t ↦ exp(t v)` is an isometric lift, for a minimal
  vector `v` and a left invariant metric.
* `MBLieGroup.IsLUniform.isMinimalTangent_of_length_eq`, `IsLUniform.length_eq_of_subinterval`,
  `IsRightInvariantOn.length_eq_iInf_dist_of_subinterval`: **[Lar19, Remark 3.30]**. Left
  invariant case: `MBLieGroup.isMinimalVector_of_length_eq`, `MBLieGroup.length_eq_of_subinterval`,
  `MBLieGroup.length_eq_iInf_dist_of_subinterval`.

## Infinite-dimensional and asymmetric subtleties

* In [Lar19, Theorem 3.26(3)] the hypothesis is that `d_μ` is a metric. What the proof uses is
  that `inf_k d_μ(g, h k) = 0` forces `g ∈ h K` ([Lar19, Remark 3.10]), which is the hypothesis
  here: `K` closed in the manifold topology does not give it, since the topology of `d_μ` may be
  strictly coarser.
* Completeness without symmetry is **forward completeness** (`IsForwardComplete`): forward
  Cauchy sequences, `d(uₙ, uₘ) < ε` for large `n ≤ m`, converge in the sense `d(uₙ, x) → 0`.
  For a reversible left invariant metric, the statement with the uniform structure of the
  distance is `completeSpace_pathDist`.
* The function `L` of an L-uniform metric is only upper semicontinuous, with `L(1) = 1`; it is
  used through `limsup_{g → 1} L(g) ≤ 1`. In [Lar19, Remark 3.21] the bound needs `0 < L(h)`.
* [Lar19, Theorem 3.29] is stated for a single `C¹` arc (`length_eq_iInf_dist_iff`) and for a
  piecewise `C¹` path (`ChainLengths.eq_iInf_dist_iff`). A piecewise `C¹` path is a chain of
  `C¹` arcs, with no parametrization on a single interval; `ChainLengths` records its length and
  the length of its projection.
* [Lar19, Theorem 3.26(5)] needs the manifold structure of `M` and is not in this file.

## Implementation notes

* [Lar19, Theorem 3.25] corrects a lift `Λ` by a curve `u` of `K` with `u̇ u⁻¹ = -w`, where
  `w` is a polygonal path in `𝔨`, and uses that `K` is a regular Lie group to integrate `w`.
  Here the correction is piecewise: on a short arc, `Λ(t)` is replaced by `Λ(t) exp(-t z)`
  with `z ∈ 𝔨` fixed, whose logarithmic derivative is `Ad(e^{t z})(Λ⁻¹ Λ̇ - z)`; by the right
  invariance of `μ` for `K`, its speed is `|Λ̇ - Λ z|_Λ`. Since paths are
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

/-! ### Almost isometric lifts for a metric that is right invariant for `K` -/

namespace IsRightInvariantOn

variable {μ : FinslerMetric E G} {L : G → ℝ} (hμ : IsRightInvariantOn K μ)

include hμ

/-- **Speed of the correction of a curve by a one-parameter group of `K`.** For `z ∈ 𝔨`, the
curve `r ↦ γ(r) exp(-r z)` has speed `|γ̇ - γ z|_γ`. -/
theorem apply_velocity_mul_exp (hexp : IsExp E exp) (hK : ∀ z ∈ 𝔨, exp z ∈ K) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {z : E} (hz : z ∈ 𝔨) (r : ℝ) :
    μ.toFun (velocity E (fun r : ℝ ↦ γ r * exp (r • -z)) r) =
      trivSeminorm μ (γ r) (leftTriv E (velocity E γ r) - z) := by
  have hc₂ : IsCkCurve E 1 (fun r : ℝ ↦ exp (r • -z)) :=
    (isCkCurve_self (by simpa using contDiffMBOn_affine (0 : E) (-z))).comp (hexp.smooth 1)
  have hc : IsCkCurve E 1 (fun r : ℝ ↦ γ r * exp (r • -z)) :=
    (hγ.prodMk hc₂).comp (smoothMBM_mul (E := E) (G := G) 1)
  have hmem : exp (r • -z) ∈ K := hK _ (𝔨.smul_mem r (𝔨.neg_mem hz))
  have hlt : leftTriv E (velocity E (fun r : ℝ ↦ γ r * exp (r • -z)) r) =
      AdAction ((exp (r • -z))⁻¹, leftTriv E (velocity E γ r)) + -z :=
    leftTriv_velocity hc
      ((hasLogDerivAt_leftTriv_velocity hγ r).mul (hexp.hasLogDerivAt_smul (-z) r))
  have hw : AdAction ((exp (r • -z))⁻¹, z) = z := by
    have hg : (exp (r • -z))⁻¹ = exp (r • z) := by rw [smul_neg, hexp.exp_neg, inv_inv]
    rw [hg]
    exact hexp.AdAction_exp_self z r
  have hsub : AdAction ((exp (r • -z))⁻¹, leftTriv E (velocity E γ r)) + -z =
      AdAction ((exp (r • -z))⁻¹, leftTriv E (velocity E γ r) - z) := by
    have e : AdAction ((exp (r • -z))⁻¹, leftTriv E (velocity E γ r) - z) =
        AdAction ((exp (r • -z))⁻¹, leftTriv E (velocity E γ r)) -
          AdAction ((exp (r • -z))⁻¹, z) := by
      simp only [AdAction, map_sub]
    rw [e, hw, sub_eq_add_neg]
  rw [← trivSeminorm_leftTriv μ (velocity E (fun r : ℝ ↦ γ r * exp (r • -z)) r)]
  change trivSeminorm μ (γ r * exp (r • -z)) _ = _
  rw [hlt, hsub]
  exact hμ.trivSeminorm_mul hmem (γ r) _

/-- `r ↦ |γ̇ - γ z|_γ` is continuous, for `z ∈ 𝔨`: it is the speed of a `C¹` curve. -/
theorem continuous_trivSeminorm_velocity_sub (hexp : IsExp E exp) (hK : ∀ z ∈ 𝔨, exp z ∈ K)
    {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {z : E} (hz : z ∈ 𝔨) :
    Continuous fun r ↦ trivSeminorm μ (γ r) (leftTriv E (velocity E γ r) - z) := by
  have hc₂ : IsCkCurve E 1 (fun r : ℝ ↦ exp (r • -z)) :=
    (isCkCurve_self (by simpa using contDiffMBOn_affine (0 : E) (-z))).comp (hexp.smooth 1)
  have hc : IsCkCurve E 1 (fun r : ℝ ↦ γ r * exp (r • -z)) :=
    (hγ.prodMk hc₂).comp (smoothMBM_mul (E := E) (G := G) 1)
  exact (μ.toFinslerLengthStructure.continuous_velocity hc).congr
    fun r ↦ hμ.apply_velocity_mul_exp hexp hK hγ hz r

/-- **Correction of an arc by a one-parameter group of `K`.** For `z ∈ 𝔨`, the curve
`t ↦ γ(t) exp(-t z)` has speed `|γ̇ - γ z|_γ`; hence `γ(u)` can be moved inside its coset to
distance at most `∫ₛᵘ |γ̇ - γ z|_γ` from `γ(s)`. -/
theorem exists_mem_dist_le_integral_sub (hexp : IsExp E exp) (hK : ∀ z ∈ 𝔨, exp z ∈ K)
    {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {z : E} (hz : z ∈ 𝔨) {s u : ℝ} (hsu : s ≤ u) :
    ∃ k ∈ K, μ.dist (γ s) (γ u * k) ≤
      ENNReal.ofReal (∫ r in s..u, trivSeminorm μ (γ r) (leftTriv E (velocity E γ r) - z)) := by
  have hc₂ : IsCkCurve E 1 (fun r : ℝ ↦ exp (r • -z)) :=
    (isCkCurve_self (by simpa using contDiffMBOn_affine (0 : E) (-z))).comp (hexp.smooth 1)
  have hc : IsCkCurve E 1 (fun r : ℝ ↦ γ r * exp (r • -z)) :=
    (hγ.prodMk hc₂).comp (smoothMBM_mul (E := E) (G := G) 1)
  have hmem : ∀ r : ℝ, exp (r • -z) ∈ K := fun r ↦ hK _ (𝔨.smul_mem r (𝔨.neg_mem hz))
  have hlen : μ.toFinslerLengthStructure.length (fun r : ℝ ↦ γ r * exp (r • -z)) s u =
      ∫ r in s..u, trivSeminorm μ (γ r) (leftTriv E (velocity E γ r) - z) :=
    intervalIntegral.integral_congr fun r _ ↦ hμ.apply_velocity_mul_exp hexp hK hγ hz r
  have hd : μ.dist (γ s * exp (s • -z)) (γ u * exp (u • -z)) ≤
      ENNReal.ofReal (μ.toFinslerLengthStructure.length (fun r : ℝ ↦ γ r * exp (r • -z)) s u) :=
    FinslerLengthStructure.dist_le _ hc hsu
  refine ⟨exp (u • -z) * (exp (s • -z))⁻¹, K.mul_mem (hmem u) (K.inv_mem (hmem s)), ?_⟩
  rw [← hμ.dist_mul_right (hmem s), ← hlen]
  simpa [mul_assoc] using hd

/-- **[Lar19, Theorem 3.25] on a `C¹` arc**: `γ(b)` can be moved inside its coset to distance at
most `∫ₐᵇ (μ̄(γ̇) + ε)` from `γ(a)`, where `μ̄` is the quotient Finsler metric. -/
theorem exists_mem_dist_le_integral_quotField (hexp : IsExp E exp) (hL : IsLUniform μ L)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k ∈ K, μ.dist (γ a) (γ b * k) ≤
      ENNReal.ofReal (∫ r in a..b, ((quotField μ 𝔨).toFun (velocity E γ r) + ε)) := by
  set ξ : ℝ → E := fun r ↦ leftTriv E (velocity E γ r) with hξdef
  set g : ℝ → ℝ := fun r ↦ (quotField μ 𝔨).toFun (velocity E γ r) + ε with hgdef
  have hg : Continuous g := (hL.continuous_quotField_velocity 𝔨 hγ).add continuous_const
  have hg0 : ∀ r, 0 ≤ g r := fun r ↦ add_nonneg ((quotField μ 𝔨).nonneg' _) hε.le
  have hI0 : ∀ {s u : ℝ}, s ≤ u → 0 ≤ ∫ r in s..u, g r := fun hsu ↦
    intervalIntegral.integral_nonneg hsu fun r _ ↦ hg0 r
  let P : ℝ → Prop := fun u ↦ ∃ k ∈ K, μ.dist (γ a) (γ u * k) ≤
    ENNReal.ofReal (∫ r in a..u, g r)
  have ha : P a := ⟨1, K.one_mem, by
    rw [mul_one]
    exact (μ.toFinslerLengthStructure.dist_self _).trans_le bot_le⟩
  refine forall_mem_Icc_of_local (P := P) ha (fun t _ ↦ ?_) b ⟨hab, le_rfl⟩
  -- a vector of `𝔨` almost realizing the quotient seminorm at `t`
  obtain ⟨z, hzlt⟩ := exists_lt_of_ciInf_lt
    (show (⨅ z : 𝔨, trivSeminorm μ (γ t) (ξ t - z)) <
      (quotField μ 𝔨).toFun (velocity E γ t) + ε from lt_add_of_pos_right _ hε)
  have hcz : Continuous fun r ↦ trivSeminorm μ (γ r) (ξ r - z) :=
    hμ.continuous_trivSeminorm_velocity_sub hexp hK hγ z.2
  have hf : Continuous fun r ↦ g r - trivSeminorm μ (γ r) (ξ r - z) := hg.sub hcz
  have hpos : ∀ᶠ r in 𝓝 t, 0 < g r - trivSeminorm μ (γ r) (ξ r - z) :=
    hf.continuousAt.eventually (lt_mem_nhds (by simpa [hgdef] using sub_pos.2 hzlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpos
  refine ⟨δ, hδ, fun s hs u _ hts hsu hut ⟨k, hk, hkd⟩ ↦ ?_⟩
  obtain ⟨k', hk', hk'd⟩ := hμ.exists_mem_dist_le_integral_sub hexp hK hγ z.2 hsu
  have hmono : ∫ r in s..u, trivSeminorm μ (γ r) (ξ r - z) ≤ ∫ r in s..u, g r :=
    intervalIntegral.integral_mono_on hsu (hcz.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) fun r hr ↦ by
        have := hball (y := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
        linarith
  refine ⟨k' * k, K.mul_mem hk' hk, ?_⟩
  calc μ.dist (γ a) (γ u * (k' * k))
      ≤ μ.dist (γ a) (γ s * k) + μ.dist (γ s * k) (γ u * (k' * k)) :=
        μ.toFinslerLengthStructure.dist_triangle _ _ _
    _ = μ.dist (γ a) (γ s * k) + μ.dist (γ s) (γ u * k') := by
        rw [← mul_assoc, hμ.dist_mul_right hk]
    _ ≤ ENNReal.ofReal (∫ r in a..s, g r) + ENNReal.ofReal (∫ r in s..u, g r) :=
        add_le_add hkd (hk'd.trans (ENNReal.ofReal_le_ofReal hmono))
    _ = ENNReal.ofReal (∫ r in a..u, g r) := by
        rw [← ENNReal.ofReal_add (hI0 hs.1) (hI0 hsu),
          intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
            (hg.intervalIntegrable _ _)]

/-- **[Lar19, Theorem 3.25], almost isometric lifts**: if `y` is reached from `x` by a piecewise
`C¹` path of length `ℓ` for the quotient Finsler metric, then for every `ε > 0` there is `k ∈ K`
with `d_μ(x, y k) ≤ ℓ + ε`. -/
theorem exists_mem_dist_le_of_reach (hexp : IsExp E exp) (hL : IsLUniform μ L)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) {x y : G} {ℓ : ℝ}
    (h : (quotLengthStructure 𝔨 hL).Reach x y ℓ) :
    ∀ {ε : ℝ}, 0 < ε → ∃ k ∈ K, μ.dist x (y * k) ≤ ENNReal.ofReal (ℓ + ε) := by
  induction h with
  | refl x =>
    intro ε hε
    exact ⟨1, K.one_mem, by
      rw [mul_one]
      exact (μ.toFinslerLengthStructure.dist_self _).trans_le bot_le⟩
  | @cons γ a b y ℓ hγ hab hreach ih =>
    intro ε hε
    obtain ⟨k₂, hk₂, hd₂⟩ := ih (half_pos hε)
    have hε' : 0 < ε / (2 * (b - a + 1)) := div_pos hε (by nlinarith)
    obtain ⟨k₁, hk₁, hd₁⟩ :=
      hμ.exists_mem_dist_le_integral_quotField (𝔨 := 𝔨) hexp hL hK hγ hab hε'
    have hq : Continuous fun r ↦ (quotField μ 𝔨).toFun (velocity E γ r) :=
      hL.continuous_quotField_velocity 𝔨 hγ
    have hint : ∫ r in a..b, ((quotField μ 𝔨).toFun (velocity E γ r) +
        ε / (2 * (b - a + 1))) =
        (quotLengthStructure 𝔨 hL).length γ a b + (b - a) * (ε / (2 * (b - a + 1))) := by
      rw [intervalIntegral.integral_add (hq.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
      rfl
    have hsmall : (b - a) * (ε / (2 * (b - a + 1))) ≤ ε / 2 := by
      have hpos : 0 < 2 * (b - a + 1) := by nlinarith
      rw [mul_div_assoc', div_le_div_iff₀ hpos two_pos]
      nlinarith
    have hLq := (quotLengthStructure 𝔨 hL).length_nonneg γ hab
    have hℓ := hreach.nonneg
    refine ⟨k₂ * k₁, K.mul_mem hk₂ hk₁, ?_⟩
    calc μ.dist (γ a) (y * (k₂ * k₁))
        ≤ μ.dist (γ a) (γ b * k₁) + μ.dist (γ b * k₁) (y * (k₂ * k₁)) :=
          μ.toFinslerLengthStructure.dist_triangle _ _ _
      _ = μ.dist (γ a) (γ b * k₁) + μ.dist (γ b) (y * k₂) := by
          rw [← mul_assoc, hμ.dist_mul_right hk₁]
      _ ≤ ENNReal.ofReal ((quotLengthStructure 𝔨 hL).length γ a b + ε / 2) +
            ENNReal.ofReal (ℓ + ε / 2) := by
          refine add_le_add (hd₁.trans (ENNReal.ofReal_le_ofReal ?_)) hd₂
          rw [hint]; linarith
      _ = ENNReal.ofReal ((quotLengthStructure 𝔨 hL).length γ a b + ℓ + ε) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

/-- **[Lar19, Theorem 3.26(1)]**: for an L-uniform metric `μ` that is right invariant for `K`,
the distance of the quotient Finsler metric on `M = G ⧸ K` is the quotient distance,
`d_M = ḋ`. -/
theorem quotDist_quotLengthStructure_eq (hexp : IsExp E exp) (hL : IsLUniform μ L)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) (x y : G ⧸ K) :
    quotDist (quotLengthStructure 𝔨 hL).dist K x y = quotDist μ.dist K x y := by
  refine le_antisymm (quotDist_quotLengthStructure_le hL K x y) ?_
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H h => ?_
  rw [quotDist_mk (quotLengthStructure 𝔨 hL).dist]
  refine le_iInf₂ fun k₁ k₂ ↦ le_iInf fun ℓ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨k, hk, hd⟩ :=
    hμ.exists_mem_dist_le_of_reach hexp hL hK ℓ.2 (ε := ε) (by exact_mod_cast hε)
  have e₁ : ((g * k₁ : G) : G ⧸ K) = g := QuotientGroup.mk_mul_of_mem g k₁.2
  have e₂ : ((h * k₂ * k : G) : G ⧸ K) = h := by
    rw [mul_assoc]; exact QuotientGroup.mk_mul_of_mem h (K.mul_mem k₂.2 hk)
  calc quotDist μ.dist K (g : G ⧸ K) (h : G ⧸ K)
      = quotDist μ.dist K ((g * k₁ : G) : G ⧸ K) ((h * k₂ * k : G) : G ⧸ K) := by rw [e₁, e₂]
    _ ≤ μ.dist (g * k₁) (h * k₂ * k) := hμ.isRightInvariantDist.quotDist_mk_le _ _
    _ ≤ ENNReal.ofReal (ℓ.1 + ε) := hd
    _ = ENNReal.ofReal ℓ.1 + ε := by
        rw [ENNReal.ofReal_add ℓ.2.nonneg ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **[Lar19, Theorem 3.26(2)]**: `d_M(gK, hK) = inf_k d_μ(g, h k)`. -/
theorem quotDist_quotLengthStructure_mk (hexp : IsExp E exp) (hL : IsLUniform μ L)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) (g h : G) :
    quotDist (quotLengthStructure 𝔨 hL).dist K (g : G ⧸ K) (h : G ⧸ K) =
      ⨅ k : K, μ.dist g (h * k) := by
  rw [hμ.quotDist_quotLengthStructure_eq hexp hL hK]
  exact hμ.isRightInvariantDist.quotDist_mk_eq_iInf_right g h

/-- **[Lar19, Theorem 3.26(3)]**: if the cosets of `K` are closed for the distance of `μ`, in
the sense that `inf_k d_μ(g, h k) = 0` only for `g ∈ h K`, then `d_M` separates points. -/
theorem eq_of_quotDist_quotLengthStructure_eq_zero (hexp : IsExp E exp) (hL : IsLUniform μ L)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K)
    (hclosed : ∀ g h : G, ⨅ k : K, μ.dist g (h * k) = 0 → h⁻¹ * g ∈ K) {x y : G ⧸ K}
    (hxy : quotDist (quotLengthStructure 𝔨 hL).dist K x y = 0) : x = y := by
  rw [hμ.quotDist_quotLengthStructure_eq hexp hL hK] at hxy
  exact hμ.isRightInvariantDist.eq_of_quotDist_eq_zero hclosed hxy

/-- **[Lar19, Theorem 3.26(4)], without symmetry**: if `G` is forward complete for the distance
of `μ`, then `M = G ⧸ K` is forward complete for `d_M`. -/
theorem isForwardComplete_quotDist_quotLengthStructure (hexp : IsExp E exp)
    (hL : IsLUniform μ L) (hK : ∀ z ∈ 𝔨, exp z ∈ K) (hG : IsForwardComplete μ.dist) :
    IsForwardComplete (quotDist (quotLengthStructure 𝔨 hL).dist K) := by
  have e : quotDist (quotLengthStructure 𝔨 hL).dist K = quotDist μ.dist K :=
    funext₂ fun x y ↦ hμ.quotDist_quotLengthStructure_eq hexp hL hK x y
  rw [e]
  exact hμ.isRightInvariantDist.isForwardComplete_quotDist hG

end IsRightInvariantOn

/-- **[Lar19, Remark 3.21]**: for an L-uniform metric, the action of `G` on `M = G ⧸ K` is
Lipschitz for `d_M`: `d_M(h x, h y) ≤ L(h) d_M(x, y)`. -/
theorem IsLUniform.quotDist_quotLengthStructure_smul_le {μ : FinslerMetric E G} {L : G → ℝ}
    (hL : IsLUniform μ L) {h : G} (hh : 0 < L h) (x y : G ⧸ K) :
    quotDist (quotLengthStructure 𝔨 hL).dist K (h • x) (h • y) ≤
      ENNReal.ofReal (L h) * quotDist (quotLengthStructure 𝔨 hL).dist K x y := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H g' => ?_
  change quotDist (quotLengthStructure 𝔨 hL).dist K ((h * g : G) : G ⧸ K)
    ((h * g' : G) : G ⧸ K) ≤ _
  rw [quotDist_mk, quotDist_mk]
  have hne : ENNReal.ofReal (L h) ≠ 0 := by simpa using hh
  simp_rw [ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top]
  refine iInf₂_mono fun k₁ k₂ ↦ ?_
  rw [mul_assoc, mul_assoc]
  exact FinslerLengthStructure.dist_map_le _ _ (smoothMBM_mul_left (E := E) h 1) hh
    (hL.quotField_le h) _ _

/-! ### Left invariant metrics -/

/-- **Correction of an arc by a one-parameter group of `K`**, for a left invariant metric: for
`z ∈ 𝔨`, the curve `t ↦ γ(t) exp(-t z)` has speed `ν(γ⁻¹ γ̇ - z)`. -/
theorem exists_mem_dist_le_integral_sub (hexp : IsExp E exp) (hν : IsAdInvariantOn K ν)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {z : E} (hz : z ∈ 𝔨)
    {s u : ℝ} (hsu : s ≤ u) :
    ∃ k ∈ K, (leftFinsler ν).dist (γ s) (γ u * k) ≤
      ENNReal.ofReal (∫ r in s..u, ν (leftTriv E (velocity E γ r) - z)) := by
  obtain ⟨k, hk, hd⟩ := hν.isRightInvariantOn.exists_mem_dist_le_integral_sub hexp hK hγ hz hsu
  refine ⟨k, hk, hd.trans_eq ?_⟩
  congr 1
  exact intervalIntegral.integral_congr fun r _ ↦ trivSeminorm_leftFinsler ν _ _

/-- **[Lar19, Theorem 3.25], almost isometric lifts**, for a left invariant metric: if `y` is
reached from `x` by a piecewise `C¹` path of length `L` for the quotient seminorm, then for every
`ε > 0` there is `k ∈ K` with `d_ν(x, y k) ≤ L + ε`. -/
theorem exists_mem_dist_le_of_reach (hexp : IsExp E exp) (hν : IsAdInvariantOn K ν)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) {x y : G} {L : ℝ}
    (h : (leftFinsler (G := G) (quotSeminorm ν 𝔨)).toFinslerLengthStructure.Reach x y L)
    {ε : ℝ} (hε : 0 < ε) : ∃ k ∈ K, (leftFinsler ν).dist x (y * k) ≤ ENNReal.ofReal (L + ε) := by
  rw [← quotLengthStructure_leftFinsler] at h
  exact hν.isRightInvariantOn.exists_mem_dist_le_of_reach hexp
    (isLUniform_leftFinsler (G := G) ν) hK h hε

/-- **[Lar19, Theorem 3.26(1), (2)]**: the distance of the quotient Finsler metric on
`M = G ⧸ K` is the quotient distance, `d_M = ḋ`. -/
theorem pathDist_eq_coDist (hexp : IsExp E exp) (hν : IsAdInvariantOn K ν)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) (x y : G ⧸ K) : pathDist ν 𝔨 K x y = coDist ν K x y := by
  rw [pathDist_eq_quotDist_quotLengthStructure]
  exact hν.isRightInvariantOn.quotDist_quotLengthStructure_eq hexp
    (isLUniform_leftFinsler (G := G) ν) hK x y

/-- **[Lar19, Theorem 3.26(2)]**: `d_M(gK, hK) = inf_k d_ν(g, h k)`. -/
theorem pathDist_mk (hexp : IsExp E exp) (hν : IsAdInvariantOn K ν)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) (g h : G) :
    pathDist ν 𝔨 K (g : G ⧸ K) (h : G ⧸ K) = ⨅ k : K, (leftFinsler ν).dist g (h * k) := by
  rw [pathDist_eq_coDist hexp hν hK]
  exact hν.isRightInvariantDist.quotDist_mk_eq_iInf_right g h

/-! ### The quotient distance as a metric ([Lar19, Theorem 3.26(3), (4)]) -/

/-- **[Lar19, Theorem 3.26(3)]**: if the cosets of `K` are closed for the distance of `ν`, in the
sense that `inf_k d_ν(g, h k) = 0` only for `g ∈ h K`, then `d_M` separates points. -/
theorem eq_of_pathDist_eq_zero (hexp : IsExp E exp) (hν : IsAdInvariantOn K ν)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K)
    (hclosed : ∀ g h : G, ⨅ k : K, (leftFinsler ν).dist g (h * k) = 0 → h⁻¹ * g ∈ K)
    {x y : G ⧸ K} (hxy : pathDist ν 𝔨 K x y = 0) : x = y := by
  rw [pathDist_eq_coDist hexp hν hK] at hxy
  exact hν.isRightInvariantDist.eq_of_quotDist_eq_zero hclosed hxy

/-- The distance of a reversible seminorm is symmetric. -/
theorem dist_comm_of_isReversible (hrev : ν.IsReversible) (g h : G) :
    (leftFinsler ν).dist g h = (leftFinsler ν).dist h g :=
  (leftFinsler (G := G) ν).toFinslerLengthStructure.dist_comm
    ((leftFinsler_isReversible_iff (G := G) (ν := ν)).mpr hrev) g h

/-- The extended pseudo-metric structure on `M = G ⧸ K` defined by `d_M`, for a reversible
`ν`. -/
@[reducible] noncomputable def pathPseudoEMetricSpace (hexp : IsExp E exp)
    (hν : IsAdInvariantOn K ν) (hK : ∀ z ∈ 𝔨, exp z ∈ K) (hrev : ν.IsReversible) :
    PseudoEMetricSpace (G ⧸ K) where
  edist := pathDist ν 𝔨 K
  edist_self x := by
    rw [pathDist_eq_coDist hexp hν hK]; exact hν.isRightInvariantDist.quotDist_self x
  edist_comm x y := by
    rw [pathDist_eq_coDist hexp hν hK, pathDist_eq_coDist hexp hν hK]
    exact hν.isRightInvariantDist.quotDist_comm (dist_comm_of_isReversible hrev) x y
  edist_triangle x y z := by
    rw [pathDist_eq_coDist hexp hν hK, pathDist_eq_coDist hexp hν hK,
      pathDist_eq_coDist hexp hν hK]
    exact hν.isRightInvariantDist.quotDist_triangle x y z

/-- **[Lar19, Theorem 3.26(4)]**, for a reversible `ν`: if `G` is complete for the distance of
`ν`, then `M = G ⧸ K` is complete for `d_M`. -/
theorem completeSpace_pathDist (hexp : IsExp E exp) (hν : IsAdInvariantOn K ν)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) (hrev : ν.IsReversible)
    (hG : @CompleteSpace G (hν.isRightInvariantDist.pseudoEMetricSpace
      (dist_comm_of_isReversible hrev)).toUniformSpace) :
    @CompleteSpace (G ⧸ K) (pathPseudoEMetricSpace (𝔨 := 𝔨) hexp hν hK hrev).toUniformSpace := by
  have e : pathPseudoEMetricSpace (𝔨 := 𝔨) hexp hν hK hrev =
      hν.isRightInvariantDist.pseudoEMetricSpaceQuotient (dist_comm_of_isReversible hrev) :=
    PseudoEMetricSpace.ext (congrArg EDist.mk
      (funext₂ fun x y ↦ pathDist_eq_coDist hexp hν hK x y))
  rw [e]
  exact hν.isRightInvariantDist.completeSpace_quotient (dist_comm_of_isReversible hrev) hG

/-- **[Lar19, Theorem 3.26(4)], without symmetry**: if `G` is forward complete for the distance
of `ν`, then `M = G ⧸ K` is forward complete for `d_M`. The seminorm need not be reversible. -/
theorem isForwardComplete_pathDist (hexp : IsExp E exp) (hν : IsAdInvariantOn K ν)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) (hG : IsForwardComplete (leftFinsler (G := G) ν).dist) :
    IsForwardComplete (pathDist ν 𝔨 K) := by
  have e : pathDist ν 𝔨 K = coDist ν K :=
    funext₂ fun x y ↦ pathDist_eq_coDist hexp hν hK x y
  rw [e]
  exact hν.isRightInvariantDist.isForwardComplete_quotDist hG

/-! ### Geodesics ([Lar19, §3.5]) -/

/-- **[Lar19, Definition 3.27]**: `v` is a **minimal vector** if `ν(v) = inf {ν(v - z) : z ∈ 𝔨}`,
that is, if `v` is an isometric lift of its class in `L(G) / 𝔨`. Minimal vectors need not exist
in a given class, and need not be unique ([Lar19, Remark 3.28]). -/
def IsMinimalVector (ν : FinslerSeminorm E) (𝔨 : Submodule ℝ E) (v : E) : Prop :=
  ν v = quotSeminorm ν 𝔨 v

/-- **[Lar19, Definition 3.27]**, for a Finsler metric `μ` on `G`: the tangent vector `p ∈ T_g G`
is **minimal** if `|p|_g = μ̄(p)`, that is, if `p` is an isometric lift of its projection to
`T(G ⧸ K)`. -/
def IsMinimalTangent (μ : FinslerMetric E G) (𝔨 : Submodule ℝ E) (p : TangentBundle E G) :
    Prop :=
  μ.toFun p = (quotField μ 𝔨).toFun p

/-- For a left invariant metric, `v ∈ T_g G` is minimal iff `g⁻¹ v` is a minimal vector. -/
theorem isMinimalTangent_leftFinsler_iff (p : TangentBundle E G) :
    IsMinimalTangent (leftFinsler (G := G) ν) 𝔨 p ↔ IsMinimalVector ν 𝔨 (leftTriv E p) := by
  unfold IsMinimalTangent IsMinimalVector
  rw [quotField_leftFinsler]
  rfl

section General

variable {μ : FinslerMetric E G} {L : G → ℝ}

/-- **[Lar19, (3.3)]**: the length in `M` of the projection of a curve is at most its length. -/
theorem IsLUniform.length_quotLengthStructure_le (hL : IsLUniform μ L) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b) :
    (quotLengthStructure 𝔨 hL).length γ a b ≤ μ.length γ a b :=
  intervalIntegral.integral_mono_on hab
    ((hL.continuous_quotField_velocity 𝔨 hγ).intervalIntegrable _ _)
    ((μ.toFinslerLengthStructure.continuous_velocity hγ).intervalIntegrable _ _)
    fun _ _ ↦ MBLieGroup.quotField_le μ 𝔨 _

/-- **[Lar19, Theorem 3.29]**: for a `C¹` arc `Γ` of `G` from `g` to `h`, the following are
equivalent: (1) the length of `Γ` is the distance from `g` to the coset `h K`; (2) the projection
of `Γ` is short in `M = G ⧸ K`, and `Γ` is an isometric lift of it. -/
theorem IsRightInvariantOn.length_eq_iInf_dist_iff (hμ : IsRightInvariantOn K μ)
    (hexp : IsExp E exp) (hL : IsLUniform μ L) (hK : ∀ z ∈ 𝔨, exp z ∈ K) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal (μ.length γ a b) = ⨅ k : K, μ.dist (γ a) (γ b * k) ↔
      ENNReal.ofReal ((quotLengthStructure 𝔨 hL).length γ a b) =
          quotDist (quotLengthStructure 𝔨 hL).dist K (γ a : G ⧸ K) (γ b : G ⧸ K) ∧
        (quotLengthStructure 𝔨 hL).length γ a b = μ.length γ a b := by
  rw [← hμ.quotDist_quotLengthStructure_mk (𝔨 := 𝔨) hexp hL hK (γ a) (γ b)]
  have h1 := hL.length_quotLengthStructure_le (𝔨 := 𝔨) hγ hab
  have h2 : quotDist (quotLengthStructure 𝔨 hL).dist K (γ a : G ⧸ K) (γ b : G ⧸ K) ≤
      ENNReal.ofReal ((quotLengthStructure 𝔨 hL).length γ a b) := by
    rw [quotDist_mk]
    refine iInf_le_of_le 1 (iInf_le_of_le 1 ?_)
    simpa using FinslerLengthStructure.dist_le (quotLengthStructure 𝔨 hL) hγ hab
  constructor
  · intro h
    have h4 : μ.length γ a b ≤ (quotLengthStructure 𝔨 hL).length γ a b :=
      (ENNReal.ofReal_le_ofReal_iff ((quotLengthStructure 𝔨 hL).length_nonneg γ hab)).1
        (h.trans_le h2)
    have e := le_antisymm h1 h4
    exact ⟨by rw [e]; exact h, e⟩
  · rintro ⟨h, e⟩
    rw [← e]; exact h

/-- **[Lar19, Remark 3.30]**: the velocities of an isometric lift are minimal. -/
theorem IsLUniform.isMinimalTangent_of_length_eq (hL : IsLUniform μ L) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a < b)
    (h : (quotLengthStructure 𝔨 hL).length γ a b = μ.length γ a b) :
    ∀ t ∈ Icc a b, IsMinimalTangent μ 𝔨 (velocity E γ t) := by
  intro t ht
  by_contra hne
  have hlt : (quotField μ 𝔨).toFun (velocity E γ t) < μ.toFun (velocity E γ t) :=
    lt_of_le_of_ne (MBLieGroup.quotField_le μ 𝔨 _) fun e ↦ hne e.symm
  have hlt' := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    (hL.continuous_quotField_velocity 𝔨 hγ).continuousOn
    (μ.toFinslerLengthStructure.continuous_velocity hγ).continuousOn
    (fun r _ ↦ MBLieGroup.quotField_le μ 𝔨 _) ⟨t, ht, hlt⟩
  exact hlt'.ne h

/-- **[Lar19, Remark 3.30]**: an isometric lift is isometric on every subinterval. -/
theorem IsLUniform.length_eq_of_subinterval (hL : IsLUniform μ L) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {a b s u : ℝ}
    (h : (quotLengthStructure 𝔨 hL).length γ a b = μ.length γ a b)
    (has : a ≤ s) (hsu : s ≤ u) (hub : u ≤ b) :
    (quotLengthStructure 𝔨 hL).length γ s u = μ.length γ s u := by
  rcases (has.trans (hsu.trans hub)).eq_or_lt with hab | hab
  · obtain rfl : s = u := le_antisymm hsu (by linarith)
    simp [FinslerLengthStructure.length]
  · refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hsu] at hr
    exact (hL.isMinimalTangent_of_length_eq hγ hab h r ⟨has.trans hr.1, hr.2.trans hub⟩).symm

/-- **[Lar19, Theorem 3.29 and Remark 3.30]**: if the length of `Γ` is the distance from `Γ(a)` to
the coset `Γ(b) K`, then the velocities of `Γ` are minimal. -/
theorem IsRightInvariantOn.isMinimalTangent_of_length_eq_iInf_dist
    (hμ : IsRightInvariantOn K μ) (hexp : IsExp E exp) (hL : IsLUniform μ L)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a < b)
    (h : ENNReal.ofReal (μ.length γ a b) = ⨅ k : K, μ.dist (γ a) (γ b * k)) :
    ∀ t ∈ Icc a b, IsMinimalTangent μ 𝔨 (velocity E γ t) :=
  hL.isMinimalTangent_of_length_eq hγ hab
    ((hμ.length_eq_iInf_dist_iff (𝔨 := 𝔨) hexp hL hK hγ hab.le).1 h).2

/-- **[Lar19, Remark 3.30]**: if the length of `Γ` is the distance from `Γ(a)` to the coset
`Γ(b) K`, the same holds on every subinterval: the length of `Γ` on `[s, u]` is the distance
from `Γ(s)` to the coset `Γ(u) K`. In particular `d(Γ(t), Γ(b)) = d(Γ(t), Γ(b) K)`. Neither an
exponential map nor L-uniformity is needed. -/
theorem IsRightInvariantOn.length_eq_iInf_dist_of_subinterval (hμ : IsRightInvariantOn K μ)
    {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b s u : ℝ}
    (h : ENNReal.ofReal (μ.length γ a b) = ⨅ k : K, μ.dist (γ a) (γ b * k))
    (has : a ≤ s) (hsu : s ≤ u) (hub : u ≤ b) :
    ENNReal.ofReal (μ.length γ s u) = ⨅ k : K, μ.dist (γ s) (γ u * k) := by
  set m := μ.toFinslerLengthStructure with hm
  change ENNReal.ofReal (m.length γ a b) = ⨅ k : K, m.dist (γ a) (γ b * k) at h
  change ENNReal.ofReal (m.length γ s u) = ⨅ k : K, m.dist (γ s) (γ u * k)
  refine le_antisymm (le_iInf fun k ↦ ?_) (iInf_le_of_le 1 ?_)
  · have hsum : ENNReal.ofReal (m.length γ a b) = ENNReal.ofReal (m.length γ a s) +
        ENNReal.ofReal (m.length γ s u) + ENNReal.ofReal (m.length γ u b) := by
      rw [← m.length_add hγ a s b, ← m.length_add hγ s u b,
        ENNReal.ofReal_add (m.length_nonneg γ has)
          (add_nonneg (m.length_nonneg γ hsu) (m.length_nonneg γ hub)),
        ENNReal.ofReal_add (m.length_nonneg γ hsu) (m.length_nonneg γ hub), add_assoc]
    have h1 : ENNReal.ofReal (m.length γ a b) ≤ ENNReal.ofReal (m.length γ a s) +
        m.dist (γ s) (γ u * k) + ENNReal.ofReal (m.length γ u b) :=
      calc ENNReal.ofReal (m.length γ a b) ≤ m.dist (γ a) (γ b * k) := h.trans_le (iInf_le _ k)
        _ ≤ m.dist (γ a) (γ u * k) + m.dist (γ u * k) (γ b * k) := m.dist_triangle _ _ _
        _ ≤ m.dist (γ a) (γ s) + m.dist (γ s) (γ u * k) + m.dist (γ u * k) (γ b * k) :=
          add_le_add_left (m.dist_triangle _ _ _) _
        _ ≤ _ := by
          have e : m.dist (γ u * k) (γ b * k) = m.dist (γ u) (γ b) :=
            hμ.isRightInvariantDist.mul_right k k.2 (γ u) (γ b)
          rw [e]
          exact add_le_add (add_le_add_left (m.dist_le hγ has) _) (m.dist_le hγ hub)
    rw [hsum, add_assoc, add_assoc, ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top,
      ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top] at h1
    exact h1
  · simpa using m.dist_le hγ hsu

/-! ### Theorem 3.29 for piecewise `C¹` paths -/

variable (𝔨) in
/-- `ChainLengths 𝔨 hL x y ℓ ℓ'`: there is a **chain of `C¹` arcs** of `G` from `x` to `y`
(a piecewise `C¹` path) of length `ℓ` for `μ`, whose projection to `M = G ⧸ K` has length `ℓ'`,
that is, of length `ℓ'` for the quotient Finsler metric. -/
inductive ChainLengths (hL : IsLUniform μ L) : G → G → ℝ → ℝ → Prop
  | refl (x : G) : ChainLengths hL x x 0 0
  | cons {γ : ℝ → G} {a b : ℝ} {y : G} {ℓ ℓ' : ℝ} : IsCkCurve E 1 γ → a ≤ b →
      ChainLengths hL (γ b) y ℓ ℓ' →
      ChainLengths hL (γ a) y (μ.length γ a b + ℓ)
        ((quotLengthStructure 𝔨 hL).length γ a b + ℓ')

namespace ChainLengths

variable {hL : IsLUniform μ L}

/-- A single `C¹` arc is a chain. -/
theorem single {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b) :
    ChainLengths 𝔨 hL (γ a) (γ b) (μ.length γ a b)
      ((quotLengthStructure 𝔨 hL).length γ a b) := by
  simpa using ChainLengths.cons hγ hab (ChainLengths.refl (𝔨 := 𝔨) (hL := hL) (γ b))

theorem reach {x y : G} {ℓ ℓ' : ℝ} (h : ChainLengths 𝔨 hL x y ℓ ℓ') :
    μ.toFinslerLengthStructure.Reach x y ℓ := by
  induction h with
  | refl x => exact FinslerLengthStructure.Reach.refl x
  | cons hγ hab _ ih => exact FinslerLengthStructure.Reach.cons hγ hab ih

theorem reach_quot {x y : G} {ℓ ℓ' : ℝ} (h : ChainLengths 𝔨 hL x y ℓ ℓ') :
    (quotLengthStructure 𝔨 hL).Reach x y ℓ' := by
  induction h with
  | refl x => exact FinslerLengthStructure.Reach.refl x
  | cons hγ hab _ ih => exact FinslerLengthStructure.Reach.cons hγ hab ih

/-- **[Lar19, (3.3)]** for chains: the length of the projection is at most the length. -/
theorem le {x y : G} {ℓ ℓ' : ℝ} (h : ChainLengths 𝔨 hL x y ℓ ℓ') : ℓ' ≤ ℓ := by
  induction h with
  | refl x => exact le_rfl
  | cons hγ hab _ ih => exact add_le_add (hL.length_quotLengthStructure_le hγ hab) ih

/-- **[Lar19, Theorem 3.29] for piecewise `C¹` paths**: for a chain of `C¹` arcs `Γ` of `G` from
`g` to `h`, of length `ℓ`, whose projection has length `ℓ'`, the following are equivalent:
(1) `ℓ` is the distance from `g` to the coset `h K`; (2) the projection of `Γ` is short in
`M = G ⧸ K`, and `Γ` is an isometric lift of it. -/
theorem eq_iInf_dist_iff (hμ : IsRightInvariantOn K μ) (hexp : IsExp E exp)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) {g h : G} {ℓ ℓ' : ℝ} (hc : ChainLengths 𝔨 hL g h ℓ ℓ') :
    ENNReal.ofReal ℓ = ⨅ k : K, μ.dist g (h * k) ↔
      ENNReal.ofReal ℓ' =
          quotDist (quotLengthStructure 𝔨 hL).dist K (g : G ⧸ K) (h : G ⧸ K) ∧ ℓ' = ℓ := by
  rw [← hμ.quotDist_quotLengthStructure_mk (𝔨 := 𝔨) hexp hL hK g h]
  have h1 := hc.le
  have h2 : quotDist (quotLengthStructure 𝔨 hL).dist K (g : G ⧸ K) (h : G ⧸ K) ≤
      ENNReal.ofReal ℓ' := by
    rw [quotDist_mk]
    refine iInf_le_of_le 1 (iInf_le_of_le 1 ?_)
    simpa using FinslerLengthStructure.dist_le_of_reach _ hc.reach_quot
  constructor
  · intro e
    have h4 : ℓ ≤ ℓ' := (ENNReal.ofReal_le_ofReal_iff hc.reach_quot.nonneg).1 (e.trans_le h2)
    have e' := le_antisymm h1 h4
    exact ⟨by rw [e']; exact e, e'⟩
  · rintro ⟨e, e'⟩
    rw [← e']; exact e

end ChainLengths

end General

/-! ### Geodesics for left invariant metrics -/

/-- **[Lar19, (3.3)]**: the length in `M` of the projection of a curve is at most its length. -/
theorem length_quotSeminorm_le {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b) :
    (leftFinsler (quotSeminorm ν 𝔨)).length γ a b ≤ (leftFinsler ν).length γ a b := by
  have h := (isLUniform_leftFinsler (G := G) ν).length_quotLengthStructure_le (𝔨 := 𝔨) hγ hab
  rwa [quotLengthStructure_leftFinsler] at h

/-- **[Lar19, Theorem 3.29]**, for a left invariant metric: for a `C¹` arc `Γ` of `G` from `g`
to `h`, the following are equivalent: (1) the length of `Γ` is the distance from `g` to the
coset `h K`; (2) the projection of `Γ` is short in `M = G ⧸ K`, and `Γ` is an isometric lift of
it. -/
theorem length_eq_iInf_dist_iff (hexp : IsExp E exp) (hν : IsAdInvariantOn K ν)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal ((leftFinsler ν).length γ a b) =
        ⨅ k : K, (leftFinsler ν).dist (γ a) (γ b * k) ↔
      ENNReal.ofReal ((leftFinsler (quotSeminorm ν 𝔨)).length γ a b) =
          pathDist ν 𝔨 K (γ a : G ⧸ K) (γ b : G ⧸ K) ∧
        (leftFinsler (quotSeminorm ν 𝔨)).length γ a b = (leftFinsler ν).length γ a b := by
  have h := hν.isRightInvariantOn.length_eq_iInf_dist_iff (𝔨 := 𝔨) hexp
    (isLUniform_leftFinsler (G := G) ν) hK hγ hab
  rw [← pathDist_eq_quotDist_quotLengthStructure, quotLengthStructure_leftFinsler] at h
  exact h

/-- **One-parameter groups with minimal velocity are isometric lifts** ([Lar19, Definition 3.27
and Theorem 3.29]): for a minimal vector `v`, the curve `t ↦ exp(t v)` and its projection to
`M = G ⧸ K` have the same length. -/
theorem IsMinimalVector.length_exp_eq (hexp : IsExp E exp) {v : E}
    (hv : IsMinimalVector ν 𝔨 v) (a b : ℝ) :
    (leftFinsler (quotSeminorm ν 𝔨)).length (fun t : ℝ ↦ exp (t • v)) a b =
      (leftFinsler ν).length (fun t : ℝ ↦ exp (t • v)) a b := by
  have hseg : IsCkCurve E 1 (fun t : ℝ ↦ exp (t • v)) :=
    (isCkCurve_self (by simpa using contDiffMBOn_affine (0 : E) v)).comp (hexp.smooth 1)
  rw [length_eq_integral _ hseg (fun t ↦ hexp.hasLogDerivAt_smul v t),
    length_eq_integral ν hseg (fun t ↦ hexp.hasLogDerivAt_smul v t), hv]

/-- **[Lar19, Remark 3.30]**: the velocities of an isometric lift are minimal vectors. -/
theorem isMinimalVector_of_length_eq {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a < b)
    (h : (leftFinsler (quotSeminorm ν 𝔨)).length γ a b = (leftFinsler ν).length γ a b) :
    ∀ t ∈ Icc a b, IsMinimalVector ν 𝔨 (leftTriv E (velocity E γ t)) := by
  have h' : (quotLengthStructure 𝔨 (isLUniform_leftFinsler (G := G) ν)).length γ a b =
      (leftFinsler ν).length γ a b := by
    rw [quotLengthStructure_leftFinsler]; exact h
  exact fun t ht ↦ (isMinimalTangent_leftFinsler_iff _).1
    ((isLUniform_leftFinsler (G := G) ν).isMinimalTangent_of_length_eq hγ hab h' t ht)

/-- **[Lar19, Remark 3.30]**: an isometric lift is isometric on every subinterval. -/
theorem length_eq_of_subinterval {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b s u : ℝ}
    (h : (leftFinsler (quotSeminorm ν 𝔨)).length γ a b = (leftFinsler ν).length γ a b)
    (has : a ≤ s) (hsu : s ≤ u) (hub : u ≤ b) :
    (leftFinsler (quotSeminorm ν 𝔨)).length γ s u = (leftFinsler ν).length γ s u := by
  have h' : (quotLengthStructure 𝔨 (isLUniform_leftFinsler (G := G) ν)).length γ a b =
      (leftFinsler ν).length γ a b := by
    rw [quotLengthStructure_leftFinsler]; exact h
  have := (isLUniform_leftFinsler (G := G) ν).length_eq_of_subinterval hγ h' has hsu hub
  rwa [quotLengthStructure_leftFinsler] at this

/-- **[Lar19, Theorem 3.29 and Remark 3.30]**: if the length of `Γ` is the distance from `Γ(a)` to
the coset `Γ(b) K`, then the velocities of `Γ` are minimal vectors. -/
theorem isMinimalVector_of_length_eq_iInf_dist (hexp : IsExp E exp) (hν : IsAdInvariantOn K ν)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a < b)
    (h : ENNReal.ofReal ((leftFinsler ν).length γ a b) =
      ⨅ k : K, (leftFinsler ν).dist (γ a) (γ b * k)) :
    ∀ t ∈ Icc a b, IsMinimalVector ν 𝔨 (leftTriv E (velocity E γ t)) :=
  isMinimalVector_of_length_eq hγ hab
    ((length_eq_iInf_dist_iff (𝔨 := 𝔨) hexp hν hK hγ hab.le).1 h).2

/-- **[Lar19, Remark 3.30]**: if the length of `Γ` is the distance from `Γ(a)` to the coset
`Γ(b) K`, the same holds on every subinterval: the length of `Γ` on `[s, u]` is the distance
from `Γ(s)` to the coset `Γ(u) K`. In particular `d(Γ(t), Γ(b)) = d(Γ(t), Γ(b) K)`. No
exponential map is needed. -/
theorem length_eq_iInf_dist_of_subinterval (hν : IsAdInvariantOn K ν) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {a b s u : ℝ}
    (h : ENNReal.ofReal ((leftFinsler ν).length γ a b) =
      ⨅ k : K, (leftFinsler ν).dist (γ a) (γ b * k))
    (has : a ≤ s) (hsu : s ≤ u) (hub : u ≤ b) :
    ENNReal.ofReal ((leftFinsler ν).length γ s u) =
      ⨅ k : K, (leftFinsler ν).dist (γ s) (γ u * k) :=
  hν.isRightInvariantOn.length_eq_iInf_dist_of_subinterval hγ h has hsu hub

end LocallyConvex.LieGroups.MBLieGroup
