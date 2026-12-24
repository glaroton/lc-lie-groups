/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.LeftInvariantBounded
public import LocallyConvexLieGroups.Metric.QuotientLift
public import LocallyConvexManifolds.Metric.FinslerTopology

/-!
# Banach–Lie groups are complete for a left invariant distance

Let `G` be a Banach–Lie group and `ν` a Finsler seminorm on its Lie algebra which dominates the
norm of the model. Then **`(G, d_ν)` is complete**: each sequence which is Cauchy for the left
invariant distance `d_ν` converges, in `G` and for `d_ν`.

By left invariance it suffices to consider a Cauchy sequence in a small ball of `d_ν` around `1`.
The metric is bounded below (`MBLieGroup.isBoundedBelow_leftFinsler`), so there
`‖ψ x - ψ y‖ ≤ C d_ν(x, y)` in a chart `ψ` at `1`
(`FinslerLengthStructure.reach_norm_sub_le`); the sequence converges in the chart, since the
model is complete, and it converges for `d_ν` since `d_ν` is continuous.

This is the hypothesis of [Lar19, Theorem 3.12 and Theorem 3.26(4)]. Hence, for a reversible
`ν`, the quotient `G ⧸ K` is complete for the quotient distance.

## Main results

* `FinslerLengthStructure.reach_norm_sub_le`: a chain of short length which starts near `x₀`
  stays in the chart, with `‖φ y - φ x‖ ≤ C L`.
* `MBLieGroup.exists_tendsto_of_cauchy`: Cauchy sequences of `d_ν` converge.
* `MBLieGroup.completeSpace_dist_of_norm_le`: `(G, d_ν)` is a complete space, for a symmetric
  `d_ν`.
* `MBLieGroup.completeSpace_pathDist_of_norm_le`: `G ⧸ K` is complete for the quotient distance
  ([Lar19, Theorem 3.26(4)]), for a reversible `ν`.

## Infinite-dimensional and asymmetric subtleties

* `ν` must dominate the norm of the model, and the model must be complete: for a weak metric
  `(G, d_ν)` is not complete in general.
* In `exists_tendsto_of_cauchy`, `ν` need not be reversible: the sequence is assumed Cauchy in
  the symmetric sense, `d_ν(uₙ, uₘ) < ε` for all `n, m ≥ N` in both orders, and the conclusion is
  `d_ν(uₙ, x) → 0`. The statements on complete spaces are for a symmetric distance only.
* `reach_norm_sub_le` is a statement on Finsler length structures of a manifold; it is proved
  here, where it is used.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.Manifolds.FinslerLengthStructure

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MBManifold E M]
  (μ : FinslerLengthStructure E M) [CompleteSpace E] [T2Space M] {i : atlas E M} {U : Set M}
  {C : ℝ}

/-- **A short chain which starts near `x₀` stays in the chart**, with the two-point bound
`‖φ y − φ x‖ ≤ C L`. -/
theorem reach_norm_sub_le (hUo : IsOpen U) (hU : U ⊆ i.1.source)
    (hC : μ.toFinslerSeminormField.IsBoundedBelowOn i U C) (hCpos : 0 < C) {x₀ : M} {r : ℝ}
    (hball : ∀ z ∈ Metric.closedBall (i.1 x₀) r, z ∈ i.1.target ∧ i.1.symm z ∈ U)
    {x y : M} {L : ℝ} (h : μ.Reach x y L) (hx : x ∈ U)
    (hρ : ‖i.1 x - i.1 x₀‖ + C * L < r) : y ∈ U ∧ ‖i.1 y - i.1 x‖ ≤ C * L := by
  induction h with
  | refl x => exact ⟨hx, by simp⟩
  | @cons γ a b y L hγ hab hrest ih =>
    have hL := hrest.nonneg
    have hlab := μ.length_nonneg γ hab
    have hCL : 0 ≤ C * L := mul_nonneg hCpos.le hL
    have hmul : C * (μ.length γ a b + L) = C * μ.length γ a b + C * L := mul_add _ _ _
    have hρ0 : ‖i.1 (γ a) - i.1 x₀‖ < r := by
      have := mul_nonneg hCpos.le hlab
      linarith
    have hin : ∀ τ ∈ Icc a b, γ τ ∈ U := by
      intro τ hτ
      have hadd := μ.length_add hγ a τ b
      have hτb := μ.length_nonneg γ hτ.2
      rcases μ.arc_exit hUo hU hC hCpos hball hγ hτ.1 hx hρ0 with h1 | ⟨h1, -⟩
      · exfalso
        have : C * μ.length γ a τ ≤ C * μ.length γ a b :=
          mul_le_mul_of_nonneg_left (by linarith) hCpos.le
        linarith
      · exact h1
    have h1 := μ.norm_chart_sub_le hC hU hγ hab hin
    have hb : γ b ∈ U := hin b (right_mem_Icc.2 hab)
    have htri : ‖i.1 (γ b) - i.1 x₀‖ ≤ ‖i.1 (γ b) - i.1 (γ a)‖ + ‖i.1 (γ a) - i.1 x₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    obtain ⟨hy, h2⟩ := ih hb (by linarith)
    refine ⟨hy, ?_⟩
    calc ‖i.1 y - i.1 (γ a)‖ ≤ ‖i.1 y - i.1 (γ b)‖ + ‖i.1 (γ b) - i.1 (γ a)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C * (μ.length γ a b + L) := by linarith

end LocallyConvex.Manifolds.FinslerLengthStructure

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G] [T2Space G]

/-- **Cauchy sequences of a left invariant distance of a Banach–Lie group converge**, in `G` and
for the distance, if the seminorm dominates the norm of the model. -/
theorem exists_tendsto_of_cauchy {ν : FinslerSeminorm E} {c : ℝ} (hc : 0 < c)
    (hν : ∀ v, ‖v‖ ≤ c * ν v) (u : ℕ → G)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      (leftFinsler ν).dist (u n) (u m) < ENNReal.ofReal ε) :
    ∃ x : G, Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun n ↦ (leftFinsler ν).dist (u n) x) atTop (𝓝 0) := by
  obtain ⟨i, U, hUo, h1U, hUs, C, hCpos, hC⟩ := isBoundedBelow_leftFinsler (G := G) hc hν 1
  have h1 : (1 : G) ∈ i.1.source := hUs h1U
  have hN : i.1.target ∩ i.1.symm ⁻¹' U ∈ 𝓝 (i.1 1) := by
    refine Filter.inter_mem (i.1.open_target.mem_nhds (i.1.map_source h1)) ?_
    exact (i.1.continuousAt_symm (i.1.map_source h1)).preimage_mem_nhds
      (by rw [i.1.left_inv h1]; exact hUo.mem_nhds h1U)
  obtain ⟨r', hr', hr'N⟩ := Metric.mem_nhds_iff.mp hN
  set r := r' / 2
  have hr : 0 < r := half_pos hr'
  have hball : ∀ z ∈ Metric.closedBall (i.1 1) r, z ∈ i.1.target ∧ i.1.symm z ∈ U :=
    fun z hz ↦ hr'N (Metric.closedBall_subset_ball (half_lt_self hr') hz)
  set δ := r / (4 * C)
  have hδ : 0 < δ := by positivity
  have hCδ : ∀ L : ℝ, L < δ → C * L < r / 4 := by
    intro L hL
    have h := mul_lt_mul_of_pos_left hL hCpos
    have e : C * δ = r / 4 := by simp only [δ]; field_simp
    rwa [e] at h
  -- points close to `1` for the distance are in the chart, with a two-point bound
  have near : ∀ x y : G, (leftFinsler ν).dist 1 x < ENNReal.ofReal δ →
      (leftFinsler ν).dist x y < ENNReal.ofReal δ →
      x ∈ U ∧ ‖i.1 x - i.1 1‖ ≤ r / 4 ∧
        ‖i.1 y - i.1 x‖ ≤ C * ((leftFinsler ν).dist x y).toReal := by
    intro x y hx hy
    obtain ⟨⟨L, hL⟩, hLlt⟩ := iInf_lt_iff.mp hx
    have hLδ : L < δ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL.nonneg).mp hLlt
    obtain ⟨hxU, hx1⟩ :=
      (leftFinsler (G := G) ν).toFinslerLengthStructure.reach_norm_sub_le hUo hUs hC hCpos
        hball hL h1U (by rw [sub_self, norm_zero, zero_add]; linarith [hCδ L hLδ])
    have hx1' : ‖i.1 x - i.1 1‖ ≤ r / 4 := hx1.trans (hCδ L hLδ).le
    refine ⟨hxU, hx1', ?_⟩
    set D := (leftFinsler ν).dist x y
    have hDtop : D ≠ ⊤ := ne_top_of_lt hy
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    have hlt : D < min (ENNReal.ofReal δ) (ENNReal.ofReal (D.toReal + η / (2 * C))) := by
      refine lt_min hy ?_
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal hDtop]
      exact ENNReal.lt_add_right hDtop (by simpa using (by positivity : 0 < η / (2 * C)))
    obtain ⟨⟨L', hL'⟩, hL'lt⟩ := iInf_lt_iff.mp hlt
    have hL'δ : L' < δ :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL'.nonneg).mp (hL'lt.trans_le (min_le_left _ _))
    have hL'D : L' < D.toReal + η / (2 * C) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL'.nonneg).mp (hL'lt.trans_le (min_le_right _ _))
    obtain ⟨-, h2⟩ :=
      (leftFinsler (G := G) ν).toFinslerLengthStructure.reach_norm_sub_le hUo hUs hC hCpos
        hball hL' hxU (by linarith [hCδ L' hL'δ])
    calc ‖i.1 y - i.1 x‖ ≤ C * L' := h2
      _ < C * (D.toReal + η / (2 * C)) := mul_lt_mul_of_pos_left hL'D hCpos
      _ = C * D.toReal + η / 2 := by field_simp
      _ < C * D.toReal + η := by linarith
  -- translate the tail of the sequence to a neighborhood of `1`
  obtain ⟨N, hNu⟩ := hu δ hδ
  set g := u N
  set w : ℕ → G := fun m ↦ g⁻¹ * u (m + N)
  have hww : ∀ m k : ℕ, (leftFinsler ν).dist (w m) (w k) =
      (leftFinsler ν).dist (u (m + N)) (u (k + N)) := fun m k ↦ dist_mul_left (ν := ν) g⁻¹ _ _
  have hw1 : ∀ m : ℕ, (leftFinsler ν).dist 1 (w m) < ENNReal.ofReal δ := by
    intro m
    have e : (leftFinsler ν).dist 1 (w m) = (leftFinsler ν).dist g (u (m + N)) := by
      rw [← dist_mul_left (ν := ν) g⁻¹ g (u (m + N)), inv_mul_cancel]
    rw [e]
    exact hNu N (m + N) le_rfl (Nat.le_add_left _ _)
  have hself : ∀ m : ℕ, (leftFinsler ν).dist (w m) (w m) < ENNReal.ofReal δ := fun m ↦ by
    have e : (leftFinsler ν).dist (w m) (w m) = 0 :=
      (leftFinsler (G := G) ν).toFinslerLengthStructure.dist_self (w m)
    rw [e]
    exact ENNReal.ofReal_pos.2 hδ
  have hwU : ∀ m : ℕ, w m ∈ U := fun m ↦ (near (w m) (w m) (hw1 m) (hself m)).1
  -- the sequence is Cauchy in the chart
  have hcauchy : CauchySeq fun m ↦ i.1 (w m) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hu (min δ (ε / (2 * C))) (lt_min hδ (by positivity))
    refine ⟨N₁, fun n hn ↦ ?_⟩
    have hd : (leftFinsler ν).dist (w N₁) (w n) < ENNReal.ofReal (min δ (ε / (2 * C))) := by
      rw [hww]
      exact hN₁ _ _ (Nat.le_add_right _ _) (hn.trans (Nat.le_add_right _ _))
    have h2 := (near (w N₁) (w n) (hw1 N₁)
      (hd.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))).2.2
    have h3 : ((leftFinsler ν).dist (w N₁) (w n)).toReal < ε / (2 * C) :=
      ENNReal.toReal_lt_of_lt_ofReal (hd.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    rw [dist_eq_norm]
    calc ‖i.1 (w n) - i.1 (w N₁)‖ ≤ C * ((leftFinsler ν).dist (w N₁) (w n)).toReal := h2
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left h3 hCpos
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzball : z ∈ Metric.closedBall (i.1 1) r :=
    Metric.isClosed_closedBall.mem_of_tendsto hz (Eventually.of_forall fun m ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have := (near (w m) (w m) (hw1 m) (hself m)).2.1
      linarith)
  obtain ⟨hzT, -⟩ := hball z hzball
  set x := i.1.symm z
  have hwx : Tendsto w atTop (𝓝 x) :=
    ((i.1.continuousAt_symm hzT).tendsto.comp hz).congr fun m ↦ i.1.left_inv (hUs (hwU m))
  have hdx : Tendsto (fun m ↦ (leftFinsler ν).dist (w m) x) atTop (𝓝 0) :=
    ((leftFinsler (G := G) ν).tendsto_dist_right x).comp hwx
  have hgw : ∀ m : ℕ, g * w m = u (m + N) := fun m ↦ mul_inv_cancel_left g _
  have hcont : Continuous fun k : G ↦ g * k :=
    continuousOn_univ.mp (smoothMBM_mul_left (E := E) g 0).1
  refine ⟨g * x, ?_, ?_⟩
  · refine (tendsto_add_atTop_iff_nat N).1 ?_
    exact ((hcont.tendsto x).comp hwx).congr hgw
  · refine (tendsto_add_atTop_iff_nat (f := fun n ↦ (leftFinsler ν).dist (u n) (g * x)) N).1 ?_
    refine hdx.congr fun m ↦ ?_
    rw [← hgw m, dist_mul_left (ν := ν) g]

variable {K : Subgroup G} {ν : FinslerSeminorm E}

/-- **A Banach–Lie group is complete for a symmetric left invariant distance** of a seminorm
which dominates the norm of the model: the hypothesis of [Lar19, Theorem 3.12]. -/
theorem completeSpace_dist_of_norm_le (hν : IsAdInvariantOn K ν)
    (hsymm : ∀ g h : G, (leftFinsler ν).dist g h = (leftFinsler ν).dist h g) {c : ℝ}
    (hc : 0 < c) (hνc : ∀ v, ‖v‖ ≤ c * ν v) :
    @CompleteSpace G (hν.isRightInvariantDist.pseudoEMetricSpace hsymm).toUniformSpace := by
  refine @EMetric.complete_of_convergent_controlled_sequences _
    (hν.isRightInvariantDist.pseudoEMetricSpace hsymm)
    (fun N ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ N))
    (fun N ↦ ENNReal.ofReal_pos.2 (by positivity)) fun u hu ↦ ?_
  have hu' : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      (leftFinsler ν).dist (u n) (u m) < ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := hu
  obtain ⟨x, -, hx⟩ := exists_tendsto_of_cauchy hc hνc u fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨N, fun n m hn hm ↦ (hu' N n m hn hm).trans (ENNReal.ofReal_lt_ofReal_iff hε |>.2 hN)⟩
  refine ⟨x, (@EMetric.tendsto_atTop _ _ (hν.isRightInvariantDist.pseudoEMetricSpace hsymm)
    _ _ u x).2 fun ε hε ↦ ?_⟩
  exact eventually_atTop.1 (hx.eventually (gt_mem_nhds hε))

/-- **[Lar19, Theorem 3.26(4)] for a Banach–Lie group**: if `ν` is reversible, `Ad_K`-invariant
and dominates the norm of the model, `G ⧸ K` is complete for the quotient distance. -/
theorem completeSpace_pathDist_of_norm_le {exp : E → G} {𝔨 : Submodule ℝ E} (hexp : IsExp E exp)
    (hν : IsAdInvariantOn K ν) (hK : ∀ z ∈ 𝔨, exp z ∈ K) (hrev : ν.IsReversible) {c : ℝ}
    (hc : 0 < c) (hνc : ∀ v, ‖v‖ ≤ c * ν v) :
    @CompleteSpace (G ⧸ K) (pathPseudoEMetricSpace (𝔨 := 𝔨) hexp hν hK hrev).toUniformSpace :=
  completeSpace_pathDist hexp hν hK hrev (completeSpace_dist_of_norm_le hν _ hc hνc)

end LocallyConvex.LieGroups.MBLieGroup
