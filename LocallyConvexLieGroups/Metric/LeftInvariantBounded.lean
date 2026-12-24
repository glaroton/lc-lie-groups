/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientSeparation
public import LocallyConvexLieGroups.Metric.QuotientSplit
public import LocallyConvexManifolds.Metric.FinslerBounded

/-!
# Left invariant metrics of a Banach–Lie group are bounded below

Let `G` be a Lie group modeled on a normed space `E`, and `ν` a Finsler seminorm on `L(G) = E`
which dominates the norm, `‖v‖ ≤ c ν(v)`. Then the left invariant Finsler metric
`|v|_g = ν(g⁻¹ v)` is *bounded below*: near each point `p`, in the chart `ψ` at `p`,

  `‖ψ_{*x} v‖ ≤ C |v|_x`.

Indeed `ψ_{*x} v = ∂₂F((ψ x, φ 1), g⁻¹ v)` for the local representative `F` of the
multiplication, and `(y, w) ↦ ∂₂F((y, φ 1), w)` is continuous, and linear in `w`: it is bounded
by `C ‖w‖` for `y` near `ψ p`.

If `E` is complete, the distance of a metric bounded below controls the topology: each
neighborhood of `1` contains a ball of the distance. This is the hypothesis
`MBLieGroup.DistControlsNhds` of [Lar19, Theorem 3.26(3)] on `G / K`, which therefore holds for
every Banach–Lie group with a left invariant metric given by a seminorm of its Lie algebra which
dominates the norm of the model.

## Main results

* `MBLieGroup.tangentCoordChange_eq_dMB_mul_left`: the expression of a tangent vector at `x` in
  the chart at `p`, from its left trivialization.
* `MBLieGroup.isBoundedBelow_leftFinsler`: the left invariant metric of `ν` is bounded below.
* `MBLieGroup.distControlsNhds_of_norm_le`: `DistControlsNhds G ν`, for a Banach–Lie group.
* `MBLieGroup.IsSplitLieSubgroup.exists_isSlice_dist_separates`: for a split Lie subgroup `K` of
  a Banach–Lie group, the distance of the quotient metric of `G / K` is
  `inf {d(g, h k) : k ∈ K}` and it separates points ([Lar19, Theorem 3.26(2), (3)]).

## Infinite-dimensional and asymmetric subtleties

* `ν` need not be reversible. It must dominate the norm of the model: for a weak metric (a
  continuous norm with a strictly coarser topology) the statements fail.
* Completeness of `E` is used only in the second statement (curves of small length do not leave
  a chart, which uses the mean value inequality of `LocallyConvex.Manifolds`).
* No bound above is claimed here (it holds for every continuous `ν`, since the metric is
  continuous on `TG`).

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

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-- A tangent vector `v` at `x`, read in the chart at `p`, is the derivative at `1` of the left
translation `λ_x` applied to the left trivialization `x⁻¹ v`. -/
theorem tangentCoordChange_eq_dMB_mul_left (p x : G) (hx : x ∈ (chartAt E p).source) (v : E) :
    tangentCoordChange (prefAtlas E x) (prefAtlas E p) x v =
      dMB (chartAt E p ∘ (fun k ↦ x * k) ∘ (chartAt E (1 : G)).symm)
        (chartAt E (1 : G) 1, leftTriv E (⟨x, v⟩ : TangentBundle E G)) := by
  have h : tangentMap E E (fun k ↦ x * k)
      (⟨1, leftTriv E (⟨x, v⟩ : TangentBundle E G)⟩ : TangentBundle E G) = ⟨x, v⟩ :=
    tangentMap_mul_left_leftTriv (⟨x, v⟩ : TangentBundle E G)
  have key : ∀ a : G, a = x → ∀ u : E, (⟨a, u⟩ : TangentBundle E G) = ⟨x, v⟩ →
      dMB (chartAt E p ∘ (chartAt E a).symm) (chartAt E a a, u) =
        dMB (chartAt E p ∘ (chartAt E x).symm) (chartAt E x x, v) := by
    rintro a rfl u hu
    obtain rfl : u = v := TotalSpace.mk_inj.mp hu
    rfl
  have h2 := dMB_comp_chart (smoothMBM_mul_left (E := E) x 1) (chart_mem_atlas E (1 : G))
    (chart_mem_atlas E (x * 1)) (chart_mem_atlas E p) (mem_chart_source E (1 : G))
    (mem_chart_source E (x * 1)) (by simpa using hx)
    (leftTriv E (⟨x, v⟩ : TangentBundle E G))
  exact (key (x * 1) (mul_one x) _ h).symm.trans h2

/-- **The left invariant metric of a seminorm dominating the norm is bounded below.** -/
theorem isBoundedBelow_leftFinsler {ν : FinslerSeminorm E} {c : ℝ} (hc : 0 < c)
    (hν : ∀ v, ‖v‖ ≤ c * ν v) :
    (leftFinsler (G := G) ν).toFinslerSeminormField.IsBoundedBelow := by
  intro p
  set ψ := chartAt E p
  set φ := chartAt E (1 : G)
  set M : G × G → G := fun q ↦ q.1 * q.2
  have hM : SmoothMBM (ModelProd E E) E M := smoothMBM_mul (E := E) (G := G)
  set e := chartAt (ModelProd E E) (p, (1 : G))
  set Dom := chartDomain M univ e ψ
  have hDom : IsOpen Dom := isOpen_chartDomain isOpen_univ (hM 0).1 e ψ
  set F : E × E → E := ψ ∘ M ∘ e.symm
  have hF : ContDiffMBOn 1 F Dom :=
    ContMDiffMBOn.contDiffMBOn_chart isOpen_univ (hM 1) (chart_mem_atlas _ _)
      (chart_mem_atlas E p)
  have he : e = ψ.prod φ := rfl
  have hp : p ∈ ψ.source := mem_chart_source E p
  have hmemDom : ∀ x ∈ ψ.source, (ψ x, φ 1) ∈ Dom := by
    intro x hx
    refine ⟨?_, mem_univ _, ?_⟩
    · rw [he]; exact ⟨ψ.map_source hx, φ.map_source (mem_chart_source E 1)⟩
    · change ψ.symm (ψ x) * φ.symm (φ 1) ∈ ψ.source
      rw [ψ.left_inv hx, φ.left_inv (mem_chart_source E 1), mul_one]
      exact hx
  -- the formula in the chart
  set H : E × E → E := fun q ↦ dMB F ((q.1, φ 1), (0, q.2))
  have hform : ∀ x ∈ ψ.source, ∀ v : E,
      tangentCoordChange (prefAtlas E x) (prefAtlas E p) x v =
        H (ψ x, leftTriv E (⟨x, v⟩ : TangentBundle E G)) := by
    intro x hx v
    rw [tangentCoordChange_eq_dMB_mul_left p x hx v]
    have key : ∀ x' : G, x' = ψ.symm (ψ x) → ∀ w : E,
        dMB (ψ ∘ (fun k ↦ x' * k) ∘ φ.symm) (φ 1, w) = H (ψ x, w) := by
      rintro x' rfl w
      exact (dMB_slice₂ F (ψ x) (φ 1) w).symm
    exact key x (ψ.left_inv hx).symm _
  -- `H` is continuous, and homogeneous in the second variable
  set O : Set E := {y | (y, φ 1) ∈ Dom}
  have hO : IsOpen O := hDom.preimage (by fun_prop)
  have hH : ContinuousOn H (O ×ˢ univ) := by
    have hmap : Continuous fun q : E × E ↦
        (((q.1, φ 1), ((0 : E), q.2)) : (E × E) × E × E) := by fun_prop
    have hdF : ContinuousOn (dMB F) (Dom ×ˢ univ) := hF.2.2
    exact hdF.comp hmap.continuousOn fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hsmul : ∀ y ∈ O, ∀ (t : ℝ) (w : E), H (y, t • w) = t • H (y, w) := by
    intro y hy t w
    have h := hF.dMB_smul hy t ((0 : E), w)
    rwa [Prod.smul_mk, smul_zero] at h
  have hH0 : H (ψ p, 0) = 0 := by
    have h := hsmul (ψ p) (hmemDom p hp) 0 0
    rwa [zero_smul, zero_smul] at h
  have hat : ContinuousAt H (ψ p, 0) :=
    hH.continuousAt ((hO.prod isOpen_univ).mem_nhds ⟨hmemDom p hp, mem_univ _⟩)
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.1 hat 1 one_pos
  obtain ⟨ρ', hρ', hO'⟩ := Metric.isOpen_iff.1 hO (ψ p) (hmemDom p hp)
  set r := min ρ ρ'
  have hr : 0 < r := lt_min hρ hρ'
  refine ⟨prefAtlas E p, ψ.source ∩ ψ ⁻¹' Metric.ball (ψ p) r,
    ψ.isOpen_inter_preimage Metric.isOpen_ball, ⟨hp, Metric.mem_ball_self hr⟩,
    inter_subset_left, 2 / r * c, by positivity, fun x hx v ↦ ?_⟩
  change ‖tangentCoordChange (prefAtlas E x) (prefAtlas E p) x v‖ ≤
    2 / r * c * ν (leftTriv E (⟨x, v⟩ : TangentBundle E G))
  rw [hform x hx.1 v]
  set w := leftTriv E (⟨x, v⟩ : TangentBundle E G)
  have hxr : dist (ψ x) (ψ p) < r := Metric.mem_ball.1 hx.2
  have hy : ψ x ∈ O := hO' (Metric.mem_ball.2 (hxr.trans_le (min_le_right _ _)))
  have hbound : ‖H (ψ x, w)‖ ≤ 2 / r * ‖w‖ := by
    rcases eq_or_ne w 0 with hw | hw
    · have h := hsmul (ψ x) hy 0 0
      rw [zero_smul, zero_smul] at h
      rw [hw, h, norm_zero, mul_zero]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
      set t := r / 2 / ‖w‖
      have ht : 0 < t := by positivity
      have hlt : dist ((ψ x, t • w) : E × E) (ψ p, 0) < ρ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hxr.trans_le (min_le_left _ _), ?_⟩
        change dist (t • w) 0 < ρ
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hwn.ne']
        exact (half_lt_self hr).trans_le (min_le_left _ _)
      have h1 := hball hlt
      rw [hH0, dist_zero_right, hsmul _ hy, norm_smul, Real.norm_of_nonneg ht.le] at h1
      have h2 : ‖H (ψ x, w)‖ < 1 / t := by rwa [lt_div_iff₀' ht]
      calc ‖H (ψ x, w)‖ ≤ 1 / t := h2.le
        _ = 2 / r * ‖w‖ := by simp only [t]; field_simp
  calc ‖H (ψ x, w)‖ ≤ 2 / r * ‖w‖ := hbound
    _ ≤ 2 / r * (c * ν w) := by gcongr; exact hν w
    _ = 2 / r * c * ν w := by ring

/-- **The distance of a left invariant metric of a Banach–Lie group controls the topology**, if
the seminorm dominates the norm of the model: each neighborhood of `1` contains a ball of the
distance. -/
theorem distControlsNhds_of_norm_le [CompleteSpace E] [T2Space G] {ν : FinslerSeminorm E}
    {c : ℝ} (hc : 0 < c) (hν : ∀ v, ‖v‖ ≤ c * ν v) : DistControlsNhds G ν := by
  intro W hW
  obtain ⟨i, h1, C, hC, r, hr, hball⟩ :=
    (leftFinsler (G := G) ν).toFinslerLengthStructure.exists_chart_norm_le_dist
      (isBoundedBelow_leftFinsler hc hν) 1
  have hW' : i.1.symm ⁻¹' W ∈ 𝓝 (i.1 1) :=
    (i.1.continuousAt_symm (i.1.map_source h1)).preimage_mem_nhds (by rwa [i.1.left_inv h1])
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW'
  refine ⟨min (r / C) (ε / C), lt_min (div_pos hr hC) (div_pos hε hC), fun u hu ↦ ?_⟩
  obtain ⟨hus, hnorm⟩ :=
    hball u (hu.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hreal : ((leftFinsler ν).dist 1 u).toReal < ε / C :=
    ENNReal.toReal_lt_of_lt_ofReal (hu.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  have hmem : i.1 u ∈ Metric.ball (i.1 1) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖i.1 u - i.1 1‖ ≤ C * ((leftFinsler ν).dist 1 u).toReal := hnorm
      _ < C * (ε / C) := by gcongr
      _ = ε := by field_simp
  have h := hεW hmem
  rwa [mem_preimage, i.1.left_inv hus] at h

/-- **[Lar19, Theorem 3.26(2), (3)] for a split Lie subgroup of a Banach–Lie group**: `G / K`
is a manifold modeled on `𝔪`, with `ker π_{*1} = 𝔨`; if `ν` is `Ad_K`-invariant and dominates
the norm of the model, the distance of the quotient metric is `inf {d(g, h k) : k ∈ K}`, and it
separates points. -/
theorem IsSplitLieSubgroup.exists_isSlice_dist_separates [CompleteSpace E] [T2Space G]
    {exp : E → G} {K : Subgroup G} {𝔨 𝔪 : Submodule ℝ E} (hexp : IsExp E exp)
    (hK : IsSplitLieSubgroup exp K 𝔨 𝔪) {ν : FinslerSeminorm E} (hν : IsAdInvariantOn K ν)
    {c : ℝ} (hc : 0 < c) (hνc : ∀ v, ‖v‖ ≤ c * ν v) :
    ∃ (V : Set 𝔪) (τ : G → 𝔪) (hS : IsSlice E 𝔪 K V (fun x : 𝔪 ↦ exp (x : E)) τ),
      hS.lieKer = 𝔨 ∧
      (∀ g h : G, (hS.quotientMetric hν).dist (hS.proj g) (hS.proj h) =
        ⨅ k : K, (leftFinsler ν).dist g (h * k)) ∧
      ∀ x y : hS.Space, (hS.quotientMetric hν).dist x y = 0 → x = y := by
  obtain ⟨V, τ, hS, e, hd⟩ := hK.exists_isSlice_dist hexp hν
  exact ⟨V, τ, hS, e, hd, fun x y hxy ↦
    hS.eq_of_dist_quotientMetric_eq_zero hexp hν (distControlsNhds_of_norm_le hc hνc) hxy⟩

end LocallyConvex.LieGroups.MBLieGroup
