/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientSlice
public import LocallyConvexLieGroups.Metric.LocalMinimality

/-!
# The quotient distance of `G / K` separates points ([Lar19, Theorem 3.26(3)])

Let `K` be a subgroup of the Lie group `G` with a slice, and `ν` an `Ad(K)`-invariant Finsler
seminorm, with left invariant distance `d_ν` on `G`. The quotient distance of `M = G / K`,
`d_μ(g K, h K) = inf_k d_ν(g, h k)`, separates the points of `M` if the cosets of `K` are closed
for `d_ν` ([Lar19, Remark 3.10, Theorem 3.26(3)]). Since a subgroup with a slice is closed in
the manifold topology, it suffices that **small `d_ν`-balls around `1` are small in the manifold
topology** (`MBLieGroup.DistControlsNhds`): the topology of `d_ν` is finer than that of `G`.

This holds when `exp` is a chart on a ball of `ν` and small balls of `ν` are small in the model
(`IsExpBall`, [Lar19, Theorem 4.11, Corollary 4.14]): then the `d_ν`-ball of radius `r` around
`1` is `exp({ν < r})`.

## Main definitions

* `MBLieGroup.DistControlsNhds ν`: each neighborhood of `1` contains a `d_ν`-ball around `1`.

## Main results

* `MBLieGroup.IsSlice.inv_mul_mem_of_iInf_dist_eq_zero`: the cosets of `K` are closed for `d_ν`
  ([Lar19, Remark 3.10]).
* `MBLieGroup.IsSlice.eq_of_dist_quotientMetric_eq_zero`: **[Lar19, Theorem 3.26(3)] on
  `G / K`**.
* `MBLieGroup.IsSlice.exists_dist_quotientMetric_ball_subset`,
  `MBLieGroup.IsSlice.tendsto_iff_dist_quotientMetric_tendsto_zero`: the quotient distance
  induces the topology of `G / K`.
* `MBLieGroup.IsExpBall.distControlsNhds`: the hypothesis holds for an exponential ball.

## Infinite-dimensional and asymmetric subtleties

* `DistControlsNhds` is a hypothesis: for a continuous seminorm `ν` which is not a norm of the
  model (a weak metric), the topology of `d_ν` is strictly coarser than the manifold topology
  and `d_ν` may even vanish at some pairs of different points.
* The distance is taken from `1`: for an asymmetric `ν`, `d_ν(1, u)` and `d_ν(u, 1)` differ.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E F : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

variable (G) in
/-- Each neighborhood of `1` in `G` contains a ball around `1` of the left invariant distance of
`ν`: the topology of the distance is finer than the manifold topology. -/
def DistControlsNhds (ν : FinslerSeminorm E) : Prop :=
  ∀ W ∈ 𝓝 (1 : G), ∃ ε : ℝ, 0 < ε ∧
    ∀ u : G, (leftFinsler ν).dist 1 u < ENNReal.ofReal ε → u ∈ W

namespace IsSlice

variable {K : Subgroup G} {V : Set F} {s : F → G} {τ : G → F} (hS : IsSlice E F K V s τ)
  {ν : FinslerSeminorm E}

include hS

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] in
/-- **The cosets of `K` are closed for the distance of `ν`** ([Lar19, Remark 3.10]), if this
distance controls the topology of `G`. -/
theorem inv_mul_mem_of_iInf_dist_eq_zero (hd : DistControlsNhds G ν) (g h : G)
    (h0 : ⨅ k : K, (leftFinsler ν).dist g (h * k) = 0) : h⁻¹ * g ∈ K := by
  have := isTopologicalGroup E G
  by_contra hgh
  have hW : IsOpen {u : G | h⁻¹ * g * u ∈ (K : Set G)ᶜ} :=
    hS.isClosed_subgroup.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have h1 : (1 : G) ∈ {u : G | h⁻¹ * g * u ∈ (K : Set G)ᶜ} := by
    change h⁻¹ * g * 1 ∉ K
    rwa [mul_one]
  obtain ⟨ε, hε, hball⟩ := hd _ (hW.mem_nhds h1)
  have hlt : ⨅ k : K, (leftFinsler ν).dist g (h * k) < ENNReal.ofReal ε := by
    rw [h0]; exact ENNReal.ofReal_pos.2 hε
  obtain ⟨k, hk⟩ := iInf_lt_iff.1 hlt
  have e : (leftFinsler ν).dist g (h * k) = (leftFinsler ν).dist 1 (g⁻¹ * (h * k)) := by
    rw [← dist_mul_left (ν := ν) g⁻¹ g (h * k), inv_mul_cancel]
  rw [e] at hk
  have hmem := hball _ hk
  have e2 : h⁻¹ * g * (g⁻¹ * (h * k)) = k := by group
  change h⁻¹ * g * (g⁻¹ * (h * k)) ∉ K at hmem
  rw [e2] at hmem
  exact hmem k.2

/-- **[Lar19, Theorem 3.26(3)] on `G / K`**: the distance of the quotient metric separates
points, if the distance of `ν` controls the topology of `G`. -/
theorem eq_of_dist_quotientMetric_eq_zero {exp : E → G} (hexp : IsExp E exp)
    (hν : IsAdInvariantOn K ν) (hd : DistControlsNhds G ν) {x y : hS.Space}
    (hxy : (hS.quotientMetric hν).dist x y = 0) : x = y := by
  obtain ⟨g, rfl⟩ := hS.proj_surjective x
  obtain ⟨h, rfl⟩ := hS.proj_surjective y
  rw [hS.dist_quotientMetric_eq_iInf hexp hν] at hxy
  have hk := hS.inv_mul_mem_of_iInf_dist_eq_zero hd g h hxy
  exact ((hS.proj_eq_iff h g).2 hk).symm

/-- **Small balls of the quotient distance are small in the topology of `G / K`**: each
neighborhood of `x` contains a ball `{y : d_μ(x, y) < ε}`, if the distance of `ν` controls the
topology of `G`. -/
theorem exists_dist_quotientMetric_ball_subset {exp : E → G} (hexp : IsExp E exp)
    (hν : IsAdInvariantOn K ν) (hd : DistControlsNhds G ν) {x : hS.Space} {W : Set hS.Space}
    (hW : W ∈ 𝓝 x) : ∃ ε : ℝ, 0 < ε ∧
      ∀ y : hS.Space, (hS.quotientMetric hν).dist x y < ENNReal.ofReal ε → y ∈ W := by
  have := isTopologicalGroup E G
  obtain ⟨g, rfl⟩ := hS.proj_surjective x
  have hcont : Continuous fun u : G ↦ hS.proj (g * u) :=
    (continuousOn_univ.1 (hS.smoothMBM_proj 0).1).comp (continuous_const.mul continuous_id)
  have h1 : (fun u : G ↦ hS.proj (g * u)) ⁻¹' W ∈ 𝓝 (1 : G) :=
    hcont.continuousAt.preimage_mem_nhds (by rwa [mul_one])
  obtain ⟨ε, hε, hball⟩ := hd _ h1
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  obtain ⟨h, rfl⟩ := hS.proj_surjective y
  rw [hS.dist_quotientMetric_eq_iInf hexp hν] at hy
  obtain ⟨k, hk⟩ := iInf_lt_iff.1 hy
  have e : (leftFinsler ν).dist g (h * k) = (leftFinsler ν).dist 1 (g⁻¹ * (h * k)) := by
    rw [← dist_mul_left (ν := ν) g⁻¹ g (h * k), inv_mul_cancel]
  rw [e] at hk
  have hmem : hS.proj (g * (g⁻¹ * (h * k))) ∈ W := hball _ hk
  rw [mul_inv_cancel_left] at hmem
  have e2 : hS.proj (h * k) = hS.proj h :=
    ((hS.proj_eq_iff h (h * k)).2 (by rw [inv_mul_cancel_left]; exact k.2)).symm
  rwa [e2] at hmem

/-- **The quotient distance induces the topology of `G / K`**, if the distance of `ν` controls
the topology of `G`: `y_i → x` if and only if `d_μ(x, y_i) → 0`. -/
theorem tendsto_iff_dist_quotientMetric_tendsto_zero {exp : E → G} (hexp : IsExp E exp)
    (hν : IsAdInvariantOn K ν) (hd : DistControlsNhds G ν) {ι : Type*} {l : Filter ι}
    {y : ι → hS.Space} {x : hS.Space} :
    Tendsto y l (𝓝 x) ↔
      Tendsto (fun i ↦ (hS.quotientMetric hν).dist x (y i)) l (𝓝 0) := by
  constructor
  · intro h
    have hc := (hS.continuous_dist_quotientMetric hν).tendsto (x, x)
    have h2 : Tendsto (fun i ↦ (x, y i)) l (𝓝 (x, x)) := tendsto_const_nhds.prodMk_nhds h
    have h3 := hc.comp h2
    simpa [Function.comp_def] using h3
  · intro h
    rw [tendsto_def]
    intro W hW
    obtain ⟨ε, hε, hball⟩ := hS.exists_dist_quotientMetric_ball_subset hexp hν hd hW
    filter_upwards [h (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε))] with i hi
    exact hball _ hi

end IsSlice

/-- **The distance of an exponential ball controls the topology**: if `exp` is a chart on the
ball `{ν < R}` ([Lar19, Theorem 4.11]) and small balls of `ν` are small in the model, then each
neighborhood of `1` contains a ball of the distance of `ν`
([Lar19, Corollary 4.14]). -/
theorem IsExpBall.distControlsNhds {ν : FinslerSeminorm E} {exp : E → G} {log : G → E} {R : ℝ}
    (hB : IsExpBall E ν exp log R) (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hsmall : ∀ U ∈ 𝓝 (0 : E), ∃ r : ℝ, 0 < r ∧ {v | ν v < r} ⊆ U) :
    DistControlsNhds G ν := by
  intro W hW
  have hpre : exp ⁻¹' W ∈ 𝓝 (0 : E) :=
    hexp.continuous.continuousAt.preimage_mem_nhds (by rwa [hexp.exp_zero])
  obtain ⟨r, hr, hsub⟩ := hsmall _ hpre
  refine ⟨min r R, lt_min hr hB.pos, fun u hu ↦ ?_⟩
  have himg := hB.image_ball_eq hexp hν (min_le_right r R)
  have hu' : u ∈ exp '' {v | ν v < min r R} := by rw [himg]; exact hu
  obtain ⟨v, hv, rfl⟩ := hu'
  exact hsub (lt_of_lt_of_le hv (min_le_left r R))

end LocallyConvex.LieGroups.MBLieGroup
