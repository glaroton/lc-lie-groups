/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientDiscrete
public import LocallyConvexManifolds.Metric.FinslerTopology

/-!
# Continuity of the quotient distance ([Lar19, Theorem 3.26(5)])

Let `π : G → M` be a homogeneous projection with fibers `g K` and `μ` the quotient metric on
`TM` of an `Ad(K)`-invariant seminorm `ν` (`LocallyConvexLieGroups.Metric.QuotientManifold`).
[Lar19, Theorem 3.26(5)] asserts that if `π_* : TG → TM` is a quotient map, then `μ` and the
distance `d_M` are continuous for the topology of the manifold `M`.

## Main results

* `MBLieGroup.continuous_pathDist_mk`: `(g, h) ↦ d_M(gK, hK)` is continuous on `G × G`. No
  hypothesis on the topology of `M` is involved: `d_M(gK, hK) ≤ d_q(g, h)`, the distance `d_q`
  of the left invariant metric of the quotient seminorm is continuous on `G × G`, and `d_M`
  satisfies the triangle inequality.
* `MBLieGroup.continuous_dist_of_isOpenMap`: **if `π` is an open map, the distance of the
  quotient metric is continuous on `M × M`**, with values in `[0, ∞]`.
* `MBLieGroup.continuous_dist_quotientFinslerMetric`: the statement of [Lar19, Theorem 3.26(5)],
  for `π_*` a quotient map.
* `MBLieGroup.continuous_dist_discreteQuotient`: the distance of `G ⧸ Γ`, for `Γ` discrete, is
  continuous.

## Implementation notes

* The hypothesis of `continuous_dist_of_isOpenMap` is on `π`, not on `π_*`, and the continuity
  of `μ` on `TM` is neither assumed nor obtained there. The quotient metric need not be a Finsler
  metric for the distance to be continuous.
* As in [Lar19, Proposition 2.10], continuity says that the topology of the distance is
  **coarser** than that of `M`. The distance may be degenerate.

## L-uniform metrics

`MBLieGroup.continuous_quotDist_quotLengthStructure_mk` and
`MBLieGroup.continuous_dist_of_isOpenMap_of_isLUniform` are [Lar19, Theorem 3.26(5)] for an
L-uniform Finsler metric of `G` that is right invariant for `K`: `d_M(gK, hK) ≤ d_μ(g, h)`, and
the distance of a Finsler metric is continuous.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups

/-- A function `D : X → X → [0, ∞]` with the triangle inequality, such that `D(x₀, y) → 0` and
`D(y, x₀) → 0` as `y → x₀`, is continuous on `X × X`. It need not be symmetric. -/
theorem continuous_of_triangle_of_tendsto {X : Type*} [TopologicalSpace X] {D : X → X → ℝ≥0∞}
    (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hl : ∀ x₀, Tendsto (fun y ↦ D x₀ y) (𝓝 x₀) (𝓝 0))
    (hr : ∀ x₀, Tendsto (fun y ↦ D y x₀) (𝓝 x₀) (𝓝 0)) :
    Continuous fun p : X × X ↦ D p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  set d₀ := D x₀ y₀
  have hA : Tendsto (fun p : X × X ↦ D x₀ p.1) (𝓝 (x₀, y₀)) (𝓝 0) :=
    (hl x₀).comp continuous_fst.continuousAt
  have hA' : Tendsto (fun p : X × X ↦ D p.1 x₀) (𝓝 (x₀, y₀)) (𝓝 0) :=
    (hr x₀).comp continuous_fst.continuousAt
  have hB : Tendsto (fun p : X × X ↦ D p.2 y₀) (𝓝 (x₀, y₀)) (𝓝 0) :=
    (hr y₀).comp continuous_snd.continuousAt
  have hB' : Tendsto (fun p : X × X ↦ D y₀ p.2) (𝓝 (x₀, y₀)) (𝓝 0) :=
    (hl y₀).comp continuous_snd.continuousAt
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · -- lower bound: `d₀ ≤ D(x₀, x) + D(x, y) + D(y, y₀)`
    have hlim : Tendsto (fun p : X × X ↦ D x₀ p.1 + a + D p.2 y₀) (𝓝 (x₀, y₀))
        (𝓝 (0 + a + 0)) := (hA.add tendsto_const_nhds).add hB
    rw [zero_add, add_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).2 d₀ ha] with p hp
    by_contra hle
    rw [not_lt] at hle
    have h3 : d₀ ≤ D x₀ p.1 + D p.1 p.2 + D p.2 y₀ :=
      (htri x₀ p.2 y₀).trans (add_le_add_left (htri x₀ p.1 p.2) _)
    exact absurd (h3.trans (by gcongr)) (not_le.mpr hp)
  · -- upper bound: `D(x, y) ≤ D(x, x₀) + d₀ + D(y₀, y)`
    have hlim : Tendsto (fun p : X × X ↦ D p.1 x₀ + d₀ + D y₀ p.2) (𝓝 (x₀, y₀))
        (𝓝 (0 + d₀ + 0)) := (hA'.add tendsto_const_nhds).add hB'
    rw [zero_add, add_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).2 a ha] with p hp
    refine lt_of_le_of_lt ?_ hp
    exact (htri p.1 y₀ p.2).trans (add_le_add_left (htri p.1 x₀ y₀) _)

namespace MBLieGroup

universe u

variable {E F : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [MBManifold F M]
  {ν : FinslerSeminorm E} {𝔨 : Submodule ℝ E} {K : Subgroup G} {pr : G → M}

/-- **The distance `d_M` is continuous on `G × G`**: the map `(g, h) ↦ d_M(gK, hK)` is
continuous, with values in `[0, ∞]`. -/
theorem continuous_pathDist_mk (hν : IsAdInvariantOn K ν) (hst : IsAdStable K 𝔨) :
    Continuous fun p : G × G ↦ pathDist ν 𝔨 K (p.1 : G ⧸ K) (p.2 : G ⧸ K) := by
  have Hq := (hν.quotSeminorm hst).isRightInvariantDist
  refine continuous_of_triangle_of_tendsto
    (D := fun g h : G ↦ pathDist ν 𝔨 K (g : G ⧸ K) (h : G ⧸ K))
    (fun x y z ↦ Hq.quotDist_triangle _ _ _) (fun x₀ ↦ ?_) (fun x₀ ↦ ?_)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((leftFinsler (G := G) (quotSeminorm ν 𝔨)).tendsto_dist_left x₀) (fun _ ↦ zero_le)
      (fun y ↦ Hq.quotDist_mk_le x₀ y)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((leftFinsler (G := G) (quotSeminorm ν 𝔨)).tendsto_dist_right x₀) (fun _ ↦ zero_le)
      (fun y ↦ Hq.quotDist_mk_le y x₀)

/-- **[Lar19, Theorem 3.26(5)], for an open projection**: if `π : G → M` is an open map, the
distance of the quotient metric is continuous on `M × M`, with values in `[0, ∞]`. The metric
`μ` need not be continuous on `TM`. -/
theorem continuous_dist_of_isOpenMap {μ : FinslerLengthStructure F M}
    (hpr : IsHomogeneousProjection E F K pr)
    (hμ : IsQuotientField ν 𝔨 pr μ.toFinslerSeminormField) (hν : IsAdInvariantOn K ν)
    (hst : IsAdStable K 𝔨) (hopen : IsOpenMap pr) :
    Continuous fun p : M × M ↦ μ.dist p.1 p.2 := by
  have hq : IsOpenQuotientMap pr :=
    ⟨hpr.surjective, continuousOn_univ.mp hpr.contMDiff.1, hopen⟩
  rw [← (hq.prodMap hq).continuous_comp_iff]
  exact (continuous_pathDist_mk hν hst).congr fun p ↦ (dist_eq_pathDist hpr hμ hν hst p.1 p.2).symm

/-- **The distance `d_M` of an L-uniform metric is continuous on `G × G`**: the map
`(g, h) ↦ d_M(gK, hK)` is continuous, with values in `[0, ∞]`, since `d_M(gK, hK) ≤ d_{μ₀}(g, h)`
and the distance of a Finsler metric is continuous. -/
theorem continuous_quotDist_quotLengthStructure_mk {μ₀ : FinslerMetric E G} {L : G → ℝ}
    (hμ₀ : IsRightInvariantOn K μ₀) (hst : IsAdStable K 𝔨) (hL : IsLUniform μ₀ L) :
    Continuous fun p : G × G ↦
      quotDist (quotLengthStructure 𝔨 hL).dist K (p.1 : G ⧸ K) (p.2 : G ⧸ K) := by
  have Hq := hμ₀.isRightInvariantDist_quot hst hL
  refine continuous_of_triangle_of_tendsto
    (D := fun g h : G ↦ quotDist (quotLengthStructure 𝔨 hL).dist K (g : G ⧸ K) (h : G ⧸ K))
    (fun x y z ↦ Hq.quotDist_triangle _ _ _) (fun x₀ ↦ ?_) (fun x₀ ↦ ?_)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (μ₀.tendsto_dist_left x₀) (fun _ ↦ zero_le)
      (fun y ↦ (Hq.quotDist_mk_le x₀ y).trans (dist_quotLengthStructure_le hL x₀ y))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (μ₀.tendsto_dist_right x₀) (fun _ ↦ zero_le)
      (fun y ↦ (Hq.quotDist_mk_le y x₀).trans (dist_quotLengthStructure_le hL y x₀))

/-- **[Lar19, Theorem 3.26(5)], for an open projection and an L-uniform metric**: if
`π : G → M` is an open map, the distance of the quotient metric is continuous on `M × M`, with
values in `[0, ∞]`. The quotient metric need not be continuous on `TM`. -/
theorem continuous_dist_of_isOpenMap_of_isLUniform {μ : FinslerLengthStructure F M}
    {μ₀ : FinslerMetric E G} {L : G → ℝ} (hpr : IsHomogeneousProjection E F K pr)
    (hL : IsLUniform μ₀ L) (hμ : IsQuotientFieldOf μ₀ 𝔨 pr μ.toFinslerSeminormField)
    (hμ₀ : IsRightInvariantOn K μ₀) (hst : IsAdStable K 𝔨) (hopen : IsOpenMap pr) :
    Continuous fun p : M × M ↦ μ.dist p.1 p.2 := by
  have hq : IsOpenQuotientMap pr :=
    ⟨hpr.surjective, continuousOn_univ.mp hpr.contMDiff.1, hopen⟩
  rw [← (hq.prodMap hq).continuous_comp_iff]
  exact (continuous_quotDist_quotLengthStructure_mk hμ₀ hst hL).congr fun p ↦
    (dist_eq_quotDist hpr hL hμ hμ₀ hst p.1 p.2).symm

/-- **[Lar19, Theorem 3.26(5)]**: if `π_* : TG → TM` is a quotient map, the quotient metric is a
Finsler metric of `M`, and its distance is continuous on `M × M`. -/
theorem continuous_dist_quotientFinslerMetric
    (hq : Topology.IsQuotientMap (tangentMap E F pr)) {μ : FinslerSeminormField F M}
    (hμ : IsQuotientField ν 𝔨 pr μ) :
    Continuous fun p : M × M ↦ (quotientFinslerMetric hq hμ).dist p.1 p.2 :=
  (quotientFinslerMetric hq hμ).continuous_dist

/-- **The distance of `G ⧸ Γ` is continuous**, for a discrete subgroup `Γ` and an
`Ad(Γ)`-invariant seminorm. -/
theorem continuous_dist_discreteQuotient {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace E G] [MBLieGroup E G] (Γ : Subgroup G) [DiscreteTopology Γ]
    {ν : FinslerSeminorm E} (hν : IsAdInvariantOn Γ ν) :
    Continuous fun p : (G ⧸ Γ) × (G ⧸ Γ) ↦ (discreteQuotientLengthStructure Γ hν).dist p.1 p.2 := by
  have := isTopologicalGroup E G
  have hst : IsAdStable Γ (⊥ : Submodule ℝ E) := fun k _ z hz ↦ by
    rw [(Submodule.mem_bot ℝ).1 hz, AdAction_zero]; exact Submodule.zero_mem _
  exact continuous_dist_of_isOpenMap (isHomogeneousProjection_mk (E := E) Γ)
    (isQuotientField_mk Γ hν) hν hst QuotientGroup.isOpenMap_coe

end MBLieGroup

end LocallyConvex.LieGroups
