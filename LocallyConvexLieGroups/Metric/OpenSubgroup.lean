/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientLift
public import LocallyConvexLieGroups.Regular.OpenSubgroup

/-!
# Left invariant metrics on open subgroups

Let `U` be an open subgroup of the Lie group `G`, with the Lie group structure of
`LieGroup/OpenSubgroup.lean`, and `ν` a Finsler seminorm on the common Lie algebra. The left
invariant metrics defined by `ν` on `U` and on `G` have the same lengths, and the distance of
`U` is the restriction of the distance of `G`.

## Main results

* `MBLieGroup.isCkCurve_val_openSubgroup`, `MBLieGroup.isCkCurve_openSubgroup_of_val`: a curve
  in `U` is `C^k` if and only if it is `C^k` in `G`.
* `MBLieGroup.mem_openSubgroup_of_continuous`: a continuous curve in `G` that meets `U` stays
  in `U`.
* `MBLieGroup.length_val_openSubgroup`: curves in `U` have the same length in `U` and in `G`.
* `MBLieGroup.dist_val_openSubgroup`: **`d_U(x, y) = d_G(x, y)` for `x, y ∈ U`.**

## Implementation notes

* The inclusion `U → G` is the identity in the charts at `1`, so it preserves logarithmic
  derivatives (`HasLogDerivAt.map`), and the length is the integral of the seminorm of the
  logarithmic derivative.
* For the inequality `d_U ≤ d_G` the chains of arcs of `G` between points of `U` have to be
  chains in `U`: open subgroups are closed and `ℝ` is connected. For an open subset which is
  not a subgroup (not closed) the distance of the subset can be larger.
-/

@[expose] public section

open Set Filter Function TopologicalSpace
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  (U : OpenSubgroup G)

/-! ### Curves -/

/-- A `C^k` curve in `U` is a `C^k` curve in `G`. -/
theorem isCkCurve_val_openSubgroup {k : ℕ} {q : ℝ → U} (hq : IsCkCurve E k q) :
    IsCkCurve E k (fun t ↦ (q t : G)) :=
  hq.comp (smoothMBM_subtype_val (U : Opens G) k)

/-- A curve in `U` which is `C^k` in `G` is `C^k` in `U`. -/
theorem isCkCurve_openSubgroup_of_val {k : ℕ} {q : ℝ → U}
    (hq : IsCkCurve E k (fun t ↦ (q t : G))) : IsCkCurve E k q := by
  have hqc : Continuous q := continuous_induced_rng.2 hq.1
  refine ⟨hqc, fun i ↦ ?_⟩
  have hO : IsOpen (q ⁻¹' i.1.source) := i.1.open_source.preimage hqc
  refine ContDiffMBOn.of_local hO fun t ht ↦ ?_
  set j := chartAt E (q t : G)
  have hW : IsOpen ((fun r ↦ (q r : G)) ⁻¹' j.source) := j.open_source.preimage hq.1
  refine ⟨(fun r ↦ (q r : G)) ⁻¹' j.source, hW, mem_chart_source E (q t : G), ?_⟩
  have hj := hq.2 ⟨j, chart_mem_atlas E (q t : G)⟩
  have hrep := (smoothMBMOn_openSubgroupRetr (E := E) U k).contDiffMBOn_chart_of_mem_maximalAtlas
    U.isOpen ((mbGroupoid E).chart_mem_maximalAtlas (q t : G))
    ((mbGroupoid E).subset_maximalAtlas i.2)
  have hD : IsOpen (chartDomain (openSubgroupRetr U) (U : Set G) j i.1) :=
    isOpen_chartDomain U.isOpen (smoothMBMOn_openSubgroupRetr (E := E) U k).1 _ _
  have hcomp := ContDiffMBOn.comp (hO.inter hW) hD hrep
    (hj.mono inter_subset_right) fun r hr ↦ by
      refine ⟨j.map_source hr.2, ?_, ?_⟩
      · change j.symm (j (q r : G)) ∈ (U : Set G)
        rw [j.left_inv hr.2]
        exact (q r).2
      · change openSubgroupRetr U (j.symm (j (q r : G))) ∈ i.1.source
        rw [j.left_inv hr.2, openSubgroupRetr_of_mem U (q r).2]
        exact hr.1
  refine ContDiffMBOn.congr_of_isOpen (hO.inter hW) (fun r hr ↦ ?_) hcomp
  change i.1 (openSubgroupRetr U (j.symm (j (q r : G)))) = i.1 (q r)
  rw [j.left_inv hr.2, openSubgroupRetr_of_mem U (q r).2]

omit [ChartedSpace E G] [MBLieGroup E G] in
/-- A continuous curve in `G` that meets the open subgroup `U` stays in `U`: open subgroups
are closed. -/
theorem mem_openSubgroup_of_continuous [IsTopologicalGroup G] {γ : ℝ → G}
    (hγ : Continuous γ) {a : ℝ}
    (ha : γ a ∈ U) (t : ℝ) : γ t ∈ U := by
  have hcl : IsClopen (γ ⁻¹' (U : Set G)) :=
    ⟨U.isClosed.preimage hγ, U.isOpen.preimage hγ⟩
  have := hcl.eq_univ ⟨a, ha⟩
  exact (this ▸ mem_univ t : t ∈ γ ⁻¹' (U : Set G))

/-! ### Lengths and distances -/

variable (ν : FinslerSeminorm E)

/-- The length of a curve in `U` is its length in `G`, for the left invariant metrics of the
same seminorm. -/
theorem length_val_openSubgroup {q : ℝ → U} (hq : IsCkCurve E 1 q) (a b : ℝ) :
    (leftFinsler (G := G) ν).length (fun t ↦ (q t : G)) a b =
      (leftFinsler (G := U) ν).length q a b := by
  have hξ := fun t ↦ hasLogDerivAt_leftTriv_velocity hq t
  have hξ' : ∀ t, HasLogDerivAt E (fun s ↦ (q s : G)) (leftTriv E (velocity E q t)) t :=
    fun t ↦ by
      have h := (hξ t).map (isHom_openSubgroupIncl (E := E) U)
      rwa [dMB_localRep_openSubgroupIncl] at h
  rw [length_eq_integral ν (isCkCurve_val_openSubgroup U hq) hξ', length_eq_integral ν hq hξ]

/-- A chain of arcs in `U` is a chain in `G`, of the same length. -/
theorem reach_val_openSubgroup {x y : U} {L : ℝ}
    (h : (leftFinsler (G := U) ν).toFinslerLengthStructure.Reach x y L) :
    (leftFinsler (G := G) ν).toFinslerLengthStructure.Reach (x : G) (y : G) L := by
  induction h with
  | refl x => exact FinslerLengthStructure.Reach.refl _
  | cons hγ hab _ ih =>
    have hl := length_val_openSubgroup U ν hγ
    simp only [FinslerMetric.length] at hl
    rw [← hl]
    exact FinslerLengthStructure.Reach.cons (isCkCurve_val_openSubgroup U hγ) hab ih

/-- A chain of arcs in `G` that starts in `U` is a chain in `U`. -/
theorem exists_reach_openSubgroup {x y : G} {L : ℝ}
    (h : (leftFinsler (G := G) ν).toFinslerLengthStructure.Reach x y L) (hx : x ∈ U) :
    ∃ hy : y ∈ U, (leftFinsler (G := U) ν).toFinslerLengthStructure.Reach
      (⟨x, hx⟩ : U) ⟨y, hy⟩ L := by
  induction h with
  | refl x => exact ⟨hx, FinslerLengthStructure.Reach.refl _⟩
  | @cons γ a b y L hγ hab _ ih =>
    have := isTopologicalGroup E G
    have hmem := mem_openSubgroup_of_continuous U hγ.1 hx
    obtain ⟨hy, hr⟩ := ih (hmem b)
    refine ⟨hy, ?_⟩
    have hq : IsCkCurve E 1 (fun t ↦ (⟨γ t, hmem t⟩ : U)) :=
      isCkCurve_openSubgroup_of_val U hγ
    have hl := length_val_openSubgroup U ν hq a b
    simp only [FinslerMetric.length] at hl
    rw [hl]
    exact FinslerLengthStructure.Reach.cons hq hab hr

/-- **The left invariant distance of an open subgroup is the restriction of the distance of the
group**, for the left invariant metrics of the same seminorm. -/
theorem dist_val_openSubgroup (x y : U) :
    (leftFinsler (G := G) ν).dist (x : G) (y : G) = (leftFinsler (G := U) ν).dist x y := by
  refine le_antisymm (le_iInf fun L ↦ ?_) (le_iInf fun L ↦ ?_)
  · exact (leftFinsler (G := G) ν).toFinslerLengthStructure.dist_le_of_reach
      (reach_val_openSubgroup U ν L.2)
  · obtain ⟨hy, hr⟩ := exists_reach_openSubgroup U ν L.2 x.2
    exact (leftFinsler (G := U) ν).toFinslerLengthStructure.dist_le_of_reach hr

end LocallyConvex.LieGroups.MBLieGroup
