/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.SplitSubgroup
public import LocallyConvexLieGroups.Metric.QuotientSlice

/-!
# The quotient metric of `G / K` for a split Lie subgroup of a Banach–Lie group

Let `G` be a Lie group modeled on a Banach space `E`, with exponential map `exp`, and `K` a
split Lie subgroup with Lie algebra `𝔨` and complement `𝔪` (`MBLieGroup.IsSplitLieSubgroup`).
Then `M = G / K` is a manifold modeled on `𝔪`, and the kernel of `π_{*1}` is `𝔨`. Therefore
all the hypotheses of [Lar19, §3] hold with `Lie(K) = 𝔨`: for a seminorm `ν` on `E` invariant
under `Ad(K)`, the quotient metric `μ(π_* ġ) = inf {ν(g⁻¹ ġ - z) : z ∈ 𝔨}` exists on `M`, and

`d_μ(g K, h K) = inf {d_ν(g, h k) : k ∈ K}`

([Lar19, Theorem 3.26(2)]; `MBLieGroup.IsSlice.dist_quotientMetric_eq_iInf`, which holds for
every slice). This is the setting of [Lar19, Remark 3.3].

## Main results

* `MBLieGroup.IsSlice.lieKer_eq`: for a slice `x ↦ exp(x)` on a neighborhood of `0` in `𝔪`,
  `ker π_{*1} = 𝔨` if `E = 𝔪 ⊕ 𝔨` and `exp(𝔨) ⊆ K`.
* `MBLieGroup.IsSplitLieSubgroup.exists_isSlice_lieKer`: a split Lie subgroup has a slice with
  `ker π_{*1} = 𝔨`.
* `MBLieGroup.IsSplitLieSubgroup.isAdStable`: `Ad(K) 𝔨 ⊆ 𝔨`.
* `MBLieGroup.IsSplitLieSubgroup.exists_isSlice_dist`: [Lar19, Theorem 3.26(2)] on `G / K`.

## Infinite-dimensional subtleties

* Completeness of `E` is used only for the existence of the slice (inverse function theorem).
  `IsSlice.lieKer_eq` holds for a normed model.
* The seminorm `ν` is any continuous Finsler seminorm on `E`, not necessarily the norm of `E`,
  and not necessarily reversible.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [H. Upmeier, *Symmetric Banach Manifolds and Jordan C\*-Algebras*][Upm85]
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  {exp : E → G} {K : Subgroup G} {𝔨 𝔪 : Submodule ℝ E} {V : Set 𝔪} {τ : G → 𝔪}

namespace IsSlice

variable (hS : IsSlice E 𝔪 K V (fun x : 𝔪 ↦ exp (x : E)) τ)

/-- `π ∘ exp`, read in the chart of `G / K` at `π(1)`. -/
noncomputable def expRep (hS : IsSlice E 𝔪 K V (fun x : 𝔪 ↦ exp (x : E)) τ) (v : E) : 𝔪 :=
  chartAt 𝔪 (hS.proj 1) (hS.proj (exp v))

include hS

theorem contMDiffMB_proj_exp (hexp : IsExp E exp) :
    ContMDiffMB E 𝔪 1 (fun v : E ↦ hS.proj (exp v)) :=
  ContMDiffMBOn.comp isOpen_univ isOpen_univ (hS.smoothMBM_proj 1) (hexp.smooth 1)
    (mapsTo_univ _ _)

theorem isOpen_expRepDom (hexp : IsExp E exp) :
    IsOpen ((fun v : E ↦ hS.proj (exp v)) ⁻¹' (chartAt 𝔪 (hS.proj 1)).source) :=
  (chartAt 𝔪 (hS.proj 1)).open_source.preimage
    (continuousOn_univ.1 (hS.contMDiffMB_proj_exp hexp).1)

theorem zero_mem_expRepDom (hexp : IsExp E exp) :
    (0 : E) ∈ (fun v : E ↦ hS.proj (exp v)) ⁻¹' (chartAt 𝔪 (hS.proj 1)).source := by
  change hS.proj (exp 0) ∈ (chartAt 𝔪 (hS.proj 1)).source
  rw [hexp.exp_zero]
  exact mem_chart_source 𝔪 (hS.proj 1)

theorem contDiffMBOn_expRep (hexp : IsExp E exp) :
    ContDiffMBOn 1 hS.expRep
      ((fun v : E ↦ hS.proj (exp v)) ⁻¹' (chartAt 𝔪 (hS.proj 1)).source) :=
  (contMDiffMBOn_iff_contDiffMBOn (hS.isOpen_expRepDom hexp)).1
    (ContMDiffMBOn.comp (hS.isOpen_expRepDom hexp) (chartAt 𝔪 (hS.proj 1)).open_source
      (contMDiffMBOn_chart (_root_.chart_mem_atlas 𝔪 (hS.proj 1)))
      (contMDiffMBOn_mono (hS.contMDiffMB_proj_exp hexp) (subset_univ _)) fun _ hv ↦ hv)

/-- `π_{*1} v` is the derivative at `0` of `π ∘ exp` in the direction `v`. -/
theorem fiberMap_proj_one (hexp : IsExp E exp) (v : E) :
    fiberMap E 𝔪 hS.proj 1 v = dMB hS.expRep (0, v) := by
  have hexpc : Continuous exp := continuousOn_univ.1 (hexp.smooth 0).1
  set c := chartAt 𝔪 (hS.proj 1)
  set P : E → 𝔪 := c ∘ hS.proj ∘ (chartAt E (1 : G)).symm
  set D := chartDomain hS.proj univ (chartAt E (1 : G)) c
  have hD : IsOpen D := isOpen_chartDomain isOpen_univ (hS.smoothMBM_proj 1).1 _ c
  have hP : ContDiffMBOn 1 P D := (hS.smoothMBM_proj 1).2 1 (mem_univ 1)
  set e : E → E := fun y ↦ chartAt E (1 : G) (exp y)
  have hO : IsOpen (exp ⁻¹' (chartAt E (1 : G)).source) :=
    (chartAt E (1 : G)).open_source.preimage hexpc
  have he : ContDiffMBOn 1 e (exp ⁻¹' (chartAt E (1 : G)).source) :=
    (contMDiffMBOn_iff_contDiffMBOn hO).1
      (ContMDiffMBOn.comp hO (chartAt E (1 : G)).open_source
        (contMDiffMBOn_chart (_root_.chart_mem_atlas E (1 : G)))
        (contMDiffMBOn_mono (hexp.smooth 1) (subset_univ _)) fun v hv ↦ hv)
  set W := exp ⁻¹' (chartAt E (1 : G)).source ∩ e ⁻¹' D
  have hW : IsOpen W := he.1.isOpen_inter_preimage hO hD
  have e0 : e 0 = chartAt E (1 : G) 1 := by
    change chartAt E (1 : G) (exp 0) = _
    rw [hexp.exp_zero]
  have h0W : (0 : E) ∈ W := by
    refine ⟨?_, ?_⟩
    · change exp 0 ∈ (chartAt E (1 : G)).source
      rw [hexp.exp_zero]; exact mem_chart_source E (1 : G)
    · change e 0 ∈ D
      rw [e0]; exact mem_fiberMapDom hS.proj 1
  have h1 := ContDiffMBOn.dMB_comp hD hP (he.mono inter_subset_left) (fun y hy ↦ hy.2) h0W v
  have hd : dMB e (0, v) = v := hexp.dMB_chart v
  rw [hd, e0] at h1
  have hev : (P ∘ e) =ᶠ[𝓝 0] hS.expRep :=
    eventuallyEq_of_mem (hW.mem_nhds h0W) fun y hy ↦ by
      change c (hS.proj ((chartAt E (1 : G)).symm (chartAt E (1 : G) (exp y)))) = _
      rw [(chartAt E (1 : G)).left_inv hy.1]
      rfl
  exact h1.symm.trans (dMB_congr_of_eventuallyEq hev v)

/-- If `exp(t y) ∈ K` for all `t`, then `π_{*1} y = 0`. -/
theorem dMB_expRep_of_exp_mem (hexp : IsExp E exp) {y : E} (hy : ∀ t : ℝ, exp (t • y) ∈ K) :
    dMB hS.expRep (0, y) = 0 := by
  refine HasDirDerivAt.dMB_eq ?_
  unfold HasDirDerivAt
  refine tendsto_const_nhds.congr fun t ↦ ?_
  have h : hS.proj (exp (0 + t • y)) = hS.proj (exp 0) :=
    (hS.proj_eq_iff _ _).2 (by rw [zero_add, hexp.exp_zero, mul_one]; exact K.inv_mem (hy t))
  unfold expRep
  rw [h, sub_self, smul_zero]

/-- `π_{*1}` is injective on the complement `𝔪`. -/
theorem eq_zero_of_dMB_expRep (hexp : IsExp E exp) (h0 : (0 : 𝔪) ∈ V) (x : 𝔪)
    (hx : dMB hS.expRep (0, (x : E)) = 0) : x = 0 := by
  have hexpc : Continuous exp := continuousOn_univ.1 (hexp.smooth 0).1
  set c := chartAt 𝔪 (hS.proj 1)
  set χ := hS.chart 1
  set T' : 𝔪 → 𝔪 := χ ∘ c.symm
  set D' := c.target ∩ c.symm ⁻¹' χ.source
  have hD' : IsOpen D' := c.isOpen_inter_preimage_symm χ.open_source
  have hT' : SmoothMBOn T' D' :=
    smoothMBOn_transition (_root_.chart_mem_atlas 𝔪 (hS.proj 1)) (hS.chart_mem_atlas 1)
  set R : 𝔪 → 𝔪 := fun x' ↦ hS.expRep (x' : E)
  set pe : 𝔪 → hS.Space := fun x' ↦ hS.proj (exp (x' : E))
  have hpe : Continuous pe :=
    (continuousOn_univ.1 (hS.contMDiffMB_proj_exp hexp).1).comp continuous_subtype_val
  set U₂ := V ∩ pe ⁻¹' (c.source ∩ χ.source)
  have hU₂ : IsOpen U₂ := hS.isOpen.inter ((c.open_source.inter χ.open_source).preimage hpe)
  have hpe0 : pe 0 = hS.proj 1 := by
    change hS.proj (exp ((0 : 𝔪) : E)) = _
    rw [Submodule.coe_zero, hexp.exp_zero]
  have h0U₂ : (0 : 𝔪) ∈ U₂ := by
    refine ⟨h0, ?_⟩
    change pe 0 ∈ c.source ∩ χ.source
    rw [hpe0]
    exact ⟨mem_chart_source 𝔪 (hS.proj 1), hS.mk_mem_quotChart_source 1⟩
  have hR : ContDiffMBOn 1 R U₂ :=
    (ContDiffMBOn.comp_clm 𝔪.subtypeL (hS.isOpen_expRepDom hexp)
      (hS.contDiffMBOn_expRep hexp)).mono fun x' hx' ↦ hx'.2.1
  have hmaps : MapsTo R U₂ D' := fun x' hx' ↦ by
    refine ⟨c.map_source hx'.2.1, ?_⟩
    change c.symm (c (pe x')) ∈ χ.source
    rw [c.left_inv hx'.2.1]; exact hx'.2.2
  have hTR : ∀ x' ∈ U₂, T' (R x') = x' := fun x' hx' ↦ by
    change χ (c.symm (c (pe x'))) = x'
    rw [c.left_inv hx'.2.1]
    have e := hS.quotFun_mk (g := 1) (h := exp (x' : E))
      (by rw [inv_one, one_mul]; exact s_mem_dom hx'.1)
    rw [inv_one, one_mul] at e
    exact e.trans (hS.τ_s hx'.1)
  have h1 := ContDiffMBOn.dMB_comp hD' (hT' 1) hR hmaps h0U₂ x
  have hRx : dMB R (0, x) = dMB hS.expRep (0, (x : E)) := by
    unfold dMB
    congr 1
  have hev : (T' ∘ R) =ᶠ[𝓝 0] fun b ↦ (ContinuousLinearMap.id ℝ 𝔪) b :=
    eventuallyEq_of_mem (hU₂.mem_nhds h0U₂) fun x' hx' ↦ hTR x' hx'
  have h2 : dMB (T' ∘ R) (0, x) = x :=
    (dMB_congr_of_eventuallyEq hev x).trans
      ((ContinuousLinearMap.id ℝ 𝔪).hasDirDerivAt _ _).dMB_eq
  have h3 := (hT' 1).dMB_smul (hmaps h0U₂) 0 (0 : 𝔪)
  rw [zero_smul, zero_smul] at h3
  rw [h2, hRx, hx, h3] at h1
  exact h1

/-- **The kernel of `π_{*1}` is `𝔨`** ([Upm85, Theorem 8.19]), for a slice `x ↦ exp(x)` on a
neighborhood of `0` in a complement `𝔪` of `𝔨`, if `exp(𝔨) ⊆ K`. -/
theorem lieKer_eq (hexp : IsExp E exp) (hc : IsCompl 𝔪 𝔨) (h0 : (0 : 𝔪) ∈ V)
    (hexpK : ∀ y ∈ 𝔨, exp y ∈ K) : hS.lieKer = 𝔨 := by
  ext v
  rw [mem_lieKer, hS.fiberMap_proj_one hexp]
  constructor
  · intro hv
    have hvs : v ∈ 𝔪 ⊔ 𝔨 := by rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hvs
    rw [(hS.contDiffMBOn_expRep hexp).dMB_add (hS.isOpen_expRepDom hexp)
      (hS.zero_mem_expRepDom hexp),
      hS.dMB_expRep_of_exp_mem hexp (y := y) (fun t ↦ hexpK _ (𝔨.smul_mem t hy)),
      add_zero] at hv
    have h := hS.eq_zero_of_dMB_expRep hexp h0 ⟨x, hx⟩ hv
    have hx0 : x = 0 := congrArg Subtype.val h
    rw [hx0, zero_add]
    exact hy
  · intro hv
    exact hS.dMB_expRep_of_exp_mem hexp fun t ↦ hexpK _ (𝔨.smul_mem t hv)

end IsSlice

namespace IsSplitLieSubgroup

variable [CompleteSpace E]

/-- **A split Lie subgroup of a Banach–Lie group has a slice with `ker π_{*1} = 𝔨`**
([Upm85, Theorem 8.19]). -/
theorem exists_isSlice_lieKer (hexp : IsExp E exp) (hK : IsSplitLieSubgroup exp K 𝔨 𝔪) :
    ∃ (V : Set 𝔪) (τ : G → 𝔪) (hS : IsSlice E 𝔪 K V (fun x : 𝔪 ↦ exp (x : E)) τ),
      (0 : 𝔪) ∈ V ∧ hS.lieKer = 𝔨 := by
  obtain ⟨V, τ, h0, hS⟩ := hK.exists_isSlice hexp
  exact ⟨V, τ, hS, h0, hS.lieKer_eq hexp hK.isTopCompl.isCompl h0 hK.exp_mem⟩

/-- **`Ad(K) 𝔨 ⊆ 𝔨`** for a split Lie subgroup `K` with Lie algebra `𝔨`
([Lar19, Remark 3.15]). -/
theorem isAdStable (hexp : IsExp E exp) (hK : IsSplitLieSubgroup exp K 𝔨 𝔪) :
    IsAdStable K 𝔨 := by
  obtain ⟨V, τ, hS, -, e⟩ := hK.exists_isSlice_lieKer hexp
  rw [← e]
  exact hS.isAdStable_lieKer

/-- **[Lar19, Theorem 3.26(2)] for a split Lie subgroup of a Banach–Lie group**: `G / K` is a
manifold modeled on `𝔪`, with `ker π_{*1} = 𝔨`, and for every `Ad(K)`-invariant seminorm `ν` the
distance of its quotient metric is `d_μ(g K, h K) = inf {d_ν(g, h k) : k ∈ K}`. -/
theorem exists_isSlice_dist (hexp : IsExp E exp) (hK : IsSplitLieSubgroup exp K 𝔨 𝔪)
    {ν : FinslerSeminorm E} (hν : IsAdInvariantOn K ν) :
    ∃ (V : Set 𝔪) (τ : G → 𝔪) (hS : IsSlice E 𝔪 K V (fun x : 𝔪 ↦ exp (x : E)) τ),
      hS.lieKer = 𝔨 ∧ ∀ g h : G, (hS.quotientMetric hν).dist (hS.proj g) (hS.proj h) =
        ⨅ k : K, (leftFinsler ν).dist g (h * k) := by
  obtain ⟨V, τ, hS, -, e⟩ := hK.exists_isSlice_lieKer hexp
  exact ⟨V, τ, hS, e, fun g h ↦ hS.dist_quotientMetric_eq_iInf hexp hν g h⟩

end IsSplitLieSubgroup

end LocallyConvex.LieGroups.MBLieGroup
