/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientField
public import LocallyConvexLieGroups.Metric.QuotientDiscrete

/-!
# Homogeneous projections with local sections ([Lar19, Remark 3.3])

Let `π : G → M` be a `C¹` map of a Lie group onto a manifold, with fibers the cosets `g K`. In
`LocallyConvexLieGroups.Metric.QuotientManifold` and `LocallyConvexLieGroups.Metric.QuotientField`
the local lifting of curves, the surjectivity of `π_*` and the openness of each
`π_{*g} : T_g G → T_{π g} M` are hypotheses. Here they are derived from the existence of **`C¹`
local sections** of `π` (`HasLocalSections`): every point of `M` has an open neighborhood `V` and
a `C¹` map `σ : V → G` with `π ∘ σ = id`.

For Banach manifolds this is the case of a submersion ([Lar19, Remark 3.3]): `ker π_{*g}` is
complemented. It is the case of a discrete `K`, and of a semidirect product `N ⋊ G → G`
(`LocallyConvexLieGroups.Metric.QuotientSemidirect`).

## Main results

* `tangentMap_comp_of_eventuallyEq_of_mem`: a chain rule for maps defined on open sets.
* `MBLieGroup.exists_lift_of_sections`: `C¹` curves of `M` lift locally to `G`.
* `MBLieGroup.isHomogeneousProjection_of_sections`: `π` is a homogeneous projection.
* `MBLieGroup.exists_section_through`: there is a local section through every `g ∈ G`.
* `MBLieGroup.fiberMap_fiberMap_section`: `π_{*g} ∘ σ_{*π g} = id`.
* `MBLieGroup.isOpenMap_fiberMap_of_sections`: each `π_{*g}` is open.
* `MBLieGroup.surjective_tangentMap_of_sections`: `π_*` is surjective.
* `MBLieGroup.hasQuotientDifferential_of_sections`: with sections, the differential of `π` is a
  quotient by `g 𝔨` as soon as vectors of `T_g G` with the same image differ by an element of
  `g 𝔨`.

## Infinite-dimensional subtleties

* Local sections are a hypothesis. They exist if and only if `π` is locally a projection of a
  product; a continuous linear surjection of locally convex spaces need not have a continuous
  linear right inverse, even between Banach spaces.
* That `ker π_{*g} ⊆ g 𝔨` is not derived from the sections: it says that `K` is tangent to `𝔨`,
  and remains a hypothesis.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups

universe u

section ChainRule

variable {E F H : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
  [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MBManifold E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [MBManifold F N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [MBManifold H P]

/-- **A local chain rule**: if `f` is `C¹` on an open set `U ∋ x`, `h` is `C¹` on an open set
`V ∋ f x` and `h ∘ f = k` near `x`, then `Th (Tf v) = Tk v` for `v ∈ T_x M`. -/
theorem tangentMap_comp_of_eventuallyEq_of_mem {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffMBOn (E := E) (F := F) 1 f U) {x : M} (hxU' : x ∈ U) {h : N → P}
    {V : Set N} (hV : IsOpen V) (hh : ContMDiffMBOn (E := F) (F := H) 1 h V) {k : M → P}
    (hxV : f x ∈ V) (hk : h ∘ f =ᶠ[𝓝 x] k) (a : E) :
    tangentMap F H h (tangentMap E F f ⟨x, a⟩) = tangentMap E H k ⟨x, a⟩ := by
  have hx : h (f x) = k x := hk.self_of_nhds
  set c := chartAt E x
  set c' := chartAt F (f x)
  have key : dMB (chartAt H (h (f x)) ∘ h ∘ c'.symm) (c' (f x), dMB (c' ∘ f ∘ c.symm) (c x, a)) =
      dMB (chartAt H (h (f x)) ∘ k ∘ c.symm) (c x, a) := by
    set c'' := chartAt H (h (f x))
    have hfc : ContinuousAt f x := hf.1.continuousAt (hU.mem_nhds hxU')
    have hD₂ : IsOpen (chartDomain h V c' c'') := isOpen_chartDomain hV hh.1 c' c''
    have hφ : ContDiffMBOn 1 (c'' ∘ h ∘ c'.symm) (chartDomain h V c' c'') := hh.2 (f x) hxV
    have hψ : ContDiffMBOn 1 (c' ∘ f ∘ c.symm) (chartDomain f U c c') := hf.2 x hxU'
    have hcx : c.symm (c x) = x := c.left_inv (mem_chart_source E x)
    have hpt : (c' ∘ f ∘ c.symm) (c x) = c' (f x) := by simp [hcx]
    have hxU : c x ∈ chartDomain f U c c' ∩ (c' ∘ f ∘ c.symm) ⁻¹' chartDomain h V c' c'' := by
      refine ⟨⟨c.map_source (mem_chart_source E x), ?_⟩, ?_⟩
      · rw [mem_preimage, hcx]; exact ⟨hxU', mem_chart_source F _⟩
      · rw [mem_preimage, hpt]
        refine ⟨c'.map_source (mem_chart_source F _), ?_⟩
        rw [mem_preimage, c'.left_inv (mem_chart_source F _)]
        exact ⟨hxV, mem_chart_source H _⟩
    have e1 := ContDiffMBOn.dMB_comp hD₂ hφ (hψ.mono inter_subset_left) (fun z hz ↦ hz.2) hxU a
    rw [hpt] at e1
    have hev : (c'' ∘ h ∘ c'.symm) ∘ (c' ∘ f ∘ c.symm) =ᶠ[𝓝 (c x)] c'' ∘ k ∘ c.symm := by
      have ht : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
        have := (c.continuousAt_symm (c.map_source (mem_chart_source E x))).tendsto
        rwa [hcx] at this
      have h1 : ∀ᶠ w in 𝓝 x, f w ∈ c'.source :=
        hfc.preimage_mem_nhds (c'.open_source.mem_nhds (mem_chart_source F _))
      filter_upwards [ht.eventually h1, ht.eventually hk] with z hz1 hz2
      simp only [Function.comp_apply]
      rw [c'.left_inv hz1]
      exact congrArg c'' hz2
    rw [← dMB_congr_of_eventuallyEq hev a, e1]
  change (⟨h (f x), _⟩ : TangentBundle H P) =
    ⟨k x, dMB (chartAt H (k x) ∘ k ∘ c.symm) (c x, a)⟩
  rw [← hx]
  exact congrArg (fun v : H ↦ (⟨h (f x), v⟩ : TangentBundle H P)) key

end ChainRule

namespace MBLieGroup

variable {E F : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [MBManifold F M]
  {𝔨 : Submodule ℝ E} {K : Subgroup G} {pr : G → M}

variable (E F) in
/-- **`π : G → M` has `C¹` local sections**: every point of `M` has an open neighborhood `V` and
a map `σ`, of class `C¹` on `V`, with `π ∘ σ = id` on `V`. -/
def HasLocalSections (pr : G → M) : Prop :=
  ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ σ : M → G,
    ContMDiffMBOn (E := F) (F := E) 1 σ V ∧ ∀ y ∈ V, pr (σ y) = y

/-- **With local sections, `C¹` curves of `M` lift locally to `G`** ([Lar19, Remark 3.2]). -/
theorem exists_lift_of_sections (hsec : HasLocalSections E F pr) {γ : ℝ → M}
    (hγ : IsCkCurve F 1 γ) (t₀ : ℝ) :
    ∃ Λ : ℝ → G, IsCkCurve E 1 Λ ∧ ∀ᶠ t in 𝓝 t₀, pr (Λ t) = γ t := by
  obtain ⟨V, hV, hxV, σ, hσ, hσid⟩ := hsec (γ t₀)
  have hmem : γ ⁻¹' V ∈ 𝓝 t₀ := hγ.1.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  set ρ := cutoffId t₀ (ε / 2)
  have hρ : ContDiffMBOn 1 ρ univ :=
    (contDiffMBOn_iff_contDiffOn isOpen_univ).2 (contDiff_cutoffId t₀ (ε / 2)).contDiffOn
  have hρV : ∀ t, γ (ρ t) ∈ V := fun t ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    linarith [abs_cutoffId_sub_lt (t₀ := t₀) (half_pos hε) t])
  refine ⟨σ ∘ (γ ∘ ρ), (hγ.comp_contDiffMBOn hρ).comp_of_mapsTo hV hσ hρV, ?_⟩
  have hnhds : Metric.ball t₀ (ε / 2) ∈ 𝓝 t₀ := Metric.ball_mem_nhds _ (half_pos hε)
  filter_upwards [hnhds] with t ht
  have hρt : ρ t = t := cutoffId_of_abs_le (half_pos hε) (by
    rw [Metric.mem_ball, Real.dist_eq] at ht; exact ht.le)
  change pr (σ (γ (ρ t))) = γ t
  rw [hσid _ (hρV t), hρt]

/-- **A `C¹` map with fibers `g K` and local sections is a homogeneous projection**
([Lar19, Definition 3.1]). -/
theorem isHomogeneousProjection_of_sections (hC : ContMDiffMB E F 1 pr)
    (heq : ∀ g h : G, pr g = pr h ↔ g⁻¹ * h ∈ K) (hsec : HasLocalSections E F pr) :
    IsHomogeneousProjection E F K pr where
  contMDiff := hC
  surjective x := by
    obtain ⟨V, -, hxV, σ, -, hσid⟩ := hsec x
    exact ⟨σ x, hσid x hxV⟩
  eq_iff := heq
  exists_lift _ hγ t₀ := exists_lift_of_sections hsec hγ t₀

/-- There is a local section through every point of `G`. -/
theorem exists_section_through (hpr : IsHomogeneousProjection E F K pr)
    (hsec : HasLocalSections E F pr) (g : G) :
    ∃ V : Set M, IsOpen V ∧ pr g ∈ V ∧ ∃ σ : M → G,
      ContMDiffMBOn (E := F) (F := E) 1 σ V ∧ (∀ y ∈ V, pr (σ y) = y) ∧ σ (pr g) = g := by
  obtain ⟨V, hV, hxV, σ, hσ, hσid⟩ := hsec (pr g)
  have hk : (σ (pr g))⁻¹ * g ∈ K := (hpr.eq_iff _ _).1 (hσid _ hxV)
  refine ⟨V, hV, hxV, (fun x ↦ x * ((σ (pr g))⁻¹ * g)) ∘ σ, ?_, fun y hy ↦ ?_, ?_⟩
  · exact ContMDiffMBOn.comp hV isOpen_univ (smoothMBM_mul_right (E := E) _ 1) hσ
      (mapsTo_univ _ _)
  · change pr (σ y * ((σ (pr g))⁻¹ * g)) = y
    rw [hpr.apply_mul_mem _ hk, hσid y hy]
  · change σ (pr g) * ((σ (pr g))⁻¹ * g) = g
    rw [mul_inv_cancel_left]

/-- **`π_{*g} ∘ σ_{*π g} = id`** for a local section `σ` through `g`. -/
theorem fiberMap_fiberMap_section (hpr : IsHomogeneousProjection E F K pr) {g : G}
    {V : Set M} (hV : IsOpen V) (hgV : pr g ∈ V) {σ : M → G}
    (hσ : ContMDiffMBOn (E := F) (F := E) 1 σ V) (hσid : ∀ y ∈ V, pr (σ y) = y)
    (hσg : σ (pr g) = g) (v : F) :
    fiberMap E F pr g (fiberMap F E σ (pr g) v) = v := by
  have hev : pr ∘ σ =ᶠ[𝓝 (pr g)] id := by
    filter_upwards [hV.mem_nhds hgV] with y hy using hσid y hy
  have h1 := tangentMap_comp_of_eventuallyEq_of_mem hV hσ hgV isOpen_univ hpr.contMDiff
    (mem_univ _) hev v
  rw [tangentMap_id] at h1
  have key : ∀ g' : G, g' = g → ∀ w : E,
      tangentMap E F pr (⟨g', w⟩ : TangentBundle E G) = ⟨pr g, v⟩ →
        fiberMap E F pr g w = v := by
    rintro g' rfl w hw
    exact TotalSpace.mk_inj.mp hw
  exact key _ hσg _ h1

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] [Group G]
  [MBLieGroup E G] [MBManifold F M] in
/-- The differential of a local section is continuous on each tangent space. -/
theorem continuous_fiberMap_section {V : Set M} {x : M} (hxV : x ∈ V) {σ : M → G}
    (hσ : ContMDiffMBOn (E := F) (F := E) 1 σ V) : Continuous (fiberMap F E σ x) := by
  refine (hσ.2 x hxV).continuous_dMB ⟨(chartAt F x).map_source (mem_chart_source F x), ?_⟩
  rw [mem_preimage, (chartAt F x).left_inv (mem_chart_source F x)]
  exact ⟨hxV, mem_chart_source E _⟩

/-- **With local sections, each `π_{*g} : T_g G → T_{π g} M` is open**: it has a continuous
linear right inverse. -/
theorem isOpenMap_fiberMap_of_sections (hpr : IsHomogeneousProjection E F K pr)
    (hsec : HasLocalSections E F pr) (g : G) : IsOpenMap (fiberMap E F pr g) := by
  obtain ⟨V, hV, hgV, σ, hσ, hσid, hσg⟩ := exists_section_through hpr hsec g
  have hs := fiberMap_fiberMap_section hpr hV hgV hσ hσid hσg
  have hsc := continuous_fiberMap_section (E := E) hgV hσ
  set s := fiberMap F E σ (pr g)
  set D := fiberMap E F pr g
  have hadd : ∀ a b : E, D (a + b) = D a + D b := fiberMap_add hpr.contMDiff g
  refine IsOpenMap.of_sections fun a ↦
    ⟨fun v ↦ s v + (a - s (D a)), ?_, ?_, fun v ↦ ?_⟩
  · exact (hsc.add continuous_const).continuousAt
  · change s (D a) + (a - s (D a)) = a
    abel
  · change D (s v + (a - s (D a))) = v
    have h2 : D (a - s (D a)) + D (s (D a)) = D a := by
      rw [← hadd, sub_add_cancel]
    rw [hs] at h2
    rw [hadd, hs, add_eq_right.mp h2, add_zero]

/-- **With local sections, `π_* : TG → TM` is surjective** ([Lar19, Remark 3.2]). -/
theorem surjective_tangentMap_of_sections (hpr : IsHomogeneousProjection E F K pr)
    (hsec : HasLocalSections E F pr) : Function.Surjective (tangentMap E F pr) := by
  rintro ⟨x, v⟩
  obtain ⟨g, rfl⟩ := hpr.surjective x
  obtain ⟨V, hV, hgV, σ, hσ, hσid, hσg⟩ := exists_section_through hpr hsec g
  exact ⟨⟨g, fiberMap F E σ (pr g) v⟩, congrArg (fun w : F ↦ (⟨pr g, w⟩ : TangentBundle F M))
    (fiberMap_fiberMap_section hpr hV hgV hσ hσid hσg v)⟩

/-- **With local sections, the differential of `π` is a quotient by `g 𝔨`**
(`HasQuotientDifferential`), if vectors of `T_g G` with the same image differ by an element
of `g 𝔨`. -/
theorem hasQuotientDifferential_of_sections (hpr : IsHomogeneousProjection E F K pr)
    (hsec : HasLocalSections E F pr)
    (hker : ∀ p q : TangentBundle E G, p.proj = q.proj →
      tangentMap E F pr p = tangentMap E F pr q → leftTriv E p - leftTriv E q ∈ 𝔨) :
    HasQuotientDifferential E F 𝔨 pr where
  surjective := surjective_tangentMap_of_sections hpr hsec
  sub_mem := hker
  isOpenMap_fiberMap := isOpenMap_fiberMap_of_sections hpr hsec

end MBLieGroup

end LocallyConvex.LieGroups
