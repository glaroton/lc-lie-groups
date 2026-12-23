/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientManifold
public import LocallyConvexLieGroups.LieGroup.Quotient
public import LocallyConvexAnalysis.Calculus.MBFrechetFinite
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The quotient by a discrete subgroup is a homogeneous projection

For a discrete subgroup `Γ` of a Lie group `G`, the quotient `G ⧸ Γ` is a manifold and
`G → G ⧸ Γ` is a local diffeomorphism (`LocallyConvexLieGroups.LieGroup.Quotient`). This file
checks that it satisfies the hypotheses of `LocallyConvexLieGroups.Metric.QuotientManifold`: it is
a homogeneous projection in the sense of [Lar19, Definition 3.1 and Remark 3.2], with `K = Γ`.

## Main results

* `IsCkCurve.comp_contDiffMBOn`: reparametrizations of `C^k` curves.
* `IsCkCurve.comp_of_mapsTo`: the composition of a `C^k` curve with a map that is `C^k` on an
  open set containing the curve.
* `MBLieGroup.exists_lift_mk`: `C¹` curves of `G ⧸ Γ` lift locally to `G`.
* `MBLieGroup.isHomogeneousProjection_mk`: `G → G ⧸ Γ` is a homogeneous projection.
* `tangentMap_comp_of_eventuallyEq`: a local chain rule for tangent maps.
* `MBLieGroup.discreteQuotientField`, `MBLieGroup.isQuotientField_mk`: for an `Ad(Γ)`-invariant
  seminorm `ν`, the quotient metric on `T(G ⧸ Γ)` ([Lar19, Definition 3.17], with `Lie(Γ) = 0`).
  A tangent vector at `y` is lifted to `G` with a smooth local section and measured there; two
  local sections differ by a right translation by an element of `Γ`.
* `MBLieGroup.dist_discreteQuotient`: **[Lar19, Theorem 3.26(2)] for a discrete subgroup**: the
  Finsler distance of the manifold `G ⧸ Γ` is `d(gΓ, hΓ) = inf_{γ ∈ Γ} d_ν(g, h γ)`. Neither an
  exponential map nor normality of `Γ` is assumed.

## Implementation notes

A local lift has to be a `C¹` curve defined on all of `ℝ`. If `σ` is a smooth local inverse of
`G → G ⧸ Γ` on an open set `V`, and `γ(t) ∈ V` for `|t - t₀| < ε`, the lift is `σ ∘ γ ∘ ρ`, where
`ρ : ℝ → (t₀ - ε, t₀ + ε)` is a smooth map that is the identity near `t₀` (`cutoffId`).

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups

universe u

section Curves

variable {E F : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MBManifold E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [MBManifold F N]

omit [MBManifold E M] in
/-- **Reparametrizations of `C^k` curves are `C^k` curves.** -/
theorem _root_.LocallyConvex.Manifolds.IsCkCurve.comp_contDiffMBOn {k : ℕ} {γ : ℝ → M}
    (hγ : IsCkCurve E k γ) {ρ : ℝ → ℝ} (hρ : ContDiffMBOn k ρ univ) : IsCkCurve E k (γ ∘ ρ) := by
  have hρc : Continuous ρ := continuousOn_univ.mp hρ.continuousOn
  refine ⟨hγ.1.comp hρc, fun i ↦ ?_⟩
  have hO : IsOpen ((γ ∘ ρ) ⁻¹' i.1.source) := i.1.open_source.preimage (hγ.1.comp hρc)
  have hO' : IsOpen (γ ⁻¹' i.1.source) := i.1.open_source.preimage hγ.1
  exact ContDiffMBOn.comp (f := ρ) (g := i.1 ∘ γ) hO hO' (hγ.2 i) (hρ.mono (subset_univ _))
    fun s hs ↦ hs

/-- **The composition of a `C^k` curve with a map that is `C^k` on an open set containing the
curve** is a `C^k` curve. -/
theorem _root_.LocallyConvex.Manifolds.IsCkCurve.comp_of_mapsTo {k : ℕ} {f : M → N} {V : Set M}
    (hV : IsOpen V) (hf : ContMDiffMBOn (E := E) (F := F) k f V) {γ : ℝ → M}
    (hγ : IsCkCurve E k γ) (hγV : ∀ t, γ t ∈ V) : IsCkCurve F k (f ∘ γ) := by
  have hc : Continuous (f ∘ γ) := hf.1.comp_continuous hγ.1 hγV
  refine ⟨hc, fun j ↦ ?_⟩
  have hU : IsOpen ((f ∘ γ) ⁻¹' j.1.source) := j.1.open_source.preimage hc
  refine ContDiffMBOn.of_local hU fun t ht ↦ ?_
  set c := chartAt E (γ t)
  set O := γ ⁻¹' (c.source ∩ (V ∩ f ⁻¹' j.1.source))
  have hO : IsOpen O :=
    (c.open_source.inter (hf.1.isOpen_inter_preimage hV j.1.open_source)).preimage hγ.1
  refine ⟨O, hO, ⟨mem_chart_source E _, hγV t, ht⟩, ?_⟩
  have hD : IsOpen (chartDomain f V c j.1) := isOpen_chartDomain hV hf.1 c j.1
  have hh : ContDiffMBOn k (j.1 ∘ f ∘ c.symm) (chartDomain f V c j.1) :=
    ContMDiffMBOn.contDiffMBOn_chart hV hf (chart_mem_atlas E _) j.2
  have hcγ : ContDiffMBOn k (c ∘ γ) O :=
    (hγ.2 ⟨c, chart_mem_atlas E _⟩).mono fun s hs ↦ hs.1
  have hmaps : MapsTo (c ∘ γ) O (chartDomain f V c j.1) := fun s hs ↦
    ⟨c.map_source hs.1, by
      rw [mem_preimage, Function.comp_apply, c.left_inv hs.1]; exact hs.2⟩
  have hcomp : ContDiffMBOn k ((j.1 ∘ f ∘ c.symm) ∘ (c ∘ γ)) O :=
    ContDiffMBOn.comp hO hD hh hcγ hmaps
  have hUO : IsOpen ((f ∘ γ) ⁻¹' j.1.source ∩ O) := hU.inter hO
  refine ContDiffMBOn.congr_of_isOpen hUO (fun s hs ↦ ?_)
    (hcomp.mono inter_subset_right)
  simp [c.left_inv hs.2.1]

variable {H : Type u} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
  [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [MBManifold H P]

/-- **A local chain rule**: if `h` is `C¹` on an open set `V ∋ f x` and `h ∘ f = k` near `x`,
then `Th (Tf v) = Tk v` for `v ∈ T_x M`. -/
theorem tangentMap_comp_of_eventuallyEq {f : M → N} (hf : ContMDiffMB E F 1 f) {h : N → P}
    {V : Set N} (hV : IsOpen V) (hh : ContMDiffMBOn (E := F) (F := H) 1 h V) {k : M → P} {x : M}
    (hxV : f x ∈ V) (hk : h ∘ f =ᶠ[𝓝 x] k) (a : E) :
    tangentMap F H h (tangentMap E F f ⟨x, a⟩) = tangentMap E H k ⟨x, a⟩ := by
  have hx : h (f x) = k x := hk.self_of_nhds
  set c := chartAt E x
  set c' := chartAt F (f x)
  have key : dMB (chartAt H (h (f x)) ∘ h ∘ c'.symm) (c' (f x), dMB (c' ∘ f ∘ c.symm) (c x, a)) =
      dMB (chartAt H (h (f x)) ∘ k ∘ c.symm) (c x, a) := by
    set c'' := chartAt H (h (f x))
    have hfc : Continuous f := continuousOn_univ.mp hf.1
    have hD₂ : IsOpen (chartDomain h V c' c'') := isOpen_chartDomain hV hh.1 c' c''
    have hφ : ContDiffMBOn 1 (c'' ∘ h ∘ c'.symm) (chartDomain h V c' c'') := hh.2 (f x) hxV
    have hψ : ContDiffMBOn 1 (c' ∘ f ∘ c.symm) (chartDomain f univ c c') := hf.2 x (mem_univ _)
    have hcx : c.symm (c x) = x := c.left_inv (mem_chart_source E x)
    have hpt : (c' ∘ f ∘ c.symm) (c x) = c' (f x) := by simp [hcx]
    have hxU : c x ∈ chartDomain f univ c c' ∩ (c' ∘ f ∘ c.symm) ⁻¹' chartDomain h V c' c'' := by
      refine ⟨⟨c.map_source (mem_chart_source E x), ?_⟩, ?_⟩
      · rw [mem_preimage, hcx]; exact ⟨mem_univ _, mem_chart_source F _⟩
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
        hfc.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds (mem_chart_source F _))
      filter_upwards [ht.eventually h1, ht.eventually hk] with z hz1 hz2
      simp only [Function.comp_apply]
      rw [c'.left_inv hz1]
      exact congrArg c'' hz2
    rw [← dMB_congr_of_eventuallyEq hev a, e1]
  change (⟨h (f x), _⟩ : TangentBundle H P) =
    ⟨k x, dMB (chartAt H (k x) ∘ k ∘ c.symm) (c x, a)⟩
  rw [← hx]
  exact congrArg (fun v : H ↦ (⟨h (f x), v⟩ : TangentBundle H P)) key

end Curves

/-! ### A smooth map `ℝ → (t₀ - 2r, t₀ + 2r)` that is the identity near `t₀` -/

/-- A smooth map of `ℝ` into `(t₀ - 2r, t₀ + 2r)` that is the identity on `[t₀ - r, t₀ + r]`. -/
noncomputable def cutoffId (t₀ r t : ℝ) : ℝ :=
  t₀ + (t - t₀) * Real.smoothTransition (2 - ((t - t₀) / r) ^ 2)

theorem contDiff_cutoffId (t₀ r : ℝ) : ContDiff ℝ 1 (cutoffId t₀ r) := by
  have h1 : ContDiff ℝ 1 Real.smoothTransition := by
    simpa using Real.smoothTransition.contDiff (n := 1)
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (h1.comp (contDiff_const.sub (((contDiff_id.sub contDiff_const).div_const r).pow 2))))

theorem cutoffId_of_abs_le {t₀ r t : ℝ} (hr : 0 < r) (ht : |t - t₀| ≤ r) :
    cutoffId t₀ r t = t := by
  have h1 : ((t - t₀) / r) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity), ← sq_abs (t - t₀)]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [cutoffId, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem abs_cutoffId_sub_lt {t₀ r : ℝ} (hr : 0 < r) (t : ℝ) : |cutoffId t₀ r t - t₀| < 2 * r := by
  rcases le_or_gt 2 (((t - t₀) / r) ^ 2) with h | h
  · rw [cutoffId, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simpa using hr
  · have h0 := Real.smoothTransition.nonneg (2 - ((t - t₀) / r) ^ 2)
    have h1 := Real.smoothTransition.le_one (2 - ((t - t₀) / r) ^ 2)
    have hsq : (t - t₀) ^ 2 < (2 * r) ^ 2 := by
      rw [div_pow, div_lt_iff₀ (by positivity)] at h
      nlinarith
    have habs : |t - t₀| < 2 * r := abs_lt_of_sq_lt_sq hsq (by positivity)
    have e : cutoffId t₀ r t - t₀ = (t - t₀) * Real.smoothTransition (2 - ((t - t₀) / r) ^ 2) := by
      rw [cutoffId]; ring
    rw [e, abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans_lt habs

namespace MBLieGroup

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  (Γ : Subgroup G) [DiscreteTopology Γ]

/-- **`C¹` curves of `G ⧸ Γ` lift locally to `G`** ([Lar19, Remark 3.2]), for `Γ` discrete. -/
theorem exists_lift_mk {γ : ℝ → G ⧸ Γ} (hγ : IsCkCurve E 1 γ) (t₀ : ℝ) :
    ∃ Λ : ℝ → G, IsCkCurve E 1 Λ ∧ ∀ᶠ t in 𝓝 t₀, (Λ t : G ⧸ Γ) = γ t := by
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (γ t₀)
  obtain ⟨U, -, hxU, -, hV, σ, hσ, hσid⟩ := exists_smooth_local_inverse (E := E) Γ x
  set V := (QuotientGroup.mk : G → G ⧸ Γ) '' U
  have hmem : γ ⁻¹' V ∈ 𝓝 t₀ :=
    hγ.1.continuousAt.preimage_mem_nhds (hV.mem_nhds (hx ▸ mem_image_of_mem _ hxU))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  set ρ := cutoffId t₀ (ε / 2)
  have hρ : ContDiffMBOn 1 ρ univ :=
    (contDiffMBOn_iff_contDiffOn isOpen_univ).2 (contDiff_cutoffId t₀ (ε / 2)).contDiffOn
  have hρV : ∀ t, γ (ρ t) ∈ V := fun t ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    linarith [abs_cutoffId_sub_lt (t₀ := t₀) (half_pos hε) t])
  refine ⟨σ ∘ (γ ∘ ρ), (hγ.comp_contDiffMBOn hρ).comp_of_mapsTo hV (hσ 1) hρV, ?_⟩
  have hnhds : Metric.ball t₀ (ε / 2) ∈ 𝓝 t₀ := Metric.ball_mem_nhds _ (half_pos hε)
  filter_upwards [hnhds] with t ht
  have hρt : ρ t = t := cutoffId_of_abs_le (half_pos hε) (by
    rw [Metric.mem_ball, Real.dist_eq] at ht; exact ht.le)
  obtain ⟨y, hy, hyγ⟩ := hρV t
  rw [hρt] at hyγ
  change ((σ (γ (ρ t)) : G) : G ⧸ Γ) = γ t
  rw [hρt, ← hyγ, hσid y hy]

/-- **The quotient map `G → G ⧸ Γ` by a discrete subgroup is a homogeneous projection**
([Lar19, Definition 3.1]). -/
theorem isHomogeneousProjection_mk :
    IsHomogeneousProjection E E Γ (QuotientGroup.mk : G → G ⧸ Γ) where
  contMDiff := smoothMBM_mk (E := E) Γ 1
  surjective := QuotientGroup.mk_surjective
  eq_iff _ _ := QuotientGroup.eq
  exists_lift _ hγ t₀ := exists_lift_mk Γ hγ t₀

/-! ### The quotient metric on `T(G ⧸ Γ)` -/

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
theorem _root_.LocallyConvex.Manifolds.FinslerSeminorm.ext_toFun {μ ν : FinslerSeminorm E}
    (h : μ.toFun = ν.toFun) : μ = ν := by
  cases μ; cases ν; cases h; rfl

omit [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- For the zero subspace, the quotient seminorm is the seminorm. -/
theorem quotSeminorm_bot (ν : FinslerSeminorm E) : quotSeminorm ν (⊥ : Submodule ℝ E) = ν :=
  FinslerSeminorm.ext_toFun <| funext fun v ↦
    le_antisymm (quotSeminorm_le v) (le_ciInf fun z ↦ by
      rw [(Submodule.mem_bot ℝ).1 z.2, sub_zero])

variable (E) in
theorem exists_sec (y : G ⧸ Γ) : ∃ U : Set G, ∃ σ : G ⧸ Γ → G,
    IsOpen U ∧ IsOpen ((QuotientGroup.mk : G → G ⧸ Γ) '' U) ∧ y.out ∈ U ∧
      SmoothMBMOn E E σ ((QuotientGroup.mk : G → G ⧸ Γ) '' U) ∧ ∀ z ∈ U, σ (z : G ⧸ Γ) = z := by
  obtain ⟨U, hU, hxU, -, hV, σ, hσ, hσid⟩ := exists_smooth_local_inverse (E := E) Γ y.out
  exact ⟨U, σ, hU, hV, hxU, hσ, hσid⟩

variable (E) in
/-- The domain of the chosen local section of `G → G ⧸ Γ` through `y.out`. -/
noncomputable def secDom (y : G ⧸ Γ) : Set G := (exists_sec E Γ y).choose

variable (E) in
/-- A chosen smooth local section of `G → G ⧸ Γ` near `y`, with `sec y y = y.out`. -/
noncomputable def sec (y : G ⧸ Γ) : G ⧸ Γ → G := (exists_sec E Γ y).choose_spec.choose

theorem sec_spec (y : G ⧸ Γ) : IsOpen (secDom E Γ y) ∧
    IsOpen ((QuotientGroup.mk : G → G ⧸ Γ) '' secDom E Γ y) ∧ y.out ∈ secDom E Γ y ∧
      SmoothMBMOn E E (sec E Γ y) ((QuotientGroup.mk : G → G ⧸ Γ) '' secDom E Γ y) ∧
        ∀ z ∈ secDom E Γ y, sec E Γ y (z : G ⧸ Γ) = z :=
  (exists_sec E Γ y).choose_spec.choose_spec

theorem mem_image_secDom (y : G ⧸ Γ) :
    y ∈ (QuotientGroup.mk : G → G ⧸ Γ) '' secDom E Γ y :=
  ⟨y.out, (sec_spec Γ y).2.2.1, QuotientGroup.out_eq' y⟩

theorem sec_self (y : G ⧸ Γ) : sec E Γ y y = y.out := by
  have := (sec_spec (E := E) Γ y).2.2.2.2 y.out (sec_spec Γ y).2.2.1
  rwa [QuotientGroup.out_eq'] at this

variable (E) in
/-- The differential at `y` of the chosen section, in the preferred charts. -/
noncomputable def secFiber (y : G ⧸ Γ) (v : E) : E :=
  dMB (chartAt E (sec E Γ y y) ∘ sec E Γ y ∘ (chartAt E y).symm) (chartAt E y y, v)

theorem tangentMap_sec (y : G ⧸ Γ) (v : E) :
    tangentMap E E (sec E Γ y) (⟨y, v⟩ : TangentBundle E (G ⧸ Γ)) =
      ⟨sec E Γ y y, secFiber E Γ y v⟩ :=
  rfl

theorem contDiffMBOn_secRep (y : G ⧸ Γ) :
    ContDiffMBOn 1 (chartAt E (sec E Γ y y) ∘ sec E Γ y ∘ (chartAt E y).symm)
      (chartDomain (sec E Γ y) ((QuotientGroup.mk : G → G ⧸ Γ) '' secDom E Γ y)
        (chartAt E y) (chartAt E (sec E Γ y y))) :=
  ((sec_spec (E := E) Γ y).2.2.2.1 1).2 y (mem_image_secDom Γ y)

theorem isOpen_secRepDom (y : G ⧸ Γ) :
    IsOpen (chartDomain (sec E Γ y) ((QuotientGroup.mk : G → G ⧸ Γ) '' secDom E Γ y)
      (chartAt E y) (chartAt E (sec E Γ y y))) :=
  isOpen_chartDomain (sec_spec Γ y).2.1 ((sec_spec (E := E) Γ y).2.2.2.1 1).1 _ _

theorem mem_secRepDom (y : G ⧸ Γ) :
    chartAt E y y ∈ chartDomain (sec E Γ y) ((QuotientGroup.mk : G → G ⧸ Γ) '' secDom E Γ y)
      (chartAt E y) (chartAt E (sec E Γ y y)) := by
  refine ⟨(chartAt E y).map_source (mem_chart_source E y), ?_⟩
  rw [mem_preimage, (chartAt E y).left_inv (mem_chart_source E y)]
  exact ⟨mem_image_secDom Γ y, mem_chart_source E _⟩

/-- **The quotient metric on `T(G ⧸ Γ)`**: a tangent vector at `y` is lifted to `G` with a local
section, and measured there. -/
noncomputable def discreteQuotientField (ν : FinslerSeminorm E) :
    FinslerSeminormField E (G ⧸ Γ) where
  toFun p := ν (leftTriv E (⟨sec E Γ p.proj p.proj, secFiber E Γ p.proj p.2⟩ : TangentBundle E G))
  nonneg' _ := ν.nonneg _
  add_le' y v w := by
    change ν (leftTriv E (⟨sec E Γ y y, secFiber E Γ y (v + w)⟩ : TangentBundle E G)) ≤
      ν (leftTriv E (⟨sec E Γ y y, secFiber E Γ y v⟩ : TangentBundle E G)) +
        ν (leftTriv E (⟨sec E Γ y y, secFiber E Γ y w⟩ : TangentBundle E G))
    have e : secFiber E Γ y (v + w) = secFiber E Γ y v + secFiber E Γ y w :=
      (contDiffMBOn_secRep Γ y).dMB_add (isOpen_secRepDom Γ y) (mem_secRepDom Γ y) v w
    rw [e, leftTriv_add]
    exact ν.add_le _ _
  smul_eq' y c hc v := by
    change ν (leftTriv E (⟨sec E Γ y y, secFiber E Γ y (c • v)⟩ : TangentBundle E G)) =
      c * ν (leftTriv E (⟨sec E Γ y y, secFiber E Γ y v⟩ : TangentBundle E G))
    have e : secFiber E Γ y (c • v) = c • secFiber E Γ y v :=
      (contDiffMBOn_secRep Γ y).dMB_smul (mem_secRepDom Γ y) c v
    rw [e, leftTriv_smul]
    exact ν.smul_eq hc _
  continuous_fiber' y := by
    have h1 : Continuous (secFiber E Γ y) :=
      (contDiffMBOn_secRep Γ y).continuous_dMB (mem_secRepDom Γ y)
    have h2 : Continuous fun v : E ↦
        leftTriv E (⟨sec E Γ y y, secFiber E Γ y v⟩ : TangentBundle E G) :=
      (continuous_leftTriv_fiber (E := E) (sec E Γ y y)).comp h1
    exact ν.continuous.comp h2

/-- **The field `discreteQuotientField` is the quotient metric of `ν`**
([Lar19, Definition 3.17]), if `ν` is invariant under `Ad(Γ)`. Here `Lie(Γ) = 0`. -/
theorem isQuotientField_mk {ν : FinslerSeminorm E} (hν : IsAdInvariantOn Γ ν) :
    IsQuotientField ν (⊥ : Submodule ℝ E) (QuotientGroup.mk : G → G ⧸ Γ)
      (discreteQuotientField Γ ν) := by
  have := isTopologicalGroup E G
  rintro ⟨g, a⟩
  rw [quotSeminorm_bot]
  set y : G ⧸ Γ := (g : G ⧸ Γ)
  obtain ⟨hU, hV, hout, hσ, hσid⟩ := sec_spec (E := E) Γ y
  have hγ : g⁻¹ * y.out ∈ Γ := QuotientGroup.eq.1 (QuotientGroup.out_eq' y).symm
  have hmk : ∀ w : G, ((w * (g⁻¹ * y.out) : G) : G ⧸ Γ) = w := fun w ↦
    QuotientGroup.eq.2 (by simpa [mul_assoc] using Γ.inv_mem hγ)
  have hev : sec E Γ y ∘ (QuotientGroup.mk : G → G ⧸ Γ) =ᶠ[𝓝 g] fun w ↦ w * (g⁻¹ * y.out) := by
    have hc : Continuous fun w : G ↦ w * (g⁻¹ * y.out) := continuous_id.mul continuous_const
    have hmem : (fun w : G ↦ w * (g⁻¹ * y.out)) ⁻¹' secDom E Γ y ∈ 𝓝 g :=
      hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hout))
    filter_upwards [hmem] with w hw
    have := hσid _ hw
    rwa [hmk] at this
  have key := tangentMap_comp_of_eventuallyEq (smoothMBM_mk (E := E) Γ 1) hV (hσ 1)
    (mem_image_secDom Γ y) hev a
  change ν (leftTriv E (tangentMap E E (sec E Γ y)
    (tangentMap E E (QuotientGroup.mk : G → G ⧸ Γ) ⟨g, a⟩))) = _
  rw [key, leftTriv_tangentMap_mul_right]
  exact hν _ (Γ.inv_mem hγ) _

/-- **The Finsler length structure of `G ⧸ Γ`** defined by an `Ad(Γ)`-invariant seminorm. -/
noncomputable def discreteQuotientLengthStructure {ν : FinslerSeminorm E}
    (hν : IsAdInvariantOn Γ ν) : FinslerLengthStructure E (G ⧸ Γ) :=
  quotientLengthStructure (isHomogeneousProjection_mk Γ) (isQuotientField_mk Γ hν)

/-- **[Lar19, Theorem 3.26(2)] for a discrete subgroup**: the Finsler distance of the quotient
metric of the manifold `G ⧸ Γ` is `d(g Γ, h Γ) = inf_{γ ∈ Γ} d_ν(g, h γ)`. No exponential map is
needed. -/
theorem dist_discreteQuotient {ν : FinslerSeminorm E} (hν : IsAdInvariantOn Γ ν) (g h : G) :
    (discreteQuotientLengthStructure Γ hν).dist (g : G ⧸ Γ) (h : G ⧸ Γ) =
      ⨅ γ : Γ, (leftFinsler ν).dist g (h * γ) := by
  have hst : IsAdStable Γ (⊥ : Submodule ℝ E) := fun k _ z hz ↦ by
    rw [(Submodule.mem_bot ℝ).1 hz, AdAction_zero]; exact Submodule.zero_mem _
  have h1 := dist_eq_pathDist (μ := discreteQuotientLengthStructure Γ hν)
    (isHomogeneousProjection_mk (E := E) Γ) (isQuotientField_mk Γ hν) hν hst g h
  rw [h1, pathDist, quotSeminorm_bot]
  exact hν.isRightInvariantDist.quotDist_mk_eq_iInf_right g h

end MBLieGroup

end LocallyConvex.LieGroups
