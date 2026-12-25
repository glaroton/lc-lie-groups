/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.HomogeneousSpace
public import LocallyConvexLieGroups.Metric.QuotientContinuity
public import LocallyConvexLieGroups.Metric.QuotientSection

/-!
# The quotient metric of `G / K` for a subgroup with a slice

Let `K` be a subgroup of the Lie group `G` with a slice (`MBLieGroup.IsSlice`), so that
`M = G / K` is a manifold and `π : G → M` is smooth with smooth local sections. Here the
hypotheses of [Lar19, §3] are verified for `π`, with `𝔨 = ker π_{*1}`:

* `π` is a homogeneous projection ([Lar19, Definition 3.1]);
* the kernel of `π_{*g}` is `g 𝔨`, and `π_{*g}` is open ([Lar19, Lemma 3.16]);
* `Ad(k) 𝔨 ⊆ 𝔨` for `k ∈ K` ([Lar19, Remark 3.15]).

Therefore, for a seminorm `ν` on the model of `G` invariant under `Ad(K)`, the quotient metric
`μ` exists on `M`, its distance is the distance `d_M` defined by lifting, it is continuous on
`M × M`, and `d_μ(g K, h K) = inf_k d_ν(g, h k)` if `G` has an exponential map.

## Main definitions

* `MBLieGroup.IsSlice.lieKer`: the subspace `𝔨 = ker π_{*1}` of the model of `G`.
* `MBLieGroup.IsSlice.quotientMetric hν`: the quotient metric of `ν`, a Finsler length
  structure on `G / K`.

## Main results

* `MBLieGroup.IsSlice.isHomogeneousProjection`, `IsSlice.hasQuotientDifferential`,
  `IsSlice.isAdStable_lieKer`.
* `MBLieGroup.IsSlice.tangentMap_proj_mul_left`, `IsSlice.tangentMap_proj_mul_right`,
  `IsSlice.tangentMap_orbit`, `IsSlice.tangentMap_act_inv_proj`,
  `IsSlice.tangentMap_proj_mul_right_of_mem`, `IsSlice.act_proj_eq_iff`,
  `IsSlice.tangentMap_orbit_eq_iff`: [Lar19, Lemma 3.14(1)–(7)].
* `MBLieGroup.IsSlice.dist_quotientMetric`: `d_μ = d_M`.
* `MBLieGroup.IsSlice.dist_quotientMetric_act`: `d_μ` is invariant for the action of `G`.
* `MBLieGroup.IsSlice.exp_mem_of_mem_lieKer`: `exp(𝔨) ⊆ K` ([Lar19, Remark 3.5(3)]).
* `MBLieGroup.IsSlice.mem_lieKer_iff_exp_mem`, `MBLieGroup.IsSlice.lieKer_eq_of_isSlice`:
  `𝔨 = {v : exp(t v) ∈ K for all t}`, which does not depend on the slice.
* `MBLieGroup.IsSlice.dist_quotientMetric_eq_iInf`: `d_μ(g K, h K) = inf_k d_ν(g, h k)`
  ([Lar19, Theorem 3.26(2)]).
* `MBLieGroup.IsSlice.continuous_dist_quotientMetric`: [Lar19, Theorem 3.26(5)].

## Infinite-dimensional subtleties

* `exp(𝔨) ⊆ K` is not a hypothesis: for `v ∈ 𝔨` the curve `t ↦ π(exp(t v))` has vanishing
  derivative, and such a curve of a locally convex manifold is constant
  ([Lar19, Remark 3.5(3)]). This uses only the Hahn–Banach theorem (the mean value theorem),
  not the uniqueness of solutions of differential equations, which is not available here.
  The converse inclusion, `{X : exp(t X) ∈ K for all t} ⊆ ker π_{*1}`, is immediate; for a
  Banach–Lie subgroup see [Upm85, Theorem 8.19].
* The quotient metric is a Finsler length structure: it is continuous along `C¹` curves. Its
  continuity on `TM` is not claimed.

## L-uniform metrics

`MBLieGroup.IsSlice.quotientMetricOf`, `dist_quotientMetricOf`,
`dist_quotientMetricOf_eq_iInf` and `continuous_dist_quotientMetricOf` are the same statements
for an L-uniform Finsler metric of `G` that is right invariant for `K`
([Lar19, Definition 3.6]).

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [H. Upmeier, *Symmetric Banach Manifolds and Jordan C\*-Algebras*][Upm85]
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.MBLieGroup.IsSlice

universe u

variable {E F : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  {K : Subgroup G} {V : Set F} {s : F → G} {τ : G → F} (hS : IsSlice E F K V s τ)

include hS

/-- `π : G → G / K` has smooth local sections. -/
theorem hasLocalSections : HasLocalSections E F hS.proj := fun x ↦ by
  obtain ⟨g, rfl⟩ := hS.proj_surjective x
  exact ⟨(hS.chart g).source, (hS.chart g).open_source, hS.mk_mem_quotChart_source g,
    fun y ↦ g * s (hS.chart g y), hS.smoothMBMOn_section g 1, fun y hy ↦ hS.proj_section g hy⟩

/-- **`π : G → G / K` is a homogeneous projection** ([Lar19, Definition 3.1]). -/
theorem isHomogeneousProjection : IsHomogeneousProjection E F K hS.proj :=
  isHomogeneousProjection_of_sections (hS.smoothMBM_proj 1) hS.proj_eq_iff hS.hasLocalSections

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
theorem act_act_inv (a : G) (q : hS.Space) : hS.act a⁻¹ (hS.act a q) = q :=
  inv_smul_smul a (show G ⧸ K from q)

/-- **`π_*` is equivariant** ([Lar19, Lemma 3.14(1)]): `π_* (g ġ) = (ℓ_g)_* π_* ġ`. -/
theorem tangentMap_proj_mul_left (g : G) (p : TangentBundle E G) :
    tangentMap E F hS.proj (tangentMap E E (fun x ↦ g * x) p) =
      tangentMap F F (hS.act g) (tangentMap E F hS.proj p) := by
  have h1 := tangentMap_comp (hS.smoothMBM_proj 1) (smoothMBM_mul_left (E := E) g 1) p
  have h2 := tangentMap_comp (hS.smoothMBM_act g 1) (hS.smoothMBM_proj 1) p
  exact h1.trans h2.symm

/-- The tangent map of the action of `g` is injective. -/
theorem tangentMap_act_injective (g : G) :
    Function.Injective (tangentMap F F (hS.act g)) := by
  intro v w h
  have e : hS.act g⁻¹ ∘ hS.act g = id := funext fun q ↦ hS.act_act_inv g q
  have h2 := congrArg (tangentMap F F (hS.act g⁻¹)) h
  rwa [tangentMap_comp (hS.smoothMBM_act g⁻¹ 1) (hS.smoothMBM_act g 1),
    tangentMap_comp (hS.smoothMBM_act g⁻¹ 1) (hS.smoothMBM_act g 1), e, tangentMap_id,
    tangentMap_id] at h2

/-- **The subspace `𝔨 = ker π_{*1}`** of the model of `G`. -/
noncomputable def lieKer : Submodule ℝ E where
  carrier := {v | fiberMap E F hS.proj 1 v = 0}
  add_mem' {a b} ha hb := by
    rw [mem_ofPred_eq] at ha hb ⊢
    rw [fiberMap_add (hS.smoothMBM_proj 1), ha, hb, add_zero]
  zero_mem' := by
    rw [mem_ofPred_eq]
    have := fiberMap_smul (hS.smoothMBM_proj 1) 1 0 0
    rwa [zero_smul, zero_smul] at this
  smul_mem' c {a} ha := by
    rw [mem_ofPred_eq] at ha ⊢
    rw [fiberMap_smul (hS.smoothMBM_proj 1), ha, smul_zero]

theorem mem_lieKer {v : E} : v ∈ hS.lieKer ↔ fiberMap E F hS.proj 1 v = 0 := Iff.rfl

/-- For `v ∈ 𝔨 = ker π_{*1}`, the curve `t ↦ π(exp(t v))` has vanishing derivative, in the chart
at each of its points. -/
theorem hasDirDerivAt_proj_exp {exp : E → G} (hexp : IsExp E exp) {v : E} (hv : v ∈ hS.lieKer)
    (r : ℝ) :
    HasDirDerivAt (fun t : ℝ ↦ chartAt F (hS.act (exp (r • v)) (hS.proj 1))
      (hS.proj (exp (t • v)))) r 1 0 := by
  set a := exp (r • v)
  set χ := chartAt E (1 : G)
  set c₀ := chartAt F (hS.proj 1)
  set c := chartAt F (hS.act a (hS.proj 1))
  have hf : Continuous fun t : ℝ ↦ hS.proj (exp (t • v)) :=
    (continuousOn_univ.1 (hS.smoothMBM_proj 0).1).comp (hexp.isOneParam v).continuous
  -- `h(t) = c₀(π(exp(t v)))` has derivative `π_{*1} v = 0` at `0`
  set P : E → F := c₀ ∘ hS.proj ∘ χ.symm
  set D := chartDomain hS.proj univ χ c₀
  have hD : IsOpen D := isOpen_chartDomain isOpen_univ (hS.smoothMBM_proj 1).1 _ c₀
  have hP : ContDiffMBOn 1 P D := (hS.smoothMBM_proj 1).2 1 (mem_univ 1)
  have hc := (hexp.isOneParam v).hasDirDerivAt
  have hmem : (fun t : ℝ ↦ χ (exp (t • v))) 0 ∈ D := by
    simp only [zero_smul, hexp.exp_zero]
    exact mem_fiberMapDom hS.proj 1
  have hd := hP.hasDirDerivAt_comp hD hc hmem
  simp only [zero_smul, hexp.exp_zero] at hd
  have hv0 : dMB P (χ 1, v) = 0 := hv
  rw [hv0] at hd
  have h0src : (fun t : ℝ ↦ exp (t • v)) 0 ∈ χ.source := by
    simp only [zero_smul, hexp.exp_zero]
    exact mem_chart_source E 1
  have hh : HasDirDerivAt (fun t : ℝ ↦ c₀ (hS.proj (exp (t • v)))) 0 1 0 := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [((hexp.isOneParam v).continuous.continuousAt (x := 0)).preimage_mem_nhds
      (χ.open_source.mem_nhds h0src)] with t ht
    change c₀ (hS.proj (χ.symm (χ (exp (t • v))))) = _
    rw [χ.left_inv ht]
  -- compose with `ℓ_a` read in charts
  set Φ : F → F := c ∘ hS.act a ∘ c₀.symm
  set DΦ := chartDomain (hS.act a) univ c₀ c
  have hDΦ : IsOpen DΦ := isOpen_chartDomain isOpen_univ (hS.smoothMBM_act a 1).1 _ c
  have hΦ : ContDiffMBOn 1 Φ DΦ := (hS.smoothMBM_act a 1).2 (hS.proj 1) (mem_univ _)
  have h0Φ : c₀ (hS.proj 1) ∈ DΦ := by
    refine ⟨c₀.map_source (mem_chart_source F (hS.proj 1)), mem_univ _, ?_⟩
    change hS.act a (c₀.symm (c₀ (hS.proj 1))) ∈ c.source
    rw [c₀.left_inv (mem_chart_source F (hS.proj 1))]
    exact mem_chart_source F _
  have hmemΦ : (fun t : ℝ ↦ c₀ (hS.proj (exp (t • v)))) 0 ∈ DΦ := by
    simp only [zero_smul, hexp.exp_zero]
    exact h0Φ
  have hd2 := hΦ.hasDirDerivAt_comp hDΦ hh hmemΦ
  have hz := hΦ.dMB_smul hmemΦ 0 (0 : F)
  rw [zero_smul, zero_smul] at hz
  rw [hz] at hd2
  refine hasDirDerivAt_shift (hd2.congr_of_eventuallyEq ?_)
  have h0c : (fun t : ℝ ↦ hS.proj (exp (t • v))) 0 ∈ c₀.source := by
    simp only [zero_smul, hexp.exp_zero]
    exact mem_chart_source F (hS.proj 1)
  filter_upwards [(hf.continuousAt (x := 0)).preimage_mem_nhds
    (c₀.open_source.mem_nhds h0c)] with t ht
  change c (hS.act a (c₀.symm (c₀ (hS.proj (exp (t • v)))))) = c (hS.proj (exp ((r + t) • v)))
  rw [c₀.left_inv ht, hexp.map_add_smul]
  rfl

/-- **`exp(𝔨) ⊆ K`** for `𝔨 = ker π_{*1}` ([Lar19, Remark 3.5(3)]): for `v ∈ 𝔨` the curve
`t ↦ π(exp(t v))` has vanishing derivative, hence it is constant. -/
theorem exp_mem_of_mem_lieKer {exp : E → G} (hexp : IsExp E exp) {v : E} (hv : v ∈ hS.lieKer) :
    exp v ∈ K := by
  set f : ℝ → hS.Space := fun t ↦ hS.proj (exp (t • v))
  have hf : Continuous f :=
    (continuousOn_univ.1 (hS.smoothMBM_proj 0).1).comp (hexp.isOneParam v).continuous
  have hloc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun t ↦ ?_
    set c := chartAt F (f t)
    have ht : f t ∈ c.source := mem_chart_source F (f t)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((hf.continuousAt (x := t)).preimage_mem_nhds (c.open_source.mem_nhds ht))
    filter_upwards [Metric.ball_mem_nhds t hε] with r hr
    have hder : ∀ r' ∈ Metric.ball t ε, HasDirDerivAt (fun t' : ℝ ↦ c (f t')) r' 1 0 := by
      intro r' hr'
      set c' := chartAt F (hS.act (exp (r' • v)) (hS.proj 1))
      have hfr' : f r' = hS.act (exp (r' • v)) (hS.proj 1) := by
        change hS.proj (exp (r' • v)) = hS.proj (exp (r' • v) * 1)
        rw [mul_one]
      have h1 := hS.hasDirDerivAt_proj_exp hexp hv r'
      set T : F → F := c ∘ c'.symm
      set DT := c'.target ∩ c'.symm ⁻¹' c.source
      have hDT : IsOpen DT := c'.isOpen_inter_preimage_symm c.open_source
      have hT : SmoothMBOn T DT :=
        smoothMBOn_transition (_root_.chart_mem_atlas F _) (_root_.chart_mem_atlas F (f t))
      have hsrc' : f r' ∈ c'.source := by rw [hfr']; exact mem_chart_source F _
      have hmemT : (fun t' : ℝ ↦ c' (f t')) r' ∈ DT := by
        refine ⟨c'.map_source hsrc', ?_⟩
        change c'.symm (c' (f r')) ∈ c.source
        rw [c'.left_inv hsrc']
        exact hball hr'
      have h2 := (hT 1).hasDirDerivAt_comp hDT h1 hmemT
      have hz := (hT 1).dMB_smul hmemT 0 (0 : F)
      rw [zero_smul, zero_smul] at hz
      rw [hz] at h2
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(hf.continuousAt (x := r')).preimage_mem_nhds
        (c'.open_source.mem_nhds hsrc')] with t' ht'
      change c (c'.symm (c' (f t'))) = c (f t')
      rw [c'.left_inv ht']
    have he := eq_of_hasDirDerivAt_zero Metric.isOpen_ball
      (convex_ball t ε).isPreconnected hder hr (Metric.mem_ball_self hε)
    exact c.injOn (hball hr) ht he
  have h01 : f 1 = f 0 := hloc.apply_eq_of_preconnectedSpace 1 0
  have h := (hS.proj_eq_iff _ _).1 h01
  simp only [one_smul, zero_smul, hexp.exp_zero] at h
  simpa using K.inv_mem h

/-- **`𝔨 = ker π_{*1}` contains the generators of the one-parameter groups of `K`**: if
`exp(t v) ∈ K` for all `t`, then `π_{*1} v = 0`. -/
theorem mem_lieKer_of_exp_mem {exp : E → G} (hexp : IsExp E exp) {v : E}
    (hv : ∀ t : ℝ, exp (t • v) ∈ K) : v ∈ hS.lieKer := by
  set χ := chartAt E (1 : G)
  set c₀ := chartAt F (hS.proj 1)
  set P : E → F := c₀ ∘ hS.proj ∘ χ.symm
  set D := chartDomain hS.proj univ χ c₀
  have hD : IsOpen D := isOpen_chartDomain isOpen_univ (hS.smoothMBM_proj 1).1 _ c₀
  have hP : ContDiffMBOn 1 P D := (hS.smoothMBM_proj 1).2 1 (mem_univ 1)
  have hc := (hexp.isOneParam v).hasDirDerivAt
  have hmem : (fun t : ℝ ↦ χ (exp (t • v))) 0 ∈ D := by
    simp only [zero_smul, hexp.exp_zero]
    exact mem_fiberMapDom hS.proj 1
  have hd := hP.hasDirDerivAt_comp hD hc hmem
  simp only [zero_smul, hexp.exp_zero] at hd
  have h0src : (fun t : ℝ ↦ exp (t • v)) 0 ∈ χ.source := by
    simp only [zero_smul, hexp.exp_zero]
    exact mem_chart_source E 1
  have hconst : HasDirDerivAt (fun _ : ℝ ↦ c₀ (hS.proj 1)) 0 1 (dMB P (χ 1, v)) := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [((hexp.isOneParam v).continuous.continuousAt (x := 0)).preimage_mem_nhds
      (χ.open_source.mem_nhds h0src)] with t ht
    change c₀ (hS.proj (χ.symm (χ (exp (t • v))))) = _
    rw [χ.left_inv ht]
    congr 1
    exact ((hS.proj_eq_iff _ _).2 (by rw [inv_one, one_mul]; exact hv t)).symm
  have hzero : HasDirDerivAt (fun _ : ℝ ↦ c₀ (hS.proj 1)) 0 1 (0 : F) := by
    unfold HasDirDerivAt
    simp only [sub_self, smul_zero]
    exact tendsto_const_nhds
  exact hconst.dMB_eq.symm.trans hzero.dMB_eq

/-- **`𝔨 = ker π_{*1}` is the Lie algebra of `K`** ([Lar19, Remark 3.5(3)]): `v ∈ 𝔨` if and
only if `exp(t v) ∈ K` for all `t`. -/
theorem mem_lieKer_iff_exp_mem {exp : E → G} (hexp : IsExp E exp) {v : E} :
    v ∈ hS.lieKer ↔ ∀ t : ℝ, exp (t • v) ∈ K :=
  ⟨fun hv t ↦ hS.exp_mem_of_mem_lieKer hexp (hS.lieKer.smul_mem t hv),
    hS.mem_lieKer_of_exp_mem hexp⟩

/-- **`ker π_{*1}` does not depend on the slice**, in a group with an exponential function. -/
theorem lieKer_eq_of_isSlice {exp : E → G} (hexp : IsExp E exp) {F' : Type u} [AddCommGroup F']
    [Module ℝ F'] [TopologicalSpace F'] [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F']
    [LocallyConvexSpace ℝ F'] [T2Space F'] {V' : Set F'} {s' : F' → G} {τ' : G → F'}
    (hS' : IsSlice E F' K V' s' τ') : hS.lieKer = hS'.lieKer :=
  Submodule.ext fun _ ↦
    (hS.mem_lieKer_iff_exp_mem hexp).trans (hS'.mem_lieKer_iff_exp_mem hexp).symm

/-- Two vectors at `1` have the same image by `π_*` if and only if they differ by an element
of `𝔨`. -/
theorem tangentMap_proj_one_eq_iff (v w : E) :
    tangentMap E F hS.proj (⟨1, v⟩ : TangentBundle E G) = tangentMap E F hS.proj ⟨1, w⟩ ↔
      v - w ∈ hS.lieKer := by
  have e : fiberMap E F hS.proj 1 v =
      fiberMap E F hS.proj 1 (v - w) + fiberMap E F hS.proj 1 w := by
    rw [← fiberMap_add (hS.smoothMBM_proj 1), sub_add_cancel]
  rw [tangentMap_mk, tangentMap_mk, mem_lieKer]
  constructor
  · intro h
    have h' : fiberMap E F hS.proj 1 v = fiberMap E F hS.proj 1 w := TotalSpace.mk_inj.mp h
    rw [e] at h'
    exact add_eq_right.1 h'
  · intro h
    have h' : fiberMap E F hS.proj 1 v = fiberMap E F hS.proj 1 w := by rw [e, h, zero_add]
    exact TotalSpace.mk_inj.mpr h'

/-- **The kernel of `π_{*g}` is `g 𝔨`** ([Lar19, Lemma 3.16]). -/
theorem tangentMap_proj_eq_iff (p q : TangentBundle E G) (hpq : p.proj = q.proj) :
    tangentMap E F hS.proj p = tangentMap E F hS.proj q ↔
      leftTriv E p - leftTriv E q ∈ hS.lieKer := by
  have hp' : tangentMap E F hS.proj (⟨1, leftTriv E p⟩ : TangentBundle E G) =
      tangentMap F F (hS.act p.proj⁻¹) (tangentMap E F hS.proj p) := by
    rw [← tangentMap_inv_mul p]
    exact hS.tangentMap_proj_mul_left _ p
  have hq' : tangentMap E F hS.proj (⟨1, leftTriv E q⟩ : TangentBundle E G) =
      tangentMap F F (hS.act p.proj⁻¹) (tangentMap E F hS.proj q) := by
    rw [← tangentMap_inv_mul q, hpq]
    exact hS.tangentMap_proj_mul_left _ q
  rw [← hS.tangentMap_proj_one_eq_iff, hp', hq']
  exact ⟨fun h ↦ by rw [h], fun h ↦ hS.tangentMap_act_injective _ h⟩

/-- **The differential of `π` is a quotient by `g 𝔨`** ([Lar19, Lemma 3.16]). -/
theorem hasQuotientDifferential : HasQuotientDifferential E F hS.lieKer hS.proj :=
  hasQuotientDifferential_of_sections hS.isHomogeneousProjection hS.hasLocalSections
    fun p q hpq h ↦ (hS.tangentMap_proj_eq_iff p q hpq).1 h

/-- `π_* (Ad(k) v) = (ℓ_k)_* π_* v` for `k ∈ K` and `v ∈ T_1 G` (cf. [Lar19, Lemma 3.14(2)]). -/
theorem tangentMap_proj_Ad {k : G} (hk : k ∈ K) (v : E) :
    tangentMap E F hS.proj (⟨1, (Ad E k v : E)⟩ : TangentBundle E G) =
      tangentMap F F (hS.act k) (tangentMap E F hS.proj ⟨1, v⟩) := by
  have hc : ContMDiffMB E E 1 (fun x : G ↦ k * x * k⁻¹) :=
    ((smoothMBM_mul_right (E := E) k⁻¹).comp (smoothMBM_mul_left (E := E) k)) 1
  have e : hS.proj ∘ (fun x : G ↦ k * x * k⁻¹) = hS.proj ∘ fun x : G ↦ k * x := by
    funext x
    refine (hS.proj_eq_iff _ _).2 ?_
    have : (k * x * k⁻¹)⁻¹ * (k * x) = k := by group
    rw [this]; exact hk
  have a := tangentMap_conj_one (E := E) k v
  have b := tangentMap_comp (hS.smoothMBM_proj 1) hc (⟨1, v⟩ : TangentBundle E G)
  have c := tangentMap_comp (hS.smoothMBM_proj 1) (smoothMBM_mul_left (E := E) k 1)
    (⟨1, v⟩ : TangentBundle E G)
  rw [a, e] at b
  exact b.trans (c.symm.trans (hS.tangentMap_proj_mul_left k _))

/-- **[Lar19, Lemma 3.14(2)]**: `π_* (v g) = (ℓ_g)_* π_* (Ad(g⁻¹) v)` for `g ∈ G` and
`v ∈ T_1 G`. -/
theorem tangentMap_proj_mul_right (g : G) (v : E) :
    tangentMap E F hS.proj (tangentMap E E (fun x : G ↦ x * g) ⟨1, v⟩) =
      tangentMap F F (hS.act g) (tangentMap E F hS.proj ⟨1, (Ad E g⁻¹ v : E)⟩) := by
  have e : (fun x : G ↦ x * g) = (fun x : G ↦ g * x) ∘ fun k : G ↦ g⁻¹ * k * g⁻¹⁻¹ := by
    funext x
    change x * g = g * (g⁻¹ * x * g⁻¹⁻¹)
    group
  have a := tangentMap_conj_one (E := E) g⁻¹ v
  have b := tangentMap_comp (smoothMBM_mul_left (E := E) g 1) (smoothMBM_conj (E := E) g⁻¹ 1)
    (⟨1, v⟩ : TangentBundle E G)
  rw [a] at b
  rw [e, ← b]
  exact hS.tangentMap_proj_mul_left g _

/-- **[Lar19, Lemma 3.14(5)]**: `π_* (ġ u) = π_* ġ` for `u ∈ K`. -/
theorem tangentMap_proj_mul_right_of_mem {u : G} (hu : u ∈ K) (p : TangentBundle E G) :
    tangentMap E F hS.proj (tangentMap E E (fun x : G ↦ x * u) p) = tangentMap E F hS.proj p := by
  have e : hS.proj ∘ (fun x : G ↦ x * u) = hS.proj := by
    funext x
    refine (hS.proj_eq_iff _ _).2 ?_
    have : (x * u)⁻¹ * x = u⁻¹ := by group
    rw [this]; exact K.inv_mem hu
  rw [tangentMap_comp (hS.smoothMBM_proj 1) (smoothMBM_mul_right (E := E) u 1), e]

/-- **[Lar19, Lemma 3.14(3)]**: the differential of the orbit map `π_{a K} : g ↦ g · a K` is
`(π_{a K})_* = π_* ∘ (R_a)_*`. -/
theorem tangentMap_orbit (a : G) (p : TangentBundle E G) :
    tangentMap E F (fun g : G ↦ hS.proj (g * a)) p =
      tangentMap E F hS.proj (tangentMap E E (fun x : G ↦ x * a) p) :=
  (tangentMap_comp (hS.smoothMBM_proj 1) (smoothMBM_mul_right (E := E) a 1) p).symm

/-- **[Lar19, Lemma 3.14(4)]**: `(ℓ_{g⁻¹})_* π_* ġ = π_* (g⁻¹ ġ)`. -/
theorem tangentMap_act_inv_proj (g : G) (p : TangentBundle E G) :
    tangentMap F F (hS.act g⁻¹) (tangentMap E F hS.proj p) =
      tangentMap E F hS.proj (tangentMap E E (fun x : G ↦ g⁻¹ * x) p) :=
  (hS.tangentMap_proj_mul_left g⁻¹ p).symm

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
/-- **[Lar19, Lemma 3.14(6)]**: the isotropy group of `a K` is `a K a⁻¹`. -/
theorem act_proj_eq_iff (g a : G) : hS.act g (hS.proj a) = hS.proj a ↔ a⁻¹ * g * a ∈ K := by
  rw [← hS.proj_mul, hS.proj_eq_iff]
  have e : (g * a)⁻¹ * a = (a⁻¹ * g * a)⁻¹ := by group
  rw [e, K.inv_mem_iff]

/-- **[Lar19, Lemma 3.14(7)]**: the kernel at `1` of the differential of the orbit map
`g ↦ g · a K` is `Ad(a) 𝔨`. -/
theorem tangentMap_orbit_eq_iff (a : G) (v w : E) :
    tangentMap E F (fun g : G ↦ hS.proj (g * a)) (⟨1, v⟩ : TangentBundle E G) =
        tangentMap E F (fun g : G ↦ hS.proj (g * a)) ⟨1, w⟩ ↔
      (Ad E a⁻¹ v : E) - (Ad E a⁻¹ w : E) ∈ hS.lieKer := by
  have h : ∀ u : E, tangentMap E F (fun g : G ↦ hS.proj (g * a)) (⟨1, u⟩ : TangentBundle E G) =
      tangentMap F F (hS.act a) (tangentMap E F hS.proj ⟨1, (Ad E a⁻¹ u : E)⟩) := fun u ↦
    (tangentMap_comp (hS.smoothMBM_proj 1) (smoothMBM_mul_right (E := E) a 1)
      (⟨1, u⟩ : TangentBundle E G)).symm.trans (hS.tangentMap_proj_mul_right a u)
  rw [h v, h w]
  exact ⟨fun e ↦ (hS.tangentMap_proj_one_eq_iff _ _).1 (hS.tangentMap_act_injective a e),
    fun e ↦ congrArg _ ((hS.tangentMap_proj_one_eq_iff _ _).2 e)⟩

/-- **`Ad(k) 𝔨 ⊆ 𝔨`** for `k ∈ K` ([Lar19, Remark 3.15]). -/
theorem isAdStable_lieKer : IsAdStable K hS.lieKer := by
  intro k hk z hz
  have h1 : tangentMap E F hS.proj (⟨1, z⟩ : TangentBundle E G) =
      tangentMap E F hS.proj ⟨1, 0⟩ :=
    (hS.tangentMap_proj_one_eq_iff z 0).2 (by rwa [sub_zero])
  have h2 := (hS.tangentMap_proj_Ad hk z).trans
    ((congrArg _ h1).trans (hS.tangentMap_proj_Ad hk 0).symm)
  have h3 := (hS.tangentMap_proj_one_eq_iff _ _).1 h2
  have h4 : (Ad E k (0 : E) : E) = 0 := map_zero (Ad E k)
  have key : ∀ a b : E, a - b ∈ hS.lieKer → b = 0 → a ∈ hS.lieKer := fun a b h hb ↦ by
    rwa [hb, sub_zero] at h
  exact key _ _ h3 h4

variable {ν : FinslerSeminorm E}

/-- **The quotient metric of `G / K`** ([Lar19, Definition 3.17]): the Finsler length structure
with `μ(π_* ġ) = inf {ν(g⁻¹ ġ - z) : z ∈ 𝔨}`. -/
noncomputable def quotientMetric (hν : IsAdInvariantOn K ν) : FinslerLengthStructure F hS.Space :=
  quotientLengthStructure hS.isHomogeneousProjection
    (isQuotientField_quotientField hS.isHomogeneousProjection hS.hasQuotientDifferential hν
      hS.isAdStable_lieKer)

/-- **The quotient metric on projected vectors** ([Lar19, Definition 3.17]):
`μ(π_* ġ) = inf {ν(g⁻¹ ġ - z) : z ∈ ker π_{*1}}`. -/
theorem quotientMetric_tangentMap_proj (hν : IsAdInvariantOn K ν) (p : TangentBundle E G) :
    (hS.quotientMetric hν).toFun (tangentMap E F hS.proj p) =
      quotSeminorm ν hS.lieKer (leftTriv E p) :=
  isQuotientField_quotientField hS.isHomogeneousProjection hS.hasQuotientDifferential hν
    hS.isAdStable_lieKer p

/-- **The speed of `π ∘ Γ` for the quotient metric** is
`inf {ν(Γ⁻¹ Γ' - z) : z ∈ ker π_{*1}}`. -/
theorem quotientMetric_velocity_proj (hν : IsAdInvariantOn K ν) {Γ : ℝ → G}
    (hΓ : IsCkCurve E 1 Γ) (t : ℝ) :
    (hS.quotientMetric hν).toFun (velocity F (hS.proj ∘ Γ) t) =
      quotSeminorm ν hS.lieKer (leftTriv E (velocity E Γ t)) := by
  rw [← tangentMap_velocity (hS.smoothMBM_proj 1) hΓ t]
  exact hS.quotientMetric_tangentMap_proj hν _

/-- **[Lar19, Theorem 3.26(1)] on `G / K`**: the distance of the quotient metric is the
distance `d_M` defined by lifting. -/
theorem dist_quotientMetric (hν : IsAdInvariantOn K ν) (g h : G) :
    (hS.quotientMetric hν).dist (hS.proj g) (hS.proj h) =
      pathDist ν hS.lieKer K (g : G ⧸ K) (h : G ⧸ K) :=
  dist_quotientField hS.isHomogeneousProjection hS.hasQuotientDifferential hν
    hS.isAdStable_lieKer g h

/-- **The distance of the quotient metric is invariant for the action of `G`** on `G / K`. -/
theorem dist_quotientMetric_act (hν : IsAdInvariantOn K ν) (a : G) (x y : hS.Space) :
    (hS.quotientMetric hν).dist (hS.act a x) (hS.act a y) = (hS.quotientMetric hν).dist x y := by
  obtain ⟨g, rfl⟩ := hS.proj_surjective x
  obtain ⟨h, rfl⟩ := hS.proj_surjective y
  rw [← hS.proj_mul, ← hS.proj_mul, hS.dist_quotientMetric hν, hS.dist_quotientMetric hν]
  exact pathDist_smul hν hS.isAdStable_lieKer a (g : G ⧸ K) (h : G ⧸ K)

/-- **[Lar19, Theorem 3.26(2)] on `G / K`**: `d_μ(g K, h K) = inf {d_ν(g, h k) : k ∈ K}`, for a
group with an exponential map. -/
theorem dist_quotientMetric_eq_iInf {exp : E → G} (hexp : IsExp E exp)
    (hν : IsAdInvariantOn K ν) (g h : G) :
    (hS.quotientMetric hν).dist (hS.proj g) (hS.proj h) =
      ⨅ k : K, (leftFinsler ν).dist g (h * k) := by
  rw [hS.dist_quotientMetric hν,
    pathDist_mk hexp hν fun z hz ↦ hS.exp_mem_of_mem_lieKer hexp hz]

/-- **[Lar19, Theorem 3.26(5)] on `G / K`**: the distance of the quotient metric is continuous
on `M × M`. -/
theorem continuous_dist_quotientMetric (hν : IsAdInvariantOn K ν) :
    Continuous fun p : hS.Space × hS.Space ↦ (hS.quotientMetric hν).dist p.1 p.2 :=
  continuous_dist_of_isOpenMap hS.isHomogeneousProjection
    (isQuotientField_quotientField hS.isHomogeneousProjection hS.hasQuotientDifferential hν
      hS.isAdStable_lieKer) hν hS.isAdStable_lieKer hS.isOpenMap_proj

/-! ### The quotient metric of an L-uniform metric -/

section LUniform

variable {μ₀ : FinslerMetric E G} {L : G → ℝ}

/-- **The quotient metric of `G / K`** ([Lar19, Definition 3.17]) of an L-uniform Finsler metric
`μ₀` of `G` that is right invariant for `K`: the Finsler length structure with
`μ(π_* v) = inf {|v - g z|_g : z ∈ ker π_{*1}}` for `v ∈ T_g G`. -/
noncomputable def quotientMetricOf (hμ₀ : IsRightInvariantOn K μ₀) (hL : IsLUniform μ₀ L) :
    FinslerLengthStructure F hS.Space :=
  quotientLengthStructureOf hS.isHomogeneousProjection hL
    (isQuotientFieldOf_quotientFieldOf hS.isHomogeneousProjection hS.hasQuotientDifferential hμ₀
      hS.isAdStable_lieKer)

/-- **The quotient metric on projected vectors** ([Lar19, Definition 3.17]). -/
theorem quotientMetricOf_tangentMap_proj (hμ₀ : IsRightInvariantOn K μ₀) (hL : IsLUniform μ₀ L)
    (p : TangentBundle E G) :
    (hS.quotientMetricOf hμ₀ hL).toFun (tangentMap E F hS.proj p) =
      (quotField μ₀ hS.lieKer).toFun p :=
  isQuotientFieldOf_quotientFieldOf hS.isHomogeneousProjection hS.hasQuotientDifferential hμ₀
    hS.isAdStable_lieKer p

/-- **[Lar19, Theorem 3.26(1)] on `G / K`**, for an L-uniform metric: the distance of the
quotient metric is the distance `d_M` defined by lifting. -/
theorem dist_quotientMetricOf (hμ₀ : IsRightInvariantOn K μ₀) (hL : IsLUniform μ₀ L) (g h : G) :
    (hS.quotientMetricOf hμ₀ hL).dist (hS.proj g) (hS.proj h) =
      quotDist (quotLengthStructure hS.lieKer hL).dist K (g : G ⧸ K) (h : G ⧸ K) :=
  dist_quotientFieldOf hS.isHomogeneousProjection hS.hasQuotientDifferential hμ₀
    hS.isAdStable_lieKer hL g h

/-- **[Lar19, Theorem 3.26(2)] on `G / K`**, for an L-uniform Finsler metric `μ₀` that is right
invariant for `K`: `d_μ(g K, h K) = inf {d_{μ₀}(g, h k) : k ∈ K}`, for a group with an
exponential map. -/
theorem dist_quotientMetricOf_eq_iInf {exp : E → G} (hexp : IsExp E exp)
    (hμ₀ : IsRightInvariantOn K μ₀) (hL : IsLUniform μ₀ L) (g h : G) :
    (hS.quotientMetricOf hμ₀ hL).dist (hS.proj g) (hS.proj h) = ⨅ k : K, μ₀.dist g (h * k) := by
  rw [hS.dist_quotientMetricOf hμ₀ hL,
    hμ₀.quotDist_quotLengthStructure_mk hexp hL fun z hz ↦ hS.exp_mem_of_mem_lieKer hexp hz]

/-- **[Lar19, Theorem 3.26(5)] on `G / K`**, for an L-uniform metric: the distance of the
quotient metric is continuous on `M × M`. -/
theorem continuous_dist_quotientMetricOf (hμ₀ : IsRightInvariantOn K μ₀) (hL : IsLUniform μ₀ L) :
    Continuous fun p : hS.Space × hS.Space ↦ (hS.quotientMetricOf hμ₀ hL).dist p.1 p.2 :=
  continuous_dist_of_isOpenMap_of_isLUniform hS.isHomogeneousProjection hL
    (isQuotientFieldOf_quotientFieldOf hS.isHomogeneousProjection hS.hasQuotientDifferential hμ₀
      hS.isAdStable_lieKer) hμ₀ hS.isAdStable_lieKer hS.isOpenMap_proj

end LUniform

end LocallyConvex.LieGroups.MBLieGroup.IsSlice
