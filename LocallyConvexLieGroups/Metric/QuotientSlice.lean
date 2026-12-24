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
`M × M`, and `d_μ(g K, h K) = inf_k d_ν(g, h k)` if `exp(𝔨) ⊆ K`.

## Main definitions

* `MBLieGroup.IsSlice.lieKer`: the subspace `𝔨 = ker π_{*1}` of the model of `G`.
* `MBLieGroup.IsSlice.quotientMetric hν`: the quotient metric of `ν`, a Finsler length
  structure on `G / K`.

## Main results

* `MBLieGroup.IsSlice.isHomogeneousProjection`, `IsSlice.hasQuotientDifferential`,
  `IsSlice.isAdStable_lieKer`.
* `MBLieGroup.IsSlice.dist_quotientMetric`: `d_μ = d_M`.
* `MBLieGroup.IsSlice.dist_quotientMetric_act`: `d_μ` is invariant for the action of `G`.
* `MBLieGroup.IsSlice.dist_quotientMetric_eq_iInf`: `d_μ(g K, h K) = inf_k d_ν(g, h k)`.
* `MBLieGroup.IsSlice.continuous_dist_quotientMetric`: [Lar19, Theorem 3.26(5)].

## Infinite-dimensional subtleties

* `exp(𝔨) ⊆ K` is a hypothesis of the formula with the infimum: it is not derived from the
  slice (it would follow from the uniqueness of curves of `M` with zero velocity, which is not
  available in a general locally convex manifold). For a Banach–Lie subgroup `K` of a
  Banach–Lie group it holds: `ker π_{*1} = {X : exp(t X) ∈ K for all t}`
  ([Upm85, Theorem 8.19]).
* The quotient metric is a Finsler length structure: it is continuous along `C¹` curves. Its
  continuity on `TM` is not claimed.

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

/-- **[Lar19, Theorem 3.26(2)] on `G / K`**: `d_μ(g K, h K) = inf {d_ν(g, h k) : k ∈ K}`, if
`exp(𝔨) ⊆ K`. -/
theorem dist_quotientMetric_eq_iInf {exp : E → G} (hexp : IsExp E exp)
    (hν : IsAdInvariantOn K ν) (hK : ∀ z ∈ hS.lieKer, exp z ∈ K) (g h : G) :
    (hS.quotientMetric hν).dist (hS.proj g) (hS.proj h) =
      ⨅ k : K, (leftFinsler ν).dist g (h * k) := by
  rw [hS.dist_quotientMetric hν, pathDist_mk hexp hν hK]

/-- **[Lar19, Theorem 3.26(5)] on `G / K`**: the distance of the quotient metric is continuous
on `M × M`. -/
theorem continuous_dist_quotientMetric (hν : IsAdInvariantOn K ν) :
    Continuous fun p : hS.Space × hS.Space ↦ (hS.quotientMetric hν).dist p.1 p.2 :=
  continuous_dist_of_isOpenMap hS.isHomogeneousProjection
    (isQuotientField_quotientField hS.isHomogeneousProjection hS.hasQuotientDifferential hν
      hS.isAdStable_lieKer) hν hS.isAdStable_lieKer hS.isOpenMap_proj

end LocallyConvex.LieGroups.MBLieGroup.IsSlice
