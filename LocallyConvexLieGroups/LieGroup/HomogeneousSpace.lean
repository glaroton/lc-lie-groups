/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.Quotient
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Homogeneous spaces `G / K` from a slice

Let `G` be a Lie group modeled on `E` and `K` a subgroup, not necessarily normal or discrete.
A **slice** for `K` (`MBLieGroup.IsSlice`) is a smooth map `s : V → G` on an open subset `V` of
a locally convex space `F`, such that `s(V) K` is open in `G` and there is a smooth map
`τ : s(V) K → V` with `τ(s(x) k) = x`. Thus `(x, k) ↦ s(x) k` is a bijection of `V × K` onto the
open set `s(V) K`, and `τ` is a submersion chart of `G → G / K`.

From a slice, `G / K` is a manifold modeled on `F`: the chart at `g K` is
`h K ↦ τ(g⁻¹ h)`, with inverse `x ↦ g s(x) K`. The projection `G → G / K` is smooth with smooth
local sections `y ↦ g s(χ_g(y))`, and `G` acts on `G / K` by smooth maps.

This is the situation of a split Lie subgroup of a Banach–Lie group ([Upm85, Theorem 8.19];
see also [Bel06, Theorem 4.19]), where the slice comes from the inverse function theorem. No
completeness is used here: the slice is the hypothesis.

## Main definitions

* `MBLieGroup.sliceDom K V s`: the set `s(V) K`.
* `MBLieGroup.IsSlice E F K V s τ`: a slice.
* `MBLieGroup.IsSlice.quotChart g`: the chart of `G / K` at `g K` (`IsSlice.chart g` on
  `IsSlice.Space`).
* `MBLieGroup.IsLocalSlice E F K V s Ω τ₀`: a local slice, where the transversal coordinate `τ₀`
  is given only on a neighborhood `Ω` of `1`; `IsLocalSlice.isSlice` makes it a slice.
* `MBLieGroup.IsSlice.Space`: the type `G ⧸ K` with its manifold structure; `IsSlice.proj` the
  projection, `IsSlice.act a` the action of `a ∈ G`.

## Main results

* `MBLieGroup.IsSlice.instMBManifold`: `G / K` is a manifold modeled on `F`.
* `MBLieGroup.IsSlice.smoothMBM_proj`: `G → G / K` is smooth.
* `MBLieGroup.IsSlice.smoothMBMOn_section`: `y ↦ g s(χ_g(y))` is a smooth local section.
* `MBLieGroup.IsSlice.smoothMBM_act`: the action of each `a ∈ G` is smooth.
* `MBLieGroup.IsSlice.isClosed_subgroup`, `MBLieGroup.IsSlice.t2Space`: `K` is closed and
  `G / K` is Hausdorff.

## Infinite-dimensional subtleties

* The existence of a slice is a hypothesis. A closed subgroup of a Banach–Lie group need not have
  one, even if it is a Lie subgroup: its Lie algebra need not be complemented.
* Closedness of `K` is not a hypothesis: a subgroup with a slice is closed
  (`IsSlice.isClosed_subgroup`), since near `1` it is the fiber `{τ = τ(1)}` and the model `F`
  is Hausdorff. Hence `G / K` is Hausdorff (`IsSlice.t2Space`); as for Lie groups, Hausdorff is
  not part of the definition of a manifold here.

## References

* [H. Upmeier, *Symmetric Banach Manifolds and Jordan C\*-Algebras*][Upm85]
* [D. Beltiţă, *Smooth Homogeneous Structures in Operator Theory*][Bel06]
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups

universe u

section Helpers

variable {E F : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MBManifold E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [MBManifold F N]

/-- If `p` is an open map and `f ∘ p` is continuous on an open set `W`, then `f` is continuous
on `p(W)`. -/
theorem continuousOn_image_of_comp {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {p : α → β} (hp : IsOpenMap p) {W : Set α} (hW : IsOpen W) {f : β → γ}
    (hf : ContinuousOn (f ∘ p) W) : ContinuousOn f (p '' W) := by
  rw [continuousOn_open_iff (hp W hW)]
  intro O hO
  have : p '' W ∩ f ⁻¹' O = p '' (W ∩ (f ∘ p) ⁻¹' O) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩
  rw [this]
  exact hp _ (hf.isOpen_inter_preimage hW hO)

/-- A map is `C^k` on an open set if it is `C^k` there when read in a chart of the target. -/
theorem contMDiffMBOn_of_chart_comp {k : ℕ} {f : M → N} {U : Set M} (hU : IsOpen U)
    {e : OpenPartialHomeomorph N F} (he : e ∈ atlas F N) (hmaps : MapsTo f U e.source)
    (hf : ContMDiffMBOn (E := E) (F := F) k (e ∘ f) U) :
    ContMDiffMBOn (E := E) (F := F) k f U := by
  have h := ContMDiffMBOn.comp hU e.open_target (contMDiffMBOn_chart_symm (k := k) he) hf
    fun x hx ↦ e.map_source (hmaps hx)
  exact contMDiffMBOn_congr hU h fun x hx ↦ (e.left_inv (hmaps hx)).symm

end Helpers

namespace MBLieGroup

variable {E F : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-- The set `s(V) K`. -/
def sliceDom (K : Subgroup G) (V : Set F) (s : F → G) : Set G :=
  {g | ∃ x ∈ V, (s x)⁻¹ * g ∈ K}

variable (E F) in
/-- **A slice for the subgroup `K`**: a smooth map `s : V → G` on an open set `V ⊆ F` such that
`s(V) K` is an open neighborhood of `1`, with a smooth map `τ : s(V) K → V`, `τ(s(x) k) = x`. -/
structure IsSlice (K : Subgroup G) (V : Set F) (s : F → G) (τ : G → F) : Prop where
  isOpen : IsOpen V
  smooth_s : SmoothMBMOn F E s V
  isOpen_dom : IsOpen (sliceDom K V s)
  smooth_τ : SmoothMBMOn E F τ (sliceDom K V s)
  τ_mul : ∀ x ∈ V, ∀ k ∈ K, τ (s x * k) = x
  one_mem : (1 : G) ∈ sliceDom K V s

namespace IsSlice

variable {K : Subgroup G} {V : Set F} {s : F → G} {τ : G → F} (hS : IsSlice E F K V s τ)

include hS

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
theorem τ_eq {g : G} {x : F} (hx : x ∈ V) (hk : (s x)⁻¹ * g ∈ K) : τ g = x := by
  have := hS.τ_mul x hx _ hk
  rwa [mul_inv_cancel_left] at this

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
theorem τ_mem {g : G} (hg : g ∈ sliceDom K V s) : τ g ∈ V := by
  obtain ⟨x, hx, hk⟩ := hg
  rw [hS.τ_eq hx hk]; exact hx

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
theorem inv_mul_mem {g : G} (hg : g ∈ sliceDom K V s) : (s (τ g))⁻¹ * g ∈ K := by
  obtain ⟨x, hx, hk⟩ := hg
  rw [hS.τ_eq hx hk]; exact hk

omit [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] [TopologicalSpace G] in
omit hS in
theorem mul_mem_dom {g k : G} (hg : g ∈ sliceDom K V s) (hk : k ∈ K) :
    g * k ∈ sliceDom K V s := by
  obtain ⟨x, hx, hk₀⟩ := hg
  exact ⟨x, hx, by rw [← mul_assoc]; exact K.mul_mem hk₀ hk⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
theorem τ_mul_right {g k : G} (hg : g ∈ sliceDom K V s) (hk : k ∈ K) : τ (g * k) = τ g := by
  obtain ⟨x, hx, hk₀⟩ := hg
  rw [hS.τ_eq hx hk₀, hS.τ_eq hx (by rw [← mul_assoc]; exact K.mul_mem hk₀ hk)]

omit [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] [TopologicalSpace G] in
omit hS in
theorem s_mem_dom {x : F} (hx : x ∈ V) : s x ∈ sliceDom K V s :=
  ⟨x, hx, by rw [inv_mul_cancel]; exact K.one_mem⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
theorem τ_s {x : F} (hx : x ∈ V) : τ (s x) = x :=
  hS.τ_eq hx (by rw [inv_mul_cancel]; exact K.one_mem)

omit [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] [TopologicalSpace G] in
omit hS in
/-- The open set `g s(V) K` is a union of cosets of `K`. -/
theorem mk_mem_image_iff (g x : G) :
    (x : G ⧸ K) ∈ ((↑) : G → G ⧸ K) '' {h | g⁻¹ * h ∈ sliceDom K V s} ↔
      g⁻¹ * x ∈ sliceDom K V s := by
  refine ⟨?_, fun h ↦ ⟨x, h, rfl⟩⟩
  rintro ⟨h, hh, he⟩
  have hk : h⁻¹ * x ∈ K := QuotientGroup.eq.1 he
  have := mul_mem_dom hh hk
  rwa [mul_assoc, mul_inv_cancel_left] at this

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
theorem isOpen_translate (g : G) : IsOpen {h : G | g⁻¹ * h ∈ sliceDom K V s} := by
  have := isTopologicalGroup E G
  exact hS.isOpen_dom.preimage (continuous_const.mul continuous_id)

omit hS in
/-- The function of the chart of `G / K` at `g K`: `h K ↦ τ(g⁻¹ h)`. -/
noncomputable def quotFun (τ : G → F) (g : G) (q : G ⧸ K) : F := τ (g⁻¹ * q.out)

omit hS in
/-- The inverse of the chart of `G / K` at `g K`: `x ↦ g s(x) K`. -/
def quotInv (K : Subgroup G) (s : F → G) (g : G) (x : F) : G ⧸ K := ((g * s x : G) : G ⧸ K)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
theorem quotFun_mk {g h : G} (hh : g⁻¹ * h ∈ sliceDom K V s) :
    quotFun τ g (h : G ⧸ K) = τ (g⁻¹ * h) := by
  unfold quotFun
  have h0 := QuotientGroup.out_eq' (h : G ⧸ K)
  generalize (h : G ⧸ K).out = h' at h0 ⊢
  have hk : h⁻¹ * h' ∈ K := QuotientGroup.eq.1 h0.symm
  have he : g⁻¹ * h * (h⁻¹ * h') = g⁻¹ * h' := by rw [mul_assoc, mul_inv_cancel_left]
  rw [← he]
  exact hS.τ_mul_right hh hk

/-- **The chart of `G / K` at `g K`**: `h K ↦ τ(g⁻¹ h)` on `g s(V) K / K`, with inverse
`x ↦ g s(x) K` on `V`. -/
noncomputable def quotChart (g : G) : OpenPartialHomeomorph (G ⧸ K) F where
  toFun := quotFun τ g
  invFun := quotInv K s g
  source := ((↑) : G → G ⧸ K) '' {h | g⁻¹ * h ∈ sliceDom K V s}
  target := V
  map_source' := by
    rintro _ ⟨h, hh, rfl⟩
    rw [hS.quotFun_mk hh]
    exact hS.τ_mem hh
  map_target' := by
    intro x hx
    refine ⟨g * s x, ?_, rfl⟩
    change g⁻¹ * (g * s x) ∈ sliceDom K V s
    rw [inv_mul_cancel_left]
    exact s_mem_dom hx
  left_inv' := by
    rintro _ ⟨h, hh, rfl⟩
    rw [hS.quotFun_mk hh]
    refine QuotientGroup.eq.2 ?_
    rw [mul_inv_rev, mul_assoc]
    exact hS.inv_mul_mem hh
  right_inv' := by
    intro x hx
    have hx' : g⁻¹ * (g * s x) ∈ sliceDom K V s := by
      rw [inv_mul_cancel_left]; exact s_mem_dom hx
    change quotFun τ g ((g * s x : G) : G ⧸ K) = x
    rw [hS.quotFun_mk hx', inv_mul_cancel_left, hS.τ_s hx]
  open_source := by
    have := isTopologicalGroup E G
    exact QuotientGroup.isOpenMap_coe _ (hS.isOpen_translate g)
  open_target := hS.isOpen
  continuousOn_toFun := by
    have := isTopologicalGroup E G
    refine continuousOn_image_of_comp QuotientGroup.isOpenMap_coe (hS.isOpen_translate g) ?_
    have hc : ContinuousOn (fun h ↦ τ (g⁻¹ * h)) {h | g⁻¹ * h ∈ sliceDom K V s} :=
      (hS.smooth_τ 0).1.comp (continuous_const.mul continuous_id).continuousOn fun h hh ↦ hh
    exact hc.congr fun h hh ↦ hS.quotFun_mk hh
  continuousOn_invFun := by
    have := isTopologicalGroup E G
    exact QuotientGroup.continuous_mk.comp_continuousOn
      ((continuous_const.mul continuous_id).comp_continuousOn (hS.smooth_s 0).1)

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
theorem coe_quotChart (g : G) : ⇑(hS.quotChart g) = quotFun τ g := rfl

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
theorem coe_quotChart_symm (g : G) : ⇑(hS.quotChart g).symm = quotInv K s g := rfl

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
theorem quotChart_source (g : G) : (hS.quotChart g).source =
    ((↑) : G → G ⧸ K) '' {h | g⁻¹ * h ∈ sliceDom K V s} := rfl

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
theorem quotChart_target (g : G) : (hS.quotChart g).target = V := rfl

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
theorem mk_mem_quotChart_source (g : G) : (g : G ⧸ K) ∈ (hS.quotChart g).source :=
  ⟨g, by change g⁻¹ * g ∈ sliceDom K V s; rw [inv_mul_cancel]; exact hS.one_mem, rfl⟩

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
theorem mem_quotChart_out_source (q : G ⧸ K) : q ∈ (hS.quotChart q.out).source := by
  have h := hS.mk_mem_quotChart_source q.out
  rwa [QuotientGroup.out_eq'] at h

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- The source of a transition map of `G / K`. -/
theorem trans_source (g g' : G) :
    ((hS.quotChart g).symm.trans (hS.quotChart g')).source =
      {x : F | x ∈ V ∧ g'⁻¹ * (g * s x) ∈ sliceDom K V s} := by
  ext x
  change x ∈ V ∧ quotInv K s g x ∈ ((↑) : G → G ⧸ K) '' {h | g'⁻¹ * h ∈ sliceDom K V s} ↔ _
  unfold quotInv
  rw [mk_mem_image_iff]
  rfl

/-- **The transition maps of `G / K` are smooth**: they are `x ↦ τ(g'⁻¹ g s(x))`. -/
theorem smoothMBOn_trans (g g' : G) :
    SmoothMBOn ((hS.quotChart g).symm.trans (hS.quotChart g'))
      ((hS.quotChart g).symm.trans (hS.quotChart g')).source := by
  intro k
  set e := (hS.quotChart g).symm.trans (hS.quotChart g')
  set D := {x : F | x ∈ V ∧ g'⁻¹ * (g * s x) ∈ sliceDom K V s}
  have hsrc : e.source = D := hS.trans_source g g'
  have hD : IsOpen D := hsrc ▸ e.open_source
  rw [hsrc]
  have hm : ContMDiffMB E E k (fun y : G ↦ g'⁻¹ * (g * y)) :=
    ((smoothMBM_mul_left (E := E) g'⁻¹).comp (smoothMBM_mul_left (E := E) g)) k
  have hf : ContMDiffMBOn (E := F) (F := E) k ((fun y : G ↦ g'⁻¹ * (g * y)) ∘ s) D :=
    ContMDiffMBOn.comp hD isOpen_univ hm
      (contMDiffMBOn_mono (hS.smooth_s k) fun x hx ↦ hx.1) (mapsTo_univ _ _)
  have h2 : ContMDiffMBOn (E := F) (F := F) k (τ ∘ (fun y : G ↦ g'⁻¹ * (g * y)) ∘ s) D :=
    ContMDiffMBOn.comp hD hS.isOpen_dom (hS.smooth_τ k) hf fun x hx ↦ hx.2
  refine ContDiffMBOn.congr_of_isOpen hD (fun x hx ↦ ?_)
    ((contMDiffMBOn_iff_contDiffMBOn hD).1 h2)
  change τ (g'⁻¹ * (g * s x)) = quotFun τ g' ((g * s x : G) : G ⧸ K)
  rw [hS.quotFun_mk hx.2]

/-- The transition maps of `G / K` belong to the groupoid of smooth local diffeomorphisms. -/
theorem trans_mem_mbGroupoid (g g' : G) :
    (hS.quotChart g).symm.trans (hS.quotChart g') ∈ mbGroupoid F := by
  refine ⟨hS.smoothMBOn_trans g g', ?_⟩
  rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm]
  exact hS.smoothMBOn_trans g' g

omit hS in
/-- **The homogeneous space `G / K`**, with the manifold structure of a slice. -/
@[nolint unusedArguments]
def Space (_ : IsSlice E F K V s τ) : Type _ := G ⧸ K

instance : TopologicalSpace hS.Space := inferInstanceAs (TopologicalSpace (G ⧸ K))

omit hS in
/-- The projection `G → G / K`. -/
def proj (hS : IsSlice E F K V s τ) (g : G) : hS.Space := (g : G ⧸ K)

omit hS in
/-- The action of `a ∈ G` on `G / K`. -/
def act (hS : IsSlice E F K V s τ) (a : G) (q : hS.Space) : hS.Space :=
  (a • (show G ⧸ K from q) : G ⧸ K)

omit hS in
/-- The chart of `G / K` at `g K`, as a chart of `IsSlice.Space`. -/
noncomputable def chart (hS : IsSlice E F K V s τ) (g : G) : OpenPartialHomeomorph hS.Space F :=
  hS.quotChart g

/-- **The charted space structure of `G / K`, modeled on `F`.** -/
noncomputable instance : ChartedSpace F hS.Space where
  atlas := range hS.chart
  chartAt q := hS.chart (q : G ⧸ K).out
  mem_chart_source q := hS.mem_quotChart_out_source q
  chart_mem_atlas q := ⟨(q : G ⧸ K).out, rfl⟩

/-- **`G / K` is a manifold modeled on `F`.** -/
instance instMBManifold : MBManifold F hS.Space := by
  refine ⟨?_⟩
  rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
  exact hS.trans_mem_mbGroupoid g g'

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
theorem chart_mem_atlas (g : G) : hS.chart g ∈ atlas F hS.Space := ⟨g, rfl⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
theorem proj_surjective : Function.Surjective hS.proj := QuotientGroup.mk_surjective

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
theorem proj_eq_iff (g h : G) : hS.proj g = hS.proj h ↔ g⁻¹ * h ∈ K := QuotientGroup.eq

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
theorem proj_mul (a g : G) : hS.proj (a * g) = hS.act a (hS.proj g) := rfl

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
theorem isOpenMap_proj : IsOpenMap hS.proj := by
  have := isTopologicalGroup E G
  exact QuotientGroup.isOpenMap_coe

/-- **The projection `G → G / K` is smooth.** Near `x`, in the chart at `x K`, it is
`h ↦ τ(x⁻¹ h)`. -/
theorem smoothMBM_proj : SmoothMBM E F hS.proj := by
  have := isTopologicalGroup E G
  intro k
  refine ContMDiffMBOn.of_local isOpen_univ fun x _ ↦ ?_
  set W := {h : G | x⁻¹ * h ∈ sliceDom K V s}
  have hW : IsOpen W := hS.isOpen_translate x
  have hxW : x ∈ W := by
    change x⁻¹ * x ∈ sliceDom K V s
    rw [inv_mul_cancel]; exact hS.one_mem
  refine ⟨W, hW, hxW, ?_⟩
  refine contMDiffMBOn_of_chart_comp hW (hS.chart_mem_atlas x)
    (fun h hh ↦ ⟨h, hh, rfl⟩) ?_
  have h1 : ContMDiffMBOn (E := E) (F := F) k (fun h ↦ τ (x⁻¹ * h)) W :=
    ContMDiffMBOn.comp hW hS.isOpen_dom (hS.smooth_τ k)
      (contMDiffMBOn_mono (smoothMBM_mul_left (E := E) x⁻¹ k) (subset_univ _)) fun h hh ↦ hh
  exact contMDiffMBOn_congr hW h1 fun h hh ↦ hS.quotFun_mk hh

/-- **The smooth local section** `y ↦ g s(χ_g(y))` of `G → G / K` near `g K`. -/
theorem smoothMBMOn_section (g : G) :
    SmoothMBMOn F E (fun y : hS.Space ↦ g * s (hS.chart g y)) (hS.chart g).source := by
  intro k
  have h1 : ContMDiffMBOn (E := F) (F := E) k (s ∘ hS.chart g) (hS.chart g).source :=
    ContMDiffMBOn.comp (hS.chart g).open_source hS.isOpen (hS.smooth_s k)
      (contMDiffMBOn_chart (hS.chart_mem_atlas g)) fun y hy ↦ (hS.chart g).map_source hy
  exact ContMDiffMBOn.comp (hS.chart g).open_source isOpen_univ
    (smoothMBM_mul_left (E := E) g k) h1 (mapsTo_univ _ _)

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
theorem proj_section (g : G) {y : hS.Space} (hy : y ∈ (hS.chart g).source) :
    hS.proj (g * s (hS.chart g y)) = y :=
  (hS.chart g).left_inv hy

/-- **`G` acts on `G / K` by smooth maps.** -/
theorem smoothMBM_act (a : G) : SmoothMBM F F (hS.act a) := by
  intro k
  refine ContMDiffMBOn.of_local isOpen_univ fun q _ ↦ ?_
  obtain ⟨g, rfl⟩ := hS.proj_surjective q
  refine ⟨(hS.chart g).source, (hS.chart g).open_source,
    hS.mk_mem_quotChart_source g, ?_⟩
  have h1 : ContMDiffMBOn (E := F) (F := E) k
      (fun y : hS.Space ↦ a * (g * s (hS.chart g y))) (hS.chart g).source :=
    ContMDiffMBOn.comp (hS.chart g).open_source isOpen_univ
      (smoothMBM_mul_left (E := E) a k) (hS.smoothMBMOn_section g k) (mapsTo_univ _ _)
  have h2 := ContMDiffMBOn.comp (hS.chart g).open_source isOpen_univ (hS.smoothMBM_proj k) h1
    (mapsTo_univ _ _)
  refine contMDiffMBOn_congr (hS.chart g).open_source h2 fun y hy ↦ ?_
  change hS.act a y = hS.proj (a * (g * s (hS.chart g y)))
  rw [hS.proj_mul, hS.proj_section g hy]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
/-- An element of the domain of the slice is in `K` if and only if its transversal coordinate
is that of `1`. -/
theorem mem_iff_τ_eq {g : G} (hg : g ∈ sliceDom K V s) : g ∈ K ↔ τ g = τ 1 := by
  constructor
  · intro hk
    have h := hS.τ_mul_right hS.one_mem hk
    rwa [one_mul] at h
  · intro h
    have h1 := hS.inv_mul_mem hg
    have h2 := hS.inv_mul_mem hS.one_mem
    rw [mul_one] at h2
    rw [h] at h1
    have h3 := K.mul_mem (K.inv_mem h2) h1
    simpa using h3

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] in
/-- **A subgroup with a slice is closed.** -/
theorem isClosed_subgroup : IsClosed (K : Set G) := by
  have := isTopologicalGroup E G
  rw [← closure_subset_iff_isClosed]
  intro g hg
  have hO : IsOpen (sliceDom K V s ∩ τ ⁻¹' {τ 1}ᶜ) :=
    (hS.smooth_τ 0).1.isOpen_inter_preimage hS.isOpen_dom isOpen_compl_singleton
  have hsub : ∀ y ∈ closure (K : Set G), y ∈ sliceDom K V s → y ∈ K := by
    intro y hy hyd
    by_contra hyK
    have hyO : y ∈ sliceDom K V s ∩ τ ⁻¹' {τ 1}ᶜ :=
      ⟨hyd, fun h ↦ hyK ((hS.mem_iff_τ_eq hyd).2 h)⟩
    obtain ⟨z, hzO, hzK⟩ := mem_closure_iff.1 hy _ hO hyO
    exact hzO.2 ((hS.mem_iff_τ_eq hzO.1).1 hzK)
  have hN : IsOpen {a : G | a⁻¹ * g ∈ sliceDom K V s} :=
    hS.isOpen_dom.preimage (continuous_inv.mul continuous_const)
  have hgN : g ∈ {a : G | a⁻¹ * g ∈ sliceDom K V s} := by
    change g⁻¹ * g ∈ sliceDom K V s
    rw [inv_mul_cancel]; exact hS.one_mem
  obtain ⟨k, hkN, hkK⟩ := mem_closure_iff.1 hg _ hN hgN
  have hcl : k⁻¹ * g ∈ closure (K : Set G) :=
    K.topologicalClosure.mul_mem (K.topologicalClosure.inv_mem (subset_closure hkK)) hg
  have h := K.mul_mem hkK (hsub _ hcl hkN)
  simpa using h

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] in
/-- **`G / K` is Hausdorff**, for a subgroup `K` with a slice. -/
theorem t2Space : T2Space hS.Space := by
  have := isTopologicalGroup E G
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hS.proj_surjective x
  obtain ⟨h, rfl⟩ := hS.proj_surjective y
  have hgh : g⁻¹ * h ∉ K := fun hk ↦ hxy ((hS.proj_eq_iff g h).2 hk)
  have hW : IsOpen {p : G × G | p.1⁻¹ * p.2 ∈ (K : Set G)ᶜ} :=
    hS.isClosed_subgroup.isOpen_compl.preimage (continuous_fst.inv.mul continuous_snd)
  obtain ⟨U, U', hU, hU', hgU, hhU', hsub⟩ := isOpen_prod_iff.1 hW g h hgh
  refine ⟨hS.proj '' U, hS.proj '' U', hS.isOpenMap_proj U hU, hS.isOpenMap_proj U' hU',
    ⟨g, hgU, rfl⟩, ⟨h, hhU', rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  exact hsub (mk_mem_prod ha hb) ((hS.proj_eq_iff a b).1 hab.symm)

instance instT2Space : T2Space hS.Space := hS.t2Space

end IsSlice

/-! ### Slices from a local product decomposition -/

variable (E F) in
/-- **A local slice for `K`**: a smooth `s : V → G` and a smooth `τ₀ : Ω → V` on an open
neighborhood `Ω` of `1` containing `s(V)`, such that every `g ∈ Ω` is `s(τ₀ g) k` with `k ∈ K`,
and `s(x) K = s(y) K` only if `x = y`. In contrast with `IsSlice`, nothing is asked on the
whole set `s(V) K`. -/
structure IsLocalSlice (K : Subgroup G) (V : Set F) (s : F → G) (Ω : Set G) (τ₀ : G → F) :
    Prop where
  isOpen : IsOpen V
  smooth_s : SmoothMBMOn F E s V
  isOpen_dom : IsOpen Ω
  one_mem : (1 : G) ∈ Ω
  smooth_τ : SmoothMBMOn E F τ₀ Ω
  τ_mem : ∀ g ∈ Ω, τ₀ g ∈ V
  s_mem : ∀ x ∈ V, s x ∈ Ω
  inv_mul_mem : ∀ g ∈ Ω, (s (τ₀ g))⁻¹ * g ∈ K
  inj : ∀ x ∈ V, ∀ y ∈ V, (s x)⁻¹ * s y ∈ K → x = y

open Classical in
/-- The transversal coordinate on `s(V) K`: `sliceCoord K V s (s(x) k) = x`. -/
noncomputable def sliceCoord (K : Subgroup G) (V : Set F) (s : F → G) (g : G) : F :=
  if h : ∃ x ∈ V, (s x)⁻¹ * g ∈ K then h.choose else 0

namespace IsLocalSlice

variable {K : Subgroup G} {V : Set F} {s : F → G} {Ω : Set G} {τ₀ : G → F}
  (hL : IsLocalSlice E F K V s Ω τ₀)

include hL

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
theorem sliceCoord_eq {g : G} {x : F} (hx : x ∈ V) (hk : (s x)⁻¹ * g ∈ K) :
    sliceCoord K V s g = x := by
  have h : ∃ x ∈ V, (s x)⁻¹ * g ∈ K := ⟨x, hx, hk⟩
  unfold sliceCoord
  rw [dite_eq_left_of_eq_true (eq_true h)]
  refine hL.inj _ h.choose_spec.1 _ hx ?_
  have e : (s h.choose)⁻¹ * s x = (s h.choose)⁻¹ * g * ((s x)⁻¹ * g)⁻¹ := by group
  rw [e]
  exact K.mul_mem h.choose_spec.2 (K.inv_mem hk)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
/-- `s(V) K = Ω K`. -/
theorem mem_sliceDom_iff {g : G} : g ∈ sliceDom K V s ↔ ∃ k ∈ K, g * k⁻¹ ∈ Ω := by
  constructor
  · rintro ⟨x, hx, hk⟩
    refine ⟨(s x)⁻¹ * g, hk, ?_⟩
    have e : g * ((s x)⁻¹ * g)⁻¹ = s x := by group
    rw [e]
    exact hL.s_mem x hx
  · rintro ⟨k, hk, hΩ⟩
    refine ⟨τ₀ (g * k⁻¹), hL.τ_mem _ hΩ, ?_⟩
    have e : (s (τ₀ (g * k⁻¹)))⁻¹ * g = (s (τ₀ (g * k⁻¹)))⁻¹ * (g * k⁻¹) * k := by group
    rw [e]
    exact K.mul_mem (hL.inv_mul_mem _ hΩ) hk

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] in
/-- On `Ω k`, `k ∈ K`, the transversal coordinate is `g ↦ τ₀(g k⁻¹)`. -/
theorem sliceCoord_eq_of_mul_inv_mem {g k : G} (hk : k ∈ K) (hΩ : g * k⁻¹ ∈ Ω) :
    sliceCoord K V s g = τ₀ (g * k⁻¹) := by
  refine hL.sliceCoord_eq (hL.τ_mem _ hΩ) ?_
  have e : (s (τ₀ (g * k⁻¹)))⁻¹ * g = (s (τ₀ (g * k⁻¹)))⁻¹ * (g * k⁻¹) * k := by group
  rw [e]
  exact K.mul_mem (hL.inv_mul_mem _ hΩ) hk

/-- **A local slice is a slice**: `s(V) K = Ω K` is open, and the transversal coordinate is
smooth there, since on `Ω k` it is `τ₀ ∘ ρ_{k⁻¹}`. -/
theorem isSlice : IsSlice E F K V s (sliceCoord K V s) := by
  have := isTopologicalGroup E G
  have hopen : ∀ k : G, IsOpen {g : G | g * k⁻¹ ∈ Ω} := fun k ↦
    hL.isOpen_dom.preimage (continuous_id.mul continuous_const)
  have hdom : sliceDom K V s = ⋃ k : K, {g : G | g * (k : G)⁻¹ ∈ Ω} := by
    ext g
    rw [hL.mem_sliceDom_iff, mem_iUnion]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk⟩, h⟩, fun ⟨k, h⟩ ↦ ⟨k, k.2, h⟩⟩
  have hdomOpen : IsOpen (sliceDom K V s) := by
    rw [hdom]
    exact isOpen_iUnion fun k ↦ hopen k
  refine ⟨hL.isOpen, hL.smooth_s, hdomOpen, ?_, ?_, ?_⟩
  · intro n
    refine ContMDiffMBOn.of_local hdomOpen fun g hg ↦ ?_
    obtain ⟨k, hk, hΩ⟩ := hL.mem_sliceDom_iff.1 hg
    refine ⟨{h : G | h * k⁻¹ ∈ Ω}, hopen k, hΩ, ?_⟩
    have h1 : ContMDiffMBOn (E := E) (F := F) n (τ₀ ∘ fun h : G ↦ h * k⁻¹)
        {h : G | h * k⁻¹ ∈ Ω} :=
      ContMDiffMBOn.comp (hopen k) hL.isOpen_dom (hL.smooth_τ n)
        (contMDiffMBOn_mono (smoothMBM_mul_right (E := E) k⁻¹ n) (subset_univ _)) fun h hh ↦ hh
    exact contMDiffMBOn_congr (hopen k) h1 fun h hh ↦ hL.sliceCoord_eq_of_mul_inv_mem hk hh
  · intro x hx k hk
    exact hL.sliceCoord_eq hx (by rw [inv_mul_cancel_left]; exact hk)
  · exact hL.mem_sliceDom_iff.2 ⟨1, K.one_mem, by rw [inv_one, mul_one]; exact hL.one_mem⟩

end IsLocalSlice

end MBLieGroup

end LocallyConvex.LieGroups
