/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.HomogeneousSpace
public import LocallyConvexLieGroups.Exponential.Basic
public import LocallyConvexManifolds.Geodesic.Normal
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Topology.Algebra.Module.Complement

/-!
# Split Lie subgroups of Banach–Lie groups have slices

Let `G` be a Lie group modeled on a Banach space `E`, with an exponential map `exp`. A subgroup
`K` is a **split Lie subgroup** with Lie algebra `𝔨` and complement `𝔪`
(`MBLieGroup.IsSplitLieSubgroup`) if `E = 𝔪 ⊕ 𝔨` topologically, `exp(𝔨) ⊆ K`, and
every element of `K` close to `1` is `exp y` with `y ∈ 𝔨` small. The last condition says that
`exp : 𝔨 → K` is open at `0` for the topology of `K` induced by `G`.

For such a subgroup, `(x, y) ↦ exp(x) exp(y)` is a local diffeomorphism of `𝔪 × 𝔨` onto a
neighborhood of `1` by the inverse function theorem, and `x ↦ exp(x)` on a small neighborhood
of `0` in `𝔪` is a slice. Hence `G / K` is a manifold modeled on `𝔪`
([Upm85, Theorem 8.19]; see also [Bel06, Theorem 4.19]).

## Main definitions

* `MBLieGroup.IsSplitLieSubgroup exp K 𝔨 𝔪`; `MBLieGroup.isSplitLieSubgroup_bot` is the trivial
  subgroup.

## Main results

* `MBLieGroup.IsExp.exists_openPartialHomeomorph`: on a Banach–Lie group, `exp` is a local
  homeomorphism at `0`.
* `MBLieGroup.IsSplitLieSubgroup.of_log`: the criterion `K ∩ exp(U) = exp(U ∩ 𝔨)`.
* `MBLieGroup.IsSplitLieSubgroup.exists_isLocalSlice`, `IsSplitLieSubgroup.exists_isSlice`: a
  split Lie subgroup has a slice `x ↦ exp(x)`, `x ∈ V ⊆ 𝔪`.

## Infinite-dimensional subtleties

* Completeness of `E` is used here, by the inverse function theorem.
* The complement `𝔪` is part of the data: a closed subspace of a Banach space need not be
  complemented, and then this construction is not available.
* `K` is not asked to be closed; it is closed in a neighborhood of `1` by the last condition.

## References

* [H. Upmeier, *Symmetric Banach Manifolds and Jordan C\*-Algebras*][Upm85]
* [D. Beltiţă, *Smooth Homogeneous Structures in Operator Theory*][Bel06]
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-- **A split Lie subgroup** `K` of `G`, with Lie algebra `𝔨` and topological complement `𝔪`:
`exp(𝔨) ⊆ K`, and the elements of `K` close to `1` are `exp y` with `y ∈ 𝔨` small. -/
structure IsSplitLieSubgroup (exp : E → G) (K : Subgroup G) (𝔨 𝔪 : Submodule ℝ E) : Prop where
  isTopCompl : Submodule.IsTopCompl 𝔪 𝔨
  exp_mem : ∀ y ∈ 𝔨, exp y ∈ K
  exists_log : ∀ W ∈ 𝓝 (0 : 𝔨), ∃ N ∈ 𝓝 (1 : G), ∀ k ∈ K, k ∈ N → ∃ y ∈ W, exp (y : E) = k

omit [MBLieGroup E G] in
/-- A sanity check: the trivial subgroup is a split Lie subgroup, with `𝔨 = 0` and `𝔪 = E`. -/
theorem isSplitLieSubgroup_bot {exp : E → G} (hexp : IsExp E exp) :
    IsSplitLieSubgroup exp (⊥ : Subgroup G) (⊥ : Submodule ℝ E) ⊤ where
  isTopCompl := Submodule.isTopCompl_top_bot
  exp_mem y hy := by
    rw [(Submodule.mem_bot ℝ).1 hy, hexp.exp_zero]
    exact Subgroup.mem_bot.2 rfl
  exists_log W hW := ⟨univ, univ_mem, fun k hk _ ↦ ⟨0, mem_of_mem_nhds hW, by
    rw [Submodule.coe_zero, hexp.exp_zero, Subgroup.mem_bot.1 hk]⟩⟩

namespace IsSplitLieSubgroup

variable [CompleteSpace E] {exp : E → G} {K : Subgroup G} {𝔨 𝔪 : Submodule ℝ E}

omit [MBLieGroup E G] [CompleteSpace E] in
/-- The differential at `0` of `(x, y) ↦ φ(exp(x) exp(y))` is `(x, y) ↦ x + y`, where `φ` is the
chart of `G` at `1`. -/
theorem dMB_chart_exp_mul_exp (hexp : IsExp E exp) (v : 𝔪 × 𝔨)
    (hsm : ContDiffMBOn 1 (fun p : 𝔪 × 𝔨 ↦ chartAt E (1 : G) (exp (p.1 : E) * exp (p.2 : E)))
      ((fun p : 𝔪 × 𝔨 ↦ exp (p.1 : E) * exp (p.2 : E)) ⁻¹' (chartAt E (1 : G)).source))
    (hU : IsOpen ((fun p : 𝔪 × 𝔨 ↦ exp (p.1 : E) * exp (p.2 : E)) ⁻¹'
      (chartAt E (1 : G)).source)) :
    dMB (fun p : 𝔪 × 𝔨 ↦ chartAt E (1 : G) (exp (p.1 : E) * exp (p.2 : E))) (0, v) =
      (v.1 : E) + (v.2 : E) := by
  set φ := chartAt E (1 : G)
  set f : 𝔪 × 𝔨 → E := fun p ↦ φ (exp (p.1 : E) * exp (p.2 : E))
  have h0 : (0 : 𝔪 × 𝔨) ∈ (fun p : 𝔪 × 𝔨 ↦ exp (p.1 : E) * exp (p.2 : E)) ⁻¹' φ.source := by
    change exp ((0 : 𝔪) : E) * exp ((0 : 𝔨) : E) ∈ φ.source
    rw [Submodule.coe_zero, Submodule.coe_zero, hexp.exp_zero, mul_one]
    exact mem_chart_source E (1 : G)
  have e1 : dMB f (0, (v.1, 0)) = dMB (fun y : E ↦ φ (exp y)) (0, (v.1 : E)) := by
    unfold dMB
    congr 1
    funext t
    simp [f, hexp.exp_zero]
  have e2 : dMB f (0, (0, v.2)) = dMB (fun y : E ↦ φ (exp y)) (0, (v.2 : E)) := by
    unfold dMB
    congr 1
    funext t
    simp [f, hexp.exp_zero]
  have hv : v = (v.1, 0) + (0, v.2) := by simp
  rw [hv, hsm.dMB_add hU h0, e1, e2, hexp.dMB_chart, hexp.dMB_chart]
  simp

/-- **A split Lie subgroup of a Banach–Lie group has a local slice** `x ↦ exp(x)`, on a
neighborhood `V` of `0` in the complement `𝔪` ([Upm85, Theorem 8.19]). -/
theorem exists_isLocalSlice (hexp : IsExp E exp) (hK : IsSplitLieSubgroup exp K 𝔨 𝔪) :
    ∃ (V : Set 𝔪) (Ω : Set G) (τ₀ : G → 𝔪),
      (0 : 𝔪) ∈ V ∧ IsLocalSlice E 𝔪 K V (fun x : 𝔪 ↦ exp (x : E)) Ω τ₀ := by
  have := isTopologicalGroup E G
  have : CompleteSpace 𝔪 := hK.isTopCompl.isClosed.completeSpace_coe
  have : CompleteSpace 𝔨 := hK.isTopCompl.isClosed'.completeSpace_coe
  set φ := chartAt E (1 : G)
  set m : 𝔪 × 𝔨 → G := fun p ↦ exp (p.1 : E) * exp (p.2 : E)
  -- smoothness of `m`
  have hL1 : ∀ k, ContMDiffMB (𝔪 × 𝔨) E k (fun p : 𝔪 × 𝔨 ↦ (p.1 : E)) := fun k ↦
    (contMDiffMBOn_iff_contDiffMBOn isOpen_univ).2
      ((𝔪.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔪 𝔨)).contDiffMBOn k univ)
  have hL2 : ∀ k, ContMDiffMB (𝔪 × 𝔨) E k (fun p : 𝔪 × 𝔨 ↦ (p.2 : E)) := fun k ↦
    (contMDiffMBOn_iff_contDiffMBOn isOpen_univ).2
      ((𝔨.subtypeL.comp (ContinuousLinearMap.snd ℝ 𝔪 𝔨)).contDiffMBOn k univ)
  have hm : SmoothMBM (𝔪 × 𝔨) E m := fun k ↦
    ContMDiffMBOn.comp isOpen_univ isOpen_univ (MBLieGroup.smoothMBM_mul (E := E) (G := G) k)
      (ContMDiffMBOn.prodMk isOpen_univ
        (ContMDiffMBOn.comp isOpen_univ isOpen_univ (hexp.smooth k) (hL1 k) (mapsTo_univ _ _))
        (ContMDiffMBOn.comp isOpen_univ isOpen_univ (hexp.smooth k) (hL2 k) (mapsTo_univ _ _)))
      (mapsTo_univ _ _)
  set U : Set (𝔪 × 𝔨) := m ⁻¹' φ.source
  have hU : IsOpen U := φ.open_source.preimage (continuousOn_univ.1 (hm 0).1)
  set f : 𝔪 × 𝔨 → E := fun p ↦ φ (m p)
  have hfMB : SmoothMBOn f U := fun k ↦
    (contMDiffMBOn_iff_contDiffMBOn hU).1
      (ContMDiffMBOn.comp hU φ.open_source (contMDiffMBOn_chart (chart_mem_atlas E (1 : G)))
        (contMDiffMBOn_mono (hm k) (subset_univ _)) fun p hp ↦ hp)
  have hfF : ContDiffOn ℝ ∞ f U := (smoothMBOn_iff_contDiffOn hU).1 hfMB
  have hm0 : m 0 = 1 := by
    change exp ((0 : 𝔪) : E) * exp ((0 : 𝔨) : E) = 1
    rw [Submodule.coe_zero, Submodule.coe_zero, hexp.exp_zero, mul_one]
  have h0U : (0 : 𝔪 × 𝔨) ∈ U := by
    change m 0 ∈ φ.source
    rw [hm0]; exact mem_chart_source E (1 : G)
  -- the derivative at `0`
  set A : (𝔪 × 𝔨) ≃L[ℝ] E := 𝔪.prodEquivOfIsTopCompl 𝔨 hK.isTopCompl
  have hd : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    ((hfF.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
  have hA : fderiv ℝ f 0 = (A : (𝔪 × 𝔨) →L[ℝ] E) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [← dMB_eq_fderiv hU (hfF.of_le (by simp)) h0U,
      dMB_chart_exp_mul_exp hexp v (hfMB 1) hU]
    rfl
  rw [hA] at hd
  obtain ⟨ψ, h0ψ, hψU, hψf, -, hψinv⟩ :=
    exists_openPartialHomeomorph_of_contDiffOn hU hfF h0U hd
  -- the neighborhoods
  obtain ⟨V₀, W₀, hV₀, hW₀, h0V₀, h0W₀, hbox⟩ :=
    isOpen_prod_iff.1 ψ.open_source 0 0 h0ψ
  obtain ⟨N, hN, hlog⟩ := hK.exists_log W₀ (hW₀.mem_nhds h0W₀)
  set c : 𝔪 × 𝔪 → G := fun q ↦ (exp (q.1 : E))⁻¹ * exp (q.2 : E)
  have hexpc : Continuous exp := continuousOn_univ.1 (hexp.smooth 0).1
  have hc : Continuous c :=
    (hexpc.comp (continuous_subtype_val.comp continuous_fst)).inv.mul
      (hexpc.comp (continuous_subtype_val.comp continuous_snd))
  have hc0 : c (0, 0) = 1 := by
    change (exp ((0 : 𝔪) : E))⁻¹ * exp ((0 : 𝔪) : E) = 1
    rw [inv_mul_cancel]
  have hcN : c ⁻¹' N ∈ 𝓝 ((0, 0) : 𝔪 × 𝔪) := hc.continuousAt.preimage_mem_nhds (by rwa [hc0])
  obtain ⟨V₁, V₂, hV₁, h0V₁, hV₂, h0V₂, hV12⟩ := mem_nhds_prod_iff'.1 hcN
  set V : Set 𝔪 := V₀ ∩ (V₁ ∩ V₂)
  have hV : IsOpen V := hV₀.inter (hV₁.inter hV₂)
  have h0V : (0 : 𝔪) ∈ V := ⟨h0V₀, h0V₁, h0V₂⟩
  have hVW : V ×ˢ W₀ ⊆ ψ.source := fun p hp ↦ hbox ⟨hp.1.1, hp.2⟩
  set Ω : Set G := φ.source ∩ φ ⁻¹' (ψ.target ∩ ψ.symm ⁻¹' (V ×ˢ W₀))
  have hΩ : IsOpen Ω :=
    φ.continuousOn.isOpen_inter_preimage φ.open_source
      (ψ.isOpen_inter_preimage_symm (hV.prod hW₀))
  -- `ψ p = φ (m p)` on the source of `ψ`
  have hψm : ∀ p ∈ ψ.source, ψ p = φ (m p) := fun p _ ↦ by rw [hψf]
  have hmΩ : ∀ p ∈ V ×ˢ W₀, m p ∈ Ω := fun p hp ↦ by
    have hps := hVW hp
    refine ⟨hψU hps, ?_, ?_⟩
    · rw [← hψm p hps]; exact ψ.map_source hps
    · change ψ.symm (φ (m p)) ∈ V ×ˢ W₀
      rw [← hψm p hps, ψ.left_inv hps]; exact hp
  have hΩm : ∀ g ∈ Ω, m (ψ.symm (φ g)) = g := fun g hg ↦ by
    have hp : ψ.symm (φ g) ∈ V ×ˢ W₀ := hg.2.2
    have hps := hVW hp
    have e : φ (m (ψ.symm (φ g))) = φ g := by rw [← hψm _ hps, ψ.right_inv hg.2.1]
    exact φ.injOn (hψU hps) hg.1 e
  have hmx : ∀ x : 𝔪, m (x, 0) = exp (x : E) := fun x ↦ by
    change exp (x : E) * exp ((0 : 𝔨) : E) = exp (x : E)
    rw [Submodule.coe_zero, hexp.exp_zero, mul_one]
  refine ⟨V, Ω, fun g ↦ (ψ.symm (φ g)).1, h0V, hV, ?_, hΩ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact contMDiffMBOn_mono
      (ContMDiffMBOn.comp isOpen_univ isOpen_univ (hexp.smooth k)
        ((contMDiffMBOn_iff_contDiffMBOn isOpen_univ).2 (𝔪.subtypeL.contDiffMBOn k univ))
        (mapsTo_univ _ _)) (subset_univ _)
  · have h := hmΩ (0, 0) ⟨h0V, h0W₀⟩
    rwa [show m ((0 : 𝔪), (0 : 𝔨)) = 1 from hm0] at h
  · intro k
    have h1 : SmoothMBOn (fun z : E ↦ (ψ.symm z).1) ψ.target :=
      (smoothMBOn_iff_contDiffOn ψ.open_target).2
        ((ContinuousLinearMap.fst ℝ 𝔪 𝔨).contDiff.comp_contDiffOn hψinv)
    have h2 : ContMDiffMBOn (E := E) (F := 𝔪) k ((fun z : E ↦ (ψ.symm z).1) ∘ φ) Ω :=
      ContMDiffMBOn.comp hΩ ψ.open_target
        ((contMDiffMBOn_iff_contDiffMBOn ψ.open_target).2 (h1 k))
        (contMDiffMBOn_mono (contMDiffMBOn_chart (chart_mem_atlas E (1 : G)))
          fun g hg ↦ hg.1) fun g hg ↦ hg.2.1
    exact h2
  · intro g hg
    exact (show ψ.symm (φ g) ∈ V ×ˢ W₀ from hg.2.2).1
  · intro x hx
    have h := hmΩ (x, 0) ⟨hx, h0W₀⟩
    rwa [hmx] at h
  · intro g hg
    have h := hΩm g hg
    have e : (exp ((ψ.symm (φ g)).1 : E))⁻¹ * g = exp ((ψ.symm (φ g)).2 : E) := by
      rw [inv_mul_eq_iff_eq_mul]; exact h.symm
    rw [e]
    exact hK.exp_mem _ (ψ.symm (φ g)).2.2
  · intro x hx x' hx' hk
    have hN' : c (x, x') ∈ N := hV12 ⟨hx.2.1, hx'.2.2⟩
    obtain ⟨y, hyW, hy⟩ := hlog _ hk hN'
    have e : m (x, y) = m (x', 0) := by
      rw [hmx]
      change exp (x : E) * exp (y : E) = exp (x' : E)
      rw [hy, mul_inv_cancel_left]
    have hs1 : (x, y) ∈ ψ.source := hbox ⟨hx.1, hyW⟩
    have hs2 : (x', (0 : 𝔨)) ∈ ψ.source := hbox ⟨hx'.1, h0W₀⟩
    have e' : ψ (x, y) = ψ (x', 0) := by rw [hψm _ hs1, hψm _ hs2, e]
    exact (Prod.mk.inj (ψ.injOn hs1 hs2 e')).1

end IsSplitLieSubgroup

omit [MBLieGroup E G] in
/-- **On a Banach–Lie group, `exp` is a local homeomorphism at `0`**: in the chart `φ` at `1`,
`φ ∘ exp` restricts to a homeomorphism between open sets, on a neighborhood of `0`. -/
theorem IsExp.exists_openPartialHomeomorph [CompleteSpace E] {exp : E → G} (hexp : IsExp E exp) :
    ∃ ψ : OpenPartialHomeomorph E E, (0 : E) ∈ ψ.source ∧
      ψ.source ⊆ exp ⁻¹' (chartAt E (1 : G)).source ∧
      ⇑ψ = fun y ↦ chartAt E (1 : G) (exp y) := by
  set e : E → E := fun y ↦ chartAt E (1 : G) (exp y)
  have hO : IsOpen (exp ⁻¹' (chartAt E (1 : G)).source) :=
    (chartAt E (1 : G)).open_source.preimage hexp.continuous
  have h0 : (0 : E) ∈ exp ⁻¹' (chartAt E (1 : G)).source := by
    change exp 0 ∈ (chartAt E (1 : G)).source
    rw [hexp.exp_zero]; exact mem_chart_source E (1 : G)
  have hF : ContDiffOn ℝ ∞ e (exp ⁻¹' (chartAt E (1 : G)).source) :=
    (smoothMBOn_iff_contDiffOn hO).1 fun k ↦ hexp.contDiffMBOn_chart k
  have hd : HasFDerivAt e (fderiv ℝ e 0) 0 :=
    ((hF.contDiffAt (hO.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hA : fderiv ℝ e 0 = ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [← dMB_eq_fderiv hO (hF.of_le (by simp)) h0]
    exact hexp.dMB_chart v
  rw [hA] at hd
  obtain ⟨ψ, h0ψ, hψU, hψf, -, -⟩ := exists_openPartialHomeomorph_of_contDiffOn hO hF h0 hd
  exact ⟨ψ, h0ψ, hψU, hψf⟩

omit [MBLieGroup E G] in
/-- **A criterion for split Lie subgroups** of a Banach–Lie group: `E = 𝔪 ⊕ 𝔨` topologically,
`exp(𝔨) ⊆ K`, and `exp v ∈ K` only if `v ∈ 𝔨`, for `v` in a neighborhood of `0`. That is,
`K ∩ exp(U) = exp(U ∩ 𝔨)` for a small neighborhood `U` of `0`. -/
theorem IsSplitLieSubgroup.of_log [CompleteSpace E] {exp : E → G} (hexp : IsExp E exp)
    {K : Subgroup G} {𝔨 𝔪 : Submodule ℝ E} (hc : Submodule.IsTopCompl 𝔪 𝔨)
    (hmem : ∀ y ∈ 𝔨, exp y ∈ K) {U : Set E} (hU : U ∈ 𝓝 (0 : E))
    (h : ∀ v ∈ U, exp v ∈ K → v ∈ 𝔨) : IsSplitLieSubgroup exp K 𝔨 𝔪 := by
  refine ⟨hc, hmem, fun W hW ↦ ?_⟩
  obtain ⟨ψ, h0ψ, hψU, hψf⟩ := hexp.exists_openPartialHomeomorph
  obtain ⟨W', hW', hWW'⟩ := (mem_nhds_subtype _ _ _).1 hW
  set S := interior (ψ.source ∩ U ∩ W')
  have hS : IsOpen S := isOpen_interior
  have h0S : (0 : E) ∈ S :=
    mem_interior_iff_mem_nhds.2
      (inter_mem (inter_mem (ψ.open_source.mem_nhds h0ψ) hU) hW')
  have hSsub : S ⊆ ψ.source := fun v hv ↦ (interior_subset hv).1.1
  set N := (chartAt E (1 : G)).source ∩ chartAt E (1 : G) ⁻¹' (ψ '' S)
  have hN : IsOpen N :=
    (chartAt E (1 : G)).continuousOn.isOpen_inter_preimage (chartAt E (1 : G)).open_source
      (ψ.isOpen_image_of_subset_source hS hSsub)
  have h1N : (1 : G) ∈ N := by
    refine ⟨mem_chart_source E (1 : G), 0, h0S, ?_⟩
    rw [hψf]
    change chartAt E (1 : G) (exp 0) = _
    rw [hexp.exp_zero]
  refine ⟨N, hN.mem_nhds h1N, fun k hk hkN ↦ ?_⟩
  obtain ⟨v, hvS, hv⟩ := hkN.2
  rw [hψf] at hv
  have hkv : exp v = k := (chartAt E (1 : G)).injOn (hψU (hSsub hvS)) hkN.1 hv
  have hv𝔨 : v ∈ 𝔨 := h v (interior_subset hvS).1.2 (by rw [hkv]; exact hk)
  exact ⟨⟨v, hv𝔨⟩, hWW' (interior_subset hvS).2, hkv⟩

namespace IsSplitLieSubgroup

variable [CompleteSpace E] {exp : E → G} {K : Subgroup G} {𝔨 𝔪 : Submodule ℝ E}

/-- **A split Lie subgroup of a Banach–Lie group has a slice**: `G / K` is a manifold modeled
on the complement `𝔪` of the Lie algebra of `K` ([Upm85, Theorem 8.19]). -/
theorem exists_isSlice (hexp : IsExp E exp) (hK : IsSplitLieSubgroup exp K 𝔨 𝔪) :
    ∃ (V : Set 𝔪) (τ : G → 𝔪),
      (0 : 𝔪) ∈ V ∧ IsSlice E 𝔪 K V (fun x : 𝔪 ↦ exp (x : E)) τ := by
  obtain ⟨V, Ω, τ₀, h0, hL⟩ := hK.exists_isLocalSlice hexp
  exact ⟨V, _, h0, hL.isSlice⟩

end IsSplitLieSubgroup

end LocallyConvex.LieGroups.MBLieGroup
