/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitaryOrbitSmooth

/-!
# The cone map and the orbit map are smooth embeddings

Let `ι : M → B` be a smooth map from a manifold into a Banach space with smooth local left
inverses: each point `ι q₀` has an open neighborhood `U` in `B` and a smooth `σ : U → M` with
`σ (ι q) = q` whenever `ι q ∈ U`. Then `M` has the differentiable structure induced by `ι`:

* a map `f : N → M` is `C^k` if and only if `ι ∘ f` is `C^k`;
* a curve `q : ℝ → M` is `C^k` if and only if `ι ∘ q` is `C^k`.

This applies to the cone map `g U(A) ↦ g g*` of `A^× / U(A)` and to the orbit map
`g Z(s) ↦ g s g*` of `U(A) / Z(s)` for a symmetry `s` of a unital C⋆-algebra `A`: with the
topological statements (`UnitGroup.isEmbedding_coneMap`,
`UnitaryGroup.isClosedEmbedding_orbitMap`), these maps are smooth embeddings, and the quotients
are diffeomorphic to the cone of positive invertible elements and to the unitary orbit of `s`
([Lar19, §5.5]; [PR87]).

## Main results

* `contMDiffMB_iff_comp_of_leftInverse`, `isCkCurve_iff_comp_of_leftInverse`: the general
  statements.
* `UnitGroup.contMDiffMB_iff_coneMap_comp`, `UnitGroup.isCkCurve_iff_coneMap_comp`.
* `UnitaryGroup.contMDiffMB_iff_orbitMap_comp`, `UnitaryGroup.isCkCurve_iff_orbitMap_comp`.

## Subtleties

* No manifold structure is put on the images: the statements say that the manifold structure
  of the quotient is the one induced from `A` by the embedding.
* No splitting of the tangent spaces of the images in `A` is claimed (for the cone, the
  self-adjoint elements are complemented by the skew-adjoint ones, but this is not used).

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [H. Porta, L. Recht, *Minimality of geodesics in Grassmann manifolds*][PR87]
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups

universe u

section General

variable {F H : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
  [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [MBManifold F M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [MBManifold H N]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] {ι : M → B}

/-- **Maps into `M` are `C^k` if and only if they are `C^k` into `B`**, for a smooth map
`ι : M → B` with smooth local left inverses. -/
theorem contMDiffMB_iff_comp_of_leftInverse (hι : SmoothMBM F B ι)
    (hloc : ∀ q₀ : M, ∃ (U : Set B) (σ : B → M), IsOpen U ∧ ι q₀ ∈ U ∧
      SmoothMBMOn B F σ U ∧ ∀ q : M, ι q ∈ U → σ (ι q) = q) {f : N → M} {k : ℕ} :
    ContMDiffMB H F k f ↔ ContMDiffMB H B k (ι ∘ f) := by
  constructor
  · intro hf
    exact ContMDiffMBOn.comp isOpen_univ isOpen_univ (hι k) hf (mapsTo_univ _ _)
  · intro hf
    refine ContMDiffMBOn.of_local isOpen_univ fun x _ ↦ ?_
    obtain ⟨U, σ, hU, hxU, hσ, hleft⟩ := hloc (f x)
    have hW : IsOpen ((ι ∘ f) ⁻¹' U) := hU.preimage (continuousOn_univ.mp hf.1)
    refine ⟨(ι ∘ f) ⁻¹' U, hW, hxU, ?_⟩
    have h1 : ContMDiffMBOn (E := H) (F := B) k (ι ∘ f) ((ι ∘ f) ⁻¹' U) :=
      contMDiffMBOn_mono hf (subset_univ _)
    have h2 := ContMDiffMBOn.comp hW hU (hσ k) h1 fun y hy ↦ hy
    exact contMDiffMBOn_congr hW h2 fun y hy ↦ (hleft (f y) hy).symm

/-- **Curves in `M` are `C^k` if and only if they are `C^k` in `B`**, for a smooth map
`ι : M → B` with smooth local left inverses. -/
theorem isCkCurve_iff_comp_of_leftInverse (hι : SmoothMBM F B ι)
    (hloc : ∀ q₀ : M, ∃ (U : Set B) (σ : B → M), IsOpen U ∧ ι q₀ ∈ U ∧
      SmoothMBMOn B F σ U ∧ ∀ q : M, ι q ∈ U → σ (ι q) = q) {q : ℝ → M} {k : ℕ} :
    IsCkCurve F k q ↔ IsCkCurve B k (ι ∘ q) := by
  constructor
  · intro hq
    exact hq.comp (hι k)
  · intro hq
    have hιq : ContDiffMBOn k (ι ∘ q) univ := by
      have h := hq.2 ⟨chartAt B (0 : B), chart_mem_atlas B (0 : B)⟩
      simpa using h
    have hqc : Continuous q := by
      rw [continuous_iff_continuousAt]
      intro t
      obtain ⟨U, σ, hU, htU, hσ, hleft⟩ := hloc (q t)
      have hev : ∀ᶠ r in 𝓝 t, q r = σ ((ι ∘ q) r) := by
        filter_upwards [hq.1.continuousAt.eventually (hU.mem_nhds htU)] with r hr
        exact (hleft (q r) hr).symm
      have hc : ContinuousAt (fun r ↦ σ ((ι ∘ q) r)) t :=
        ContinuousAt.comp (g := σ) ((hσ 0).1.continuousAt (hU.mem_nhds htU)) hq.1.continuousAt
      exact hc.congr (hev.mono fun r hr ↦ hr.symm)
    refine ⟨hqc, fun i ↦ ?_⟩
    have hO : IsOpen (q ⁻¹' i.1.source) := i.1.open_source.preimage hqc
    refine ContDiffMBOn.of_local hO fun t ht ↦ ?_
    obtain ⟨U, σ, hU, htU, hσ, hleft⟩ := hloc (q t)
    have hW : IsOpen ((ι ∘ q) ⁻¹' U) := hU.preimage hq.1
    refine ⟨(ι ∘ q) ⁻¹' U, hW, htU, ?_⟩
    have hrep := (hσ k).contDiffMBOn_chart_of_mem_maximalAtlas hU
      ((mbGroupoid B).chart_mem_maximalAtlas (0 : B))
      ((mbGroupoid F).subset_maximalAtlas i.2)
    have hD : IsOpen (chartDomain σ U (chartAt B (0 : B)) i.1) :=
      isOpen_chartDomain hU (hσ k).1 _ _
    have hcomp := ContDiffMBOn.comp (hO.inter hW) hD hrep
      (hιq.mono (subset_univ _)) fun r hr ↦ by
        refine ⟨mem_univ _, hr.2, ?_⟩
        change σ (ι (q r)) ∈ i.1.source
        rw [hleft (q r) hr.2]
        exact hr.1
    refine ContDiffMBOn.congr_of_isOpen (hO.inter hW) (fun r hr ↦ ?_) hcomp
    change i.1 (σ (ι (q r))) = i.1 (q r)
    rw [hleft (q r) hr.2]

end General

namespace UnitGroup

variable {A : Type u} [CStarAlgebra A] {F H : Type u} [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
  [T2Space F] [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
  [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [MBManifold H N]

/-- **The cone map is a smooth embedding**: a map `f` into `A^× / U(A)` is `C^k` if and only if
`x ↦ coneMap (f x)` is `C^k` as a map into `A`. -/
theorem contMDiffMB_iff_coneMap_comp {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    {f : N → hS.Space} {k : ℕ} :
    ContMDiffMB H F k f ↔ ContMDiffMB H A k fun x ↦ coneMap (A := A) (f x) :=
  contMDiffMB_iff_comp_of_leftInverse (ι := fun q : hS.Space ↦ coneMap (A := A) q)
    (smoothMBM_coneMap hS) (exists_smoothMBMOn_leftInverse_coneMap hS)

/-- **Curves in `A^× / U(A)` are `C^k` if and only if the corresponding curves of positive
invertible elements are `C^k` in `A`.** -/
theorem isCkCurve_iff_coneMap_comp {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    {q : ℝ → hS.Space} {k : ℕ} :
    IsCkCurve F k q ↔ IsCkCurve A k fun t ↦ coneMap (A := A) (q t) :=
  isCkCurve_iff_comp_of_leftInverse (ι := fun q : hS.Space ↦ coneMap (A := A) q)
    (smoothMBM_coneMap hS) (exists_smoothMBMOn_leftInverse_coneMap hS)

end UnitGroup

namespace UnitaryGroup

variable {A : Type u} [CStarAlgebra A] {F H : Type u} [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
  [T2Space F] [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
  [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [MBManifold H N]

/-- **The orbit map of a symmetry is a smooth embedding**: a map `f` into `U(A) / Z(s)` is `C^k`
if and only if `x ↦ orbitMap s (f x)` is `C^k` as a map into `A`. -/
theorem contMDiffMB_iff_orbitMap_comp {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1) {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    {f : N → hS.Space} {k : ℕ} :
    ContMDiffMB H F k f ↔ ContMDiffMB H A k fun x ↦ orbitMap s₀ (f x) :=
  contMDiffMB_iff_comp_of_leftInverse (ι := fun q : hS.Space ↦ orbitMap s₀ q)
    (smoothMBM_orbitMap s₀ hS) (exists_smoothMBMOn_leftInverse_orbitMap hs hS)

/-- **Curves in `U(A) / Z(s)` are `C^k` if and only if the corresponding curves of symmetries
are `C^k` in `A`.** -/
theorem isCkCurve_iff_orbitMap_comp {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1) {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    {q : ℝ → hS.Space} {k : ℕ} :
    IsCkCurve F k q ↔ IsCkCurve A k fun t ↦ orbitMap s₀ (q t) :=
  isCkCurve_iff_comp_of_leftInverse (ι := fun q : hS.Space ↦ orbitMap s₀ q)
    (smoothMBM_orbitMap s₀ hS) (exists_smoothMBMOn_leftInverse_orbitMap hs hS)

end UnitaryGroup

end LocallyConvex.LieGroups
