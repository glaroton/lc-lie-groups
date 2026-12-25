/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.HomogeneousSpace
public import LocallyConvexLieGroups.LieGroup.SymmetryConjugate
public import LocallyConvexLieGroups.Metric.PositiveCone

/-!
# Smooth maps on the quotient `G / K`

Let `K` be a subgroup of a Lie group `G` with a slice, so that `G / K` is a manifold and
`π : G → G / K` has smooth local sections (`MBLieGroup.IsSlice`). Then `G / K` has the
universal property of a quotient manifold: a map `f : G / K → N` is `C^k` if and only if
`f ∘ π` is `C^k`.

For a C⋆-algebra `A` this gives that the bijections

  `A^× / U(A) → A`, `g U(A) ↦ g g*`,   `U(A) / Z(s) → A`, `g Z(s) ↦ g s g*`

onto the positive invertible elements and onto the unitary orbit of a symmetry `s` are smooth
(they are homeomorphisms onto their images by `UnitGroup.isEmbedding_coneMap` and
`UnitaryGroup.isEmbedding_orbitMap`).

## Main results

* `MBLieGroup.IsSlice.contMDiffMB_iff_comp_proj`,
  `MBLieGroup.IsSlice.smoothMBM_iff_comp_proj`: the universal property.
* `smoothMBM_of_contDiff`: Fréchet smooth maps between Banach spaces are smooth maps of
  manifolds.
* `UnitGroup.smoothMBM_val`: the inclusion `A^× → A` is smooth.
* `UnitGroup.smoothMBM_coneMap`, `UnitaryGroup.smoothMBM_orbitMap`: the two maps above are
  smooth, for the manifold structure of the quotient given by any slice.
* `UnitGroup.coneMap_act`, `UnitaryGroup.orbitMap_act`: they are equivariant for the actions
  `g · p = g p g*` ([Lar19, (5.3)]).

## Subtleties

* The inverse of the cone map is locally the restriction of a smooth map of an open set of `A`
  (`UnitGroup.exists_smoothMBMOn_leftInverse_coneMap`, in `Metric/PositiveConeSmooth.lean`).
  The same holds for the orbit map (`UnitaryGroup.exists_smoothMBMOn_leftInverse_orbitMap`, in
  `Metric/UnitaryOrbitSmooth.lean`). The cone and the orbit are not given manifold structures
  of their own.
* The manifold structure of `G / K` is the one of a given slice; the statements hold for every
  slice.
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups

universe u

namespace MBLieGroup.IsSlice

variable {E F H : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
  [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [MBManifold H N]
  {K : Subgroup G} {V : Set F} {s : F → G} {τ : G → F} (hS : IsSlice E F K V s τ)

include hS

/-- **The universal property of `G / K`**: `f : G / K → N` is `C^k` if and only if `f ∘ π` is
`C^k`. -/
theorem contMDiffMB_iff_comp_proj {f : hS.Space → N} {k : ℕ} :
    ContMDiffMB F H k f ↔ ContMDiffMB E H k (f ∘ hS.proj) := by
  constructor
  · intro hf
    exact ContMDiffMBOn.comp isOpen_univ isOpen_univ hf (hS.smoothMBM_proj k) (mapsTo_univ _ _)
  · intro hf
    refine ContMDiffMBOn.of_local isOpen_univ fun q _ ↦ ?_
    obtain ⟨g, rfl⟩ := hS.proj_surjective q
    refine ⟨(hS.chart g).source, (hS.chart g).open_source, hS.mk_mem_quotChart_source g, ?_⟩
    have h1 := ContMDiffMBOn.comp (hS.chart g).open_source isOpen_univ hf
      (hS.smoothMBMOn_section g k) (mapsTo_univ _ _)
    refine contMDiffMBOn_congr (hS.chart g).open_source h1 fun y hy ↦ ?_
    change f y = f (hS.proj (g * s (hS.chart g y)))
    rw [hS.proj_section g hy]

/-- **The universal property of `G / K`**, for smooth maps. -/
theorem smoothMBM_iff_comp_proj {f : hS.Space → N} :
    SmoothMBM F H f ↔ SmoothMBM E H (f ∘ hS.proj) :=
  ⟨fun hf k ↦ hS.contMDiffMB_iff_comp_proj.1 (hf k),
    fun hf k ↦ hS.contMDiffMB_iff_comp_proj.2 (hf k)⟩

end MBLieGroup.IsSlice

/-- Fréchet smooth maps between Banach spaces are smooth maps of manifolds. -/
theorem smoothMBM_of_contDiff {A B : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A → B} (hf : ∀ k : ℕ, ContDiff ℝ k f) :
    SmoothMBM A B f := fun k ↦
  (contMDiffMBOn_iff_contDiffMBOn isOpen_univ).2
    (ContDiffOn.contDiffMBOn isOpen_univ (hf k).contDiffOn)

namespace UnitGroup

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **The inclusion `A^× → A` is smooth.** -/
theorem smoothMBM_val : SmoothMBM A A (val : UnitGroup A → A) := by
  intro k
  have h1 : ContMDiffMBOn (E := A) (F := A) k (chartAt A (1 : UnitGroup A))
      (chartAt A (1 : UnitGroup A)).source :=
    contMDiffMBOn_chart (chart_mem_atlas A (1 : UnitGroup A))
  have h2 := ContMDiffMBOn.comp (chartAt A (1 : UnitGroup A)).open_source isOpen_univ
    (smoothMBM_of_contDiff (f := fun a : A ↦ a + 1)
      (fun k ↦ contDiff_id.add contDiff_const) k) h1 (mapsTo_univ _ _)
  have hsrc : (chartAt A (1 : UnitGroup A)).source = univ :=
    (isOpenEmbedding_unitChart A).toOpenPartialHomeomorph_source _
  rw [hsrc] at h2
  refine contMDiffMBOn_congr isOpen_univ h2 fun u _ ↦ ?_
  change val u = unitChart A u + 1
  rw [unitChart, sub_add_cancel]

end UnitGroup

namespace UnitGroup

variable {A : Type u} [CStarAlgebra A] {F : Type u} [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
  [T2Space F]

/-- **The map `A^× / U(A) → A`, `g U(A) ↦ g g*`, is smooth**, for the manifold structure of the
quotient given by a slice. -/
theorem smoothMBM_coneMap {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ) :
    SmoothMBM F A fun q : hS.Space ↦ coneMap (A := A) q := by
  rw [hS.smoothMBM_iff_comp_proj]
  exact (smoothMBM_of_contDiff (f := fun a : A ↦ a * star a) fun k ↦
    contDiff_id.mul (starL' ℝ (A := A)).toContinuousLinearMap.contDiff).comp smoothMBM_val

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- **The map `g U(A) ↦ g g*` is equivariant** for the action `g · p = g p g*` of `A^×` on `A`
([Lar19, (5.3)]). -/
theorem coneMap_act {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    (g : UnitGroup A) (q : hS.Space) :
    coneMap (hS.act g q) = val g * coneMap (A := A) q * star (val g) := by
  obtain ⟨h, rfl⟩ := hS.proj_surjective q
  rw [← hS.proj_mul]
  change val (g * h) * star (val (g * h)) = val g * (val h * star (val h)) * star (val g)
  rw [val_mul, star_mul]
  simp only [mul_assoc]

end UnitGroup

namespace UnitaryGroup

variable {A : Type u} [CStarAlgebra A] {F : Type u} [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
  [T2Space F]

/-- **The orbit map `U(A) / Z(s) → A`, `g Z(s) ↦ g s g*`, is smooth**, for the manifold
structure of the quotient given by a slice. -/
theorem smoothMBM_orbitMap (s₀ : UnitaryGroup A) {V : Set F} {s : F → UnitaryGroup A}
    {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ) :
    SmoothMBM F A fun q : hS.Space ↦ orbitMap s₀ q := by
  rw [hS.smoothMBM_iff_comp_proj]
  exact (smoothMBM_of_contDiff (f := fun a : A ↦ a * val s₀ * star a) fun k ↦
    (contDiff_id.mul contDiff_const).mul
      (starL' ℝ (A := A)).toContinuousLinearMap.contDiff).comp smoothMBM_val

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- **The orbit map is equivariant** for the action `g · r = g r g*` of `U(A)` on `A`. -/
theorem orbitMap_act (s₀ : UnitaryGroup A) {V : Set F} {s : F → UnitaryGroup A}
    {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    (g : UnitaryGroup A) (q : hS.Space) :
    orbitMap s₀ (hS.act g q) = val g * orbitMap s₀ q * star (val g) := by
  obtain ⟨h, rfl⟩ := hS.proj_surjective q
  rw [← hS.proj_mul]
  change val (g * h * s₀ * (g * h)⁻¹) = val g * val (h * s₀ * h⁻¹) * star (val g)
  rw [← val_inv, ← val_mul, ← val_mul]
  congr 1
  group

end UnitaryGroup

end LocallyConvex.LieGroups
