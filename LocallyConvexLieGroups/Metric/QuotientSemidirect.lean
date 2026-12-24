/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientHom
public import LocallyConvexLieGroups.LieGroup.Semidirect
public import LocallyConvexLieGroups.LieGroup.Prod

/-!
# Quotient metrics on semidirect products and products ([Lar19, Section 3])

Examples of homogeneous spaces `G / K` with `K` not discrete, to which
`LocallyConvexLieGroups.Metric.QuotientHom` applies: the projection has a global smooth section.

* **Semidirect products.** For `π : N ⋊_α G → G`, the group `G` is the homogeneous space
  `(N ⋊_α G) / N`. For a seminorm `ν` on the model of `N ⋊_α G`, invariant under `Ad(N)`, the
  quotient metric is the left invariant metric of `G` of the seminorm `ν̃`, and
  `d_ν̃(π x, π y) = inf {d_ν(x, y k) : k ∈ ker π}`. This includes the tangent group
  `T(G) = L(G) ⋊_Ad G → G`.
* **Products.** The same for `G × H → G`, with `K = 1 × H`.

## Main results

* `SDProd.hasLocalSections_proj`, `SDProd.dist_proj`, `SDProd.dist_proj_eq_iInf`.
* `MBLieGroup.hasLocalSections_fst`, `MBLieGroup.dist_fst`, `MBLieGroup.dist_fst_eq_iInf`.

## Implementation notes

The Lie group structure of `N ⋊_α G` needs the smoothness of the action
(`SDProd.mbLieGroup`); here it is an instance argument, as it is for the tangent group.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups

open MBLieGroup

universe u

variable {E F : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

namespace SDProd

variable {N : Type*} [Group N] [TopologicalSpace N] [ChartedSpace F N] [MBLieGroup F N]
  (α : G →* MulAut N)

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [MBLieGroup E G]
  [MBLieGroup F N] in
/-- The projection `N ⋊_α G → G` has a global smooth section. -/
theorem hasLocalSections_proj : HasLocalSections (ModelProd F E) E (proj α) :=
  hasLocalSections_of_rightInverse (σ := sec α) (isHom_sec (E := E) (F := F) (α := α) 1)
    fun _ ↦ rfl

variable [MBLieGroup (ModelProd F E) (SDProd α)] {ν : FinslerSeminorm (ModelProd F E)}

omit [MBLieGroup F N] in
/-- **[Lar19, Theorem 3.26(1)] for a semidirect product**: the distance in `G` of the quotient
metric of `N ⋊_α G → G` is the distance `d_M` of `(N ⋊_α G) / N`. -/
theorem dist_proj (hν : IsAdInvariantOn (proj α).ker ν) (x y : SDProd α) :
    (leftFinsler (G := G) ((isHom_proj (E := E) (F := F) (α := α)).quotSeminormHom
        (hasLocalSections_proj α) hν)).dist (proj α x) (proj α y) =
      pathDist ν (isHom_proj (E := E) (F := F) (α := α)).lieKer (proj α).ker
        (x : SDProd α ⧸ (proj α).ker) (y : SDProd α ⧸ (proj α).ker) :=
  (isHom_proj (E := E) (F := F) (α := α)).dist_eq_pathDist (hasLocalSections_proj α) hν x y

omit [MBLieGroup F N] in
/-- **[Lar19, Theorem 3.26(2)] for a semidirect product**:
`d_ν̃(π x, π y) = inf {d_ν(x, y k) : k ∈ ker π}`. -/
theorem dist_proj_eq_iInf {exp : ModelProd F E → SDProd α} (hexp : IsExp (ModelProd F E) exp)
    (hν : IsAdInvariantOn (proj α).ker ν) (x y : SDProd α) :
    (leftFinsler (G := G) ((isHom_proj (E := E) (F := F) (α := α)).quotSeminormHom
        (hasLocalSections_proj α) hν)).dist (proj α x) (proj α y) =
      ⨅ k : (proj α).ker, (leftFinsler ν).dist x (y * k) :=
  (isHom_proj (E := E) (F := F) (α := α)).dist_eq_iInf_dist hexp (hasLocalSections_proj α) hν x y

end SDProd

namespace MBLieGroup

section Prod

variable {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H] [MBLieGroup F H]

omit [MBLieGroup E G] [MBLieGroup F H] in
variable (E F G H) in
/-- The first projection `G × H → G` is a morphism of Lie groups. -/
theorem isHom_fst : IsHom (ModelProd E F) E (MonoidHom.fst G H) :=
  smoothMBM_fst (M := G) (N := H)

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [MBLieGroup E G]
  [MBLieGroup F H] in
variable (E F G H) in
/-- The projection `G × H → G` has a global smooth section. -/
theorem hasLocalSections_fst : HasLocalSections (ModelProd E F) E (MonoidHom.fst G H) :=
  hasLocalSections_of_rightInverse (σ := fun g : G ↦ (g, (1 : H)))
    (ContMDiffMBOn.prodMk (f := fun g : G ↦ g) (g := fun _ : G ↦ (1 : H)) isOpen_univ
      (smoothMBMOn_id isOpen_univ 1) (smoothMBMOn_const univ (1 : H) 1)) fun _ ↦ rfl

variable {ν : FinslerSeminorm (ModelProd E F)}

/-- **[Lar19, Theorem 3.26(1)] for a product**: the distance in `G` of the quotient metric of
`G × H → G` is the distance `d_M` of `(G × H) / (1 × H)`. -/
theorem dist_fst (hν : IsAdInvariantOn (MonoidHom.fst G H).ker ν) (x y : G × H) :
    (leftFinsler (G := G) ((isHom_fst E F G H).quotSeminormHom
        (hasLocalSections_fst E F G H) hν)).dist x.1 y.1 =
      pathDist ν (isHom_fst E F G H).lieKer (MonoidHom.fst G H).ker
        (x : (G × H) ⧸ (MonoidHom.fst G H).ker) (y : (G × H) ⧸ (MonoidHom.fst G H).ker) :=
  (isHom_fst E F G H).dist_eq_pathDist (hasLocalSections_fst E F G H) hν x y

/-- **[Lar19, Theorem 3.26(2)] for a product**:
`d_ν̃(g, g') = inf {d_ν((g, h), (g', h') k) : k ∈ 1 × H}`. -/
theorem dist_fst_eq_iInf {exp : ModelProd E F → G × H} (hexp : IsExp (ModelProd E F) exp)
    (hν : IsAdInvariantOn (MonoidHom.fst G H).ker ν) (x y : G × H) :
    (leftFinsler (G := G) ((isHom_fst E F G H).quotSeminormHom
        (hasLocalSections_fst E F G H) hν)).dist x.1 y.1 =
      ⨅ k : (MonoidHom.fst G H).ker, (leftFinsler ν).dist x (y * k) :=
  (isHom_fst E F G H).dist_eq_iInf_dist hexp (hasLocalSections_fst E F G H) hν x y

end Prod

/-- **The tangent group** `T(G) = L(G) ⋊_Ad G → G`: the distance in `G` of the quotient metric
is the distance `d_M` of `T(G) / L(G)` ([Lar19, Theorem 3.26(1)]). -/
theorem dist_tangentGroup_proj {ν : FinslerSeminorm (ModelProd E E)}
    (hν : IsAdInvariantOn (SDProd.proj (AdMulAut E G)).ker ν) (x y : TangentGroup E G) :
    (leftFinsler (G := G) ((SDProd.isHom_proj (E := E) (F := E)
        (α := AdMulAut E G)).quotSeminormHom
          (SDProd.hasLocalSections_proj (AdMulAut E G)) hν)).dist
        (SDProd.proj (AdMulAut E G) x) (SDProd.proj (AdMulAut E G) y) =
      pathDist ν (SDProd.isHom_proj (E := E) (F := E) (α := AdMulAut E G)).lieKer
        (SDProd.proj (AdMulAut E G)).ker
        (x : TangentGroup E G ⧸ (SDProd.proj (AdMulAut E G)).ker)
        (y : TangentGroup E G ⧸ (SDProd.proj (AdMulAut E G)).ker) :=
  SDProd.dist_proj (AdMulAut E G) hν x y

end MBLieGroup

end LocallyConvex.LieGroups
