/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieAlgebra.LeftInvariant
public import LocallyConvexLieGroups.LieAlgebra.Taylor

/-!
# The derived action of a Lie group action

Let the Lie group `G` act on the manifold `M` on the left. The derived action
([GN26, Proposition 5.2.1(ii)]) sends `x ∈ L(G)` to the vector field
`σ̇(x)(p) = T_1(g ↦ g⁻¹ • p) x = -T_1(g ↦ g • p) x` on `M`, and
`[σ̇(x), σ̇(y)] = σ̇([x, y])`.

## Main definitions

* `MBLieGroup.derivedField E F x`: the vector field `σ̇(x)` on `M`.

## Main results

* `MBLieGroup.contMDiffMB_leftField`: the left invariant vector fields are smooth.
* `MBLieGroup.tangentMap_inv_one`: `T_1(g ↦ g⁻¹) x = -x`.
* `MBLieGroup.derivedField_eq`: `σ̇(x)(p) = T_1(g ↦ g • p)(-x)`.
* `MBLieGroup.isRelated_leftField_derivedField`: `x_l` and `σ̇(x)` are related by the orbit map
  `g ↦ g⁻¹ • p`.
* `MBLieGroup.lieBracket_derivedField`: `[σ̇(x), σ̇(y)] = σ̇([x, y])`.

## Implementation notes

The action is a `MulAction G M`, and the hypotheses are those used in the proof: the orbit maps
`g ↦ g⁻¹ • p` are `C^2` and the fields `σ̇(x)`, `σ̇(y)` are `C^1`. Both hold for a smooth action
`G × M → M`; no class of smooth actions is introduced here. The right action of
[GN26, Proposition 5.2.1(i)] is `(p, g) ↦ g⁻¹ • p`.

## References

* [H. Glöckner, K.-H. Neeb, *Infinite-Dimensional Lie Groups*][GN26]
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u

namespace MBLieGroup

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-- **The left invariant vector fields are smooth**: in the chart `ψ` at `g`, `x_l` is
`w ↦ d(b ↦ ψ(ψ⁻¹(w) φ⁻¹(b)))(φ 1) x` (`localRep_leftField`). -/
theorem contMDiffMB_leftField (x : LieAlg E G) (k : ℕ) :
    ContMDiffMB E (E × E) k (leftField E x) :=
  contMDiffMB_of_localRep (isVectorField_leftField x) fun g ↦ by
    have hd : ContDiffMBOn k (dMB (mixedMul E g)) (mixedDom E g ×ˢ univ) :=
      (smoothMBOn_mixedMul E g (k + 1)).2.2
    have ht := (chartAt E g).open_target
    have haff : ContDiffMBOn k
        (fun w : E ↦ ((w, chartAt E (1 : G) 1), ((0 : E), (x : E)))) (chartAt E g).target :=
      ContDiffMBOn.prodMk ht
        (ContDiffMBOn.prodMk ht ((ContinuousLinearMap.id ℝ E).contDiffMBOn k _)
          (contDiffMBOn_const k _ _))
        (contDiffMBOn_const k _ _)
    have hmaps : MapsTo (fun w : E ↦ ((w, chartAt E (1 : G) 1), ((0 : E), (x : E))))
        (chartAt E g).target (mixedDom E g ×ˢ univ) := fun w hw ↦ by
      refine ⟨⟨⟨hw, (chartAt E (1 : G)).map_source (mem_chart_source E (1 : G))⟩, ?_⟩,
        mem_univ _⟩
      change (chartAt E g).symm w * (chartAt E (1 : G)).symm (chartAt E (1 : G) 1) ∈
        (chartAt E g).source
      rw [(chartAt E (1 : G)).left_inv (mem_chart_source E (1 : G)), _root_.mul_one]
      exact (chartAt E g).map_target hw
    exact ContDiffMBOn.congr_of_isOpen ht (fun w hw ↦ (localRep_leftField x g hw).symm)
      (ContDiffMBOn.comp (g := dMB (mixedMul E g))
        (f := fun w : E ↦ ((w, chartAt E (1 : G) 1), ((0 : E), (x : E)))) ht
        ((isOpen_mixedDom E g).prod isOpen_univ) hd haff hmaps)

/-- **The tangent map of the inversion at the identity** ([GN26, (5.6)]): `T_1(η_G) x = -x`. -/
theorem tangentMap_inv_one (x : LieAlg E G) :
    tangentMap E E (fun g : G ↦ g⁻¹) ⟨1, (x : E)⟩ = ⟨1, -(x : E)⟩ := by
  have key : ∀ a : G, (1 : G)⁻¹ = a → tangentMap E E (fun g : G ↦ g⁻¹) ⟨1, (x : E)⟩ =
      (⟨a, (dMB (chartAt E a ∘ (fun g : G ↦ g⁻¹) ∘ (chartAt E (1 : G)).symm)
        (chartAt E (1 : G) 1, (x : E)) : E)⟩ : TangentBundle E G) := by
    rintro a rfl
    rfl
  rw [key 1 inv_one]
  exact congrArg (Bundle.TotalSpace.mk (F := E) (1 : G)) ((localInverse E G).dMB_inv_one (x : E))

/-! ### The derived action -/

variable {F : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [MBManifold F M] [MulAction G M]

variable (E F) in
/-- **The derived action** of a left action of `G` on `M` ([GN26, Proposition 5.2.1(ii)]): the
vector field `σ̇(x)(p) = T_1(g ↦ g⁻¹ • p) x` on `M`, for `x ∈ L(G)`. -/
def derivedField (x : LieAlg E G) (p : M) : TangentBundle F M :=
  tangentMap E F (fun g : G ↦ g⁻¹ • p) ⟨1, (x : E)⟩

theorem isVectorField_derivedField (x : LieAlg E G) :
    IsVectorField (derivedField E F x : M → TangentBundle F M) := fun p ↦ by
  change (1 : G)⁻¹ • p = p
  rw [inv_one, one_smul]

/-- **The sign of the derived action** ([GN26, Proposition 5.2.1(ii)]):
`σ̇(x)(p) = T_1(g ↦ g • p)(-x)`. -/
theorem derivedField_eq (x : LieAlg E G) {p : M} (hp : ContMDiffMB E F 1 (fun g : G ↦ g • p)) :
    derivedField E F x p = tangentMap E F (fun g : G ↦ g • p) ⟨1, -(x : E)⟩ := by
  rw [← tangentMap_inv_one x, tangentMap_comp hp (smoothMBM_inv (E := E) (G := G) 1)]
  rfl

/-- The left invariant vector field `x_l` and `σ̇(x)` are related by the orbit map
`g ↦ g⁻¹ • p`. -/
theorem isRelated_leftField_derivedField (x : LieAlg E G) {p : M}
    (hσ : ∀ q : M, ContMDiffMB E F 1 (fun g : G ↦ g⁻¹ • q)) :
    IsRelated (fun g : G ↦ g⁻¹ • p) (leftField E x) (derivedField E F x) := fun g ↦ by
  rw [leftField_eq_tangentMap, tangentMap_comp (hσ p) (smoothMBM_mul_left g 1)]
  change _ = tangentMap E F (fun h : G ↦ h⁻¹ • g⁻¹ • p) ⟨1, (x : E)⟩
  congr 1
  funext h
  simp [mul_smul]

/-- **The derived action is a homomorphism of Lie algebras**
([GN26, Proposition 5.2.1(ii)]): `[σ̇(x), σ̇(y)] = σ̇([x, y])`, if the orbit maps
`g ↦ g⁻¹ • p` are `C^2` and the vector fields `σ̇(x)`, `σ̇(y)` are `C^1`. -/
theorem lieBracket_derivedField (x y : LieAlg E G)
    (hσ : ∀ q : M, ContMDiffMB E F 2 (fun g : G ↦ g⁻¹ • q))
    (hx : ContMDiffMB F (F × F) 1 (derivedField E F x : M → TangentBundle F M))
    (hy : ContMDiffMB F (F × F) 1 (derivedField E F y : M → TangentBundle F M)) (p : M) :
    lieBracket (derivedField E F x) (derivedField E F y) p = derivedField E F ⁅x, y⁆ p := by
  have hσ1 : ∀ q : M, ContMDiffMB E F 1 (fun g : G ↦ g⁻¹ • q) := fun q ↦
    (hσ q).of_le' (by norm_num)
  have h := lieBracket_related (hσ p) (isVectorField_leftField x) (isVectorField_leftField y)
    (isVectorField_derivedField x) (isVectorField_derivedField y) (contMDiffMB_leftField x 1)
    (contMDiffMB_leftField y 1) hx hy (isRelated_leftField_derivedField x hσ1)
    (isRelated_leftField_derivedField y hσ1) 1
  rw [lieBracket_leftField, leftField_one] at h
  simp only [inv_one, one_smul] at h
  exact h.symm

end MBLieGroup

end LocallyConvex.LieGroups
