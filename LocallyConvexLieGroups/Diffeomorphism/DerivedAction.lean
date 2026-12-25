/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Diffeomorphism.VectorFields
public import LocallyConvexLieGroups.LieAlgebra.DerivedAction

/-!
# The derived action of `Diff(K)` on `K`

The Lie group `Diff(K)` of a compact manifold `K` acts on `K` by evaluation, `g • p = g(p)`, and
the orbit maps are smooth. For a normalized local addition, the tangent map of the orbit map at
the identity is the evaluation, `T_1(g ↦ g(p)) x = X(p)`, where `X` is the vector field with
fiber coordinates `x ∈ L(Diff(K)) = Γ_id`. Hence the derived action
([GN26, Proposition 5.2.1(ii)]) is `σ̇(x) = -X`: it is the isomorphism of Lie algebras
`Diffeo.lieEquiv`, which is the statement `σ̇ = -id` of [GN26, Example 5.4.3].

## Main results

* `Diffeo.smoothMBM_smul_const`: the orbit maps `g ↦ g(p)` are smooth.
* `Diffeo.tangentMap_smul_one`: `T_1(g ↦ g(p)) x = X(p)`.
* `Diffeo.derivedField_eq_lieEquiv`: the derived action of `Diff(K)` on `K` is `x ↦ -X`.
* `Diffeo.lieBracket_derivedField`: `[σ̇(x), σ̇(y)] = σ̇([x, y])`, from the general statement on
  derived actions.

## References

* [H. Glöckner, K.-H. Neeb, *Infinite-Dimensional Lie Groups*][GN26]
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

universe u

variable {H : Type u} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  {K : Type u} [TopologicalSpace K] [ChartedSpace H K] [MBManifold H K]

namespace LocallyConvex.LieGroups

variable [CompactSpace K] [T2Space K] (A : LocalAddition H K)

namespace Diffeo

/-- **The action of `Diff(K)` on `K`** by evaluation: `g • p = g(p)`. -/
instance : MulAction (Diffeo A) K where
  smul g p := (g : diffeos H K).1 p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

omit [CompactSpace K] [T2Space K] in
theorem smul_def (g : Diffeo A) (p : K) : g • p = (g : diffeos H K).1 p :=
  rfl

/-- **The orbit maps of `Diff(K)` on `K` are smooth** ([GN26, Theorem 4.2.2(c)]). -/
theorem smoothMBM_smul_const (p : K) :
    SmoothMBM (DiffeoModel A) H (fun g : Diffeo A ↦ g • p) := by
  have hev := A.smooth_evalSm (H := H) (M := K) p
  have hval := VaryingAtlas.smooth_val (A.mappingAtlasSm (H := H) (M := K))
    SmoothMap.isOpen_setOf_isDiffeo
  have h := (hev.comp hval).comp (isVaryingLieGroup_diffeos A).smooth_ofChartedSpace_id
  exact fun k ↦ (VaryingAtlas.contMDiffOn_ofChartedSpace_iff isOpen_univ).1 (h k)

/-- The orbit maps `g ↦ g⁻¹(p)` are smooth. -/
theorem smoothMBM_inv_smul_const (p : K) :
    SmoothMBM (DiffeoModel A) H (fun g : Diffeo A ↦ g⁻¹ • p) :=
  (smoothMBM_smul_const A p).comp (MBLieGroup.smoothMBM_inv (E := DiffeoModel A) (G := Diffeo A))

/-- **The inverse of the chart of `Diff(K)` at the identity** is `c ↦ (q ↦ Σ(q, c(q)))`. -/
theorem chartAt_one_symm_smul {c : DiffeoModel A}
    (hc : c ∈ (chartAt (DiffeoModel A) (1 : Diffeo A)).target) (q : K) :
    (chartAt (DiffeoModel A) (1 : Diffeo A)).symm c • q = A.toFun ⟨q, evalAt A q c⟩ := by
  have hV := isVaryingLieGroup_diffeos A
  have hc1 : c ∈ (chartOne A).target := hV.transChart_target_subset 1 hc
  have hc2 : c ∈ A.chartTargetSm (1 : diffeos H K).1 :=
    VaryingAtlas.restrict_chart_target_subset _ _ _ hc1
  have hsym : (chartAt (DiffeoModel A) (1 : Diffeo A)).symm c = (chartOne A).symm c :=
    (hV.transChart_symm_apply 1 c).trans (one_mul _)
  change ((chartAt (DiffeoModel A) (1 : Diffeo A)).symm c : diffeos H K).1 q = _
  rw [hsym, show (((chartOne A).symm c : diffeos H K) : SmoothMap H H K K) =
    A.chartInvFunSm _ c from VaryingAtlas.restrict_chart_symm_apply _ _ _ hc1]
  exact LocalAdditionAux.chartInvFunSm_apply A _ hc2 q

/-- **The tangent map of the orbit map at the identity is the evaluation**: for a normalized
local addition, `T_1(g ↦ g(p)) x = X(p)`, where `X` is the vector field with fiber coordinates
`x`. -/
theorem tangentMap_smul_one (hA : A.IsNormalized)
    (x : MBLieGroup.LieAlg (DiffeoModel A) (Diffeo A)) (p : K) :
    tangentMap (DiffeoModel A) H (fun g : Diffeo A ↦ g • p) ⟨1, (x : DiffeoModel A)⟩ =
      toField A x p := by
  set φ := chartAt (DiffeoModel A) (1 : Diffeo A)
  have h0 : φ 1 = 0 := law_one A
  have hmem : (0 : DiffeoModel A) ∈ φ.target := h0 ▸ φ.map_source (mem_chart_source _ _)
  have hev : (chartAt H p ∘ (fun g : Diffeo A ↦ g • p) ∘ φ.symm) =ᶠ[𝓝 (0 : DiffeoModel A)]
      fun c ↦ A.fibreMap p (evalAt A p c) :=
    eventuallyEq_of_mem (φ.open_target.mem_nhds hmem) fun c hc ↦ by
      change chartAt H p (φ.symm c • p) = _
      rw [chartAt_one_symm_smul A hc p]
      rfl
  have hcomp : dMB (fun c : DiffeoModel A ↦ A.fibreMap p (evalAt A p c))
      (0, (x : DiffeoModel A)) = dMB (A.fibreMap p) (0, evalAt A p x) := by
    have hs : ∀ t : ℝ, evalAt A p (t • (x : DiffeoModel A)) =
        t • evalAt A p (x : DiffeoModel A) := fun t ↦ (evalAt A p).map_smul t _
    have hz : evalAt A p 0 = 0 := (evalAt A p).map_zero
    simp only [dMB, zero_add]
    refine congrArg _ (funext fun t ↦ ?_)
    rw [hz]
    exact congrArg (fun v ↦ t⁻¹ • (A.fibreMap p v - A.fibreMap p 0)) (hs t)
  have key : dMB (chartAt H p ∘ (fun g : Diffeo A ↦ g • p) ∘ φ.symm)
      (φ 1, (x : DiffeoModel A)) = evalAt A p x := by
    rw [h0]
    exact (dMB_congr_of_eventuallyEq hev _).trans
      (hcomp.trans (LocalAdditionAux.dMB_fibreMap_zero A hA p _))
  change (⟨p, (dMB (chartAt H p ∘ (fun g : Diffeo A ↦ g • p) ∘ φ.symm)
    (φ 1, (x : DiffeoModel A)) : H)⟩ : TangentBundle H K) = ⟨p, evalAt A p x⟩
  exact congrArg (Bundle.TotalSpace.mk (F := H) p) key

/-- **The derived action of `Diff(K)` on `K` is `x ↦ -X`** ([GN26, Example 5.4.3]): the
isomorphism of Lie algebras `Diffeo.lieEquiv` of `L(Diff(K))` onto `V(K)`. -/
theorem derivedField_eq_lieEquiv (hA : A.IsNormalized)
    (x : MBLieGroup.LieAlg (DiffeoModel A) (Diffeo A)) :
    (MBLieGroup.derivedField (DiffeoModel A) H x : K → TangentBundle H K) =
      ⇑(lieEquiv A hA x) :=
  funext fun p ↦ by
    rw [MBLieGroup.derivedField_eq x (smoothMBM_smul_const A p 1), lieEquiv_apply, ← map_neg,
      coe_fieldEquiv]
    exact tangentMap_smul_one A hA (-x) p

/-- **The derived action of `Diff(K)` on `K` is a homomorphism of Lie algebras**
([GN26, Proposition 5.2.1(ii)]). -/
theorem lieBracket_derivedField (hA : A.IsNormalized)
    (x y : MBLieGroup.LieAlg (DiffeoModel A) (Diffeo A)) (p : K) :
    lieBracket (MBLieGroup.derivedField (DiffeoModel A) H x)
      (MBLieGroup.derivedField (DiffeoModel A) H y) p =
      MBLieGroup.derivedField (DiffeoModel A) H ⁅x, y⁆ p :=
  MBLieGroup.lieBracket_derivedField x y (fun q ↦ smoothMBM_inv_smul_const A q 2)
    (by rw [derivedField_eq_lieEquiv A hA]; exact (lieEquiv A hA x).smooth 1)
    (by rw [derivedField_eq_lieEquiv A hA]; exact (lieEquiv A hA y).smooth 1) p

end Diffeo

end LocallyConvex.LieGroups
