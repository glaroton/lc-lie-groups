/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Diffeomorphism.VectorFields
public import LocallyConvexLieGroups.LieAlgebra.SmoothAction
public import LocallyConvexManifolds.Manifold.CklProd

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
* `Diffeo.contMDiffMB₂_smul` and the instance `SmoothMulAction (DiffeoModel A) H (Diffeo A) K`:
  the action `Diff(K) × K → K` is smooth ([GN26, Theorem 4.2.2(c)]).
* `Diffeo.derivedLieHom_eq_lieEquiv`: the derived action `L(Diff(K)) → V(K)` of this smooth
  action is the isomorphism `Diffeo.lieEquiv`.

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

/-! ### The action is smooth -/

/-- **The action `Diff(K) × K → K` is `C^{k,ℓ}`** for all `k`, `ℓ`
([GN26, Theorem 4.2.2(c)]), for the charts of the Lie group `Diff(K)`: in the translated chart
at `x`, the action is the local representative of `(h, p) ↦ x(h(p))` in the chart at the
identity. -/
theorem contMDiffMB₂_smul (k ℓ : ℕ) :
    ContMDiffMB₂ H H (VaryingAtlas.ofChartedSpace (DiffeoModel A) (Diffeo A)) k ℓ
      (fun q : Diffeo A × K ↦ q.1 • q.2) := by
  intro x y
  have : Nonempty K := ⟨y⟩
  have := locallyCompactSpace_of_compactSpace (H := H) K
  have hV := isVaryingLieGroup_diffeos A
  have hev : ContMDiffMB₂ H H (diffeoAtlas A) k ℓ (fun q : diffeos H K × K ↦ q.1.1 q.2) :=
    (A.contMDiffMB₂_evalSm (H := H) (M := K) k ℓ).restrict SmoothMap.isOpen_setOf_isDiffeo
  set g : diffeos H K × K → K := (x : diffeos H K).1 ∘ fun q : diffeos H K × K ↦ q.1.1 q.2
    with hgdef
  have hg : ContMDiffMB₂ H H (diffeoAtlas A) k ℓ g :=
    hev.comp_left ((x : diffeos H K).1.2 (k + ℓ))
  have hgc : Continuous g := hg.continuous
  set φ := chartOne A
  set e' := chartAt H y
  set c := chartAt H (x • y)
  have h1 : (1 : diffeos H K) ∈ φ.source := (diffeoAtlas A).mem_chartAt_source 1
  have hy : y ∈ e'.source := mem_chart_source H y
  let D : Set (DiffeoModel A × H) := (φ.target ×ˢ e'.target) ∩
    (fun q : DiffeoModel A × H ↦ g (φ.symm q.1, e'.symm q.2)) ⁻¹' c.source
  have hD : IsOpen D :=
    (hgc.comp_continuousOn
      ((φ.continuousOn_symm.comp continuousOn_fst
        fun _ (hq : _ ∈ φ.target ×ˢ e'.target) ↦ hq.1).prodMk
        (e'.continuousOn_symm.comp continuousOn_snd
          fun _ (hq : _ ∈ φ.target ×ˢ e'.target) ↦ hq.2))).isOpen_inter_preimage
      (φ.open_target.prod e'.open_target) c.open_source
  have hmem : (φ 1, e' y) ∈ D := by
    refine ⟨⟨φ.map_source h1, e'.map_source hy⟩, ?_⟩
    change g (φ.symm (φ 1), e'.symm (e' y)) ∈ c.source
    rw [φ.left_inv h1, e'.left_inv hy]
    exact mem_chart_source H (x • y)
  obtain ⟨U, V, hU, hVo, haU, hbV, hUV⟩ := isOpen_prod_iff.1 hD _ _ hmem
  have hbox : IsChartBox g φ e' c U V :=
    ⟨hU, hVo, fun a ha ↦ (hUV (show (a, e' y) ∈ U ×ˢ V from ⟨ha, hbV⟩)).1.1,
      fun b hb ↦ (hUV (show (φ 1, b) ∈ U ×ˢ V from ⟨haU, hb⟩)).1.2,
      fun a ha b hb ↦ (hUV (show (a, b) ∈ U ×ˢ V from ⟨ha, hb⟩)).2⟩
  have hrep := hg.contDiffMBOn₂ ((diffeoAtlas A).chartAt 1) (chart_mem_atlas H y)
    (chart_mem_atlas H (x • y)) hbox
  refine ⟨(VaryingAtlas.ofChartedSpace (DiffeoModel A) (Diffeo A)).chartAt x, e',
    chart_mem_atlas H y, c, chart_mem_atlas H _, U, V, mem_chart_source (DiffeoModel A) x, hy,
    ?_, hbV,
    ⟨hU, hVo, fun a ha ↦ ⟨hbox.subset_left ha, mem_univ _⟩, hbox.subset_right,
      fun a ha b hb ↦ hbox.mapsTo a ha b hb⟩, ?_⟩
  · change φ (x⁻¹ * x) ∈ U
    rw [inv_mul_cancel]
    exact haU
  · exact hrep.congr hU hVo fun q _ ↦ rfl

/-- **`Diff(K)` acts smoothly on `K`** ([GN26, Theorem 4.2.2(c)]). -/
instance : SmoothMulAction (DiffeoModel A) H (Diffeo A) K :=
  ⟨fun k ↦ (contMDiffMB₂_smul A k k).contMDiffMB⟩

/-- **The derived action of the smooth action of `Diff(K)` on `K`**, as a homomorphism of Lie
algebras `L(Diff(K)) → V(K)`, is the isomorphism `x ↦ -X` ([GN26, Example 5.4.3]). -/
theorem derivedLieHom_eq_lieEquiv (hA : A.IsNormalized)
    (x : MBLieGroup.LieAlg (DiffeoModel A) (Diffeo A)) :
    MBLieGroup.derivedLieHom (DiffeoModel A) (Diffeo A) H K x = lieEquiv A hA x :=
  SmoothVectorField.ext_of_vec fun p ↦
    congrArg (fun v : TangentBundle H K ↦ (v.2 : H))
      (congrFun (derivedField_eq_lieEquiv A hA x) p)

end Diffeo

end LocallyConvex.LieGroups
