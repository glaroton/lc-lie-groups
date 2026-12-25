/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieAlgebra.DerivedAction
public import LocallyConvexManifolds.VectorField.LieAlgebra

/-!
# Smooth actions of Lie groups and the derived action

A smooth action of a Lie group `G` on a manifold `M` is an action such that
`G × M → M`, `(g, p) ↦ g • p`, is smooth. Its derived action
([GN26, Proposition 5.2.1(ii)]) is a homomorphism of Lie algebras `L(G) → V(M)` into the Lie
algebra of smooth vector fields on `M`.

## Main definitions

* `SmoothMulAction E F G M`: the action of `G` on `M` is smooth.
* `MBLieGroup.derivedVectorField E x`: the smooth vector field `σ̇(x)` on `M`.
* `MBLieGroup.derivedLieHom E G F M`: the derived action, a homomorphism of Lie algebras
  `L(G) →ₗ⁅ℝ⁆ V(M)`.

## Main results

* `MBLieGroup.localRep_derivedField`: in a chart `ψ` of `M`, `σ̇(x)` is the partial derivative
  `y ↦ d₁(ψ((φ⁻¹ b)⁻¹ • ψ⁻¹ y))(φ 1) x` of the action in charts.
* `MBLieGroup.contMDiffMB_derivedField`: the vector fields `σ̇(x)` are smooth.
* The instance `SmoothMulAction E E G G`: a Lie group acts smoothly on itself by left
  multiplication.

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

/-- **A smooth action** of the Lie group `G` on the manifold `M`
([GN26, Proposition 5.2.1]): the map `G × M → M`, `(g, p) ↦ g • p`, is smooth. -/
class SmoothMulAction (E F : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (M : Type*) [TopologicalSpace M] [ChartedSpace F M] [MulAction G M] : Prop where
  /-- The action is smooth. -/
  smoothMBM_smul : SmoothMBM (ModelProd E F) F (fun q : G × M ↦ q.1 • q.2)

namespace MBLieGroup

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-- A Lie group acts smoothly on itself by left multiplication. -/
instance : SmoothMulAction E E G G :=
  ⟨smoothMBM_mul (E := E) (G := G)⟩

variable {F : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [MBManifold F M] [MulAction G M]
  [SmoothMulAction E F G M]

variable (E F G M) in
/-- The right action `(g, p) ↦ g⁻¹ • p` is smooth. -/
theorem smoothMBM_inv_smul :
    SmoothMBM (ModelProd E F) F (fun q : G × M ↦ q.1⁻¹ • q.2) := by
  have hpair : SmoothMBM (ModelProd E F) (ModelProd E F)
      (fun q : G × M ↦ (q.1⁻¹, q.2)) := fun k ↦
    ContMDiffMBOn.prodMk isOpen_univ
      (((smoothMBM_inv (E := E) (G := G)).comp (smoothMBM_fst (E := E) (F := F))) k)
      (smoothMBM_snd (E := E) (F := F) k)
  exact (SmoothMulAction.smoothMBM_smul (E := E) (F := F) (G := G) (M := M)).comp hpair

variable (E) in
/-- The orbit maps `g ↦ g • p` of a smooth action are smooth. -/
theorem smoothMBM_smul_const (p : M) : SmoothMBM E F (fun g : G ↦ g • p) := by
  have hpair : SmoothMBM E (ModelProd E F) (fun g : G ↦ (g, p)) := fun k ↦
    ContMDiffMBOn.prodMk isOpen_univ (smoothMBMOn_id isOpen_univ k) (smoothMBMOn_const univ p k)
  exact (SmoothMulAction.smoothMBM_smul (E := E) (F := F) (G := G) (M := M)).comp hpair

variable (E) in
/-- The orbit maps `g ↦ g⁻¹ • p` of a smooth action are smooth. -/
theorem smoothMBM_inv_smul_const (p : M) : SmoothMBM E F (fun g : G ↦ g⁻¹ • p) :=
  (smoothMBM_smul_const E p).comp (smoothMBM_inv (E := E) (G := G))

/-! ### The derived action in charts -/

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [TopologicalSpace E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
  [T2Space F] [TopologicalSpace F] in
/-- The derivative in the first variable, as a derivative of a partial map. -/
theorem dMB_slice₁ {F' : Type*} [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']
    (g : E × F → F') (a b : E) (y : F) :
    dMB g ((a, y), (b, 0)) = dMB (fun w ↦ g (w, y)) (a, b) := by
  simp only [dMB, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]

omit [SmoothMulAction E F G M] in
/-- `σ̇(x)(q)`, with base point `q` and fiber coordinate in the preferred chart at `q`. -/
theorem derivedField_eq_mk (x : LieAlg E G) (q : M) :
    derivedField E F x q = (⟨q, (dMB (chartAt F q ∘ (fun g : G ↦ g⁻¹ • q) ∘
      (chartAt E (1 : G)).symm) (chartAt E (1 : G) 1, (x : E)) : F)⟩ : TangentBundle F M) := by
  have key : ∀ a : M, (1 : G)⁻¹ • q = a → derivedField E F x q =
      (⟨a, (dMB (chartAt F a ∘ (fun g : G ↦ g⁻¹ • q) ∘ (chartAt E (1 : G)).symm)
        (chartAt E (1 : G) 1, (x : E)) : F)⟩ : TangentBundle F M) := by
    rintro a rfl
    rfl
  exact key q (by rw [inv_one, one_smul])

variable (E F G) in
/-- The action `(b, y) ↦ ψ((φ⁻¹ b)⁻¹ • ψ⁻¹ y)` in the charts `φ` of `G` at the identity and `ψ`
of `M` at `p`. -/
def actRep (p : M) (q : E × F) : F :=
  chartAt F p (((chartAt E (1 : G)).symm q.1)⁻¹ • (chartAt F p).symm q.2)

variable (E F G) in
/-- The domain of `actRep`. -/
def actDom (p : M) : Set (E × F) :=
  ((chartAt E (1 : G)).target ×ˢ (chartAt F p).target) ∩
    (fun q : E × F ↦ ((chartAt E (1 : G)).symm q.1)⁻¹ • (chartAt F p).symm q.2) ⁻¹'
      (chartAt F p).source

theorem isOpen_actDom (p : M) : IsOpen (actDom E G F p) := by
  have hc : Continuous (fun q : G × M ↦ q.1⁻¹ • q.2) :=
    continuousOn_univ.1 (smoothMBM_inv_smul E G F M 0).1
  set φ := chartAt E (1 : G)
  set ψ := chartAt F p
  have hc' : ContinuousOn (fun q : E × F ↦ (φ.symm q.1)⁻¹ • ψ.symm q.2)
      (φ.target ×ˢ ψ.target) :=
    hc.comp_continuousOn
      ((φ.continuousOn_symm.comp continuousOn_fst
        fun _ (hq : _ ∈ φ.target ×ˢ ψ.target) ↦ hq.1).prodMk
        (ψ.continuousOn_symm.comp continuousOn_snd
          fun _ (hq : _ ∈ φ.target ×ˢ ψ.target) ↦ hq.2))
  exact hc'.isOpen_inter_preimage (φ.open_target.prod ψ.open_target) ψ.open_source

theorem smoothMBOn_actRep (p : M) : SmoothMBOn (actRep E G F p) (actDom E G F p) := by
  intro k
  have hk := (smoothMBM_inv_smul E G F M k).contDiffMBOn_chart isOpen_univ
    (chart_mem_atlas (ModelProd E F) ((1 : G), p)) (chart_mem_atlas F p)
  refine ContDiffMBOn.congr_of_isOpen (isOpen_actDom p) (fun _ _ ↦ rfl) (hk.mono ?_)
  intro q hq
  exact ⟨hq.1, mem_univ _, hq.2⟩

omit [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [T2Space E] [MBLieGroup E G] [AddCommGroup F] [Module ℝ F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBManifold F M] [SmoothMulAction E F G M] in
theorem mem_actDom (p : M) {y : F} (hy : y ∈ (chartAt F p).target) :
    (chartAt E (1 : G) 1, y) ∈ actDom E G F p := by
  refine ⟨⟨(chartAt E (1 : G)).map_source (mem_chart_source E (1 : G)), hy⟩, ?_⟩
  change ((chartAt E (1 : G)).symm (chartAt E (1 : G) 1))⁻¹ • (chartAt F p).symm y ∈
    (chartAt F p).source
  rw [(chartAt E (1 : G)).left_inv (mem_chart_source E (1 : G)), inv_one, one_smul]
  exact (chartAt F p).map_target hy

/-- **The local representative of `σ̇(x)` in the chart `ψ` at `p`** is the partial derivative
of the action in charts: `y ↦ d₁(ψ((φ⁻¹ b)⁻¹ • ψ⁻¹ y))(φ 1) x`. -/
theorem localRep_derivedField (x : LieAlg E G) (p : M) {y : F}
    (hy : y ∈ (chartAt F p).target) :
    localRep ⟨chartAt F p, chart_mem_atlas F p⟩ (derivedField E F x) y =
      dMB (actRep E G F p) ((chartAt E (1 : G) 1, y), ((x : E), 0)) := by
  set ψ := chartAt F p
  set φ := chartAt E (1 : G)
  set q := ψ.symm y
  have hq : q ∈ ψ.source := ψ.map_target hy
  have hω : ContMDiffMB E F 1 (fun g : G ↦ g⁻¹ • q) := smoothMBM_inv_smul_const E q 1
  have e1 : (1 : G)⁻¹ • q = q := by rw [inv_one, one_smul]
  have h := dMB_comp_chart hω (chart_mem_atlas E (1 : G)) (chart_mem_atlas F q)
    (chart_mem_atlas F p) (mem_chart_source E (1 : G))
    (show (1 : G)⁻¹ • q ∈ (chartAt F q).source by rw [e1]; exact mem_chart_source F q)
    (show (1 : G)⁻¹ • q ∈ ψ.source by rw [e1]; exact hq) (x : E)
  simp only [inv_one, one_smul] at h
  change (tangentChart ⟨ψ, chart_mem_atlas F p⟩ ψ (derivedField E F x q)).2 = _
  rw [derivedField_eq_mk]
  change dMB (ψ ∘ (chartAt F q).symm) (chartAt F q q,
    dMB (chartAt F q ∘ (fun g : G ↦ g⁻¹ • q) ∘ φ.symm) (φ 1, (x : E))) = _
  rw [h]
  exact (dMB_slice₁ (actRep E G F p) (φ 1) (x : E) y).symm

/-- **The vector fields `σ̇(x)` of a smooth action are smooth.** -/
theorem contMDiffMB_derivedField (x : LieAlg E G) (k : ℕ) :
    ContMDiffMB F (F × F) k (derivedField E F x : M → TangentBundle F M) :=
  contMDiffMB_of_localRep (isVectorField_derivedField x) fun p ↦ by
    have hd : ContDiffMBOn k (dMB (actRep E G F p)) (actDom E G F p ×ˢ univ) :=
      (smoothMBOn_actRep (E := E) (F := F) (G := G) p (k + 1)).2.2
    have ht := (chartAt F p).open_target
    have haff : ContDiffMBOn k
        (fun y : F ↦ ((chartAt E (1 : G) 1, y), ((x : E), (0 : F)))) (chartAt F p).target :=
      ContDiffMBOn.prodMk ht
        (ContDiffMBOn.prodMk ht (contDiffMBOn_const k _ _)
          ((ContinuousLinearMap.id ℝ F).contDiffMBOn k _))
        (contDiffMBOn_const k _ _)
    have hmaps : MapsTo (fun y : F ↦ ((chartAt E (1 : G) 1, y), ((x : E), (0 : F))))
        (chartAt F p).target (actDom E G F p ×ˢ univ) := fun y hy ↦
      ⟨mem_actDom p hy, mem_univ _⟩
    exact ContDiffMBOn.congr_of_isOpen ht (fun y hy ↦ (localRep_derivedField x p hy).symm)
      (ContDiffMBOn.comp (g := dMB (actRep E G F p))
        (f := fun y : F ↦ ((chartAt E (1 : G) 1, y), ((x : E), (0 : F)))) ht
        ((isOpen_actDom p).prod isOpen_univ) hd haff hmaps)

/-! ### The derived action as a homomorphism of Lie algebras -/

variable (E) in
/-- **The smooth vector field `σ̇(x)`** of a smooth action
([GN26, Proposition 5.2.1(ii)]). -/
def derivedVectorField (x : LieAlg E G) : SmoothVectorField F M where
  toFun := derivedField E F x
  isVectorField := isVectorField_derivedField x
  smooth := contMDiffMB_derivedField x

@[simp]
theorem coe_derivedVectorField (x : LieAlg E G) :
    ⇑(derivedVectorField E x : SmoothVectorField F M) = derivedField E F x :=
  rfl

/-- The fiber coordinate of `σ̇(x)` at `p`, in the preferred chart at `p`. -/
theorem vec_derivedVectorField (x : LieAlg E G) (p : M) :
    (derivedVectorField E x : SmoothVectorField F M).vec p =
      dMB (chartAt F p ∘ (fun g : G ↦ g⁻¹ • p) ∘ (chartAt E (1 : G)).symm)
        (chartAt E (1 : G) 1, (x : E)) :=
  congrArg (fun v : TangentBundle F M ↦ (v.2 : F)) (derivedField_eq_mk x p)

variable (E F G M) in
/-- **The derived action of a smooth action** ([GN26, Proposition 5.2.1(ii)]): the
homomorphism of Lie algebras `σ̇ : L(G) → V(M)`, `σ̇(x)(p) = T_1(g ↦ g⁻¹ • p) x`. -/
def derivedLieHom : LieAlg E G →ₗ⁅ℝ⁆ SmoothVectorField F M where
  toFun := derivedVectorField E
  map_add' x y := SmoothVectorField.ext_of_vec fun p ↦ by
    have hω := (smoothMBM_inv_smul_const E (G := G) (F := F) p 1).contDiffMBOn_chart isOpen_univ
      (chart_mem_atlas E (1 : G)) (chart_mem_atlas F p)
    have hD := isOpen_chartDomain isOpen_univ (smoothMBM_inv_smul_const E (G := G) (F := F) p 1).1
      (chartAt E (1 : G)) (chartAt F p)
    have hmem : chartAt E (1 : G) 1 ∈ chartDomain (fun g : G ↦ g⁻¹ • p) univ
        (chartAt E (1 : G)) (chartAt F p) := by
      refine ⟨(chartAt E (1 : G)).map_source (mem_chart_source E (1 : G)), mem_univ _, ?_⟩
      change ((chartAt E (1 : G)).symm (chartAt E (1 : G) 1))⁻¹ • p ∈ (chartAt F p).source
      rw [(chartAt E (1 : G)).left_inv (mem_chart_source E (1 : G)), inv_one, one_smul]
      exact mem_chart_source F p
    rw [SmoothVectorField.vec_add, Pi.add_apply, vec_derivedVectorField, vec_derivedVectorField,
      vec_derivedVectorField]
    exact hω.dMB_add hD hmem (x : E) (y : E)
  map_smul' c x := SmoothVectorField.ext_of_vec fun p ↦ by
    have hω := (smoothMBM_inv_smul_const E (G := G) (F := F) p 1).contDiffMBOn_chart isOpen_univ
      (chart_mem_atlas E (1 : G)) (chart_mem_atlas F p)
    have hmem : chartAt E (1 : G) 1 ∈ chartDomain (fun g : G ↦ g⁻¹ • p) univ
        (chartAt E (1 : G)) (chartAt F p) := by
      refine ⟨(chartAt E (1 : G)).map_source (mem_chart_source E (1 : G)), mem_univ _, ?_⟩
      change ((chartAt E (1 : G)).symm (chartAt E (1 : G) 1))⁻¹ • p ∈ (chartAt F p).source
      rw [(chartAt E (1 : G)).left_inv (mem_chart_source E (1 : G)), inv_one, one_smul]
      exact mem_chart_source F p
    rw [RingHom.id_apply, SmoothVectorField.vec_smul, Pi.smul_apply, vec_derivedVectorField,
      vec_derivedVectorField]
    exact hω.dMB_smul hmem c (x : E)
  map_lie' {x y} := SmoothVectorField.ext_of_vec fun p ↦
    (congrArg (fun v : TangentBundle F M ↦ (v.2 : F))
      (lieBracket_derivedField x y (fun q ↦ smoothMBM_inv_smul_const E q 2)
        (contMDiffMB_derivedField x 1) (contMDiffMB_derivedField y 1) p)).symm

@[simp]
theorem derivedLieHom_apply (x : LieAlg E G) :
    derivedLieHom E G F M x = derivedVectorField E x :=
  rfl

end MBLieGroup

end LocallyConvex.LieGroups
