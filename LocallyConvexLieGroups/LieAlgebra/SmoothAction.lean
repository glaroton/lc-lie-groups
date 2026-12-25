/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieAlgebra.DerivedAction
public import LocallyConvexManifolds.VectorField.Topology
public import LocallyConvexAnalysis.Calculus.ExponentialLaw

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
* `MBLieGroup.continuous_derivedLieHom`: the derived action is continuous for the compact-open
  `C^∞` topology of `V(M)`; `MBLieGroup.derivedCLM` is the continuous linear map.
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
def actRep (i : atlas F M) (q : E × F) : F :=
  i.1 (((chartAt E (1 : G)).symm q.1)⁻¹ • (i.1).symm q.2)

variable (E F G) in
/-- The domain of `actRep`. -/
def actDom (i : atlas F M) : Set (E × F) :=
  ((chartAt E (1 : G)).target ×ˢ (i.1).target) ∩
    (fun q : E × F ↦ ((chartAt E (1 : G)).symm q.1)⁻¹ • (i.1).symm q.2) ⁻¹'
      (i.1).source

theorem isOpen_actDom (i : atlas F M) : IsOpen (actDom E G F i) := by
  have hc : Continuous (fun q : G × M ↦ q.1⁻¹ • q.2) :=
    continuousOn_univ.1 (smoothMBM_inv_smul E G F M 0).1
  set φ := chartAt E (1 : G)
  set ψ := i.1
  have hc' : ContinuousOn (fun q : E × F ↦ (φ.symm q.1)⁻¹ • ψ.symm q.2)
      (φ.target ×ˢ ψ.target) :=
    hc.comp_continuousOn
      ((φ.continuousOn_symm.comp continuousOn_fst
        fun _ (hq : _ ∈ φ.target ×ˢ ψ.target) ↦ hq.1).prodMk
        (ψ.continuousOn_symm.comp continuousOn_snd
          fun _ (hq : _ ∈ φ.target ×ˢ ψ.target) ↦ hq.2))
  exact hc'.isOpen_inter_preimage (φ.open_target.prod ψ.open_target) ψ.open_source

theorem smoothMBOn_actRep (i : atlas F M) : SmoothMBOn (actRep E G F i) (actDom E G F i) := by
  intro k
  have hk := (smoothMBM_inv_smul E G F M k).contDiffMBOn_chart isOpen_univ
    (show (chartAt E (1 : G)).prod i.1 ∈ atlas (ModelProd E F) (G × M) from
      ⟨chartAt E (1 : G), chart_mem_atlas E (1 : G), i.1, i.2, rfl⟩) i.2
  refine ContDiffMBOn.congr_of_isOpen (isOpen_actDom i) (fun _ _ ↦ rfl) (hk.mono ?_)
  intro q hq
  exact ⟨hq.1, mem_univ _, hq.2⟩

omit [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [T2Space E] [MBLieGroup E G] [AddCommGroup F] [Module ℝ F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBManifold F M] [SmoothMulAction E F G M] in
theorem mem_actDom (i : atlas F M) {y : F} (hy : y ∈ (i.1).target) :
    (chartAt E (1 : G) 1, y) ∈ actDom E G F i := by
  refine ⟨⟨(chartAt E (1 : G)).map_source (mem_chart_source E (1 : G)), hy⟩, ?_⟩
  change ((chartAt E (1 : G)).symm (chartAt E (1 : G) 1))⁻¹ • (i.1).symm y ∈
    (i.1).source
  rw [(chartAt E (1 : G)).left_inv (mem_chart_source E (1 : G)), inv_one, one_smul]
  exact (i.1).map_target hy

/-- **The local representative of `σ̇(x)` in a chart `ψ` of the atlas** is the partial derivative
of the action in charts: `y ↦ d₁(ψ((φ⁻¹ b)⁻¹ • ψ⁻¹ y))(φ 1) x`. -/
theorem localRep_derivedField (x : LieAlg E G) (i : atlas F M) {y : F}
    (hy : y ∈ (i.1).target) :
    localRep i (derivedField E F x) y =
      dMB (actRep E G F i) ((chartAt E (1 : G) 1, y), ((x : E), 0)) := by
  set ψ := i.1
  set φ := chartAt E (1 : G)
  set q := ψ.symm y
  have hq : q ∈ ψ.source := ψ.map_target hy
  have hω : ContMDiffMB E F 1 (fun g : G ↦ g⁻¹ • q) := smoothMBM_inv_smul_const E q 1
  have e1 : (1 : G)⁻¹ • q = q := by rw [inv_one, one_smul]
  have h := dMB_comp_chart hω (chart_mem_atlas E (1 : G)) (chart_mem_atlas F q)
    i.2 (mem_chart_source E (1 : G))
    (show (1 : G)⁻¹ • q ∈ (chartAt F q).source by rw [e1]; exact mem_chart_source F q)
    (show (1 : G)⁻¹ • q ∈ ψ.source by rw [e1]; exact hq) (x : E)
  simp only [inv_one, one_smul] at h
  change (tangentChart i ψ (derivedField E F x q)).2 = _
  rw [derivedField_eq_mk]
  change dMB (ψ ∘ (chartAt F q).symm) (chartAt F q q,
    dMB (chartAt F q ∘ (fun g : G ↦ g⁻¹ • q) ∘ φ.symm) (φ 1, (x : E))) = _
  rw [h]
  exact (dMB_slice₁ (actRep E G F i) (φ 1) (x : E) y).symm

/-- The local representatives of the derived action are jointly smooth in `(x, y)`. -/
theorem contDiffMBOn_dMB_actRep (i : atlas F M) (k : ℕ) :
    ContDiffMBOn k (fun q : E × F ↦
      dMB (actRep E G F i) ((chartAt E (1 : G) 1, q.2), (q.1, (0 : F))))
      ((univ : Set E) ×ˢ i.1.target) := by
  have hd : ContDiffMBOn k (dMB (actRep E G F i)) (actDom E G F i ×ˢ univ) :=
    (smoothMBOn_actRep (E := E) (F := F) (G := G) i (k + 1)).2.2
  have ht : IsOpen ((univ : Set E) ×ˢ i.1.target) := isOpen_univ.prod i.1.open_target
  have haff : ContDiffMBOn k
      (fun q : E × F ↦ ((chartAt E (1 : G) 1, q.2), (q.1, (0 : F))))
      ((univ : Set E) ×ˢ i.1.target) :=
    ContDiffMBOn.prodMk ht
      (ContDiffMBOn.prodMk ht (contDiffMBOn_const k _ _)
        ((ContinuousLinearMap.snd ℝ E F).contDiffMBOn k _))
      (ContDiffMBOn.prodMk ht ((ContinuousLinearMap.fst ℝ E F).contDiffMBOn k _)
        (contDiffMBOn_const k _ _))
  have hmaps : MapsTo (fun q : E × F ↦ ((chartAt E (1 : G) 1, q.2), (q.1, (0 : F))))
      ((univ : Set E) ×ˢ i.1.target) (actDom E G F i ×ˢ univ) := fun q hq ↦
    ⟨mem_actDom i hq.2, mem_univ _⟩
  exact ContDiffMBOn.comp (g := dMB (actRep E G F i))
    (f := fun q : E × F ↦ ((chartAt E (1 : G) 1, q.2), (q.1, (0 : F)))) ht
    ((isOpen_actDom i).prod isOpen_univ) hd haff hmaps

/-- The local representatives of `σ̇(x)` are smooth. -/
theorem contDiffMBOn_localRep_derivedField (x : LieAlg E G) (i : atlas F M) (k : ℕ) :
    ContDiffMBOn k (localRep i (derivedField E F x)) i.1.target := by
  have ht := i.1.open_target
  have hpair : ContDiffMBOn k (fun y : F ↦ (((x : E), y) : E × F)) i.1.target :=
    ContDiffMBOn.prodMk ht (contDiffMBOn_const k _ _)
      ((ContinuousLinearMap.id ℝ F).contDiffMBOn k _)
  exact ContDiffMBOn.congr_of_isOpen ht (fun y hy ↦ (localRep_derivedField x i hy).symm)
    (ContDiffMBOn.comp (g := fun q : E × F ↦
        dMB (actRep E G F i) ((chartAt E (1 : G) 1, q.2), (q.1, (0 : F))))
      (f := fun y : F ↦ (((x : E), y) : E × F)) ht (isOpen_univ.prod ht)
      (contDiffMBOn_dMB_actRep i k) hpair fun y hy ↦ ⟨mem_univ _, hy⟩)

/-- **The vector fields `σ̇(x)` of a smooth action are smooth.** -/
theorem contMDiffMB_derivedField (x : LieAlg E G) (k : ℕ) :
    ContMDiffMB F (F × F) k (derivedField E F x : M → TangentBundle F M) :=
  contMDiffMB_of_localRep (isVectorField_derivedField x) fun p ↦
    contDiffMBOn_localRep_derivedField x ⟨chartAt F p, chart_mem_atlas F p⟩ k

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

/-! ### Continuity of the derived action -/

/-- **The derived action is continuous** for the compact-open `C^∞` topology of `V(M)`: the
local representatives of `σ̇(x)` are jointly smooth in `(x, y)`, and the exponential law
([GN26, Theorem 1.7.30], `ContDiffMBMap₂.contDiffMBOn_partialMap`) applies. -/
theorem continuous_derivedVectorField :
    Continuous (derivedVectorField E : LieAlg E G → SmoothVectorField F M) := by
  refine SmoothVectorField.continuous_iff.2 fun ℓ i ↦ ?_
  have hjoint : ContDiffMBOn₂ 0 ℓ (fun q : E × F ↦ i.1.target.indicator (fun y : F ↦
      dMB (actRep E G F i) ((chartAt E (1 : G) 1, y), (q.1, (0 : F)))) q.2)
      (univ : Set E) i.1.target := by
    refine ContDiffMBOn.contDiffMBOn₂ isOpen_univ i.1.open_target ?_
    rw [zero_add]
    exact ContDiffMBOn.congr_of_isOpen (isOpen_univ.prod i.1.open_target)
      (fun q hq ↦ (indicator_of_mem hq.2 _).symm) (contDiffMBOn_dMB_actRep i ℓ)
  let g : ContDiffMBMap₂ F 0 ℓ (⊤ : TopologicalSpace.Opens E)
      (SmoothVectorField.chartTargetOpens i) :=
    ContDiffMBMap₂.mk _ hjoint fun q hq ↦
      indicator_of_notMem (fun h ↦ hq ⟨mem_univ _, h⟩) _
  have hc : Continuous (ContDiffMBMap₂.partialMap g) :=
    continuousOn_univ.1 (ContDiffMBMap₂.contDiffMBOn_partialMap g)
  refine hc.congr fun x ↦ ContDiffMBMap.ext fun y ↦ ?_
  by_cases hy : y ∈ i.1.target
  · rw [SmoothVectorField.repMap_apply _ _ _ hy]
    change i.1.target.indicator (fun y : F ↦
      dMB (actRep E G F i) ((chartAt E (1 : G) 1, y), ((x : E), (0 : F)))) y = _
    rw [indicator_of_mem hy]
    exact (localRep_derivedField x i hy).symm
  · rw [ContDiffMBMap.apply_of_notMem (SmoothVectorField.repMap ℓ i (derivedVectorField E x))
      (show y ∉ SmoothVectorField.chartTargetOpens i from hy)]
    exact indicator_of_notMem hy (fun y : F ↦
      dMB (actRep E G F i) ((chartAt E (1 : G) 1, y), ((x : E), (0 : F))))

/-- **The derived action `σ̇ : L(G) → V(M)` is continuous.** -/
theorem continuous_derivedLieHom : Continuous (derivedLieHom E G F M) :=
  continuous_derivedVectorField

variable (E G F M) in
/-- The derived action, as a continuous linear map `L(G) →L[ℝ] V(M)`. -/
def derivedCLM : LieAlg E G →L[ℝ] SmoothVectorField F M :=
  ⟨(derivedLieHom E G F M : LieAlg E G →ₗ[ℝ] SmoothVectorField F M), continuous_derivedLieHom⟩

@[simp]
theorem derivedCLM_apply (x : LieAlg E G) :
    derivedCLM E G F M x = derivedVectorField E x :=
  rfl

end MBLieGroup

end LocallyConvex.LieGroups
