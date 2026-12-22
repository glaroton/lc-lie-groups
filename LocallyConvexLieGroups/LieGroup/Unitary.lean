/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.Basic
public import LocallyConvexManifolds.Examples.Unitary
public import LocallyConvexManifolds.Submanifold.LocalAddition

/-!
# The unitary group of a Banach `*`-algebra as a Lie group

Let `A` be a real Banach algebra with a continuous involution, for instance `B(H)` for a complex
or real Hilbert space `H`, seen as a real algebra. The unitary group
`U(A) = {u | u* u = 1 = u u*}` is a Banach–Lie group modeled on the closed subspace
`𝔲(A) = {X | X* = -X}` of skew-adjoint elements (for unital `C*`-algebras,
[Upm85, Corollary 15.22] (analytic); cf. [Bel06, Remark 3.12] for `U(H)`).

The manifold structure is that of an embedded submanifold of `A`, given by slice charts. The
charts are explicit (no choice): at `p ∈ U(A)`,

  `φ_p(a) = 2 (p* a - 1)(p* a + 1)⁻¹`,

the Cayley transform of `p* a`, scaled by `2` so that `dφ_1(1) = id`. With this normalization the
exponential series `X ↦ e^X` has derivative the identity at `0` in the chart at `1`, which is the
normalization of `MBLieGroup.IsExp`.

The multiplication and the inversion are smooth because they are smooth as maps into `A`
(`a ↦ p q` and `a ↦ a*` are restrictions of smooth maps of `A`), and a map into an embedded
submanifold is smooth as soon as it is smooth as a map into the ambient space.

## Main definitions and results

* `sliceChartedSpace`: the charted space structure on an embedded submanifold given by a
  prescribed family of slice charts, with `sliceChartedSpace_hasGroupoid`,
  `smoothMBM_val_slice` (the inclusion is smooth) and `contMDiffMBOn_of_val_slice` (maps into the
  submanifold are smooth when they are smooth into the ambient space).
* `UnitaryGroup A`: the unitary group of `A`, with `UnitaryGroup.instMBLieGroup`: it is a Lie
  group modeled on `𝔲(A)`; `UnitaryGroup.mbLieGroup_clm`: the case `A = B(H)`, `H` a complex
  Hilbert space.

## References

* [D. Beltiță, *Smooth Homogeneous Structures in Operator Theory*][Bel06]
* [H. Upmeier, *Symmetric Banach Manifolds and Jordan C\*-Algebras*][Upm85]
-/

@[expose] public section

open Set
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u

/-! ### Embedded submanifolds with prescribed slice charts -/

section SliceAtlas

variable {F : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {X : Set F} {S : Submodule ℝ F} (φ : X → OpenPartialHomeomorph F F)
  (hφ : ∀ p, IsSliceChart X S (φ p)) (hp : ∀ p : X, (p : F) ∈ (φ p).source)

/-- The charted space structure on `X` whose chart at `p` is the restriction of the prescribed
slice chart `φ p`. -/
@[instance_reducible]
def sliceChartedSpace : ChartedSpace S X where
  atlas := range fun p ↦ sliceChart (hφ p) p
  chartAt p := sliceChart (hφ p) p
  mem_chart_source p := hp p
  chart_mem_atlas p := ⟨p, rfl⟩

theorem sliceChartedSpace_chartAt (p : X) :
    (sliceChartedSpace φ hφ hp).chartAt p = sliceChart (hφ p) p := rfl

/-- The prescribed slice charts form a smooth atlas. -/
theorem sliceChartedSpace_hasGroupoid (hS : IsClosed (S : Set F)) :
    letI := sliceChartedSpace φ hφ hp; HasGroupoid X (mbGroupoid S) := by
  let := sliceChartedSpace φ hφ hp
  exact ⟨by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact sliceChart_transition_mem hS (hφ p) (hφ q) p q⟩

/-- The inclusion of `X` into `F` is smooth for the prescribed slice charts. -/
theorem smoothMBM_val_slice :
    letI := sliceChartedSpace φ hφ hp; SmoothMBM S F (Subtype.val : X → F) := by
  let := sliceChartedSpace φ hφ hp
  intro k
  refine ⟨continuous_subtype_val.continuousOn, fun p _ ↦ ?_⟩
  set c := chartAt F (p : F)
  change ContDiffMBOn k (c ∘ Subtype.val ∘ (sliceChart (hφ p) p).symm)
    (chartDomain Subtype.val univ (sliceChart (hφ p) p) c)
  have hD : IsOpen (chartDomain Subtype.val univ (sliceChart (hφ p) p) c) :=
    isOpen_chartDomain isOpen_univ continuous_subtype_val.continuousOn _ _
  have hsub : ∀ y ∈ chartDomain Subtype.val univ (sliceChart (hφ p) p) c,
      (y : F) ∈ (φ p).target ∩ (φ p).symm ⁻¹' c.source ∧
        (((sliceChart (hφ p) p).symm y : X) : F) = (φ p).symm y := by
    rintro y ⟨hy, -, hyc⟩
    have hc := sliceChart_symm_apply_coe (hφ p) p (y := y) hy
    refine ⟨⟨hy, ?_⟩, hc⟩
    have : (((sliceChart (hφ p) p).symm y : X) : F) ∈ c.source := hyc
    rwa [hc] at this
  have hh : ContDiffMBOn k ((c ∘ (φ p).symm) ∘ S.subtypeL)
      (chartDomain Subtype.val univ (sliceChart (hφ p) p) c) :=
    (smoothMBOn_transition_of_mem_maximalAtlas (hφ p).1
      ((mbGroupoid F).chart_mem_maximalAtlas (p : F)) k).comp hD
      ((φ p).isOpen_inter_preimage_symm c.open_source) (S.subtypeL.contDiffMBOn k _)
      fun y hy ↦ (hsub y hy).1
  refine ContDiffMBOn.congr_of_isOpen hD (fun y hy ↦ ?_) hh
  simp only [Function.comp_apply, (hsub y hy).2]
  rfl

/-- **Maps into `X`** are `C^k` for the prescribed slice charts as soon as they are `C^k` as maps
into `F`. -/
theorem contMDiffMBOn_of_val_slice (hS : IsClosed (S : Set F)) {G : Type u} [AddCommGroup G]
    [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    [LocallyConvexSpace ℝ G] [T2Space G] {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]
    [MBManifold G Y] {k : ℕ} {g : Y → X} {U : Set Y} (hU : IsOpen U)
    (hg : ContMDiffMBOn (E := G) (F := F) k (Subtype.val ∘ g) U) :
    letI := sliceChartedSpace φ hφ hp; ContMDiffMBOn (E := G) (F := S) k g U := by
  let := sliceChartedSpace φ hφ hp
  refine ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hg.1, fun x hx ↦ ?_⟩
  have hh := hg.contDiffMBOn_chart_of_mem_maximalAtlas hU
    ((mbGroupoid G).chart_mem_maximalAtlas x) (hφ (g x)).1
  exact ContDiffMBOn.codRestrict hS
    (isOpen_chartDomain hU hg.1 (chartAt G x) (φ (g x))) hh
    fun y hy ↦ sliceChart_apply_coe (hφ (g x)) (g x) hy.2.2

end SliceAtlas

/-! ### The unitary group -/

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [StarModule ℝ A] [ContinuousStar A]

namespace UnitaryGroup

open Cayley

variable (A) in
/-- Multiplication by `2`, as a continuous linear automorphism of `A`. -/
def twoSMul : A ≃L[ℝ] A where
  toFun a := (2 : ℝ) • a
  invFun a := (2⁻¹ : ℝ) • a
  map_add' := smul_add _
  map_smul' c a := smul_comm _ _ _
  left_inv a := by simp [smul_smul]
  right_inv a := by simp [smul_smul]
  continuous_toFun := continuous_const_smul _
  continuous_invFun := continuous_const_smul _

omit [CompleteSpace A] [StarRing A] [StarModule ℝ A] [ContinuousStar A] in
theorem twoSMul_mem :
    (twoSMul A).toHomeomorph.toOpenPartialHomeomorph ∈ mbGroupoid A :=
  ⟨fun k ↦ (twoSMul A).toContinuousLinearMap.contDiffMBOn k _,
    fun k ↦ (twoSMul A).symm.toContinuousLinearMap.contDiffMBOn k _⟩

/-- The chart of `U(A)` at `p`: `a ↦ 2 (p* a - 1)(p* a + 1)⁻¹`. -/
def chart (p : (unitary A : Set A)) : OpenPartialHomeomorph A A :=
  (chartAt' (A := A) ⟨p, p.2⟩).trans (twoSMul A).toHomeomorph.toOpenPartialHomeomorph

omit [StarModule ℝ A] [ContinuousStar A] in
theorem chart_apply (p : (unitary A : Set A)) (a : A) :
    chart p a = (2 : ℝ) • cay (star (p : A) * a) := rfl

omit [ContinuousStar A] in
theorem isSliceChart_chart (p : (unitary A : Set A)) :
    IsSliceChart (unitary A : Set A) (skewAdjoint.submodule ℝ A) (chart p) := by
  refine ⟨StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _
    ((mbGroupoid A).trans (chartAt'_mem _) twoSMul_mem), fun q hq ↦ ?_⟩
  have hq' : q ∈ (chartAt' (A := A) ⟨p, p.2⟩).source := hq.1
  rw [(isSliceChart (A := A) ⟨p, p.2⟩).2 q hq']
  change _ ↔ (2 : ℝ) • chartAt' (A := A) ⟨p, p.2⟩ q ∈ skewAdjoint.submodule ℝ A
  rw [Submodule.smul_mem_iff _ two_ne_zero]

omit [StarModule ℝ A] [ContinuousStar A] in
theorem mem_chart_source (p : (unitary A : Set A)) : (p : A) ∈ (chart p).source :=
  ⟨mem_chartAt'_source (A := A) ⟨p, p.2⟩, mem_univ _⟩

end UnitaryGroup

variable (A) in
/-- **The unitary group** `U(A) = {u | u* u = 1 = u u*}` of a Banach `*`-algebra. -/
def UnitaryGroup : Type u := (unitary A : Set A)

namespace UnitaryGroup

instance : Group (UnitaryGroup A) := inferInstanceAs (Group (unitary A))

instance : TopologicalSpace (UnitaryGroup A) :=
  inferInstanceAs (TopologicalSpace (unitary A : Set A))

/-- The underlying element of `A`. -/
def val (u : UnitaryGroup A) : A := Subtype.val (p := (· ∈ (unitary A : Set A))) u

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
@[simp] theorem val_mul (u v : UnitaryGroup A) : val (u * v) = val u * val v := rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
@[simp] theorem val_one : val (1 : UnitaryGroup A) = 1 := rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
@[simp] theorem val_inv (u : UnitaryGroup A) : val u⁻¹ = star (val u) := rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
theorem val_mem (u : UnitaryGroup A) : val u ∈ unitary A := u.2

/-- The charted space structure of `U(A)`, modeled on the skew-adjoint elements, by the scaled
Cayley charts. -/
instance instChartedSpace : ChartedSpace (skewAdjoint.submodule ℝ A) (UnitaryGroup A) :=
  sliceChartedSpace (X := (unitary A : Set A)) chart isSliceChart_chart mem_chart_source

instance instHasGroupoid : HasGroupoid (UnitaryGroup A) (mbGroupoid (skewAdjoint.submodule ℝ A)) :=
  sliceChartedSpace_hasGroupoid (X := (unitary A : Set A)) chart isSliceChart_chart
    mem_chart_source isClosed_skewAdjoint

omit [ContinuousStar A] in
theorem smoothMBM_val : SmoothMBM (skewAdjoint.submodule ℝ A) A (val : UnitaryGroup A → A) :=
  smoothMBM_val_slice (X := (unitary A : Set A)) chart isSliceChart_chart mem_chart_source

/-- **The unitary group of a Banach `*`-algebra is a Banach–Lie group**, modeled on the
skew-adjoint elements. -/
instance instMBLieGroup : MBLieGroup (skewAdjoint.submodule ℝ A) (UnitaryGroup A) where
  smoothMBM_mul k := by
    have hfst : ContMDiffMBOn
        (E := ModelProd (skewAdjoint.submodule ℝ A) (skewAdjoint.submodule ℝ A)) (F := A) k
        (fun p : UnitaryGroup A × UnitaryGroup A ↦ val p.1) univ :=
      (smoothMBM_val k).comp isOpen_univ isOpen_univ (smoothMBM_fst k) (mapsTo_univ _ _)
    have hsnd : ContMDiffMBOn
        (E := ModelProd (skewAdjoint.submodule ℝ A) (skewAdjoint.submodule ℝ A)) (F := A) k
        (fun p : UnitaryGroup A × UnitaryGroup A ↦ val p.2) univ :=
      (smoothMBM_val k).comp isOpen_univ isOpen_univ (smoothMBM_snd k) (mapsTo_univ _ _)
    have hpair := ContMDiffMBOn.prodMk_model isOpen_univ hfst hsnd
    have hmul : ContMDiffMBOn (E := A × A) (F := A) k (fun q : A × A ↦ q.1 * q.2) univ :=
      (contMDiffMBOn_iff_contDiffMBOn isOpen_univ).mpr
        ((contDiff_mul (𝕜 := ℝ)).contDiffOn.contDiffMBOn isOpen_univ)
    have h := hmul.comp isOpen_univ isOpen_univ hpair (mapsTo_univ _ _)
    exact contMDiffMBOn_of_val_slice (X := (unitary A : Set A)) chart isSliceChart_chart
      mem_chart_source isClosed_skewAdjoint
      (g := fun p : UnitaryGroup A × UnitaryGroup A ↦ (p.1 * p.2 : UnitaryGroup A)) isOpen_univ h
  smoothMBM_inv k := by
    have hstar : ContMDiffMBOn (E := A) (F := A) k (star : A → A) univ :=
      (contMDiffMBOn_iff_contDiffMBOn isOpen_univ).mpr
        ((starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.contDiffMBOn k univ)
    have h := hstar.comp isOpen_univ isOpen_univ (smoothMBM_val k) (mapsTo_univ _ _)
    exact contMDiffMBOn_of_val_slice (X := (unitary A : Set A)) chart isSliceChart_chart
      mem_chart_source isClosed_skewAdjoint (g := fun u : UnitaryGroup A ↦ (u⁻¹ : UnitaryGroup A))
      isOpen_univ h

/-- **The unitary group `U(H)` of a complex Hilbert space is a Banach–Lie group**, modeled on the
skew-adjoint operators. -/
theorem mbLieGroup_clm {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    MBLieGroup (skewAdjoint.submodule ℝ (H →L[ℂ] H)) (UnitaryGroup (H →L[ℂ] H)) :=
  inferInstance

end UnitaryGroup

end LocallyConvex.LieGroups
