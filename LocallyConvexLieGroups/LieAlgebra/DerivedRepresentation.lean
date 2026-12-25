/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieAlgebra.SmoothAction
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# The derived representation of a smooth representation

A smooth representation of a Lie group `G` on a locally convex space `V` is a smooth action of
`G` on `V` by linear maps. Its derived representation
([GN26, Proposition 5.2.1(iii)]) is the homomorphism of Lie algebras
`L(π) : L(G) → gl(V)`, `L(π)(x) v = T_1(g ↦ g • v) x`, into the Lie algebra of continuous linear
endomorphisms of `V`.

The space `V` is a manifold modeled on itself, and a smooth representation is stated with the
classes `DistribMulAction G V`, `SMulCommClass G ℝ V` (the action is linear) and
`SmoothMulAction E V G V` (the action `G × V → V` is smooth).

The Lie bracket of `V →L[ℝ] V` is the commutator, `LieRing.ofAssociativeRing`; Mathlib does not
make it a global instance, so a file that uses `derivedRepHom` enables it with
`attribute [local instance] LieRing.ofAssociativeRing`.

## Main definitions

* `MBLieGroup.derivedRep E x`: the continuous linear map `L(π)(x) : V →L[ℝ] V`.
* `MBLieGroup.derivedRepHom E G V`: the derived representation, a homomorphism of Lie algebras
  `L(G) →ₗ⁅ℝ⁆ (V →L[ℝ] V)`.

## Main results

* `MBLieGroup.vec_derivedVectorField_eq_neg`: the vector field `σ̇(x)` of the derived action is
  the linear vector field `v ↦ -L(π)(x) v`.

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

attribute [local instance] LieRing.ofAssociativeRing

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]

/-- On a locally convex space, as a manifold modeled on itself, the local representative of a
vector field is its fiber coordinate. -/
theorem localRep_self {Z : V → TangentBundle V V} (hZ : IsVectorField Z) (v y : V) :
    localRep ⟨chartAt V v, chart_mem_atlas V v⟩ Z y = (Z y).2 :=
  localRep_chartAt hZ y

/-- The fiber coordinate of a smooth vector field on a locally convex space is continuous. -/
theorem continuous_vec_self (X : SmoothVectorField V V) : Continuous X.vec := by
  have h : ContinuousOn (localRep ⟨chartAt V (0 : V), chart_mem_atlas V 0⟩ X) univ :=
    X.smoothMBOn_localRep _ 0
  exact (continuousOn_univ.1 h).congr fun y ↦ localRep_self X.isVectorField 0 y

variable [DistribMulAction G V] [SMulCommClass G ℝ V] [SmoothMulAction E V G V]

variable (E) in
/-- `L(π)(x) v = T_1(g ↦ g • v) x`, as a function. -/
def derivedRepFun (x : LieAlg E G) (v : V) : V :=
  dMB ((fun g : G ↦ g • v) ∘ (chartAt E (1 : G)).symm) (chartAt E (1 : G) 1, (x : E))

omit [SMulCommClass G ℝ V] in
/-- The orbit map `g ↦ g • v` in the chart at the identity is `C^1`. -/
theorem contDiffMBOn_orbit (v : V) :
    ContDiffMBOn 1 ((fun g : G ↦ g • v) ∘ (chartAt E (1 : G)).symm) (chartAt E (1 : G)).target := by
  have h := (smoothMBM_smul_const E (G := G) (F := V) v 1).contDiffMBOn_chart isOpen_univ
    (chart_mem_atlas E (1 : G)) (chart_mem_atlas V v)
  exact h.mono fun b hb ↦ ⟨hb, mem_univ _, mem_univ _⟩

omit [SMulCommClass G ℝ V] in
/-- The orbit map `g ↦ g • v` has derivative `L(π)(x) v` at the identity in the direction
`x`. -/
theorem hasDirDerivAt_orbit (x : LieAlg E G) (v : V) :
    HasDirDerivAt ((fun g : G ↦ g • v) ∘ (chartAt E (1 : G)).symm) (chartAt E (1 : G) 1) (x : E)
      (derivedRepFun E x v) :=
  (contDiffMBOn_orbit v).2.1 _ ((chartAt E (1 : G)).map_source (mem_chart_source E 1)) (x : E)

omit [SMulCommClass G ℝ V] in
theorem derivedRepFun_add_right (x : LieAlg E G) (v w : V) :
    derivedRepFun E x (v + w) = derivedRepFun E x v + derivedRepFun E x w := by
  have h := (hasDirDerivAt_orbit x v).add (hasDirDerivAt_orbit x w)
  have e : ((fun g : G ↦ g • (v + w)) ∘ (chartAt E (1 : G)).symm) = fun b ↦
      ((fun g : G ↦ g • v) ∘ (chartAt E (1 : G)).symm) b +
        ((fun g : G ↦ g • w) ∘ (chartAt E (1 : G)).symm) b :=
    funext fun b ↦ smul_add _ _ _
  unfold derivedRepFun
  rw [e]
  exact h.dMB_eq

theorem derivedRepFun_smul_right (x : LieAlg E G) (c : ℝ) (v : V) :
    derivedRepFun E x (c • v) = c • derivedRepFun E x v := by
  have h := (hasDirDerivAt_orbit x v).const_smul c
  have e : ((fun g : G ↦ g • (c • v)) ∘ (chartAt E (1 : G)).symm) = fun b ↦
      c • ((fun g : G ↦ g • v) ∘ (chartAt E (1 : G)).symm) b :=
    funext fun b ↦ smul_comm _ _ _
  unfold derivedRepFun
  rw [e]
  exact h.dMB_eq

omit [SMulCommClass G ℝ V] in
theorem derivedRepFun_add_left (x y : LieAlg E G) (v : V) :
    derivedRepFun E (x + y) v = derivedRepFun E x v + derivedRepFun E y v :=
  (contDiffMBOn_orbit v).dMB_add (chartAt E (1 : G)).open_target
    ((chartAt E (1 : G)).map_source (mem_chart_source E 1)) (x : E) (y : E)

omit [SMulCommClass G ℝ V] in
theorem derivedRepFun_smul_left (c : ℝ) (x : LieAlg E G) (v : V) :
    derivedRepFun E (c • x) v = c • derivedRepFun E x v :=
  (contDiffMBOn_orbit v).dMB_smul
    ((chartAt E (1 : G)).map_source (mem_chart_source E 1)) c (x : E)

omit [SMulCommClass G ℝ V] in
/-- **The derived action of a smooth representation is `-L(π)`**
([GN26, Proposition 5.2.1(iii)]): `σ̇(x)(v) = -L(π)(x) v`. -/
theorem vec_derivedVectorField_eq_neg (x : LieAlg E G) (v : V) :
    (derivedVectorField E x : SmoothVectorField V V).vec v = -derivedRepFun E x v := by
  have h := congrArg (fun w : TangentBundle V V ↦ (w.2 : V))
    (derivedField_eq x (smoothMBM_smul_const E (G := G) (F := V) v 1))
  have h' : (derivedVectorField E x : SmoothVectorField V V).vec v =
      dMB ((fun g : G ↦ g • v) ∘ (chartAt E (1 : G)).symm) (chartAt E (1 : G) 1, -(x : E)) := h
  have key : ∀ e : E, dMB ((fun g : G ↦ g • v) ∘ (chartAt E (1 : G)).symm)
      (chartAt E (1 : G) 1, -e) = -dMB ((fun g : G ↦ g • v) ∘ (chartAt E (1 : G)).symm)
      (chartAt E (1 : G) 1, e) := fun e ↦ by
    have := (contDiffMBOn_orbit (E := E) (G := G) v).dMB_smul
      ((chartAt E (1 : G)).map_source (mem_chart_source E 1)) (-1) e
    rwa [neg_one_smul, neg_one_smul] at this
  exact h'.trans (key x)

omit [SMulCommClass G ℝ V] in
theorem continuous_derivedRepFun (x : LieAlg E G) : Continuous (derivedRepFun E x : V → V) := by
  have h := (continuous_vec_self (derivedVectorField E x : SmoothVectorField V V)).neg
  exact h.congr fun v ↦ by
    rw [Pi.neg_apply, vec_derivedVectorField_eq_neg, neg_neg]

variable (E) in
/-- **The continuous linear map `L(π)(x)`** of a smooth representation `π` of `G` on `V`
([GN26, Proposition 5.2.1(iii)]): `L(π)(x) v = T_1(g ↦ g • v) x`. -/
def derivedRep (x : LieAlg E G) : V →L[ℝ] V where
  toFun := derivedRepFun E x
  map_add' := derivedRepFun_add_right x
  map_smul' := derivedRepFun_smul_right x
  cont := continuous_derivedRepFun x

@[simp]
theorem derivedRep_apply (x : LieAlg E G) (v : V) :
    (derivedRep E x : V →L[ℝ] V) v = dMB ((fun g : G ↦ g • v) ∘ (chartAt E (1 : G)).symm)
      (chartAt E (1 : G) 1, (x : E)) :=
  rfl

/-- The vector field `σ̇(x)` of the derived action is the linear vector field of
`-L(π)(x)`. -/
theorem vec_derivedVectorField_eq_neg_derivedRep (x : LieAlg E G) :
    (derivedVectorField E x : SmoothVectorField V V).vec = ⇑(-derivedRep E x : V →L[ℝ] V) :=
  funext fun v ↦ vec_derivedVectorField_eq_neg x v

/-- **`L(π)` preserves brackets** ([GN26, Proposition 5.2.1(iii)]):
`L(π)[x, y] = L(π)(x) L(π)(y) - L(π)(y) L(π)(x)`. -/
theorem derivedRep_lie (x y : LieAlg E G) :
    (derivedRep E ⁅x, y⁆ : V →L[ℝ] V) =
      ⁅(derivedRep E x : V →L[ℝ] V), (derivedRep E y : V →L[ℝ] V)⁆ := by
  ext v
  have hL := congrArg (fun X : SmoothVectorField V V ↦ X.vec v)
    ((derivedLieHom E G V V).map_lie x y)
  have hrep : ∀ z : LieAlg E G,
      localRep ⟨chartAt V v, chart_mem_atlas V v⟩ (derivedVectorField E z :
        SmoothVectorField V V) = ⇑(-derivedRep E z : V →L[ℝ] V) := fun z ↦
    funext fun w ↦ (localRep_self (derivedVectorField E z :
      SmoothVectorField V V).isVectorField v w).trans (vec_derivedVectorField_eq_neg z w)
  have hd : ∀ (L : V →L[ℝ] V) (a b : V), dMB (⇑L) (a, b) = L b := fun L a b ↦
    (L.hasDirDerivAt a b).dMB_eq
  have hR : (⁅(derivedVectorField E x : SmoothVectorField V V),
      (derivedVectorField E y : SmoothVectorField V V)⁆ : SmoothVectorField V V).vec v =
      (-derivedRep E y : V →L[ℝ] V) ((-derivedRep E x : V →L[ℝ] V) v) -
        (-derivedRep E x : V →L[ℝ] V) ((-derivedRep E y : V →L[ℝ] V) v) := by
    rw [SmoothVectorField.vec_lie]
    change localBracket (localRep ⟨chartAt V v, chart_mem_atlas V v⟩ _)
      (localRep ⟨chartAt V v, chart_mem_atlas V v⟩ _) v = _
    rw [hrep x, hrep y, localBracket, hd, hd]
  have hL' : -derivedRep E ⁅x, y⁆ v =
      (-derivedRep E y : V →L[ℝ] V) ((-derivedRep E x : V →L[ℝ] V) v) -
        (-derivedRep E x : V →L[ℝ] V) ((-derivedRep E y : V →L[ℝ] V) v) :=
    (vec_derivedVectorField_eq_neg ⁅x, y⁆ v).symm.trans (hL.trans hR)
  change (derivedRep E ⁅x, y⁆ : V →L[ℝ] V) v =
    (derivedRep E x : V →L[ℝ] V) ((derivedRep E y : V →L[ℝ] V) v) -
      (derivedRep E y : V →L[ℝ] V) ((derivedRep E x : V →L[ℝ] V) v)
  rw [← neg_inj, hL']
  simp only [neg_apply, map_neg, neg_neg]
  abel

variable (E G V) in
/-- **The derived representation of a smooth representation**
([GN26, Proposition 5.2.1(iii)]): the homomorphism of Lie algebras
`L(π) : L(G) → gl(V)`, `L(π)(x) v = T_1(g ↦ g • v) x`. -/
def derivedRepHom : LieAlg E G →ₗ⁅ℝ⁆ (V →L[ℝ] V) where
  toFun := derivedRep E
  map_add' x y := ContinuousLinearMap.ext fun v ↦ derivedRepFun_add_left x y v
  map_smul' c x := ContinuousLinearMap.ext fun v ↦ derivedRepFun_smul_left c x v
  map_lie' {x y} := derivedRep_lie x y

@[simp]
theorem derivedRepHom_apply (x : LieAlg E G) :
    derivedRepHom E G V x = (derivedRep E x : V →L[ℝ] V) :=
  rfl

end MBLieGroup

end LocallyConvex.LieGroups
