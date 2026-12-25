/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Diffeomorphism.Circle
public import LocallyConvexManifolds.MappingSpace.VectorField

/-!
# `L(Diff(K)) ≅ V(K)^op` as Lie algebras

For a compact manifold `K` with a normalized local addition, the Lie algebra of `Diff(K)` is the
Lie algebra `V(K)` of smooth vector fields with the opposite bracket ([GN26, Example 5.4.3]).
In `LocallyConvexLieGroups.Diffeomorphism.LieAlgebra` this is the pointwise identity
`Diffeo.toField_lie`. Here `V(K)` is the Lie algebra `SmoothVectorField H K` of lc-manifolds, and
the statement is an isomorphism of Lie algebras.

## Main definitions

* `Diffeo.fieldEquiv A`: the linear equivalence `L(Diff(K)) ≃ₗ[ℝ] V(K)`, `x ↦ X`, where `X` is the
  vector field with fiber coordinates `x ∈ Γ_id`.
* `Diffeo.lieEquiv A hA`: the isomorphism of Lie algebras `L(Diff(K)) ≃ₗ⁅ℝ⁆ V(K)`, `x ↦ -X`.
* `DiffPlusCircle.fieldEquiv`, `DiffPlusCircle.lieEquiv`: the same for `Diff⁺(S¹)`.

## Main results

* `Diffeo.fieldEquiv_lie`: `x ↦ X` is an anti-isomorphism: `⁅x, y⁆ ↦ ⁅Y, X⁆`, that is,
  `L(Diff(K)) = V(K)^op`.
* `Diffeo.fieldEquivCLE`, `Diffeo.continuous_lieEquiv`, `Diffeo.continuous_lieEquiv_symm`: the
  isomorphisms are homeomorphisms, for the compact-open `C^∞` topology of `V(K)`.
* `Diffeo.continuous_lie_smoothVectorField`: `V(K)` is a topological Lie algebra.

## Implementation notes

* Mathlib has no opposite Lie algebra. Since `X ↦ -X` is an isomorphism from a Lie algebra onto
  its opposite, `V(K)^op ≅ L(Diff(K))` is stated as the isomorphism `x ↦ -X` onto `V(K)`. This is
  the map `σ̇ = -id` of [GN26, Example 5.4.3], the derived action of the left action of `Diff(K)`
  on `K`; the action itself is not used here.
* `V(K)` carries the compact-open `C^∞` topology of lc-manifolds
  (`LocallyConvexManifolds.VectorField.Topology`), and the topology of `L(Diff(K))` is that of
  the model space `Γ_id`. The two agree under `x ↦ X` (`SecSm.toVectorFieldCLE`), so the
  isomorphisms are homeomorphisms.
* The continuity of the bracket of `V(K)` is obtained from that of `L(Diff(K))`, so it is stated
  for compact `K` with a normalized local addition.

## References

* [H. Glöckner, K.-H. Neeb, *Infinite-Dimensional Lie Groups*][GN26]
-/

@[expose] public section

open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

universe u

variable {H : Type u} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
  {K : Type u} [TopologicalSpace K] [ChartedSpace H K] [MBManifold H K]

namespace LocallyConvex.LieGroups

variable [CompactSpace K] [T2Space K] (A : LocalAddition H K)

namespace Diffeo

omit [CompactSpace K] [T2Space K] in
theorem fid_apply (x : K) : fid (H := H) x = x :=
  rfl

/-- **`L(Diff(K)) ≃ₗ[ℝ] V(K)`**: an element `x` of the model space `Γ_id` of `Diff(K)` is sent to
the smooth vector field `X` with fiber coordinates `x`. -/
def fieldEquiv : MBLieGroup.LieAlg (DiffeoModel A) (Diffeo A) ≃ₗ[ℝ] SmoothVectorField H K :=
  (MBLieGroup.LieAlg.toModel (E := DiffeoModel A) (G := Diffeo A)).trans
    (SecSm.toVectorField (f := fid (H := H)) fid_apply)

theorem vec_fieldEquiv (x : MBLieGroup.LieAlg (DiffeoModel A) (Diffeo A)) (p : K) :
    (fieldEquiv A x).vec p = evalAt A p x :=
  rfl

/-- The vector field `fieldEquiv A x` is `toField A x`. -/
theorem coe_fieldEquiv (x : MBLieGroup.LieAlg (DiffeoModel A) (Diffeo A)) :
    ⇑(fieldEquiv A x) = toField A x :=
  rfl

/-- **`L(Diff(K)) = V(K)^op`** ([GN26, Example 5.4.3]): for a normalized local addition, the
identification `x ↦ X` of `L(Diff(K))` with the Lie algebra of smooth vector fields reverses the
bracket, `⁅x, y⁆ ↦ ⁅Y, X⁆`. -/
theorem fieldEquiv_lie (hA : A.IsNormalized)
    (x y : MBLieGroup.LieAlg (DiffeoModel A) (Diffeo A)) :
    fieldEquiv A ⁅x, y⁆ = ⁅fieldEquiv A y, fieldEquiv A x⁆ :=
  SmoothVectorField.ext_of_vec fun p ↦ by
    rw [SmoothVectorField.vec_lie, vec_fieldEquiv]
    exact evalAt_lie A hA x y p

/-- **`L(Diff(K)) ≅ V(K)` as Lie algebras, by `x ↦ -X`** ([GN26, Example 5.4.3]): the
isomorphism `L(Diff(K)) = V(K)^op` composed with `X ↦ -X`, an isomorphism of `V(K)^op` onto
`V(K)`. -/
def lieEquiv (hA : A.IsNormalized) :
    MBLieGroup.LieAlg (DiffeoModel A) (Diffeo A) ≃ₗ⁅ℝ⁆ SmoothVectorField H K :=
  { (fieldEquiv A).trans (LinearEquiv.neg ℝ) with
    map_lie' := fun {x y} ↦ by
      change -fieldEquiv A ⁅x, y⁆ = ⁅-fieldEquiv A x, -fieldEquiv A y⁆
      rw [fieldEquiv_lie A hA, neg_lie, lie_neg, neg_neg]
      exact lie_skew _ _ }

theorem lieEquiv_apply (hA : A.IsNormalized)
    (x : MBLieGroup.LieAlg (DiffeoModel A) (Diffeo A)) :
    lieEquiv A hA x = -fieldEquiv A x :=
  rfl

/-- **`L(Diff(K)) ≅ V(K)` as locally convex spaces**: the identification `x ↦ X` is a
homeomorphism, for the compact-open `C^∞` topology of `V(K)`. -/
def fieldEquivCLE : MBLieGroup.LieAlg (DiffeoModel A) (Diffeo A) ≃L[ℝ] SmoothVectorField H K where
  toLinearEquiv := fieldEquiv A
  continuous_toFun := (SecSm.toVectorFieldCLE (f := fid (H := H)) fid_apply).continuous
  continuous_invFun := (SecSm.toVectorFieldCLE (f := fid (H := H)) fid_apply).symm.continuous

@[simp]
theorem coe_fieldEquivCLE : ⇑(fieldEquivCLE A) = fieldEquiv A :=
  rfl

/-- The isomorphism of Lie algebras `L(Diff(K)) ≅ V(K)`, `x ↦ -X`, is continuous. -/
theorem continuous_lieEquiv (hA : A.IsNormalized) : Continuous (lieEquiv A hA) :=
  (fieldEquivCLE A).continuous.neg

/-- The inverse of the isomorphism of Lie algebras `L(Diff(K)) ≅ V(K)` is continuous. -/
theorem continuous_lieEquiv_symm (hA : A.IsNormalized) : Continuous (lieEquiv A hA).symm :=
  (fieldEquivCLE A).symm.continuous.comp continuous_neg

/-- **`V(K)` is a topological Lie algebra**, for a compact manifold `K` with a normalized local
addition: the bracket of vector fields is continuous in the compact-open `C^∞` topology. It is
the bracket of the Lie group `Diff(K)`, up to the order of the arguments. -/
theorem continuous_lie_smoothVectorField (hA : A.IsNormalized) :
    Continuous fun p : SmoothVectorField H K × SmoothVectorField H K ↦ ⁅p.1, p.2⁆ := by
  have hs : Continuous (fieldEquiv A).symm := (fieldEquivCLE A).symm.continuous
  have hc : Continuous (fieldEquiv A) := (fieldEquivCLE A).continuous
  have key : ∀ X Y : SmoothVectorField H K,
      fieldEquiv A ⁅(fieldEquiv A).symm Y, (fieldEquiv A).symm X⁆ = ⁅X, Y⁆ := fun X Y ↦ by
    rw [fieldEquiv_lie A hA, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have h0 := (MBLieGroup.LieAlg.continuous_lie (E := DiffeoModel A) (G := Diffeo A)).comp
    ((hs.comp continuous_snd).prodMk (hs.comp continuous_fst))
  exact (hc.comp h0).congr fun p ↦ key p.1 p.2

end Diffeo

namespace DiffPlusCircle

/-- **`L(Diff⁺(S¹)) ≃ₗ[ℝ] V(S¹)`**, through `L(Diff⁺(S¹)) ≅ L(Diff(S¹))`. -/
def fieldEquiv : MBLieGroup.LieAlg (DiffeoModel UnitCircle.localAddition) DiffPlusCircle ≃ₗ[ℝ]
    SmoothVectorField CircleModel UnitCircle :=
  (OpenSubgroup.lieEquiv DiffPlusCircle).toLinearEquiv.trans
    (Diffeo.fieldEquiv UnitCircle.localAddition)

/-- **`L(Diff⁺(S¹)) = V(S¹)^op`** ([GN26, Example 5.4.3]). -/
theorem fieldEquiv_lie
    (x y : MBLieGroup.LieAlg (DiffeoModel UnitCircle.localAddition) DiffPlusCircle) :
    fieldEquiv ⁅x, y⁆ = ⁅fieldEquiv y, fieldEquiv x⁆ :=
  (congrArg (Diffeo.fieldEquiv UnitCircle.localAddition)
      ((OpenSubgroup.lieEquiv DiffPlusCircle).map_lie x y)).trans
    (Diffeo.fieldEquiv_lie UnitCircle.localAddition UnitCircle.isNormalized_localAddition _ _)

/-- **`L(Diff⁺(S¹)) ≅ V(S¹)` as Lie algebras, by `x ↦ -X`** ([GN26, Example 5.4.3]). -/
def lieEquiv : MBLieGroup.LieAlg (DiffeoModel UnitCircle.localAddition) DiffPlusCircle ≃ₗ⁅ℝ⁆
    SmoothVectorField CircleModel UnitCircle :=
  (OpenSubgroup.lieEquiv DiffPlusCircle).trans
    (Diffeo.lieEquiv UnitCircle.localAddition UnitCircle.isNormalized_localAddition)

/-- The isomorphism of Lie algebras `L(Diff⁺(S¹)) ≅ V(S¹)` is continuous. -/
theorem continuous_lieEquiv : Continuous lieEquiv := by
  have h1 := Diffeo.continuous_lieEquiv UnitCircle.localAddition
    UnitCircle.isNormalized_localAddition
  have h2 := OpenSubgroup.continuous_lieEquiv (E := DiffeoModel UnitCircle.localAddition)
    DiffPlusCircle
  exact (h1.comp h2).congr fun _ ↦ rfl

/-- The inverse of the isomorphism of Lie algebras `L(Diff⁺(S¹)) ≅ V(S¹)` is continuous. -/
theorem continuous_lieEquiv_symm : Continuous lieEquiv.symm := by
  have h1 := Diffeo.continuous_lieEquiv_symm UnitCircle.localAddition
    UnitCircle.isNormalized_localAddition
  have h2 := OpenSubgroup.continuous_lieEquiv_symm (E := DiffeoModel UnitCircle.localAddition)
    DiffPlusCircle
  exact (h2.comp h1).congr fun _ ↦ rfl

end DiffPlusCircle

end LocallyConvex.LieGroups
