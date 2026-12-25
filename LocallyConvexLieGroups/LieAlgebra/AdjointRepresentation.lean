/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieAlgebra.AdjointAction
public import LocallyConvexLieGroups.LieAlgebra.DerivedRepresentation

/-!
# The adjoint representation is smooth, and `L(Ad) = ad`

The adjoint representation `Ad : G → Aut(L(G))` is a smooth representation of the Lie group `G`
on the locally convex space `L(G)`: the action `G × L(G) → L(G)`, `(g, y) ↦ Ad(g) y`, is linear
and smooth. Its derived representation is the adjoint representation of the Lie algebra:
`L(Ad)(x) y = [x, y]` ([Bel06, Definition 2.10, Theorem 2.12]; see also
[GN26, Proposition 5.2.5, Proposition 5.2.1(iii)]). The derivative itself is
`MBLieGroup.dMB_Ad`; here it is read as a statement on the derived representation.

## Main definitions

* The instances `DistribMulAction G (LieAlg E G)`, `SMulCommClass G ℝ (LieAlg E G)` and
  `SmoothMulAction E (LieAlg E G) G (LieAlg E G)`: `g • y = Ad(g) y` is a smooth representation.

## Main results

* `MBLieGroup.derivedRep_Ad`: **`L(Ad) = ad`**, `L(Ad)(x) y = [x, y]`.
* `MBLieGroup.vec_derivedVectorField_Ad`: the vector field of the derived action of `Ad` is
  `y ↦ -[x, y]`.

## References

* [D. Beltiță, *Smooth Homogeneous Structures in Operator Theory*][Bel06]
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

/-- **The adjoint action** of `G` on `L(G)`: `g • y = Ad(g) y`. -/
instance : DistribMulAction G (LieAlg E G) where
  smul g y := Ad E g y
  one_smul y := by
    change Ad E (1 : G) y = y
    rw [Ad_one]
    rfl
  mul_smul g h y := by
    change Ad E (g * h) y = Ad E g (Ad E h y)
    rw [Ad_mul]
    rfl
  smul_zero g := (Ad E g).map_zero
  smul_add g y z := (Ad E g).map_add y z

theorem smul_eq_Ad (g : G) (y : LieAlg E G) : g • y = Ad E g y :=
  rfl

instance : SMulCommClass G ℝ (LieAlg E G) :=
  ⟨fun g c y ↦ (Ad E g).map_smul c y⟩

/-- **The adjoint representation is smooth**: `G × L(G) → L(G)`, `(g, y) ↦ Ad(g) y`, is
smooth. -/
instance : SmoothMulAction E (LieAlg E G) G (LieAlg E G) :=
  ⟨smoothMBM_AdAction (E := E) (G := G)⟩

/-- **`L(Ad) = ad`**: the derived representation of the adjoint representation of `G` is the
adjoint representation of `L(G)`, `L(Ad)(x) y = [x, y]` ([Bel06, Definition 2.10, Theorem 2.12],
where this defines the bracket; see also [GN26, Proposition 5.2.5]). -/
theorem derivedRep_Ad (x y : LieAlg E G) :
    (derivedRep E x : LieAlg E G →L[ℝ] LieAlg E G) y = ⁅x, y⁆ :=
  dMB_Ad x y

/-- The derived representation of `Ad`, as a homomorphism of Lie algebras, is `ad`. -/
theorem derivedRepHom_Ad (x y : LieAlg E G) :
    derivedRepHom E G (LieAlg E G) x y = ⁅x, y⁆ :=
  derivedRep_Ad x y

/-- The vector field of the derived action of `Ad` on `L(G)` is the linear field
`y ↦ -[x, y]`. -/
theorem vec_derivedVectorField_Ad (x y : LieAlg E G) :
    (derivedVectorField E x : SmoothVectorField (LieAlg E G) (LieAlg E G)).vec y = -⁅x, y⁆ :=
  (vec_derivedVectorField_eq_neg x y).trans (congrArg Neg.neg (derivedRep_Ad x y))

end MBLieGroup

end LocallyConvex.LieGroups
