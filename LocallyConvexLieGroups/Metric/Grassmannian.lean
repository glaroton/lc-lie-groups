/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitaryOrbitDistance

/-!
# The Grassmannian of a projection of a C⋆-algebra

Let `A` be a unital C⋆-algebra and `p ∈ A` a projection (`p² = p = p*`). Then `s = 2p - 1` is a
symmetry, the unitaries commuting with `p` are the centralizer `Z(s)`, and the unitary orbit of
`p` (the Grassmannian of `p`) is `U(A) / Z(s)` with `u Z(s) ↦ u p u*`; this map is
`(ι + 1)/2` with `ι` the orbit map of `s`. In terms of `p` the factor `1/2` of
`Metric/UnitaryOrbitMetric.lean` disappears: for the quotient metric of the operator norm,

* the speed of `π ∘ u` is `‖(u p u*)'‖`, for a `C¹` curve `u` of unitaries;
* `‖u p u* - v p v*‖ ≤ d(u Z(s), v Z(s))`.

## Main results

* `UnitaryGroup.symmetryOf`: the symmetry `2p - 1`, as an element of `U(A)`.
* `UnitaryGroup.mem_centralizer_symmetryOf_iff`: `Z(2p - 1)` is the group of unitaries
  commuting with `p`.
* `UnitaryGroup.orbitMap_symmetryOf_proj`: `ι(u Z(s)) = 2 u p u* - 1`.
* `UnitaryGroup.quotientMetric_velocity_proj_projection`: the speed of `π ∘ u`.
* `UnitaryGroup.ofReal_norm_conj_projection_sub_le_dist`: the bound of the distance.
* `UnitaryGroup.dist_proj_mul_exp_le_projection`,
  `UnitaryGroup.ofReal_sin_norm_le_dist_proj_mul_exp_projection`:
  `sin ‖X‖ ≤ d(π(u), π(u e^X)) ≤ ‖X‖` for `X` codiagonal (the lower bound for `‖X‖ ≤ π/2`).

## Subtleties

* Operator norm only.
* The bound compares the quotient distance with the norm distance of `A` (the chord). That the
  curves `t ↦ u e^{tX} p e^{-tX} u*`, `X` codiagonal with `‖X‖ ≤ π/2`, are short ([PR87]) is
  not proved here: that is the equality `d(π(u), π(u e^X)) = ‖X‖`, and only
  `sin ‖X‖ ≤ d ≤ ‖X‖` is.

## References

* [H. Porta, L. Recht, *Minimality of geodesics in Grassmann manifolds*][PR87]
* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.UnitaryGroup

universe u

variable {A : Type u} [CStarAlgebra A]

/-- `2p - 1` is unitary for a projection `p`. -/
theorem two_smul_sub_one_mem_unitary {p : A} (hp : IsStarProjection p) :
    (2 : ℝ) • p - 1 ∈ unitary A := by
  have hsa : star ((2 : ℝ) • p - 1) = (2 : ℝ) • p - 1 :=
    (((IsSelfAdjoint.all (2 : ℝ)).smul hp.isSelfAdjoint).sub (.one A)).star_eq
  have h2 : ((2 : ℝ) • p - 1) * ((2 : ℝ) • p - 1) = 1 := by
    have h : ((2 : ℝ) • p - 1) * ((2 : ℝ) • p - 1) = (4 : ℝ) • (p * p) - (4 : ℝ) • p + 1 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [h, hp.isIdempotentElem.eq, sub_self, zero_add]
  rw [Unitary.mem_iff, hsa]
  exact ⟨h2, h2⟩

/-- **The symmetry `2p - 1`** of a projection `p`, as an element of `U(A)`. -/
noncomputable def symmetryOf {p : A} (hp : IsStarProjection p) : UnitaryGroup A :=
  (⟨(2 : ℝ) • p - 1, two_smul_sub_one_mem_unitary hp⟩ : unitary A)

@[simp] theorem val_symmetryOf {p : A} (hp : IsStarProjection p) :
    val (symmetryOf hp) = (2 : ℝ) • p - 1 := rfl

theorem symmetryOf_mul_self {p : A} (hp : IsStarProjection p) :
    symmetryOf hp * symmetryOf hp = 1 := by
  have h := (two_smul_sub_one_mem_unitary hp).1
  have hsa : star ((2 : ℝ) • p - 1) = (2 : ℝ) • p - 1 :=
    (((IsSelfAdjoint.all (2 : ℝ)).smul hp.isSelfAdjoint).sub (.one A)).star_eq
  rw [hsa] at h
  exact Subtype.ext h

/-- `u (2p - 1) u* = 2 u p u* - 1`. -/
theorem val_mul_symmetryOf_mul_star {p : A} (hp : IsStarProjection p) (g : UnitaryGroup A) :
    val g * val (symmetryOf hp) * star (val g) = (2 : ℝ) • (val g * p * star (val g)) - 1 := by
  rw [val_symmetryOf, mul_sub, sub_mul, mul_one, Unitary.mul_star_self_of_mem (val_mem g),
    mul_smul_comm, smul_mul_assoc]

/-- The centralizer of `2p - 1` in `U(A)` is the group of unitaries commuting with `p`. -/
theorem mem_centralizer_symmetryOf_iff {p : A} (hp : IsStarProjection p) (g : UnitaryGroup A) :
    g ∈ Subgroup.centralizer {symmetryOf hp} ↔ val g * p = p * val g := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h' := congrArg val h
    rw [val_mul, val_mul, val_symmetryOf, mul_sub, sub_mul, mul_one, one_mul, sub_left_inj,
      mul_smul_comm, smul_mul_assoc] at h'
    exact smul_right_injective A (two_ne_zero (α := ℝ)) h'
  · intro h
    refine Subtype.ext ?_
    change val g * val (symmetryOf hp) = val (symmetryOf hp) * val g
    rw [val_symmetryOf, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, h]

variable {F : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- **The orbit map in terms of the projection**: `ι(u Z(s)) = 2 u p u* - 1` for `s = 2p - 1`. -/
theorem orbitMap_symmetryOf_proj {p : A} (hp : IsStarProjection p) {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F
      (Subgroup.centralizer {symmetryOf hp}) V s τ) (g : UnitaryGroup A) :
    orbitMap (symmetryOf hp) (hS.proj g) = (2 : ℝ) • (val g * p * star (val g)) - 1 :=
  val_mul_symmetryOf_mul_star hp g

/-- **The quotient metric of the Grassmannian of `p` is the ambient metric**: if
`p_t = u_t p u_t*`, the speed of `π ∘ u` in `U(A) / Z(2p - 1)` for the quotient metric of the
operator norm is `‖p'‖`. -/
theorem quotientMetric_velocity_proj_projection {p : A} (hp : IsStarProjection p) {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F
      (Subgroup.centralizer {symmetryOf hp}) V s τ)
    {γ : ℝ → UnitaryGroup A} (hγ : IsCkCurve (skewAdjoint.submodule ℝ A) 1 γ) (t : ℝ) {p' : A}
    (hd : HasDerivAt (fun r ↦ val (γ r) * p * star (val (γ r))) p' t) :
    (hS.quotientMetric (isAdInvariant.isAdInvariantOn
      (K := Subgroup.centralizer {symmetryOf hp}))).toFun (velocity F (hS.proj ∘ γ) t) =
      ‖p'‖ := by
  have hd' : HasDerivAt (fun r ↦ val (γ r) * val (symmetryOf hp) * star (val (γ r)))
      ((2 : ℝ) • p') t :=
    ((hd.const_smul (2 : ℝ)).sub_const 1).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ val_mul_symmetryOf_mul_star hp (γ r))
  rw [quotientMetric_velocity_proj_centralizer_eq (symmetryOf_mul_self hp) hS hγ t hd',
    norm_smul, Real.norm_ofNat]
  ring

/-- **The quotient distance of the Grassmannian of `p` dominates the norm distance**:
`‖u p u* - v p v*‖ ≤ d(u Z, v Z)`, with `Z` the unitaries commuting with `p`. -/
theorem ofReal_norm_conj_projection_sub_le_dist {p : A} (hp : IsStarProjection p) {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F
      (Subgroup.centralizer {symmetryOf hp}) V s τ) (g h : UnitaryGroup A) :
    ENNReal.ofReal ‖val h * p * star (val h) - val g * p * star (val g)‖ ≤
      (hS.quotientMetric (isAdInvariant.isAdInvariantOn
        (K := Subgroup.centralizer {symmetryOf hp}))).dist (hS.proj g) (hS.proj h) := by
  have key := ofReal_norm_orbitMap_sub_le_dist (symmetryOf_mul_self hp) hS (hS.proj g)
    (hS.proj h)
  rw [orbitMap_symmetryOf_proj hp hS h, orbitMap_symmetryOf_proj hp hS g] at key
  have e : (2 : ℝ) • (val h * p * star (val h)) - 1 - ((2 : ℝ) • (val g * p * star (val g)) - 1)
      = (2 : ℝ) • (val h * p * star (val h) - val g * p * star (val g)) := by
    module
  rw [e, norm_smul, Real.norm_ofNat] at key
  refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) key
  ring

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- An element codiagonal with respect to `p` (`p X + X p = X`) anticommutes with the symmetry
`2p - 1`. -/
theorem val_symmetryOf_mul_mul_star_of_codiagonal {p : A} (hp : IsStarProjection p) {X : A}
    (hX : p * X + X * p = X) :
    val (symmetryOf hp) * X * star (val (symmetryOf hp)) = -X := by
  have hsa : star ((2 : ℝ) • p - 1) = (2 : ℝ) • p - 1 :=
    (((IsSelfAdjoint.all (2 : ℝ)).smul hp.isSelfAdjoint).sub (.one A)).star_eq
  have hpp : p * p = p := hp.isIdempotentElem
  have hpXp : p * (X * p) = 0 := by
    have h := congrArg (fun z ↦ p * z) hX
    simp only [mul_add] at h
    rw [← mul_assoc, hpp] at h
    exact left_eq_add.1 h.symm
  have e : ((2 : ℝ) • p - 1) * X * ((2 : ℝ) • p - 1) =
      (4 : ℝ) • (p * (X * p)) - (2 : ℝ) • (p * X + X * p) + X := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
    module
  rw [val_symmetryOf, hsa, e, hpXp, hX, smul_zero, zero_sub]
  module

/-- **`d(π(u), π(u e^X)) ≤ ‖X‖` in the Grassmannian of `p`**, for `X` skew-adjoint and
codiagonal with respect to `p` (`p X + X p = X`). -/
theorem dist_proj_mul_exp_le_projection {p : A} (hp : IsStarProjection p) {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F
      (Subgroup.centralizer {symmetryOf hp}) V s τ) (g : UnitaryGroup A)
    {X : skewAdjoint.submodule ℝ A} (hX : p * (X : A) + X * p = X) :
    (hS.quotientMetric (isAdInvariant.isAdInvariantOn
      (K := Subgroup.centralizer {symmetryOf hp}))).dist (hS.proj g) (hS.proj (g * exp X)) ≤
      ENNReal.ofReal ‖X‖ :=
  dist_proj_mul_exp_le (symmetryOf_mul_self hp) hS g
    (val_symmetryOf_mul_mul_star_of_codiagonal hp hX)

/-- **`sin ‖X‖ ≤ d(π(u), π(u e^X))` in the Grassmannian of `p`**, for `X` skew-adjoint and
codiagonal with respect to `p`, with `‖X‖ ≤ π/2`. -/
theorem ofReal_sin_norm_le_dist_proj_mul_exp_projection {p : A} (hp : IsStarProjection p)
    {V : Set F} {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F
      (Subgroup.centralizer {symmetryOf hp}) V s τ) (g : UnitaryGroup A)
    {X : skewAdjoint.submodule ℝ A} (hX : p * (X : A) + X * p = X)
    (hπ : ‖X‖ ≤ Real.pi / 2) :
    ENNReal.ofReal (Real.sin ‖X‖) ≤
      (hS.quotientMetric (isAdInvariant.isAdInvariantOn
        (K := Subgroup.centralizer {symmetryOf hp}))).dist (hS.proj g)
        (hS.proj (g * exp X)) :=
  ofReal_sin_norm_le_dist_proj_mul_exp (symmetryOf_mul_self hp) hS g
    (val_symmetryOf_mul_mul_star_of_codiagonal hp hX) hπ

end LocallyConvex.LieGroups.UnitaryGroup
