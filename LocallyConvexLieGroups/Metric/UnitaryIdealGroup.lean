/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitaryIdeal

/-!
# The group `U_I` of a symmetrically normed ideal

Let `I` be a symmetrically normed ideal of the C⋆-algebra `A`, with inclusion `ι : I → A`
(`Metric/UnitaryIdeal.lean`). In [Lar19, §5.3.1] the group is

  `U_I = {u ∈ U(A) : u - 1 ∈ I}`,

while `Metric/UnitaryIdeal.lean` works in the unitary group of `B = ℝ 1 + I`. This file relates
the two: through `λ + x ↦ λ 1 + ι x`, the unitaries of `B` are the `±u` with `u ∈ U_I`, and
`U_I` corresponds to the unitaries with scalar part `λ = 1`, which contain the exponentials
`e^x` of the skew-adjoint `x ∈ I`.

## Main definitions and results

* `scalarPart`: `λ + x ↦ λ`, a continuous homomorphism of algebras `ℝ 1 + I → ℝ`.
* `fst_eq_one_or_neg_one_of_mem_unitary`: the unitaries of `ℝ 1 + I` have `λ = ±1`.
* `idealUnitary ι`: the group `U_I`, as a subgroup of the unitaries of `A`.
* `IsSymmetricNormIdeal.mem_unitary_iff`: `λ + x` is unitary if and only if `λ 1 + ι x` is.
* `IsSymmetricNormIdeal.mem_idealUnitary_iff`: `U_I` is the image of the unitaries of
  `ℝ 1 + I` with `λ = 1`; `unitizationHom_eq_or_eq_neg`: every unitary of `ℝ 1 + I` is mapped
  to `U_I` or to `-U_I`.
* `IsSymmetricNormIdeal.unitizationHom_exp_skewOfIdeal`,
  `IsSymmetricNormIdeal.exists_exp_eq_one_add`: the exponential of `U(ℝ 1 + I)` at `x` is
  `e^{ι x}`, and `e^{ι x} ∈ U_I`.

With this, `IsSymmetricNormIdeal.dist_one_exp_skewOfIdeal` reads `d_I(1, e^{ι x}) = ‖x‖_I` in
`U_I`.

## Subtleties

* `idealUnitary ι` is defined as a subgroup of `U(A)`, without topology. Its Lie group
  structure and its metric are those of the unitaries of `ℝ 1 + I` with `λ = 1`; this set is
  open and closed in `U(ℝ 1 + I)` (the scalar part is continuous with values `±1`), but the
  transport of the manifold structure to `idealUnitary ι` is not formalized.
* The topology of `U_I` is the one of the norm of `I`, strictly finer than the one induced by
  `A` in general; `U_I` is not an embedded submanifold of `U(A)`.
* Whether `-1 ∈ U(ℝ 1 + I)` is in the connected component of `1` is not addressed.

## References

* [Lar19] G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their
  homogeneous spaces*, Forum Math. 31 (2019), §5.3.
-/

@[expose] public section

open Set Filter WithLp Unitization
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u v

variable {I : Type u} [NonUnitalNormedRing I] [NormedSpace ℝ I] [IsScalarTower ℝ I I]
  [SMulCommClass ℝ I I] [StarRing I] [StarModule ℝ I] [NormedStarGroup I] [CompleteSpace I]
  {A : Type v} [CStarAlgebra A]

/-! ### The scalar part -/

omit [StarRing I] [StarModule ℝ I] [NormedStarGroup I] [CompleteSpace I] in
/-- The scalar part `λ + x ↦ λ`, as a homomorphism of algebras `ℝ 1 + I → ℝ`. -/
def scalarPart : WithLp 1 (Unitization ℝ I) →ₐ[ℝ] ℝ :=
  (Unitization.fstHom ℝ I).comp (unitizationAlgEquiv (𝕜 := ℝ) (A := I) ℝ).toAlgHom

omit [StarRing I] [StarModule ℝ I] [NormedStarGroup I] [CompleteSpace I] in
@[simp] theorem scalarPart_apply (b : WithLp 1 (Unitization ℝ I)) :
    scalarPart b = (ofLp b).fst := rfl

omit [StarRing I] [StarModule ℝ I] [NormedStarGroup I] [CompleteSpace I] in
/-- The scalar part is continuous. -/
theorem continuous_scalarPart : Continuous (scalarPart (I := I)) :=
  AddMonoidHomClass.continuous_of_bound scalarPart 1 fun b ↦ by
    rw [one_mul, scalarPart_apply, unitization_norm_def]
    exact le_add_of_nonneg_right (norm_nonneg _)

omit [NormedStarGroup I] [CompleteSpace I] in
/-- **The unitaries of `ℝ 1 + I` have scalar part `±1`.** -/
theorem fst_eq_one_or_neg_one_of_mem_unitary {b : WithLp 1 (Unitization ℝ I)}
    (hb : b ∈ unitary (WithLp 1 (Unitization ℝ I))) :
    (ofLp b).fst = 1 ∨ (ofLp b).fst = -1 := by
  have h := congrArg (scalarPart (I := I)) hb.1
  rw [map_mul, map_one, scalarPart_apply, scalarPart_apply, ofLp_star, Unitization.fst_star,
    star_trivial] at h
  exact mul_self_eq_one_iff.1 h

/-- The exponential of a skew-adjoint element of `I` has scalar part `1`. -/
theorem fst_exp_skewOfIdeal (x : I) (hx : star x = -x) :
    (ofLp (UnitaryGroup.val
      (UnitaryGroup.exp (A := WithLp 1 (Unitization ℝ I)) (skewOfIdeal x hx)))).fst = 1 := by
  let _ : NormedAlgebra ℚ (WithLp 1 (Unitization ℝ I)) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h := NormedSpace.map_exp (scalarPart (I := I)) continuous_scalarPart
    (skewOfIdeal x hx : WithLp 1 (Unitization ℝ I))
  have h0 : scalarPart (skewOfIdeal x hx : WithLp 1 (Unitization ℝ I)) = 0 :=
    Unitization.fst_inr ℝ x
  rw [h0, NormedSpace.exp_zero] at h
  exact h

/-! ### The group `U_I` -/

omit [NormedSpace ℝ I] [IsScalarTower ℝ I I] [SMulCommClass ℝ I I] [StarModule ℝ I]
  [NormedStarGroup I] [CompleteSpace I] in
/-- **The group `U_I`** of the unitaries `u` of `A` with `u - 1 ∈ I` ([Lar19, §5.3.1]). -/
def idealUnitary (ι : I →⋆ₙₐ[ℝ] A) : Subgroup (unitary A) where
  carrier := {u | ∃ x, (u : A) = 1 + ι x}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro u v ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y + x * y, ?_⟩
    change (u : A) * (v : A) = _
    rw [hx, hy, map_add, map_add, map_mul]
    noncomm_ring
  inv_mem' := by
    rintro u ⟨x, hx⟩
    refine ⟨star x, ?_⟩
    change star (u : A) = _
    rw [hx, star_add, star_one, map_star]

omit [NormedStarGroup I] [CompleteSpace I] in
/-- `λ + x ↦ λ 1 + ι x` maps unitaries to unitaries. -/
theorem unitizationHom_mem_unitary (ι : I →⋆ₙₐ[ℝ] A) {b : WithLp 1 (Unitization ℝ I)}
    (hb : b ∈ unitary (WithLp 1 (Unitization ℝ I))) : unitizationHom ι b ∈ unitary A :=
  ⟨by rw [← map_star, ← map_mul, hb.1, map_one], by rw [← map_star, ← map_mul, hb.2, map_one]⟩

omit [NormedStarGroup I] [CompleteSpace I] in
/-- **The unitaries of `ℝ 1 + I` are the `±u` with `u ∈ U_I`.** -/
theorem unitizationHom_eq_or_eq_neg (ι : I →⋆ₙₐ[ℝ] A) {b : WithLp 1 (Unitization ℝ I)}
    (hb : b ∈ unitary (WithLp 1 (Unitization ℝ I))) :
    (∃ x, unitizationHom ι b = 1 + ι x) ∨ ∃ x, unitizationHom ι b = -(1 + ι x) := by
  rcases fst_eq_one_or_neg_one_of_mem_unitary hb with h1 | h1
  · exact Or.inl ⟨(ofLp b).snd, by rw [unitizationHom_apply, h1, map_one]⟩
  · refine Or.inr ⟨-(ofLp b).snd, ?_⟩
    rw [unitizationHom_apply, h1, map_neg, map_one, map_neg]
    abel

variable {ι : I →⋆ₙₐ[ℝ] A} (h : IsSymmetricNormIdeal ι)

include h in
omit [NormedStarGroup I] [CompleteSpace I] in
/-- `λ + x` is unitary in `ℝ 1 + I` if and only if `λ 1 + ι x` is unitary in `A`. -/
theorem IsSymmetricNormIdeal.mem_unitary_iff {b : WithLp 1 (Unitization ℝ I)} :
    b ∈ unitary (WithLp 1 (Unitization ℝ I)) ↔ unitizationHom ι b ∈ unitary A :=
  ⟨unitizationHom_mem_unitary ι, fun hu ↦
    ⟨h.injective_unitizationHom (by rw [map_mul, map_star, hu.1, map_one]),
      h.injective_unitizationHom (by rw [map_mul, map_star, hu.2, map_one])⟩⟩

include h in
omit [NormedStarGroup I] [CompleteSpace I] in
/-- **`U_I` is the image of the unitaries of `ℝ 1 + I` with scalar part `1`.** -/
theorem IsSymmetricNormIdeal.mem_idealUnitary_iff (u : unitary A) :
    u ∈ idealUnitary ι ↔ ∃ b ∈ unitary (WithLp 1 (Unitization ℝ I)),
      (ofLp b).fst = 1 ∧ unitizationHom ι b = u := by
  constructor
  · rintro ⟨x, hx⟩
    have e : unitizationHom ι (toLp 1 ((1 : Unitization ℝ I) + Unitization.inr x)) = u := by
      rw [unitizationHom_apply, hx]
      simp
    exact ⟨_, h.mem_unitary_iff.2 (e ▸ u.2), by simp, e⟩
  · rintro ⟨b, -, h1, hb⟩
    exact ⟨(ofLp b).snd, by rw [← hb, unitizationHom_apply, h1, map_one]⟩

include h in
/-- The exponential of the unitary group of `ℝ 1 + I` is the exponential of `A` on the
skew-adjoint elements of `I`. -/
theorem IsSymmetricNormIdeal.unitizationHom_exp_skewOfIdeal (x : I) (hx : star x = -x) :
    unitizationHom ι (UnitaryGroup.val
      (UnitaryGroup.exp (A := WithLp 1 (Unitization ℝ I)) (skewOfIdeal x hx))) =
      NormedSpace.exp (ι x) := by
  have hc : Continuous (unitizationHom ι) :=
    AddMonoidHomClass.continuous_of_bound (unitizationHom ι) 1 fun b ↦ by
      simpa using h.norm_unitizationHom_le b
  let _ : NormedAlgebra ℚ (WithLp 1 (Unitization ℝ I)) := NormedAlgebra.restrictScalars ℚ ℝ _
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have h1 := NormedSpace.map_exp (unitizationHom ι) hc
    (skewOfIdeal x hx : WithLp 1 (Unitization ℝ I))
  have h2 : unitizationHom ι (skewOfIdeal x hx : WithLp 1 (Unitization ℝ I)) = ι x := by
    rw [unitizationHom_apply]
    change algebraMap ℝ A (Unitization.inr x : Unitization ℝ I).fst + ι x = ι x
    rw [Unitization.fst_inr, map_zero, zero_add]
  rw [h2] at h1
  exact h1

include h in
/-- **`e^{ι x} ∈ U_I`** for `x ∈ I` skew-adjoint: `e^{ι x} - 1` is in the ideal. -/
theorem IsSymmetricNormIdeal.exists_exp_eq_one_add (x : I) (hx : star x = -x) :
    ∃ y, NormedSpace.exp (ι x) = 1 + ι y :=
  ⟨_, by rw [← h.unitizationHom_exp_skewOfIdeal x hx, unitizationHom_apply,
    fst_exp_skewOfIdeal x hx, map_one]⟩

end LocallyConvex.LieGroups
