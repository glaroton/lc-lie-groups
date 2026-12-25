/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitaryIdeal
public import LocallyConvexLieGroups.Metric.OpenSubgroup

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

* `unitaryOne I`: the unitaries of `ℝ 1 + I` with `λ = 1`, an open subgroup of `U(ℝ 1 + I)`,
  hence a Banach–Lie group modeled on the skew-adjoint elements of `I`
  (`OpenSubgroup.instMBLieGroup`).
* `IsSymmetricNormIdeal.idealUnitaryEquiv`: **the isomorphism of groups between `unitaryOne I`
  and `U_I`.**
* `IsSymmetricNormIdeal.dist_one_expOne`: **`d_I(1, e^x) = ‖x‖_I` in the Banach–Lie group
  `U_I`**, for `x ∈ I` skew-adjoint with `‖x‖_I < π` ([Lar19, §5.3.1]).

## Subtleties

* `idealUnitary ι` is a subgroup of `U(A)`, and it carries no topology of its own here: the
  Banach–Lie group is `unitaryOne I`, and `idealUnitaryEquiv` is an isomorphism of abstract
  groups. The topology of `U_I` is the one of the norm of `I`, strictly finer than the one
  induced by `A` in general; `U_I` is not an embedded submanifold of `U(A)`.
* The distance of `unitaryOne I` is the restriction of the distance of `U(ℝ 1 + I)`
  (`MBLieGroup.dist_val_openSubgroup`): the two components `λ = ±1` are at infinite distance.
* Whether `unitaryOne I` is connected is not addressed.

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

/-! ### `U_I` as a Banach–Lie group -/

variable (I) in
/-- **The unitaries of `ℝ 1 + I` with scalar part `1`**, an open subgroup of the unitary group
of `ℝ 1 + I`. It is a Banach–Lie group modeled on the skew-adjoint elements of `I`. -/
def unitaryOne : OpenSubgroup (UnitaryGroup (WithLp 1 (Unitization ℝ I))) where
  carrier := {u | (ofLp (UnitaryGroup.val u)).fst = 1}
  one_mem' := Unitization.fst_one
  mul_mem' {u v} hu hv := by
    change scalarPart (UnitaryGroup.val (u * v)) = 1
    rw [UnitaryGroup.val_mul, map_mul]
    change (ofLp (UnitaryGroup.val u)).fst * (ofLp (UnitaryGroup.val v)).fst = 1
    rw [hu, hv, mul_one]
  inv_mem' {u} hu := by
    change (ofLp (UnitaryGroup.val u⁻¹)).fst = 1
    rw [UnitaryGroup.val_inv, ofLp_star, Unitization.fst_star, star_trivial]
    exact hu
  isOpen' := by
    have hc : Continuous fun u : UnitaryGroup (WithLp 1 (Unitization ℝ I)) ↦
        scalarPart (UnitaryGroup.val u) := continuous_scalarPart.comp continuous_subtype_val
    convert (isOpen_Ioi (a := (0 : ℝ))).preimage hc using 1
    ext u
    constructor
    · intro hu
      change 0 < (ofLp (UnitaryGroup.val u)).fst
      rw [show (ofLp (UnitaryGroup.val u)).fst = 1 from hu]
      exact one_pos
    · intro hu
      rcases fst_eq_one_or_neg_one_of_mem_unitary (UnitaryGroup.val_mem u) with h1 | h1
      · exact h1
      · have h0 : 0 < (ofLp (UnitaryGroup.val u)).fst := hu
        rw [h1] at h0
        linarith

omit [NormedStarGroup I] [CompleteSpace I] in
/-- Membership in the group of unitaries with scalar part `1`. -/
theorem mem_unitaryOne {u : UnitaryGroup (WithLp 1 (Unitization ℝ I))} :
    u ∈ unitaryOne I ↔ (ofLp (UnitaryGroup.val u)).fst = 1 := Iff.rfl

/-- The exponential of a skew-adjoint element of `I`, in the group of unitaries of `ℝ 1 + I`
with scalar part `1`. -/
def expOne (x : I) (hx : star x = -x) : unitaryOne I :=
  ⟨UnitaryGroup.exp (A := WithLp 1 (Unitization ℝ I)) (skewOfIdeal x hx),
    fst_exp_skewOfIdeal x hx⟩

/-- `λ + x ↦ λ 1 + ι x` on the unitaries with scalar part `1`, with values in `U_I`. -/
def unitaryOneHom (ι : I →⋆ₙₐ[ℝ] A) : unitaryOne I →* idealUnitary ι where
  toFun u := ⟨⟨unitizationHom ι (UnitaryGroup.val u.1),
      unitizationHom_mem_unitary ι (UnitaryGroup.val_mem u.1)⟩,
    ⟨(ofLp (UnitaryGroup.val u.1)).snd, by
      change unitizationHom ι (UnitaryGroup.val u.1) = _
      rw [unitizationHom_apply, mem_unitaryOne.1 u.2, map_one]⟩⟩
  map_one' := Subtype.ext (Subtype.ext (map_one (unitizationHom ι)))
  map_mul' u v := Subtype.ext (Subtype.ext
    (map_mul (unitizationHom ι) (UnitaryGroup.val u.1) (UnitaryGroup.val v.1)))

omit [NormedStarGroup I] [CompleteSpace I] in
/-- The underlying element of `A`. -/
@[simp] theorem coe_unitaryOneHom (ι : I →⋆ₙₐ[ℝ] A) (u : unitaryOne I) :
    ((unitaryOneHom ι u : unitary A) : A) = unitizationHom ι (UnitaryGroup.val u.1) := rfl

include h in
omit [NormedStarGroup I] [CompleteSpace I] in
/-- `λ + x ↦ λ 1 + ι x` is a bijection from the unitaries with scalar part `1` onto `U_I`. -/
theorem IsSymmetricNormIdeal.bijective_unitaryOneHom :
    Function.Bijective (unitaryOneHom (I := I) ι) := by
  constructor
  · intro u v huv
    have h1 : unitizationHom ι (UnitaryGroup.val u.1) = unitizationHom ι (UnitaryGroup.val v.1) :=
      congrArg (fun w : idealUnitary ι ↦ ((w : unitary A) : A)) huv
    exact Subtype.ext (Subtype.ext (h.injective_unitizationHom h1))
  · intro w
    obtain ⟨b, hb, h1, hbw⟩ := (h.mem_idealUnitary_iff (w : unitary A)).1 w.2
    exact ⟨⟨⟨b, hb⟩, h1⟩, Subtype.ext (Subtype.ext hbw)⟩

/-- **`U_I` is the group of unitaries of `ℝ 1 + I` with scalar part `1`**, an open subgroup
of the Banach–Lie group `U(ℝ 1 + I)`: the isomorphism of groups. -/
def IsSymmetricNormIdeal.idealUnitaryEquiv : unitaryOne I ≃* idealUnitary ι :=
  MulEquiv.ofBijective (unitaryOneHom ι) h.bijective_unitaryOneHom

include h in
/-- Under the identification with `U_I`, the exponential of the Lie group is `e^{ι x}`. -/
theorem IsSymmetricNormIdeal.coe_idealUnitaryEquiv_expOne (x : I) (hx : star x = -x) :
    ((h.idealUnitaryEquiv (expOne x hx) : unitary A) : A) = NormedSpace.exp (ι x) :=
  h.unitizationHom_exp_skewOfIdeal x hx

include h in
/-- **One-parameter groups are short in `U_I`** ([Lar19, §5.3.1]): for `x ∈ I` skew-adjoint
with `‖x‖_I < π`, the distance from `1` to `e^x` in the Banach–Lie group `U_I`, for the left
invariant Finsler metric of the norm of `I`, is `‖x‖_I`. -/
theorem IsSymmetricNormIdeal.dist_one_expOne {x : I} (hx : star x = -x)
    (hπ : ‖x‖ < Real.pi) :
    (MBLieGroup.leftFinsler (G := unitaryOne I) (MBLieGroup.normFinsler
      (skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ I))))).dist 1 (expOne x hx) =
      ENNReal.ofReal ‖x‖ := by
  rw [← MBLieGroup.dist_val_openSubgroup]
  exact h.dist_one_exp_skewOfIdeal hx hπ

end LocallyConvex.LieGroups
