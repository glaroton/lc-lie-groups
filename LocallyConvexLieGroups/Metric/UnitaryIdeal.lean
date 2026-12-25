/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitarySymmetricNorm
public import Mathlib.Analysis.Normed.Algebra.UnitizationL1

/-!
# Unitary groups of symmetrically normed ideals

Let `A` be a C⋆-algebra (for instance `B(H)`) and `I` a symmetrically normed ideal of `A`
([Lar19, §5.3]): a Banach `*`-algebra with an injective `*`-homomorphism `ι : I → A` onto a
proper ideal, with `‖ι x‖ ≤ ‖x‖_I` and `‖u x u*‖_I = ‖x‖_I` for `u` unitary in `A`
(`IsSymmetricNormIdeal ι`). The classical examples are the `p`-Schatten ideals of compact
operators, `1 ≤ p < ∞`.

The unitization `B = ℝ 1 + I` with the norm `|λ| + ‖x‖_I` (Mathlib's
`WithLp 1 (Unitization ℝ I)`) is a real Banach `*`-algebra. Its skew-adjoint elements are the
skew-adjoint elements of `I`, with the norm of `I`, and its unitary group `U(B)` is a Banach–Lie
group modeled on them. It contains `U_I = {u unitary : u - 1 ∈ I}` of [Lar19, §5.3.1] as the
open subgroup of the `λ + x` with `λ = 1` (the other elements have `λ = -1`; see
`Metric/UnitaryIdealGroup.lean`).

## Main definitions

* `IsSymmetricNormIdeal ι`: symmetrically normed ideals.
* `unitizationHom ι`: the `*`-homomorphism `λ + x ↦ λ 1 + ι x` from `ℝ 1 + I` to `A`.

## Main results

* `IsSymmetricNormIdeal.isPiBall`, `IsSymmetricNormIdeal.isExpBall`: the hypotheses of
  [Lar19, Theorem 4.11] hold in `U(ℝ 1 + I)` with the norm of `I` and `R = π`.
* `IsSymmetricNormIdeal.dist_one_exp`, `IsSymmetricNormIdeal.dist_one_exp_skewOfIdeal`:
  **`d_I(1, e^x) = ‖x‖_I` for `x ∈ I` skew-adjoint with `‖x‖_I < π`** ([Lar19, §5.3.1]): one
  parameter groups are short for the bi-invariant Finsler metric of the norm of `I`.

## Implementation notes

* `StarRing`, `StarModule ℝ` and `NormedStarGroup` instances on `WithLp 1 (Unitization ℝ I)`
  are declared here; Mathlib has the normed ring structure only.
* Only one side of the ideal condition is asked (`ι x * a` is in the range of `ι`); the other
  follows by the involution.
* The statements are for an abstract symmetrically normed ideal. The Hilbert–Schmidt operators
  and the `p`-Schatten operators are instances (`Metric/UnitaryHilbertSchmidt.lean`,
  `Metric/UnitarySchatten.lean`).
* The radius `π` is not optimal ([Lar19, §5.3.1]).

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

/-! ### The involution of the unitization with the `ℓ¹` norm -/

section Star

variable {I : Type u} [NonUnitalNormedRing I] [NormedSpace ℝ I] [IsScalarTower ℝ I I]
  [SMulCommClass ℝ I I] [StarRing I] [StarModule ℝ I]

instance : StarRing (WithLp 1 (Unitization ℝ I)) where
  star b := toLp 1 (star (ofLp b))
  star_involutive b := congrArg (toLp 1) (star_star (ofLp b))
  star_mul a b := congrArg (toLp 1) (star_mul (ofLp a) (ofLp b))
  star_add a b := congrArg (toLp 1) (star_add (ofLp a) (ofLp b))

/-- The involution of `ℝ 1 + I` is `(λ + x)* = λ + x*`. -/
theorem ofLp_star (b : WithLp 1 (Unitization ℝ I)) : ofLp (star b) = star (ofLp b) := rfl

instance : StarModule ℝ (WithLp 1 (Unitization ℝ I)) where
  star_smul r b := congrArg (toLp 1) (star_smul r (ofLp b))

instance [NormedStarGroup I] : NormedStarGroup (WithLp 1 (Unitization ℝ I)) where
  norm_star_le b := by
    rw [unitization_norm_def, unitization_norm_def, ofLp_star, Unitization.fst_star,
      Unitization.snd_star, norm_star, norm_star]

end Star

/-! ### Symmetrically normed ideals -/

section Ideal

variable {I : Type u} [NonUnitalNormedRing I] [NormedSpace ℝ I] [IsScalarTower ℝ I I]
  [SMulCommClass ℝ I I] [StarRing I] [StarModule ℝ I] [NormedStarGroup I] [CompleteSpace I]
  {A : Type v} [CStarAlgebra A]

/-- **A symmetrically normed ideal** of the C⋆-algebra `A` ([Lar19, §5.3]): a Banach `*`-algebra
`I` with an injective `*`-homomorphism `ι : I → A` whose range is a proper right ideal (hence a
two-sided ideal, since it is closed under the involution), with `‖ι x‖ ≤ ‖x‖_I` and
`‖u x u*‖_I = ‖x‖_I` for `u` unitary in `A`. -/
structure IsSymmetricNormIdeal (ι : I →⋆ₙₐ[ℝ] A) : Prop where
  injective : Function.Injective ι
  ne_one : ∀ x, ι x ≠ 1
  norm_le : ∀ x, ‖ι x‖ ≤ ‖x‖
  mul_mem : ∀ (x : I) (a : A), ∃ y, ι y = ι x * a
  norm_conj : ∀ u ∈ unitary A, ∀ x y : I, ι y = u * ι x * star u → ‖y‖ = ‖x‖

/-- The `*`-homomorphism `λ + x ↦ λ 1 + ι x` from the unitization `ℝ 1 + I`, with the `ℓ¹` norm,
to `A`. -/
def unitizationHom (ι : I →⋆ₙₐ[ℝ] A) : WithLp 1 (Unitization ℝ I) →⋆ₐ[ℝ] A where
  toAlgHom := (Unitization.starLift ι).toAlgHom.comp (unitizationAlgEquiv ℝ).toAlgHom
  map_star' b := map_star (Unitization.starLift ι) (ofLp b)

omit [NormedStarGroup I] [CompleteSpace I] in
/-- The formula for `unitizationHom`. -/
theorem unitizationHom_apply (ι : I →⋆ₙₐ[ℝ] A) (b : WithLp 1 (Unitization ℝ I)) :
    unitizationHom ι b = algebraMap ℝ A (ofLp b).fst + ι (ofLp b).snd := rfl

variable {ι : I →⋆ₙₐ[ℝ] A} (h : IsSymmetricNormIdeal ι)

include h in
omit [IsScalarTower ℝ I I] [SMulCommClass ℝ I I] [StarModule ℝ I] [NormedStarGroup I]
  [CompleteSpace I] in
/-- A C⋆-algebra with a proper ideal is nontrivial. -/
theorem IsSymmetricNormIdeal.nontrivial : Nontrivial A :=
  ⟨⟨0, 1, fun h0 ↦ h.ne_one 0 (by rw [map_zero]; exact h0)⟩⟩

include h in
omit [NormedStarGroup I] [CompleteSpace I] in
/-- `λ + x ↦ λ 1 + ι x` is injective, because `1` is not in the ideal. -/
theorem IsSymmetricNormIdeal.injective_unitizationHom :
    Function.Injective (unitizationHom ι) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb ↦ ?_
  rw [unitizationHom_apply] at hb
  have h0 : (ofLp b).fst = 0 := by
    by_contra hne
    refine h.ne_one (-((ofLp b).fst⁻¹ • (ofLp b).snd)) ?_
    have h1 : ι (ofLp b).snd = -algebraMap ℝ A (ofLp b).fst := eq_neg_of_add_eq_zero_right hb
    rw [map_neg, map_smul, h1, smul_neg, neg_neg, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hne, one_smul]
  have h1 : (ofLp b).snd = 0 := by
    rw [h0, map_zero, zero_add] at hb
    exact h.injective (by rw [hb, map_zero])
  exact congrArg (toLp 1) (Unitization.ext h0 h1 : ofLp b = 0)

include h in
omit [NormedStarGroup I] [CompleteSpace I] in
/-- `‖λ 1 + ι x‖ ≤ |λ| + ‖x‖_I`. -/
theorem IsSymmetricNormIdeal.norm_unitizationHom_le (b : WithLp 1 (Unitization ℝ I)) :
    ‖unitizationHom ι b‖ ≤ ‖b‖ := by
  have := h.nontrivial
  rw [unitizationHom_apply, unitization_norm_def]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h.norm_le _))
  rw [Algebra.algebraMap_eq_smul_one, norm_smul, CStarRing.norm_one, mul_one]

include h in
omit [NormedStarGroup I] [CompleteSpace I] in
/-- `ℝ 1 + I` is inverse closed in `A`: if `λ 1 + ι x` is invertible in `A`, then `λ ≠ 0` and
the inverse is `λ⁻¹ - λ⁻¹ x (λ + x)⁻¹`. -/
theorem IsSymmetricNormIdeal.isUnit_of_unitizationHom {b : WithLp 1 (Unitization ℝ I)}
    (hb : IsUnit (unitizationHom ι b)) : IsUnit b := by
  obtain ⟨w, hw⟩ := hb
  have hfst : (ofLp b).fst ≠ 0 := fun h0 ↦ by
    obtain ⟨y, hy⟩ := h.mul_mem (ofLp b).snd ↑w⁻¹
    refine h.ne_one y ?_
    rw [hy, ← Units.mul_inv w, hw, unitizationHom_apply, h0, map_zero, zero_add]
  set l := (ofLp b).fst with hl
  obtain ⟨y, hy⟩ := h.mul_mem (ofLp b).snd ↑w⁻¹
  set b' : WithLp 1 (Unitization ℝ I) := toLp 1 (Unitization.inl l⁻¹ + Unitization.inr (-l⁻¹ • y))
  have hb' : unitizationHom ι b' = ↑w⁻¹ := by
    have e : unitizationHom ι b' = algebraMap ℝ A l⁻¹ + ι (-l⁻¹ • y) := by
      rw [unitizationHom_apply]
      simp [b']
    have hx : ι (ofLp b).snd = w - algebraMap ℝ A l := by
      rw [hw, unitizationHom_apply]; abel
    rw [e, map_smul, hy, hx, sub_mul, Units.mul_inv]
    simp only [Algebra.algebraMap_eq_smul_one, smul_sub, smul_mul_assoc, one_mul, smul_smul,
      neg_mul, inv_mul_cancel₀ hfst]
    module
  have hinj := h.injective_unitizationHom
  refine ⟨⟨b, b', hinj ?_, hinj ?_⟩, rfl⟩
  · rw [map_mul, hb', ← hw, Units.mul_inv, map_one]
  · rw [map_mul, hb', ← hw, Units.inv_mul, map_one]

include h in
/-- **The ball of radius `π` in the Lie algebra of the unitary group of `ℝ 1 + I`.** -/
theorem IsSymmetricNormIdeal.isPiBall :
    UnitaryGroup.IsPiBall (WithLp 1 (Unitization ℝ I)) :=
  UnitaryGroup.isPiBall_of_starAlgHom (unitizationHom ι) h.injective_unitizationHom
    h.norm_unitizationHom_le fun _ ↦ h.isUnit_of_unitizationHom

omit [NormedStarGroup I] [CompleteSpace I] in
/-- A skew-adjoint element of `ℝ 1 + I` is in `I`. -/
theorem fst_eq_zero_of_mem_skewAdjoint {X : WithLp 1 (Unitization ℝ I)}
    (hX : X ∈ skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ I))) : (ofLp X).fst = 0 := by
  have h1 : star X = -X := hX
  have h2 := congrArg (fun b : WithLp 1 (Unitization ℝ I) ↦ (ofLp b).fst) h1
  change (ofLp X).fst = -(ofLp X).fst at h2
  linarith

omit [StarRing I] [StarModule ℝ I] [NormedStarGroup I] [CompleteSpace I] in
/-- On `I`, the `ℓ¹` norm of `ℝ 1 + I` is the norm of `I`. -/
theorem norm_eq_norm_snd {b : WithLp 1 (Unitization ℝ I)} (hb : (ofLp b).fst = 0) :
    ‖b‖ = ‖(ofLp b).snd‖ := by
  rw [unitization_norm_def, hb, norm_zero, zero_add]

include h in
omit [NormedStarGroup I] [CompleteSpace I] in
/-- The norm of `ℝ 1 + I` is invariant under conjugation by the unitaries of `ℝ 1 + I`, on the
skew-adjoint elements. -/
theorem IsSymmetricNormIdeal.norm_conj_unitization
    (u : UnitaryGroup (WithLp 1 (Unitization ℝ I)))
    (X : skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ I))) :
    ‖UnitaryGroup.val u * (X : WithLp 1 (Unitization ℝ I)) * star (UnitaryGroup.val u)‖ =
      ‖(X : WithLp 1 (Unitization ℝ I))‖ := by
  set v := UnitaryGroup.val u
  have hv : v ∈ unitary (WithLp 1 (Unitization ℝ I)) := UnitaryGroup.val_mem u
  have h0 := fst_eq_zero_of_mem_skewAdjoint X.2
  have hW : (ofLp (v * (X : WithLp 1 (Unitization ℝ I)) * star v)).fst = 0 := by
    change (ofLp v * ofLp (X : WithLp 1 (Unitization ℝ I)) * ofLp (star v)).fst = 0
    rw [Unitization.fst_mul, Unitization.fst_mul, h0, mul_zero, zero_mul]
  rw [norm_eq_norm_snd hW, norm_eq_norm_snd h0]
  have hι : ∀ b : WithLp 1 (Unitization ℝ I), (ofLp b).fst = 0 →
      ι (ofLp b).snd = unitizationHom ι b := fun b hb ↦ by
    rw [unitizationHom_apply, hb, map_zero, zero_add]
  refine h.norm_conj (unitizationHom ι v) ?_ _ _ ?_
  · rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, Unitary.star_mul_self_of_mem hv,
      Unitary.mul_star_self_of_mem hv, map_one]
    exact ⟨rfl, rfl⟩
  · rw [hι _ hW, hι _ h0, map_mul, map_mul, map_star]

/-- The skew-adjoint elements of `I`, as elements of the Lie algebra of the unitary group of
`ℝ 1 + I`. -/
def skewOfIdeal (x : I) (hx : star x = -x) :
    skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ I)) :=
  ⟨toLp 1 (Unitization.inr x), by
    change toLp 1 (star (Unitization.inr x : Unitization ℝ I)) = -toLp 1 (Unitization.inr x)
    rw [← Unitization.inr_star, hx, Unitization.inr_neg]
    rfl⟩

omit [NormedStarGroup I] [CompleteSpace I] in
/-- The norm of `skewOfIdeal x` is the norm of `x` in `I`. -/
theorem norm_skewOfIdeal (x : I) (hx : star x = -x) : ‖skewOfIdeal x hx‖ = ‖x‖ :=
  unitization_norm_inr x

include h in
/-- **[Lar19, Theorem 4.11] applies to the unitary group of a symmetrically normed ideal, with
`R = π`** ([Lar19, §5.3.1]). -/
theorem IsSymmetricNormIdeal.isExpBall :
    MBLieGroup.IsExpBall (skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ I)))
      (MBLieGroup.normFinsler _) UnitaryGroup.exp h.isPiBall.log Real.pi :=
  h.isPiBall.isExpBall

include h in
/-- **One-parameter groups are short in the unitary group of a symmetrically normed ideal**
([Lar19, §5.3.1]): for `X` skew-adjoint in `ℝ 1 + I` (hence in `I`) with `‖X‖_I < π`, the
distance from `1` to `e^X` for the bi-invariant Finsler metric of the norm of `I` is `‖X‖_I`. -/
theorem IsSymmetricNormIdeal.dist_one_exp
    {X : skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ I))} (hX : ‖X‖ < Real.pi) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler
      (skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ I))))).dist 1 (UnitaryGroup.exp X) =
      ENNReal.ofReal ‖X‖ :=
  h.isPiBall.dist_one_exp h.norm_conj_unitization hX

include h in
/-- [Lar19, §5.3.1] for `x ∈ I` skew-adjoint with `‖x‖_I < π`: `d_I(1, e^x) = ‖x‖_I`. -/
theorem IsSymmetricNormIdeal.dist_one_exp_skewOfIdeal {x : I} (hx : star x = -x)
    (hπ : ‖x‖ < Real.pi) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler
      (skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ I))))).dist 1
        (UnitaryGroup.exp (A := WithLp 1 (Unitization ℝ I)) (skewOfIdeal x hx)) =
      ENNReal.ofReal ‖x‖ := by
  have e : ‖skewOfIdeal x hx‖ = ‖x‖ := norm_skewOfIdeal x hx
  have h1 := h.dist_one_exp (X := skewOfIdeal x hx) (e.le.trans_lt hπ)
  rw [e] at h1
  exact h1

end Ideal

end LocallyConvex.LieGroups
