/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.ForMathlib.PolarDecomposition
public import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-!
# Strict contractions are means of unitaries

In a unital C⋆-algebra, an element `x` with `‖x‖ < 1 - 2/n` is the mean of `n` unitaries
(`CStarAlgebra.exists_sum_unitary_eq_nsmul`). This is the quantitative form, due to Kadison
and Pedersen [KP85, Theorem 1], of the Russo–Dye theorem: the open unit ball is contained in
the convex hull of the unitaries.

The proof is elementary. A self-adjoint contraction `a` is the mean of the unitaries
`a ± i √(1 - a²)`; by the polar decomposition, an invertible element of norm at most `2` is
the sum of two unitaries; hence `u + y` is the sum of two unitaries for `u` unitary and
`‖y‖ < 1`. By induction, `1 + k y` is the sum of `k + 1` unitaries, and one takes
`y = ((k + 1) x - 1) / k`.

## References

* [KP85] R. V. Kadison, G. K. Pedersen, *Means and convex combinations of unitary operators*,
  Math. Scand. 57 (1985), 249–266.
-/

@[expose] public section

open scoped ComplexStarModule
open Complex

namespace CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A self-adjoint contraction is the mean of two unitaries, `a ± i √(1 - a²)`. -/
theorem exists_unitary_add_eq_two_smul {a : A} (ha : IsSelfAdjoint a) (hn : ‖a‖ ≤ 1) :
    ∃ w₁ ∈ unitary A, ∃ w₂ ∈ unitary A, w₁ + w₂ = (2 : ℝ) • a := by
  have h := ha.self_add_I_smul_cfcSqrt_sub_sq_mem_unitary a hn
  refine ⟨_, h, _, Unitary.star_mem h, ?_⟩
  have hs : star (CFC.sqrt (1 - a ^ 2)) = CFC.sqrt (1 - a ^ 2) :=
    (CFC.sqrt_nonneg (1 - a ^ 2)).isSelfAdjoint.star_eq
  rw [star_add, ha.star_eq, star_smul, hs, Complex.star_def, Complex.conj_I, neg_smul, two_smul]
  abel

/-- An invertible element of norm at most `2` is the sum of two unitaries. -/
theorem exists_unitary_add_eq_of_isUnit {z : A} (hz : IsUnit z) (hn : ‖z‖ ≤ 2) :
    ∃ u₁ ∈ unitary A, ∃ u₂ ∈ unitary A, u₁ + u₂ = z := by
  set q := CFC.sqrt (star z * z) with hq
  have hq0 : 0 ≤ q := CFC.sqrt_nonneg _
  have hqn : ‖q‖ = ‖z‖ := by
    have h := CStarRing.norm_star_mul_self (x := q)
    rw [hq0.isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg z),
      CStarRing.norm_star_mul_self] at h
    exact ((mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h).symm
  obtain ⟨w₁, h1, w₂, h2, hw⟩ := exists_unitary_add_eq_two_smul (a := (2⁻¹ : ℝ) • q)
    ((IsSelfAdjoint.all (2⁻¹ : ℝ)).smul hq0.isSelfAdjoint) (by
      rw [norm_smul, hqn, Real.norm_of_nonneg (by norm_num)]
      linarith)
  have hv := polarUnitary_mem_unitary hz
  refine ⟨polarUnitary z * w₁, mul_mem hv h1, polarUnitary z * w₂, mul_mem hv h2, ?_⟩
  rw [← mul_add, hw, smul_smul, (by norm_num : (2 : ℝ) * 2⁻¹ = 1), one_smul,
    polarUnitary_mul_sqrt hz]

variable [Nontrivial A]

/-- If `u` is unitary and `‖y‖ < 1`, then `u + y` is the sum of two unitaries. -/
theorem exists_unitary_add_eq_unitary_add {u y : A} (hu : u ∈ unitary A) (hy : ‖y‖ < 1) :
    ∃ u₁ ∈ unitary A, ∃ u₂ ∈ unitary A, u₁ + u₂ = u + y := by
  have hn : ‖star u * y‖ < 1 := by
    rwa [CStarRing.norm_coe_unitary_mul ⟨star u, Unitary.star_mem hu⟩]
  have h1 : IsUnit (1 + star u * y) := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -(star u * y)) (by rwa [norm_neg])
    rwa [sub_neg_eq_add] at h
  have e : u + y = u * (1 + star u * y) := by
    rw [mul_add, mul_one, ← mul_assoc, Unitary.mul_star_self_of_mem hu, one_mul]
  have h2 : IsUnit (u + y) := by
    rw [e]
    exact (Unitary.toUnits ⟨u, hu⟩).isUnit.mul h1
  refine exists_unitary_add_eq_of_isUnit h2 ((norm_add_le _ _).trans ?_)
  rw [CStarRing.norm_of_mem_unitary hu]
  linarith

/-- `v + k y` is the sum of `k + 1` unitaries, for `v` unitary and `‖y‖ < 1`. -/
theorem exists_sum_unitary_eq_unitary_add_nsmul {y : A} (hy : ‖y‖ < 1) (k : ℕ) :
    ∀ v ∈ unitary A, ∃ u : Fin (k + 1) → A, (∀ i, u i ∈ unitary A) ∧
      ∑ i, u i = v + (k : ℝ) • y := by
  induction k with
  | zero => exact fun v hv ↦ ⟨fun _ ↦ v, fun _ ↦ hv, by simp⟩
  | succ k ih =>
    intro v hv
    obtain ⟨u₁, h1, u₂, h2, h12⟩ := exists_unitary_add_eq_unitary_add hv hy
    obtain ⟨u, hu, hsum⟩ := ih u₂ h2
    refine ⟨Fin.cons u₁ u, fun i ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using h1
      · simpa using hu j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hsum, ← add_assoc, h12]
      push_cast
      rw [add_smul, one_smul]
      abel

/-- **A strict contraction is a mean of unitaries** (Russo–Dye theorem, in the form of
Kadison–Pedersen [KP85, Theorem 1]): if `‖x‖ < 1 - 2/n`, then `x` is the mean of `n` unitaries. -/
theorem exists_sum_unitary_eq_nsmul {x : A} {k : ℕ} (hk : 0 < k)
    (hx : ‖x‖ < 1 - 2 / ((k : ℝ) + 1)) :
    ∃ u : Fin (k + 1) → A, (∀ i, u i ∈ unitary A) ∧ ∑ i, u i = ((k : ℝ) + 1) • x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set y : A := (k : ℝ)⁻¹ • (((k : ℝ) + 1) • x - 1) with hy
  have hyn : ‖y‖ < 1 := by
    rw [hy, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hk', mul_one]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), CStarRing.norm_one]
    have h1 : ((k : ℝ) + 1) * ‖x‖ < ((k : ℝ) + 1) * (1 - 2 / ((k : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left hx (by positivity)
    have h2 : ((k : ℝ) + 1) * (1 - 2 / ((k : ℝ) + 1)) = k - 1 := by
      field_simp
      ring
    linarith
  obtain ⟨u, hu, hsum⟩ := exists_sum_unitary_eq_unitary_add_nsmul hyn k 1 (one_mem _)
  refine ⟨u, hu, ?_⟩
  rw [hsum, hy, smul_smul, mul_inv_cancel₀ hk'.ne', one_smul]
  abel

end CStarAlgebra
