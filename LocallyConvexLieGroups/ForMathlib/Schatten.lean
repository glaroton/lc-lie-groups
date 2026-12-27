/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.ForMathlib.MeanUnitaries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# The Schatten ideals of a Hilbert space

Mathlib has neither singular values of operators in infinite dimension nor Schatten classes
(for the singular values see `ForMathlib/SingularValues.lean`). This file
builds the `p`-Schatten operators `B_p(H)` of a complex Hilbert space, `1 ≤ p < ∞`, without
singular values, from the variational formula

  `‖T‖_p = sup (∑ᵢ |⟨fᵢ, T eᵢ⟩|ᵖ)^{1/p}`,

the supremum over the pairs of finite orthonormal families `(eᵢ)`, `(fᵢ)` of the same length
([Sim15, Proposition 3.6.5] for `p = 1` and [Sim15, Proposition 3.7.2] for `1 < p < ∞`, where
the families are infinite; the suprema agree, since the sums have nonnegative terms).

## Main definitions and results

* `schattenENorm p T`: the `p`-Schatten norm of `T`, in `[0, ∞]`.
* `schattenENorm_add_le` (Minkowski), `schattenENorm_star`, `schattenENorm_unitary_mul`,
  `schattenENorm_mul_unitary`, `nnnorm_le_schattenENorm` (`‖T‖ ≤ ‖T‖_p`).
* `schattenENorm_mul_le`, `schattenENorm_mul_le'`: the ideal property
  `‖S T‖_p ≤ ‖S‖ ‖T‖_p`, `‖T S‖_p ≤ ‖S‖ ‖T‖_p`, with constant `1`. A strict contraction is a
  mean of unitaries (`CStarAlgebra.exists_sum_unitary_eq_nsmul`), and the norm is unitarily
  invariant and convex.
* `schattenENorm_le_of_tendsto`: lower semicontinuity for the operator norm.
* `schattenENorm_one`: the identity of an infinite-dimensional space has infinite norm.
* `Schatten H p`: the operators of finite `p`-Schatten norm, a Banach `*`-algebra (without
  unit) for the `p`-Schatten norm; `Schatten.opNorm_le`, `Schatten.incl`.

## Subtleties

* The identification of `schattenENorm p T` with `(∑ sₙ(T)ᵖ)^{1/p}`, where `sₙ(T)` are the
  singular values ([Sim15, Propositions 3.6.5 and 3.7.2]), is
  `schattenENorm_eq_rpow_tsum_singularValue` in `ForMathlib/SchattenSingular.lean`; that the
  operators of `B_p(H)` are compact is `Schatten.isCompactOperator` there. Neither is used in
  this file.
* For `p < 1` the formula does not give the Schatten quasi-norm; `1 ≤ p` is assumed where
  convexity is used.
* `Schatten H p` is a star subalgebra over the reals, since the star is conjugate linear, and
  a complex normed space (`Schatten.instNormedSpaceComplex`). The real module structure
  obtained by restriction of scalars from the complex one is equal to that of the subalgebra
  by `rfl`, but not at the reducible transparency used to compare instances: `rw` and `simp`
  may fail to identify them.

## References

* [Sim15] B. Simon, *Operator Theory. A Comprehensive Course in Analysis, Part 4*, Amer. Math.
  Soc., 2015, §3.6 and §3.7.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace

noncomputable section

namespace LocallyConvex.LieGroups

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `(∑ᵢ |⟨fᵢ, T eᵢ⟩|ᵖ)^{1/p}` for finite families `e`, `f`. -/
def schattenSum (p : ℝ) (T : H →L[ℂ] H) {n : ℕ} (e f : Fin n → H) : ℝ≥0∞ :=
  (∑ i, (‖⟪f i, T (e i)⟫_ℂ‖₊ : ℝ≥0∞) ^ p) ^ (1 / p)

/-- **The `p`-Schatten norm** of a bounded operator, in `[0, ∞]`: the supremum of
`(∑ᵢ |⟨fᵢ, T eᵢ⟩|ᵖ)^{1/p}` over the pairs of finite orthonormal families `e`, `f`
([Sim15, Propositions 3.6.5 and 3.7.2]). -/
def schattenENorm (p : ℝ) (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → H) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    schattenSum p T e f

section Basic

variable {p : ℝ} {n : ℕ}

omit [CompleteSpace H] in
theorem le_schattenENorm (T : H →L[ℂ] H) {e f : Fin n → H} (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) : schattenSum p T e f ≤ schattenENorm p T :=
  le_iSup_of_le n (le_iSup_of_le e (le_iSup_of_le f (le_iSup_of_le he
    (le_iSup_of_le hf le_rfl))))

omit [CompleteSpace H] in
theorem schattenENorm_le {T : H →L[ℂ] H} {c : ℝ≥0∞}
    (h : ∀ (n : ℕ) (e f : Fin n → H), Orthonormal ℂ e → Orthonormal ℂ f →
      schattenSum p T e f ≤ c) : schattenENorm p T ≤ c :=
  iSup_le fun n ↦ iSup_le fun e ↦ iSup_le fun f ↦ iSup_le fun he ↦ iSup_le fun hf ↦ h n e f he hf

omit [CompleteSpace H] in
theorem schattenSum_add_le (hp : 1 ≤ p) (S T : H →L[ℂ] H) (e f : Fin n → H) :
    schattenSum p (S + T) e f ≤ schattenSum p S e f + schattenSum p T e f := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine le_trans (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦
    ENNReal.rpow_le_rpow (z := p) (?_ : _ ≤ (‖⟪f i, S (e i)⟫_ℂ‖₊ : ℝ≥0∞) +
      (‖⟪f i, T (e i)⟫_ℂ‖₊ : ℝ≥0∞)) hp0) (by positivity))
    (ENNReal.Lp_add_le Finset.univ _ _ hp)
  rw [add_apply, inner_add_right]
  exact_mod_cast nnnorm_add_le _ _

omit [CompleteSpace H] in
theorem schattenSum_smul (hp : 0 < p) (c : ℂ) (T : H →L[ℂ] H) (e f : Fin n → H) :
    schattenSum p (c • T) e f = ‖c‖₊ * schattenSum p T e f := by
  unfold schattenSum
  simp only [smul_apply, inner_smul_right, nnnorm_mul, ENNReal.coe_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← Finset.mul_sum]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem schattenSum_star (T : H →L[ℂ] H) (e f : Fin n → H) :
    schattenSum p (star T) e f = schattenSum p T f e := by
  unfold schattenSum
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, RCLike.nnnorm_conj]

theorem schattenSum_mul_left (u T : H →L[ℂ] H) (e f : Fin n → H) :
    schattenSum p (u * T) e f = schattenSum p T e fun i ↦ star u (f i) := by
  unfold schattenSum
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rfl

omit [CompleteSpace H] in
theorem schattenSum_mul_right (T u : H →L[ℂ] H) (e f : Fin n → H) :
    schattenSum p (T * u) e f = schattenSum p T (fun i ↦ u (e i)) f := rfl

/-- Unitaries map orthonormal families to orthonormal families. -/
theorem orthonormal_unitary_comp {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    {ι : Type*} {e : ι → H} (he : Orthonormal ℂ e) : Orthonormal ℂ fun i ↦ u (e i) := by
  classical
  rw [orthonormal_iff_ite] at he ⊢
  intro i j
  rw [← he i j, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.comp_apply]
  change ⟪(star u * u) (e i), e j⟫_ℂ = _
  rw [Unitary.star_mul_self_of_mem hu]
  rfl

end Basic

/-! ### The norm -/

section Norm

variable {p : ℝ}

omit [CompleteSpace H] in
theorem schattenENorm_add_le (hp : 1 ≤ p) (S T : H →L[ℂ] H) :
    schattenENorm p (S + T) ≤ schattenENorm p S + schattenENorm p T :=
  schattenENorm_le fun _ e f he hf ↦ (schattenSum_add_le hp S T e f).trans
    (add_le_add (le_schattenENorm S he hf) (le_schattenENorm T he hf))

omit [CompleteSpace H] in
theorem schattenENorm_smul_le (hp : 0 < p) (c : ℂ) (T : H →L[ℂ] H) :
    schattenENorm p (c • T) ≤ ‖c‖₊ * schattenENorm p T :=
  schattenENorm_le fun _ e f he hf ↦ by
    rw [schattenSum_smul hp]
    exact mul_le_mul_right (le_schattenENorm T he hf) _

omit [CompleteSpace H] in
theorem schattenENorm_zero (hp : 0 < p) : schattenENorm p (0 : H →L[ℂ] H) = 0 :=
  le_antisymm (schattenENorm_le fun _ e f _ _ ↦ by simp [schattenSum, hp]) zero_le

theorem schattenENorm_star (T : H →L[ℂ] H) : schattenENorm p (star T) = schattenENorm p T := by
  have h : ∀ S : H →L[ℂ] H, schattenENorm p (star S) ≤ schattenENorm p S := fun S ↦
    schattenENorm_le fun _ e f he hf ↦ by
      rw [schattenSum_star]
      exact le_schattenENorm S hf he
  refine le_antisymm (h T) ?_
  have h' := h (star T)
  rwa [star_star] at h'

theorem schattenENorm_unitary_mul {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (T : H →L[ℂ] H) : schattenENorm p (u * T) = schattenENorm p T := by
  have h : ∀ (v : H →L[ℂ] H), v ∈ unitary (H →L[ℂ] H) → ∀ S : H →L[ℂ] H,
      schattenENorm p (v * S) ≤ schattenENorm p S := fun v hv S ↦
    schattenENorm_le fun _ e f he hf ↦ by
      rw [schattenSum_mul_left]
      exact le_schattenENorm S he (orthonormal_unitary_comp (Unitary.star_mem hv) hf)
  refine le_antisymm (h u hu T) ?_
  have h' := h (star u) (Unitary.star_mem hu) (u * T)
  rwa [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul] at h'

theorem schattenENorm_mul_unitary {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (T : H →L[ℂ] H) : schattenENorm p (T * u) = schattenENorm p T := by
  rw [← schattenENorm_star, star_mul, schattenENorm_unitary_mul (Unitary.star_mem hu),
    schattenENorm_star]

omit [CompleteSpace H] in
theorem schattenENorm_sum_le (hp : 1 ≤ p) {ι : Type*} (s : Finset ι) (T : ι → H →L[ℂ] H) :
    schattenENorm p (∑ i ∈ s, T i) ≤ ∑ i ∈ s, schattenENorm p (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [schattenENorm_zero (zero_lt_one.trans_le hp)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (schattenENorm_add_le hp _ _).trans (add_le_add le_rfl ih)

omit [CompleteSpace H] in
/-- `|⟨y, T x⟩| ≤ ‖T‖_p` for unit vectors `x`, `y`. -/
theorem nnnorm_inner_le_schattenENorm (hp : 0 < p) (T : H →L[ℂ] H) {x y : H} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) : (‖⟪y, T x⟫_ℂ‖₊ : ℝ≥0∞) ≤ schattenENorm p T := by
  have ho : ∀ z : H, ‖z‖ = 1 → Orthonormal ℂ fun _ : Fin 1 ↦ z := fun z hz ↦
    ⟨fun _ ↦ hz, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have h := le_schattenENorm (p := p) T (ho x hx) (ho y hy)
  rwa [schattenSum, Finset.univ_unique, Finset.sum_singleton, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h

omit [CompleteSpace H] in
/-- **The operator norm is at most the `p`-Schatten norm.** -/
theorem nnnorm_le_schattenENorm (hp : 0 < p) (T : H →L[ℂ] H) :
    (‖T‖₊ : ℝ≥0∞) ≤ schattenENorm p T := by
  rcases eq_or_ne (schattenENorm p T) ⊤ with htop | htop
  · rw [htop]; exact le_top
  lift schattenENorm p T to ℝ≥0 using htop with c hc
  rw [ENNReal.coe_le_coe]
  refine ContinuousLinearMap.opNNNorm_le_bound _ _ fun x ↦ ?_
  rcases eq_or_ne (T x) 0 with h0 | h0
  · rw [h0, nnnorm_zero]; exact zero_le
  have hx0 : x ≠ 0 := fun h ↦ h0 (by rw [h, map_zero])
  have hx : ‖(‖x‖⁻¹ : ℂ) • x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
  have hy : ‖(‖T x‖⁻¹ : ℂ) • T x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  have h := nnnorm_inner_le_schattenENorm hp T hx hy
  rw [← hc, ENNReal.coe_le_coe] at h
  have e : ‖⟪(‖T x‖⁻¹ : ℂ) • T x, T ((‖x‖⁻¹ : ℂ) • x)⟫_ℂ‖ = ‖T x‖ * ‖x‖⁻¹ := by
    rw [map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [norm_mul, norm_inv, map_inv₀, Complex.conj_ofReal, Complex.norm_real, norm_norm,
      norm_pow, Complex.norm_real, RCLike.norm_ofReal, abs_norm]
    field_simp
  have h' : ‖T x‖ * ‖x‖⁻¹ ≤ c := by
    rw [← e]
    exact_mod_cast h
  have h'' : ‖T x‖ ≤ c * ‖x‖ := by
    rwa [← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.2 hx0)] at h'
  exact_mod_cast h''

end Norm

/-! ### The ideal property -/

section Ideal

variable {p : ℝ}

/-- `‖S T‖_p ≤ ‖T‖_p` for a strict contraction `S`, which is a mean of unitaries. -/
theorem schattenENorm_mul_le_of_norm_lt_one (hp : 1 ≤ p) {S : H →L[ℂ] H} (hS : ‖S‖ < 1)
    (T : H →L[ℂ] H) : schattenENorm p (S * T) ≤ schattenENorm p T := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [Subsingleton.elim (S * T) 0, schattenENorm_zero hp0]
    exact zero_le
  have h1 : 0 < 1 - ‖S‖ := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (1 - ‖S‖))
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := by exact_mod_cast hkpos
  have hx : ‖S‖ < 1 - 2 / ((k : ℝ) + 1) := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ h1] at hk
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hk1]
    nlinarith
  obtain ⟨u, hu, hsum⟩ := CStarAlgebra.exists_sum_unitary_eq_nsmul hk0 hx
  set c : ℂ := ((k + 1 : ℕ) : ℂ) with hc
  have hcS : ((k : ℝ) + 1) • S = c • S := by
    rw [hc, ← Complex.coe_smul]
    push_cast
    rfl
  have hc0 : c ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
  have e1 : S * T = c⁻¹ • ∑ i, u i * T := by
    rw [← Finset.sum_mul, hsum, hcS, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [e1]
  refine (schattenENorm_smul_le hp0 _ _).trans ?_
  refine (mul_le_mul_right (schattenENorm_sum_le hp _ _) _).trans ?_
  simp only [schattenENorm_unitary_mul (hu _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc]
  have h2 : (‖c⁻¹‖₊ : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞) = 1 := by
    have h3 : ‖c⁻¹‖₊ * ((k + 1 : ℕ) : ℝ≥0) = 1 := by
      rw [nnnorm_inv, hc, Complex.nnnorm_natCast]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k))
    exact_mod_cast h3
  rw [h2, one_mul]

/-- **The ideal property**: `‖S T‖_p ≤ ‖S‖ ‖T‖_p`. -/
theorem schattenENorm_mul_le (hp : 1 ≤ p) (S T : H →L[ℂ] H) :
    schattenENorm p (S * T) ≤ ‖S‖₊ * schattenENorm p T := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_ne S 0 with rfl | hS
  · simp [schattenENorm_zero hp0]
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ?_
  lift a to ℝ≥0 using ha.ne_top
  have ha' : a < 1 := by exact_mod_cast ha
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have hS0 : ‖S‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 hS
  set d : ℂ := (((a / ‖S‖₊ : ℝ≥0) : ℝ) : ℂ) with hd
  have hdn : ‖d‖₊ = a / ‖S‖₊ := by
    rw [hd, Complex.nnnorm_real, NNReal.nnnorm_eq]
  have hd0 : d ≠ 0 := by
    rw [← nnnorm_ne_zero_iff, hdn]
    exact div_ne_zero ha0 hS0
  have hn : ‖d • S‖ < 1 := by
    have h : ‖d • S‖₊ = a := by rw [nnnorm_smul, hdn, div_mul_cancel₀ _ hS0]
    have h' : ‖d • S‖₊ < 1 := by rwa [h]
    exact_mod_cast h'
  have h1 := schattenENorm_mul_le_of_norm_lt_one hp hn T
  have e : S * T = d⁻¹ • (d • S * T) := by
    rw [smul_mul_assoc, smul_smul, inv_mul_cancel₀ hd0, one_smul]
  have h2 : schattenENorm p (S * T) ≤ ‖d⁻¹‖₊ * schattenENorm p T := by
    conv_lhs => rw [e]
    exact (schattenENorm_smul_le hp0 _ _).trans (mul_le_mul_right h1 _)
  refine (mul_le_mul_right h2 _).trans ?_
  rw [← mul_assoc]
  have h3 : (a : ℝ≥0∞) * (‖d⁻¹‖₊ : ℝ≥0∞) = ‖S‖₊ := by
    have h4 : a * ‖d⁻¹‖₊ = ‖S‖₊ := by
      rw [nnnorm_inv, hdn]
      field_simp
    exact_mod_cast h4
  rw [h3]

/-- `‖T S‖_p ≤ ‖S‖ ‖T‖_p`. -/
theorem schattenENorm_mul_le' (hp : 1 ≤ p) (T S : H →L[ℂ] H) :
    schattenENorm p (T * S) ≤ ‖S‖₊ * schattenENorm p T := by
  rw [← schattenENorm_star (T * S), star_mul, ← schattenENorm_star T, ← nnnorm_star S]
  exact schattenENorm_mul_le hp _ _

end Ideal

/-! ### Scalars, limits and the identity -/

section More

variable {p : ℝ}

omit [CompleteSpace H] in
theorem schattenENorm_neg (hp : 0 < p) (T : H →L[ℂ] H) :
    schattenENorm p (-T) = schattenENorm p T := by
  have h : ∀ S : H →L[ℂ] H, schattenENorm p (-S) ≤ schattenENorm p S := fun S ↦ by
    have h1 := schattenENorm_smul_le hp (-1) S
    rwa [neg_one_smul, nnnorm_neg, nnnorm_one, ENNReal.coe_one, one_mul] at h1
  refine le_antisymm (h T) ?_
  have h' := h (-T)
  rwa [neg_neg] at h'

omit [CompleteSpace H] in
/-- `T ↦ (∑ᵢ |⟨fᵢ, T eᵢ⟩|ᵖ)^{1/p}` is continuous for the operator norm. -/
theorem continuous_schattenSum {n : ℕ} (e f : Fin n → H) :
    Continuous fun T : H →L[ℂ] H ↦ schattenSum p T e f := by
  unfold schattenSum
  refine (ENNReal.continuous_rpow_const (y := 1 / p)).comp
    (continuous_finsetSum _ fun i _ ↦ ?_)
  refine (ENNReal.continuous_rpow_const (y := p)).comp (ENNReal.continuous_coe.comp ?_)
  exact (continuous_const.inner ((ContinuousLinearMap.apply ℂ H (e i)).continuous)).nnnorm

omit [CompleteSpace H] in
/-- **Lower semicontinuity of the `p`-Schatten norm** for the operator norm. -/
theorem schattenENorm_le_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → H →L[ℂ] H} {T : H →L[ℂ] H} (hu : Tendsto u l (𝓝 T)) {c : ℝ≥0∞}
    (hc : ∀ᶠ a in l, schattenENorm p (u a) ≤ c) : schattenENorm p T ≤ c :=
  schattenENorm_le fun _ e f he hf ↦
    le_of_tendsto (((continuous_schattenSum e f).tendsto T).comp hu)
      (hc.mono fun _ ha ↦ (le_schattenENorm _ he hf).trans ha)

omit [CompleteSpace H] in
/-- In infinite dimension there are orthonormal families of every finite length. -/
theorem exists_orthonormal_fin (hH : ¬ FiniteDimensional ℂ H) (n : ℕ) :
    ∃ e : Fin n → H, Orthonormal ℂ e := by
  have h : (n : Cardinal) ≤ Module.rank ℂ H := by
    by_contra hlt
    exact hH (Module.rank_lt_aleph0_iff.1 ((not_le.1 hlt).trans (Cardinal.natCast_lt_aleph0)))
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank h
  exact ⟨_, InnerProductSpace.gramSchmidtNormed_orthonormal hf⟩

omit [CompleteSpace H] in
/-- **The identity of an infinite-dimensional space has infinite `p`-Schatten norm.** -/
theorem schattenENorm_one (hp : 0 < p) (hH : ¬ FiniteDimensional ℂ H) :
    schattenENorm p (1 : H →L[ℂ] H) = ⊤ := by
  by_contra htop
  have hlt : schattenENorm p (1 : H →L[ℂ] H) ^ p < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hp.le htop
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
  obtain ⟨e, he⟩ := exists_orthonormal_fin hH n
  have h1 : schattenSum p (1 : H →L[ℂ] H) e e = (n : ℝ≥0∞) ^ (1 / p) := by
    unfold schattenSum
    have h2 : ∀ i, (‖⟪e i, (1 : H →L[ℂ] H) (e i)⟫_ℂ‖₊ : ℝ≥0∞) ^ p = 1 := fun i ↦ by
      rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, he.1 i]
      simp
    simp only [h2]
    simp
  have h3 := ENNReal.rpow_le_rpow (z := p) (le_schattenENorm (p := p) 1 he he) hp.le
  rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h3
  exact absurd h3 (not_le.2 hn)

end More

/-! ### The Schatten ideals -/

section Algebra

variable (p : ℝ) [Fact (1 ≤ p)] (H)

/-- The `p`-Schatten operators, as a non-unital star subalgebra of `B(H)`. -/
def schattenSubalgebra : NonUnitalStarSubalgebra ℝ (H →L[ℂ] H) where
  carrier := {T | schattenENorm p T < ⊤}
  add_mem' {S T} hS hT :=
    (schattenENorm_add_le (Fact.out : 1 ≤ p) S T).trans_lt (ENNReal.add_lt_top.2 ⟨hS, hT⟩)
  zero_mem' := by
    change schattenENorm p (0 : H →L[ℂ] H) < ⊤
    rw [schattenENorm_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p))]
    exact ENNReal.zero_lt_top
  mul_mem' {S T} _ hT :=
    (schattenENorm_mul_le (Fact.out : 1 ≤ p) S T).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hT)
  smul_mem' c {T} hT := by
    change schattenENorm p (c • T) < ⊤
    rw [← Complex.coe_smul]
    exact (schattenENorm_smul_le (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) _ T).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hT)
  star_mem' {T} hT := by
    change schattenENorm p (star T) < ⊤
    rwa [schattenENorm_star]

/-- **The `p`-Schatten operators** `B_p(H)`, `1 ≤ p < ∞`, with the `p`-Schatten norm. -/
def Schatten : Type u := ↥(schattenSubalgebra H p)

variable {p H}

namespace Schatten

instance : NonUnitalRing (Schatten H p) :=
  inferInstanceAs (NonUnitalRing ↥(schattenSubalgebra H p))
instance : Module ℝ (Schatten H p) :=
  inferInstanceAs (Module ℝ ↥(schattenSubalgebra H p))
instance : IsScalarTower ℝ (Schatten H p) (Schatten H p) :=
  ⟨fun c S T ↦ Subtype.ext (smul_mul_assoc c S.1 T.1)⟩
instance : SMulCommClass ℝ (Schatten H p) (Schatten H p) :=
  ⟨fun c S T ↦ Subtype.ext (mul_smul_comm c S.1 T.1).symm⟩
instance : StarRing (Schatten H p) :=
  inferInstanceAs (StarRing ↥(schattenSubalgebra H p))
instance : StarModule ℝ (Schatten H p) :=
  inferInstanceAs (StarModule ℝ ↥(schattenSubalgebra H p))

/-- The underlying bounded operator. -/
def toCLM (T : Schatten H p) : H →L[ℂ] H := T.1

/-- A bounded operator of finite `p`-Schatten norm, as an element of `B_p(H)`. -/
def mk (T : H →L[ℂ] H) (hT : schattenENorm p T < ⊤) : Schatten H p := ⟨T, hT⟩

@[simp] theorem toCLM_mk (T : H →L[ℂ] H) (hT : schattenENorm p T < ⊤) : (mk T hT).toCLM = T :=
  rfl

@[simp] theorem toCLM_sub (S T : Schatten H p) : (S - T).toCLM = S.toCLM - T.toCLM := rfl

/-- A `p`-Schatten operator has finite `p`-Schatten norm. -/
theorem schattenENorm_lt_top (T : Schatten H p) : schattenENorm p T.toCLM < ⊤ := T.2

/-- The complex scalar multiplication of `B_p(H)`. -/
instance instSMulComplex : SMul ℂ (Schatten H p) :=
  ⟨fun c T ↦ mk (c • T.toCLM)
    ((schattenENorm_smul_le (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) c T.toCLM).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top T.schattenENorm_lt_top))⟩

@[simp] theorem toCLM_smul_complex (c : ℂ) (T : Schatten H p) :
    (c • T).toCLM = c • T.toCLM := rfl

@[simp] theorem toCLM_add (S T : Schatten H p) : (S + T).toCLM = S.toCLM + T.toCLM := rfl

theorem ext {S T : Schatten H p} (h : S.toCLM = T.toCLM) : S = T := Subtype.ext h

/-- `B_p(H)` is a complex vector space. As a star subalgebra it is real, since the star is
conjugate linear; the real module structure obtained by restriction of scalars from this one
is equal to that of the subalgebra by `rfl` (at default transparency). -/
instance instModuleComplex : Module ℂ (Schatten H p) where
  one_smul T := ext (one_smul ℂ T.toCLM)
  mul_smul c d T := ext (mul_smul c d T.toCLM)
  smul_zero c := ext (smul_zero c)
  smul_add c S T := ext (smul_add c S.toCLM T.toCLM)
  add_smul c d T := ext (add_smul c d T.toCLM)
  zero_smul T := ext (zero_smul ℂ T.toCLM)

variable (p H) in
/-- The inclusion `B_p(H) → B(H)`, as a `*`-homomorphism. -/
def incl : Schatten H p →⋆ₙₐ[ℝ] (H →L[ℂ] H) :=
  NonUnitalStarSubalgebraClass.subtype (schattenSubalgebra H p)

@[simp] theorem incl_apply (T : Schatten H p) : incl H p T = T.toCLM := rfl

/-- The inclusion is injective. -/
theorem incl_injective : Function.Injective (incl H p) := Subtype.val_injective

/-- The `p`-Schatten norm, as a group norm. -/
def groupNorm : AddGroupNorm (Schatten H p) where
  toFun T := (schattenENorm p T.toCLM).toReal
  map_zero' := by
    change (schattenENorm p (0 : H →L[ℂ] H)).toReal = 0
    rw [schattenENorm_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), ENNReal.toReal_zero]
  add_le' S T := by
    rw [← ENNReal.toReal_add S.schattenENorm_lt_top.ne T.schattenENorm_lt_top.ne]
    exact ENNReal.toReal_mono
      (ENNReal.add_lt_top.2 ⟨S.schattenENorm_lt_top, T.schattenENorm_lt_top⟩).ne
      (schattenENorm_add_le (Fact.out : 1 ≤ p) S.toCLM T.toCLM)
  neg' T := by
    change (schattenENorm p (-T.toCLM)).toReal = _
    rw [schattenENorm_neg (zero_lt_one.trans_le (Fact.out : 1 ≤ p))]
  eq_zero_of_map_eq_zero' T hT := by
    have h0 : schattenENorm p T.toCLM = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 hT |>.resolve_right T.schattenENorm_lt_top.ne
    have h1 := nnnorm_le_schattenENorm (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) T.toCLM
    rw [h0, nonpos_iff_eq_zero, ENNReal.coe_eq_zero, nnnorm_eq_zero] at h1
    exact Subtype.ext h1

instance : NormedAddCommGroup (Schatten H p) := groupNorm.toNormedAddCommGroup

/-- The norm of `B_p(H)` is the `p`-Schatten norm. -/
theorem ofReal_norm (T : Schatten H p) : ENNReal.ofReal ‖T‖ = schattenENorm p T.toCLM :=
  ENNReal.ofReal_toReal T.schattenENorm_lt_top.ne

/-- A bound of `p`-Schatten norms gives a bound of norms. -/
theorem norm_le_of_le {T : Schatten H p} {c : ℝ} (hc : 0 ≤ c)
    (h : schattenENorm p T.toCLM ≤ ENNReal.ofReal c) : ‖T‖ ≤ c :=
  ENNReal.toReal_le_of_le_ofReal hc h

/-- Equal `p`-Schatten norms give equal norms. -/
theorem norm_eq_of_eq {S T : Schatten H p}
    (h : schattenENorm p S.toCLM = schattenENorm p T.toCLM) : ‖S‖ = ‖T‖ :=
  congrArg ENNReal.toReal h

/-- **The operator norm is at most the `p`-Schatten norm.** -/
theorem opNorm_le (T : Schatten H p) : ‖T.toCLM‖ ≤ ‖T‖ := by
  have h := nnnorm_le_schattenENorm (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) T.toCLM
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h

instance : NormedSpace ℝ (Schatten H p) where
  norm_smul_le c T := by
    refine norm_le_of_le (by positivity) ?_
    change schattenENorm p (c • T.toCLM) ≤ _
    rw [← Complex.coe_smul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    refine (schattenENorm_smul_le (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) _ _).trans (le_of_eq ?_)
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Complex.norm_real]

/-- `B_p(H)` is a complex normed space. -/
instance instNormedSpaceComplex : NormedSpace ℂ (Schatten H p) where
  norm_smul_le c T := by
    refine norm_le_of_le (by positivity) ?_
    change schattenENorm p (c • T.toCLM) ≤ _
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    refine (schattenENorm_smul_le (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) _ _).trans
      (le_of_eq ?_)
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]

/-- `‖S T‖_p ≤ ‖S‖ ‖T‖_p`. -/
theorem norm_mul_le_opNorm_mul (S T : Schatten H p) : ‖S * T‖ ≤ ‖S.toCLM‖ * ‖T‖ := by
  refine norm_le_of_le (by positivity) ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  refine (schattenENorm_mul_le (Fact.out : 1 ≤ p) S.toCLM T.toCLM).trans (le_of_eq ?_)
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]

instance : NonUnitalNormedRing (Schatten H p) :=
  { (inferInstance : NormedAddCommGroup (Schatten H p)),
    (inferInstance : NonUnitalRing (Schatten H p)) with
    norm_mul_le := fun S T ↦ (norm_mul_le_opNorm_mul S T).trans
      (mul_le_mul_of_nonneg_right (opNorm_le S) (norm_nonneg _)) }

/-- `‖T*‖_p = ‖T‖_p`. -/
theorem norm_star_eq (T : Schatten H p) : ‖star T‖ = ‖T‖ :=
  norm_eq_of_eq (schattenENorm_star T.toCLM)

instance : NormedStarGroup (Schatten H p) := ⟨fun T ↦ (norm_star_eq T).le⟩

/-- **The `p`-Schatten operators are complete.** -/
instance : CompleteSpace (Schatten H p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hlip : LipschitzWith 1 (toCLM (p := p) (H := H)) :=
    LipschitzWith.of_dist_le_mul fun S T ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have h := opNorm_le (S - T)
      rwa [toCLM_sub] at h
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete (hlip.uniformContinuous.comp_cauchySeq hu)
  have hT' : Tendsto (fun n ↦ (u n).toCLM) atTop (𝓝 T) := hT
  have key : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      schattenENorm p (T - (u n).toCLM) ≤ ENNReal.ofReal ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun n hn ↦ schattenENorm_le_of_tendsto
      ((hT'.sub tendsto_const_nhds : Tendsto (fun m ↦ (u m).toCLM - (u n).toCLM) atTop _)) ?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    have h := (hN m hm n hn).le
    rw [dist_eq_norm] at h
    rwa [← ENNReal.ofReal_le_ofReal_iff hε.le, ofReal_norm, toCLM_sub] at h
  obtain ⟨N, hN⟩ := key 1 one_pos
  have hmem : schattenENorm p T < ⊤ := by
    have e : T = (T - (u N).toCLM) + (u N).toCLM := by abel
    rw [e]
    exact (schattenENorm_add_le (Fact.out : 1 ≤ p) _ _).trans_lt (ENNReal.add_lt_top.2
      ⟨(hN N le_rfl).trans_lt ENNReal.ofReal_lt_top, (u N).schattenENorm_lt_top⟩)
  refine ⟨mk T hmem, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := key (ε / 2) (half_pos hε)
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine (norm_le_of_le (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  rw [toCLM_sub, toCLM_mk]
  exact hM n hn

end Schatten

end Algebra

end LocallyConvex.LieGroups
