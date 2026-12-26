/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.ForMathlib.SchattenSingular

/-!
# Hölder's inequality for the Schatten norms

For bounded operators `S`, `T` of a complex Hilbert space and exponents `1 ≤ r`, `0 < p, q` with
`1/r = 1/p + 1/q`,

  `‖S T‖_r ≤ ‖S‖_p ‖T‖_q`

in `[0, ∞]`, where `‖·‖_p` is the `p`-Schatten norm of `ForMathlib/Schatten.lean`. The constant
is `1`.

## Main results

* `sum_nnnorm_rpow_le_schattenENorm_rpow`: `∑ᵢ ‖T eᵢ‖^q ≤ ‖T‖_q^q` for a finite orthonormal
  family `(eᵢ)` and `2 ≤ q`.
* `schattenENorm_mul_le_mul_of_two_le`: the inequality for `2 ≤ p, q`.
* `schattenENorm_one_mul_le_mul`: the inequality for `r = 1`, `‖S T‖₁ ≤ ‖S‖_p ‖T‖_q` for
  conjugate exponents.
* `schattenENorm_mul_le_mul`: **Hölder's inequality**, the general case.
* `Schatten.norm_mk_mul_le`: `‖S T‖_r ≤ ‖S‖_p ‖T‖_q` for `S ∈ B_p(H)`, `T ∈ B_q(H)`, as
  norms of `B_r(H)`, `B_p(H)`, `B_q(H)`.
* `diagOp`, `schattenENorm_diagOp_rpow_le`: the operator `x ↦ ∑ᵢ βᵢ ⟨fᵢ, x⟩ eᵢ` for finite
  orthonormal families has `‖·‖_ρ^ρ ≤ ∑ᵢ |βᵢ|^ρ`.

## Proof

The usual proofs go through the inequality of Horn
`∏_{k<n} s_k(S T) ≤ ∏_{k<n} s_k(S) s_k(T)` for the singular values
([GK69, Chapter II, Lemma 4.2]; it uses Gram determinants) and a majorization argument, or
through complex interpolation ([Sim15, Theorem 3.7.6]; the case `r = 1` is
[Sim15, Theorem 3.7.4]). Here the inequality is proved without them, in three steps.

* **`2 ≤ p, q`.** For orthonormal families, `|⟨fᵢ, S T eᵢ⟩| ≤ ‖S* fᵢ‖ ‖T eᵢ‖`, and Hölder's
  inequality for finite sums with the exponents `p/r`, `q/r` reduces the claim to
  `∑ᵢ ‖T eᵢ‖^q ≤ ‖T‖_q^q`. For a Schmidt basis `(bₖ)` of `T`,
  `‖T eᵢ‖² = ∑ₖ |⟨bₖ, eᵢ⟩|² ‖T bₖ‖²`, and Jensen's inequality for `t ↦ t^{q/2}` applies
  (`sum_rpow_le_tsum_rpow_of_substochastic`). This is where `2 ≤ q` is used: for `q < 2` the
  inequality `∑ᵢ ‖T eᵢ‖^q ≤ ‖T‖_q^q` is false (take `T` of rank one).
* **`r = 1`.** Let `(bₖ)` be a Schmidt basis of `T`, `T bₖ = ‖T bₖ‖ hₖ`. For finite orthonormal
  families `(eᵢ)`, `(fᵢ)` choose `θᵢ` of modulus at most `1` with
  `θᵢ ⟨fᵢ, S T eᵢ⟩ = |⟨fᵢ, S T eᵢ⟩|`, and let `W = ∑ᵢ θᵢ ⟨fᵢ, ·⟩ eᵢ`, a contraction. Then
  `∑ᵢ |⟨fᵢ, S T eᵢ⟩| = ∑ₖ ⟨bₖ, W S T bₖ⟩ = ∑ₖ ‖T bₖ‖ ⟨bₖ, W S hₖ⟩` (the trace of `W S T`
  computed in two ways), and by Hölder's inequality for series this is at most
  `(∑ₖ ‖T bₖ‖^q)^{1/q} (∑ₖ |⟨bₖ, W S hₖ⟩|^p)^{1/p} ≤ ‖T‖_q ‖W S‖_p ≤ ‖T‖_q ‖S‖_p`.
* **`1 < r` and `p < 2`.** Then `2 < q` and `2 < r'`, where `r'` is the conjugate exponent of
  `r`. For finite orthonormal families let `xᵢ = ⟨fᵢ, S T eᵢ⟩`, `N = ∑ᵢ |xᵢ|^r` and
  `D = ∑ᵢ |xᵢ|^{r-1} ⟨fᵢ, ·⟩ eᵢ`, so that `‖D‖_{r'} ≤ N^{1/r'}` and
  `⟨fᵢ, S T D fᵢ⟩ = |xᵢ|^{r-1} xᵢ`.
  By the two previous steps,
  `N ≤ ‖S (T D)‖₁ ≤ ‖S‖_p ‖T D‖_{p'} ≤ ‖S‖_p ‖T‖_q ‖D‖_{r'} ≤ ‖S‖_p ‖T‖_q N^{1/r'}`,
  hence `N^{1/r} ≤ ‖S‖_p ‖T‖_q`. The case `q < 2` follows by taking adjoints.

Since `1/p + 1/q + 1/r' = 1`, at most one of `p`, `q`, `r'` is smaller than `2`; this is what
makes the three steps cover all the cases.

## Subtleties

* The inequality holds in `[0, ∞]` for all bounded operators; if the right-hand side is finite
  then `S T ∈ B_r(H)`. With the convention `0 · ∞ = 0` of `ℝ≥0∞` the statement includes the
  case `S = 0`, `‖T‖_q = ∞`.
* The exponents are finite. The cases `p = ∞` or `q = ∞` (operator norm) are the ideal
  property, `schattenENorm_mul_le` and `schattenENorm_mul_le'` in `ForMathlib/Schatten.lean`.
* `1 ≤ r` is assumed: the variational formula defining `schattenENorm` is not the Schatten
  quasi-norm for `r < 1`.
* No trace is defined here; the trace of `W S T` in the proof appears as two explicit sums.
* Horn's inequality and the majorization of the singular values of `S T` are not formalized.
* The Hilbert space need not be separable.

## References

* [Sim15] B. Simon, *Operator Theory. A Comprehensive Course in Analysis, Part 4*, Amer. Math.
  Soc., 2015, §3.7.
* [GK69] I. C. Gohberg, M. G. Kreĭn, *Introduction to the theory of linear nonselfadjoint
  operators*, Transl. Math. Monogr. 18, Amer. Math. Soc., 1969, Chapter II, §4.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace

noncomputable section

namespace LocallyConvex.LieGroups

universe u v

/-- Hölder's inequality for series in `ℝ≥0∞`. -/
theorem tsum_mul_le_rpow_tsum_mul_rpow_tsum {ι : Type*} {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : ι → ℝ≥0∞) :
    ∑' k, f k * g k ≤ (∑' k, f k ^ p) ^ (1 / p) * (∑' k, g k ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ (ENNReal.inner_le_Lp_mul_Lq s f g hpq).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) (by positivity))
    (ENNReal.rpow_le_rpow (sum_le_tsum s) (by positivity))

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Diagonal operators of finite rank -/

section DiagOp

variable {κ : Type*} [Fintype κ]

/-- The operator `x ↦ ∑ᵢ βᵢ ⟨fᵢ, x⟩ eᵢ`. -/
def diagOp (β : κ → ℂ) (e f : κ → H) : H →L[ℂ] H :=
  ∑ i, β i • (innerSL ℂ (f i)).smulRight (e i)

theorem diagOp_apply (β : κ → ℂ) (e f : κ → H) (x : H) :
    diagOp β e f x = ∑ i, (β i * ⟪f i, x⟫_ℂ) • e i := by
  unfold diagOp
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change β i • (⟪f i, x⟫_ℂ • e i) = _
  rw [smul_smul]

theorem inner_diagOp (β : κ → ℂ) (e f : κ → H) (z x : H) :
    ⟪z, diagOp β e f x⟫_ℂ = ∑ i, β i * ⟪f i, x⟫_ℂ * ⟪z, e i⟫_ℂ := by
  rw [diagOp_apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ inner_smul_right _ _ _

theorem diagOp_apply_self (β : κ → ℂ) (e : κ → H) {f : κ → H} (hf : Orthonormal ℂ f) (j : κ) :
    diagOp β e f (f j) = β j • e j := by
  classical
  rw [diagOp_apply, Finset.sum_eq_single j]
  · rw [inner_self_eq_norm_sq_to_K, hf.1 j]
    simp
  · intro i _ hij
    rw [hf.2 hij, mul_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- `‖∑ᵢ βᵢ ⟨fᵢ, ·⟩ eᵢ‖ ≤ 1` for orthonormal families and `|βᵢ| ≤ 1`. -/
theorem norm_diagOp_le_one {β : κ → ℂ} {e f : κ → H} (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) (hβ : ∀ i, ‖β i‖ ≤ 1) : ‖diagOp β e f‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have h : ‖diagOp β e f x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [diagOp_apply, norm_sq_sum_smul_of_orthogonal Finset.univ (fun i j hij ↦ he.2 hij)]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (Orthonormal.sum_inner_products_le x hf)
    rw [he.1 i, one_pow, mul_one, norm_mul, mul_pow]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (hβ i))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- `‖∑ᵢ βᵢ ⟨fᵢ, ·⟩ eᵢ‖_ρ^ρ ≤ ∑ᵢ |βᵢ|^ρ` for orthonormal families, `1 ≤ ρ`. -/
theorem schattenENorm_diagOp_rpow_le {ρ : ℝ} (hρ : 1 ≤ ρ) (β : κ → ℂ) {e f : κ → H}
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) :
    schattenENorm ρ (diagOp β e f) ^ ρ ≤ ∑ i, (‖β i‖₊ : ℝ≥0∞) ^ ρ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  rw [← ENNReal.le_rpow_inv_iff hρ0]
  refine schattenENorm_le fun n e' f' he' hf' ↦ ?_
  unfold schattenSum
  rw [one_div]
  refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 hρ0.le)
  have hsym : ∀ x y : H, ‖⟪x, y⟫_ℂ‖₊ = ‖⟪y, x⟫_ℂ‖₊ := fun x y ↦
    NNReal.eq (norm_inner_symm x y)
  have he1 : ∀ i, ‖e i‖ ≤ 1 := fun i ↦ (he.1 i).le
  have hf1 : ∀ i, ‖f i‖ ≤ 1 := fun i ↦ (hf.1 i).le
  have he'1 : ∀ i, ‖e' i‖ ≤ 1 := fun i ↦ (he'.1 i).le
  have hf'1 : ∀ i, ‖f' i‖ ≤ 1 := fun i ↦ (hf'.1 i).le
  have heo : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℂ = 0 := fun i j hij ↦ he.2 hij
  have hfo : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0 := fun i j hij ↦ hf.2 hij
  have he'o : ∀ i j, i ≠ j → ⟪e' i, e' j⟫_ℂ = 0 := fun i j hij ↦ he'.2 hij
  have hf'o : ∀ i j, i ≠ j → ⟪f' i, f' j⟫_ℂ = 0 := fun i j hij ↦ hf'.2 hij
  have htwo : ((1 : ℝ≥0∞) + 1) * 2⁻¹ = 1 := by
    rw [one_add_one_eq_two, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  set w : Fin n → κ → ℝ≥0∞ := fun j i ↦
    ((‖⟪f i, e' j⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 + (‖⟪e i, f' j⟫_ℂ‖₊ : ℝ≥0∞) ^ 2) * 2⁻¹ with hw
  refine le_of_le_of_eq (sum_rpow_le_tsum_rpow_of_substochastic hρ _
    (fun i ↦ (‖β i‖₊ : ℝ≥0∞)) w (fun j ↦ ?_) (fun i ↦ ?_) fun j ↦ ?_) (tsum_fintype _)
  · simp only [hw]
    rw [ENNReal.tsum_mul_right, tsum_add]
    refine le_trans ?_ htwo.le
    gcongr
    · exact tsum_nnnorm_inner_sq_le_one hfo hf1 (he'1 j)
    · exact tsum_nnnorm_inner_sq_le_one heo he1 (hf'1 j)
  · simp only [hw]
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
    have h1 : ∑ j, (‖⟪f i, e' j⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 ≤ 1 := by
      simp only [hsym (f i)]
      exact sum_nnnorm_inner_sq_le_one Finset.univ he'o he'1 (hf1 i)
    have h2 : ∑ j, (‖⟪e i, f' j⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 ≤ 1 := by
      simp only [hsym (e i)]
      exact sum_nnnorm_inner_sq_le_one Finset.univ hf'o hf'1 (he1 i)
    refine le_trans ?_ htwo.le
    gcongr
  · rw [tsum_fintype, inner_diagOp]
    refine le_trans (?_ : _ ≤ ∑ i, (‖β i * ⟪f i, e' j⟫_ℂ * ⟪f' j, e i⟫_ℂ‖₊ : ℝ≥0∞))
      (Finset.sum_le_sum fun i _ ↦ ?_)
    · exact_mod_cast nnnorm_sum_le _ _
    · have hxz : ‖⟪f i, e' j⟫_ℂ‖₊ * ‖⟪e i, f' j⟫_ℂ‖₊ ≤
          (‖⟪f i, e' j⟫_ℂ‖₊ ^ 2 + ‖⟪e i, f' j⟫_ℂ‖₊ ^ 2) * 2⁻¹ := by
        rw [← NNReal.coe_le_coe]
        push_cast
        nlinarith [sq_nonneg (‖⟪f i, e' j⟫_ℂ‖ - ‖⟪e i, f' j⟫_ℂ‖)]
      have h3 := ENNReal.coe_le_coe.2 hxz
      rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_pow,
        ENNReal.coe_inv_two] at h3
      calc (‖β i * ⟪f i, e' j⟫_ℂ * ⟪f' j, e i⟫_ℂ‖₊ : ℝ≥0∞)
          = (‖⟪f i, e' j⟫_ℂ‖₊ : ℝ≥0∞) * ‖⟪e i, f' j⟫_ℂ‖₊ * ‖β i‖₊ := by
            rw [nnnorm_mul, nnnorm_mul, hsym (f' j) (e i), ENNReal.coe_mul, ENNReal.coe_mul]
            ring
        _ ≤ w j i * ‖β i‖₊ := mul_le_mul' h3 le_rfl

end DiagOp

/-! ### The exponents `2 ≤ p, q` -/

section Basis

variable {ι : Type v} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
  (hb : ∀ j k, j ≠ k → ⟪T (b j), T (b k)⟫_ℂ = 0)
include hb

/-- `‖T x‖² ≤ ∑ₖ |⟨bₖ, x⟩|² ‖T bₖ‖²` for a Hilbert basis `(bₖ)` such that the vectors `T bₖ`
are mutually orthogonal (it is an equality). -/
theorem nnnorm_sq_le_tsum_basis (x : H) :
    (‖T x‖₊ : ℝ≥0∞) ^ 2 ≤
      ∑' k, (‖⟪b k, x⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 * (‖T (b k)‖₊ : ℝ≥0∞) ^ 2 := by
  have hsum : Tendsto (fun F : Finset ι ↦ ∑ k ∈ F, b.repr x k • b k) atTop (𝓝 x) :=
    b.hasSum_repr x
  have hcont : Continuous fun y : H ↦ (‖T y‖₊ : ℝ≥0∞) ^ 2 :=
    (ENNReal.continuous_pow 2).comp
      (ENNReal.continuous_coe.comp (continuous_nnnorm.comp T.continuous))
  refine le_of_tendsto' ((hcont.tendsto x).comp hsum) fun F ↦ ?_
  have hreal : ‖T (∑ k ∈ F, b.repr x k • b k)‖ ^ 2 =
      ∑ k ∈ F, ‖⟪b k, x⟫_ℂ‖ ^ 2 * ‖T (b k)‖ ^ 2 := by
    rw [map_sum]
    simp only [map_smul]
    rw [norm_sq_sum_smul_of_orthogonal F hb]
    simp only [b.repr_apply_apply]
  have hnn : ‖T (∑ k ∈ F, b.repr x k • b k)‖₊ ^ 2 =
      ∑ k ∈ F, ‖⟪b k, x⟫_ℂ‖₊ ^ 2 * ‖T (b k)‖₊ ^ 2 :=
    NNReal.eq (by push_cast; exact hreal)
  have h : (‖T (∑ k ∈ F, b.repr x k • b k)‖₊ : ℝ≥0∞) ^ 2 =
      ∑ k ∈ F, (‖⟪b k, x⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 * (‖T (b k)‖₊ : ℝ≥0∞) ^ 2 := by
    exact_mod_cast hnn
  change (‖T (∑ k ∈ F, b.repr x k • b k)‖₊ : ℝ≥0∞) ^ 2 ≤ _
  rw [h]
  exact sum_le_tsum F

/-- `∑ᵢ ‖T eᵢ‖^q ≤ ∑ₖ ‖T bₖ‖^q` for a finite orthonormal family `(eᵢ)`, `2 ≤ q`. -/
theorem sum_nnnorm_rpow_le_tsum_basis {q : ℝ} (hq : 2 ≤ q) {κ : Type*} [Fintype κ]
    {e : κ → H} (he : Orthonormal ℂ e) :
    ∑ i, (‖T (e i)‖₊ : ℝ≥0∞) ^ q ≤ ∑' k, (‖T (b k)‖₊ : ℝ≥0∞) ^ q := by
  have hq2 : 1 ≤ q / 2 := by linarith
  have hpow : ∀ t : ℝ≥0∞, (t ^ 2) ^ (q / 2) = t ^ q := fun t ↦ by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    congr 1
    ring
  have hsym : ∀ x y : H, ‖⟪x, y⟫_ℂ‖₊ = ‖⟪y, x⟫_ℂ‖₊ := fun x y ↦
    NNReal.eq (norm_inner_symm x y)
  have hcol : ∀ k, ∑ i, (‖⟪b k, e i⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 ≤ 1 := fun k ↦ by
    simp only [hsym (b k)]
    exact sum_nnnorm_inner_sq_le_one Finset.univ (fun i j hij ↦ he.2 hij)
      (fun i ↦ (he.1 i).le) (b.orthonormal.1 k).le
  have h := sum_rpow_le_tsum_rpow_of_substochastic hq2 (fun i ↦ (‖T (e i)‖₊ : ℝ≥0∞) ^ 2)
    (fun k ↦ (‖T (b k)‖₊ : ℝ≥0∞) ^ 2) (fun i k ↦ (‖⟪b k, e i⟫_ℂ‖₊ : ℝ≥0∞) ^ 2)
    (fun i ↦ tsum_nnnorm_inner_sq_le_one (fun j k hjk ↦ b.orthonormal.2 hjk)
      (fun k ↦ (b.orthonormal.1 k).le) (he.1 i).le)
    hcol (fun i ↦ nnnorm_sq_le_tsum_basis b hb (e i))
  simpa only [hpow] using h

end Basis

variable [CompleteSpace H]

/-- `∑ᵢ ‖T eᵢ‖^q ≤ ‖T‖_q^q` for a finite orthonormal family `(eᵢ)`, `2 ≤ q`. -/
theorem sum_nnnorm_rpow_le_schattenENorm_rpow {q : ℝ} (hq : 2 ≤ q) (T : H →L[ℂ] H)
    {κ : Type*} [Fintype κ] {e : κ → H} (he : Orthonormal ℂ e) :
    ∑ i, (‖T (e i)‖₊ : ℝ≥0∞) ^ q ≤ schattenENorm q T ^ q := by
  have hq0 : 0 < q := by linarith
  by_cases hT : IsCompactOperator T
  · obtain ⟨ι, b, hb⟩ := exists_hilbertBasis_orthogonal_image hT
    rw [schattenENorm_rpow_eq_tsum_basis b hb (by linarith)]
    exact sum_nnnorm_rpow_le_tsum_basis b hb hq he
  · rw [schattenENorm_eq_top_of_not_isCompactOperator hT hq0, ENNReal.top_rpow_of_pos hq0]
    exact le_top

/-- **Hölder's inequality for the Schatten norms, exponents at least `2`**:
`‖S T‖_r ≤ ‖S‖_p ‖T‖_q` for `1/r = 1/p + 1/q` and `2 ≤ p, q`. -/
theorem schattenENorm_mul_le_mul_of_two_le {p q r : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : r⁻¹ = p⁻¹ + q⁻¹) (S T : H →L[ℂ] H) :
    schattenENorm r (S * T) ≤ schattenENorm p S * schattenENorm q T := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := inv_pos.1 (by rw [hr]; positivity)
  have hrp : r < p := by
    have h : p⁻¹ < r⁻¹ := by
      rw [hr]
      linarith [inv_pos.2 hq0]
    exact (inv_lt_inv₀ hp0 hr0).1 h
  have hpq : (p / r).HolderConjugate (q / r) := Real.holderConjugate_iff.2
    ⟨(one_lt_div hr0).2 hrp, by
      rw [inv_div, inv_div, div_eq_mul_inv, div_eq_mul_inv, ← mul_add, ← hr,
        mul_inv_cancel₀ hr0.ne']⟩
  have hpr0 : 0 < p / r := div_pos hp0 hr0
  have hqr0 : 0 < q / r := div_pos hq0 hr0
  refine schattenENorm_le fun n e f he hf ↦ ?_
  unfold schattenSum
  rw [one_div, ENNReal.rpow_inv_le_iff hr0]
  have hterm : ∀ i, (‖⟪f i, (S * T) (e i)⟫_ℂ‖₊ : ℝ≥0∞) ^ r ≤
      (‖star S (f i)‖₊ : ℝ≥0∞) ^ r * (‖T (e i)‖₊ : ℝ≥0∞) ^ r := fun i ↦ by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    refine ENNReal.rpow_le_rpow ?_ hr0.le
    have h1 : ⟪f i, (S * T) (e i)⟫_ℂ = ⟪star S (f i), T (e i)⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rfl
    rw [h1]
    exact_mod_cast nnnorm_inner_le_nnnorm (𝕜 := ℂ) (star S (f i)) (T (e i))
  have hS : ∑ i, ((‖star S (f i)‖₊ : ℝ≥0∞) ^ r) ^ (p / r) ≤ schattenENorm p S ^ p := by
    have h := sum_nnnorm_rpow_le_schattenENorm_rpow hp (star S) hf
    rw [schattenENorm_star] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_) h
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  have hT : ∑ i, ((‖T (e i)‖₊ : ℝ≥0∞) ^ r) ^ (q / r) ≤ schattenENorm q T ^ q := by
    have h := sum_nnnorm_rpow_le_schattenENorm_rpow hq T he
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_) h
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  have e1 : p * (1 / (p / r)) = r := by field_simp
  have e2 : q * (1 / (q / r)) = r := by field_simp
  calc ∑ i, (‖⟪f i, (S * T) (e i)⟫_ℂ‖₊ : ℝ≥0∞) ^ r
      ≤ ∑ i, (‖star S (f i)‖₊ : ℝ≥0∞) ^ r * (‖T (e i)‖₊ : ℝ≥0∞) ^ r :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ ≤ (∑ i, ((‖star S (f i)‖₊ : ℝ≥0∞) ^ r) ^ (p / r)) ^ (1 / (p / r)) *
          (∑ i, ((‖T (e i)‖₊ : ℝ≥0∞) ^ r) ^ (q / r)) ^ (1 / (q / r)) :=
        ENNReal.inner_le_Lp_mul_Lq _ _ _ hpq
    _ ≤ (schattenENorm p S ^ p) ^ (1 / (p / r)) * (schattenENorm q T ^ q) ^ (1 / (q / r)) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hS (by positivity))
          (ENNReal.rpow_le_rpow hT (by positivity))
    _ = (schattenENorm p S * schattenENorm q T) ^ r := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, e1, e2,
          ENNReal.mul_rpow_of_nonneg _ _ hr0.le]

/-! ### The exponent `r = 1` -/

/-- **Hölder's inequality for the Schatten norms, `r = 1`**: `‖S T‖₁ ≤ ‖S‖_p ‖T‖_q` for
conjugate exponents `p`, `q` ([Sim15, Theorem 3.7.4]). -/
theorem schattenENorm_one_mul_le_mul {p q : ℝ} (hpq : p.HolderConjugate q)
    (S T : H →L[ℂ] H) :
    schattenENorm 1 (S * T) ≤ schattenENorm p S * schattenENorm q T := by
  classical
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hp1 : 1 ≤ p := hpq.lt.le
  have hq1 : 1 ≤ q := hpq.symm.lt.le
  rcases eq_or_ne S 0 with rfl | hS
  · rw [zero_mul, schattenENorm_zero zero_lt_one]
    exact bot_le
  have hA0 : schattenENorm p S ≠ 0 := fun h0 ↦ hS (by
    have h := nnnorm_le_schattenENorm hp0 S
    rw [h0] at h
    simpa using h)
  by_cases hB : schattenENorm q T = ⊤
  · rw [hB, ENNReal.mul_top hA0]
    exact le_top
  have hTc : IsCompactOperator T := isCompactOperator_of_schattenENorm_ne_top hq0 hB
  obtain ⟨ι, b, hb⟩ := exists_hilbertBasis_orthogonal_image hTc
  refine schattenENorm_le fun n e f he hf ↦ ?_
  unfold schattenSum
  simp only [ENNReal.rpow_one, div_one]
  set X : Fin n → ℂ := fun i ↦ ⟪f i, (S * T) (e i)⟫_ℂ with hX
  set θ : Fin n → ℂ := fun i ↦ (starRingEnd ℂ) (X i) / (‖X i‖ : ℂ) with hθ
  have hθX : ∀ i, θ i * X i = (‖X i‖ : ℂ) := fun i ↦ by
    simp only [hθ]
    by_cases h0 : X i = 0
    · simp [h0]
    · have hn : ((‖X i‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
      ring
  have hθ1 : ∀ i, ‖θ i‖ ≤ 1 := fun i ↦ by
    simp only [hθ]
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  set W : H →L[ℂ] H := diagOp θ e f with hW
  set h : ι → H := fun k ↦ ((‖T (b k)‖⁻¹ : ℝ) : ℂ) • T (b k) with hh
  have hho : ∀ j k, j ≠ k → ⟪h j, h k⟫_ℂ = 0 := fun j k hjk ↦ by
    simp only [hh]
    rw [inner_smul_left, inner_smul_right, hb j k hjk, mul_zero, mul_zero]
  have hTb : ∀ k, T (b k) = ((‖T (b k)‖ : ℝ) : ℂ) • h k := fun k ↦ by
    simp only [hh]
    by_cases h0 : T (b k) = 0
    · simp [h0]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0),
        Complex.ofReal_one, one_smul]
  -- the sum `∑ᵢ |Xᵢ|` as the trace of `W S T` in the basis `b`
  have hsumX : ∑ i, θ i * X i = ((∑ i, ‖X i‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hθX i
  have hL : ∑ i, (‖X i‖₊ : ℝ≥0∞) = ‖∑ i, θ i * X i‖ₑ := by
    rw [hsumX, enorm_eq_nnnorm, ← ofReal_norm_eq_coe_nnnorm', Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ norm_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ (ofReal_norm_eq_coe_nnnorm' _).symm
  have hterm : ∀ i, HasSum (fun k ↦ θ i * (⟪b k, e i⟫_ℂ * ⟪f i, (S * T) (b k)⟫_ℂ))
      (θ i * X i) := fun i ↦ by
    have hsum : HasSum (fun k ↦ ((innerSL ℂ (f i)).comp (S * T)) (b.repr (e i) k • b k))
        (((innerSL ℂ (f i)).comp (S * T)) (e i)) :=
      ((innerSL ℂ (f i)).comp (S * T)).hasSum (b.hasSum_repr (e i))
    have hfun : (fun k ↦ θ i * (⟪b k, e i⟫_ℂ * ⟪f i, (S * T) (b k)⟫_ℂ)) =
        fun k ↦ θ i * ((innerSL ℂ (f i)).comp (S * T)) (b.repr (e i) k • b k) :=
      funext fun k ↦ by
        rw [map_smul, smul_eq_mul, b.repr_apply_apply]
        rfl
    rw [hfun]
    exact hsum.mul_left (θ i)
  have hnnT : ∀ k, ‖((‖T (b k)‖ : ℝ) : ℂ)‖₊ = ‖T (b k)‖₊ := fun k ↦ NNReal.eq (by simp)
  have hbound : ∑ i, (‖X i‖₊ : ℝ≥0∞) ≤
      ∑' k, (‖T (b k)‖₊ : ℝ≥0∞) * (‖⟪b k, (W * S) (h k)⟫_ℂ‖₊ : ℝ≥0∞) := by
    rw [hL]
    refine (hasSum_sum fun i _ ↦ hterm i).enorm_le_of_bounded
      CompleteLattice.summable.hasSum fun k ↦ le_of_eq ?_
    have h2 : ⟪b k, W (S (T (b k)))⟫_ℂ =
        ((‖T (b k)‖ : ℝ) : ℂ) * ⟪b k, (W * S) (h k)⟫_ℂ := by
      conv_lhs => rw [hTb k, map_smul, map_smul, inner_smul_right]
      rfl
    have h1 : ∑ i, θ i * (⟪b k, e i⟫_ℂ * ⟪f i, (S * T) (b k)⟫_ℂ) =
        ((‖T (b k)‖ : ℝ) : ℂ) * ⟪b k, (W * S) (h k)⟫_ℂ := by
      rw [← h2, hW, inner_diagOp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change θ i * (⟪b k, e i⟫_ℂ * ⟪f i, S (T (b k))⟫_ℂ) = _
      ring
    rw [h1, enorm_mul, enorm_eq_nnnorm, enorm_eq_nnnorm, hnnT]
  have hWS : schattenENorm p (W * S) ≤ schattenENorm p S := by
    refine (schattenENorm_mul_le hp1 W S).trans ?_
    have hW1 : (‖W‖₊ : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast (norm_diagOp_le_one he hf hθ1 : ‖W‖ ≤ 1)
    exact mul_le_of_le_one_left' hW1
  have hc : ∑' k, (‖⟪b k, (W * S) (h k)⟫_ℂ‖₊ : ℝ≥0∞) ^ p ≤ schattenENorm p S ^ p := by
    refine le_trans ?_ (ENNReal.rpow_le_rpow hWS hp0.le)
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    set F0 : Finset ι := F.filter fun k ↦ T (b k) ≠ 0 with hF0
    have he' : Orthonormal ℂ fun k : F0 ↦ h k := by
      refine ⟨fun k ↦ ?_, fun k l hkl ↦ hho _ _ fun h' ↦ hkl (Subtype.ext h')⟩
      have hk : T (b k) ≠ 0 := (Finset.mem_filter.1 k.2).2
      simp only [hh]
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hk)]
    have hb' : Orthonormal ℂ fun k : F0 ↦ b k :=
      b.orthonormal.comp _ Subtype.val_injective
    have h1 := rpow_sum_le_schattenENorm (p := p) (W * S) he' hb'
    have h2 := ENNReal.rpow_le_rpow h1 hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      Finset.sum_coe_sort F0 (fun k ↦ (‖⟪b k, (W * S) (h k)⟫_ℂ‖₊ : ℝ≥0∞) ^ p)] at h2
    refine le_of_eq_of_le ?_ h2
    rw [hF0, Finset.sum_filter_of_ne]
    intro k _ hk hTk
    apply hk
    have h0 : h k = 0 := by
      simp only [hh]
      rw [hTk, smul_zero]
    rw [h0, map_zero, inner_zero_right, nnnorm_zero, ENNReal.coe_zero,
      ENNReal.zero_rpow_of_pos hp0]
  calc ∑ i, (‖X i‖₊ : ℝ≥0∞)
      ≤ ∑' k, (‖T (b k)‖₊ : ℝ≥0∞) * (‖⟪b k, (W * S) (h k)⟫_ℂ‖₊ : ℝ≥0∞) := hbound
    _ ≤ (∑' k, (‖T (b k)‖₊ : ℝ≥0∞) ^ q) ^ (1 / q) *
          (∑' k, (‖⟪b k, (W * S) (h k)⟫_ℂ‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) :=
        tsum_mul_le_rpow_tsum_mul_rpow_tsum hpq.symm _ _
    _ ≤ schattenENorm q T * schattenENorm p S := by
        refine mul_le_mul' (le_of_eq ?_) ?_
        · rw [← schattenENorm_rpow_eq_tsum_basis b hb hq1, ← ENNReal.rpow_mul,
            mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
        · refine (ENNReal.rpow_le_rpow hc (by positivity)).trans_eq ?_
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ = schattenENorm p S * schattenENorm q T := mul_comm _ _

/-! ### The general case -/

/-- Hölder's inequality for the Schatten norms when `1 < r` and `p < 2`. -/
theorem schattenENorm_mul_le_mul_of_lt_two {p q r : ℝ} (hr : 1 < r) (hp : p < 2)
    (hp0 : 0 < p) (hq0 : 0 < q) (hrpq : r⁻¹ = p⁻¹ + q⁻¹) (S T : H →L[ℂ] H) :
    schattenENorm r (S * T) ≤ schattenENorm p S * schattenENorm q T := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hpi : (2 : ℝ)⁻¹ < p⁻¹ := (inv_lt_inv₀ two_pos hp0).2 hp
  have hri : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hqi : q⁻¹ < (2 : ℝ)⁻¹ := by linarith
  have hq2 : 2 ≤ q := ((inv_lt_inv₀ hq0 two_pos).1 hqi).le
  have hp1 : 1 < p := by
    have h : p⁻¹ < 1 := by linarith [inv_pos.2 hq0]
    exact (inv_lt_one₀ hp0).1 h
  set r' : ℝ := Real.conjExponent r with hr'
  set p' : ℝ := Real.conjExponent p with hp'
  have hrr' : r.HolderConjugate r' := Real.HolderConjugate.conjExponent hr
  have hpp' : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp1
  have hr'0 : 0 < r' := hrr'.symm.pos
  have hr'i : r'⁻¹ = 1 - r⁻¹ := by linarith [hrr'.inv_add_inv_eq_one]
  have hp'i : p'⁻¹ = q⁻¹ + r'⁻¹ := by linarith [hpp'.inv_add_inv_eq_one]
  have hr'2 : 2 ≤ r' := by
    have h : r'⁻¹ < (2 : ℝ)⁻¹ := by
      rw [hr'i]
      linarith [inv_pos.2 hq0]
    exact ((inv_lt_inv₀ hr'0 two_pos).1 h).le
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 hr.ne'
  have hmul : (r - 1) * r' = r := by
    rw [hrr'.conjugate_eq]
    field_simp
  refine schattenENorm_le fun n e f he hf ↦ ?_
  unfold schattenSum
  set X : Fin n → ℂ := fun i ↦ ⟪f i, (S * T) (e i)⟫_ℂ with hX
  set N : ℝ≥0∞ := ∑ i, (‖X i‖₊ : ℝ≥0∞) ^ r with hN
  rcases eq_or_ne N 0 with hN0 | hN0
  · rw [hN0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact bot_le
  have hNtop : N ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ ↦
    ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.coe_ne_top
  set β : Fin n → ℂ := fun i ↦ ((‖X i‖ ^ (r - 1) : ℝ) : ℂ) with hβ
  have hβnn : ∀ i, (‖β i‖₊ : ℝ≥0∞) = (‖X i‖₊ : ℝ≥0∞) ^ (r - 1) := fun i ↦ by
    simp only [hβ]
    rw [← ofReal_norm_eq_coe_nnnorm', Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
      ofReal_norm_eq_coe_nnnorm']
  set D : H →L[ℂ] H := diagOp β e f with hD
  have hDr : schattenENorm r' D ≤ N ^ (1 / r') := by
    rw [one_div, ENNReal.le_rpow_inv_iff hr'0]
    refine (schattenENorm_diagOp_rpow_le (by linarith) β he hf).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hβnn, ← ENNReal.rpow_mul, hmul]
  have hterm : ∀ i, (‖⟪f i, (S * (T * D)) (f i)⟫_ℂ‖₊ : ℝ≥0∞) = (‖X i‖₊ : ℝ≥0∞) ^ r :=
    fun i ↦ by
      have h1 : (S * (T * D)) (f i) = β i • (S * T) (e i) := by
        change S (T (D (f i))) = _
        rw [hD, diagOp_apply_self β e hf i, map_smul, map_smul]
        rfl
      have h2 := ENNReal.rpow_add_of_nonneg (x := (‖X i‖₊ : ℝ≥0∞)) (r - 1) 1 (by linarith)
        zero_le_one
      rw [sub_add_cancel, ENNReal.rpow_one] at h2
      rw [h1, inner_smul_right, nnnorm_mul, ENNReal.coe_mul, hβnn]
      exact h2.symm
  have h1 : N ≤ schattenENorm 1 (S * (T * D)) := by
    have h := rpow_sum_le_schattenENorm (p := 1) (S * (T * D)) hf hf
    simp only [ENNReal.rpow_one, div_one] at h
    exact le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ (hterm i).symm) h
  have h2 : schattenENorm 1 (S * (T * D)) ≤ schattenENorm p S * schattenENorm p' (T * D) :=
    schattenENorm_one_mul_le_mul hpp' S (T * D)
  have h3 : schattenENorm p' (T * D) ≤ schattenENorm q T * schattenENorm r' D :=
    schattenENorm_mul_le_mul_of_two_le hq2 hr'2 hp'i T D
  have h4 : N ≤ schattenENorm p S * schattenENorm q T * N ^ (1 / r') :=
    h1.trans (h2.trans ((mul_le_mul' le_rfl (h3.trans (mul_le_mul' le_rfl hDr))).trans_eq
      (mul_assoc _ _ _).symm))
  have h5 : N ^ (1 / r) = N * (N ^ (1 / r'))⁻¹ := by
    have e1 : 1 / r = 1 + -(1 / r') := by
      rw [one_div, one_div, hr'i]
      ring
    rw [e1, ENNReal.rpow_add _ _ hN0 hNtop, ENNReal.rpow_one, ENNReal.rpow_neg]
  rw [h5, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul h4

/-- **Hölder's inequality for the Schatten norms**: `‖S T‖_r ≤ ‖S‖_p ‖T‖_q` for bounded
operators `S`, `T` and `1/r = 1/p + 1/q`, `1 ≤ r`, in `[0, ∞]`
([Sim15, Theorem 3.7.6]). -/
theorem schattenENorm_mul_le_mul {p q r : ℝ} (hr : 1 ≤ r) (hp : 0 < p) (hq : 0 < q)
    (hrpq : r⁻¹ = p⁻¹ + q⁻¹) (S T : H →L[ℂ] H) :
    schattenENorm r (S * T) ≤ schattenENorm p S * schattenENorm q T := by
  rcases hr.eq_or_lt with rfl | hr1
  · rw [inv_one] at hrpq
    have hp1 : 1 < p := by
      have h : p⁻¹ < 1 := by linarith [inv_pos.2 hq]
      exact (inv_lt_one₀ hp).1 h
    exact schattenENorm_one_mul_le_mul (Real.holderConjugate_iff.2 ⟨hp1, hrpq.symm⟩) S T
  · by_cases hp2 : p < 2
    · exact schattenENorm_mul_le_mul_of_lt_two hr1 hp2 hp hq hrpq S T
    by_cases hq2 : q < 2
    · have h := schattenENorm_mul_le_mul_of_lt_two hr1 hq2 hq hp
        (by rw [hrpq, add_comm]) (star T) (star S)
      rwa [← star_mul, schattenENorm_star, schattenENorm_star, schattenENorm_star,
        mul_comm (schattenENorm q T)] at h
    · exact schattenENorm_mul_le_mul_of_two_le (not_lt.1 hp2) (not_lt.1 hq2) hrpq S T

/-! ### The Banach spaces `B_p(H)` -/

section Schatten

variable {p q r : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The product of an operator of `B_p(H)` and an operator of `B_q(H)` is in `B_r(H)`,
`1/r = 1/p + 1/q`. -/
theorem Schatten.schattenENorm_mul_lt_top (hr : 1 ≤ r) (hrpq : r⁻¹ = p⁻¹ + q⁻¹)
    (S : Schatten H p) (T : Schatten H q) : schattenENorm r (S.toCLM * T.toCLM) < ⊤ :=
  (schattenENorm_mul_le_mul hr (zero_lt_one.trans_le Fact.out) (zero_lt_one.trans_le Fact.out)
    hrpq _ _).trans_lt (ENNReal.mul_lt_top S.schattenENorm_lt_top T.schattenENorm_lt_top)

/-- **Hölder's inequality in `B_p(H)`**: `‖S T‖_r ≤ ‖S‖_p ‖T‖_q` for `S ∈ B_p(H)`,
`T ∈ B_q(H)` and `1/r = 1/p + 1/q`. -/
theorem Schatten.norm_mk_mul_le [Fact (1 ≤ r)] (hrpq : r⁻¹ = p⁻¹ + q⁻¹) (S : Schatten H p)
    (T : Schatten H q) :
    ‖Schatten.mk (p := r) (S.toCLM * T.toCLM)
      (Schatten.schattenENorm_mul_lt_top Fact.out hrpq S T)‖ ≤ ‖S‖ * ‖T‖ := by
  refine Schatten.norm_le_of_le (by positivity) ?_
  rw [Schatten.toCLM_mk, ENNReal.ofReal_mul (norm_nonneg S), Schatten.ofReal_norm,
    Schatten.ofReal_norm]
  exact schattenENorm_mul_le_mul Fact.out (zero_lt_one.trans_le Fact.out)
    (zero_lt_one.trans_le Fact.out) hrpq _ _

end Schatten

end LocallyConvex.LieGroups
