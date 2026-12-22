/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Exponential.Derivative
public import LocallyConvexLieGroups.LieAlgebra.Adjoint
public import LocallyConvexLieGroups.ForMathlib.ExpDerivative
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The inverse of `δ(exp)` in unit groups of Banach algebras ([Lar19, §4])

Let `A` be a real Banach algebra and `exp : A → A^×` the exponential series. For `x ∈ A`, let
`T_x = R_x - L_x = -ad x`, so that `‖T_x‖ ≤ 2 ‖x‖`. We prove:

* `UnitGroup.exp_mul_mul_exp`: `e^{-s x} y e^{s x} = e^{s T_x} y`.
* `UnitGroup.dexp_eq`: `δ(exp)_x y = e^{-x} exp_{*x}(y) = Φ(T_x) y`, where
  `Φ(T) = ∫₀¹ e^{s T} ds = ∑ Tⁿ / (n + 1)!` is the entire function `(e^T - 1) / T` of `T`.
* `UnitGroup.bernoulliOp_mul_expIntegral`: for `‖T‖ < 2π`, the Bernoulli series
  `P(T) = ∑ Bₙ Tⁿ / n!` (the Taylor series of `T / (e^T - 1)`) inverts `Φ(T)`.
* `UnitGroup.abs_bernoulli_div_factorial_le`: `|Bₙ| / n! ≤ 4 / (2π)ⁿ`, from `ζ(2k)`.
* `UnitGroup.norm_le_dexp` (**the uniform bound**): for `‖x‖ ≤ r < π`,
  `‖y‖ ≤ 4π / (π - r) · ‖δ(exp)_x y‖`.

Since `‖ad z‖ ≤ 2 ‖z‖`, the differential of the exponential is invertible on the ball of
radius `π`; this is how it is shown in [Lar26], with the holomorphic functional calculus (cf.
[Upm85, Lemma 2.11] and, for complex algebras, [Bel06, Proposition A.48]: `exp` is an analytic
bijection from the elements with spectrum in the strip `|Im ζ| < π` onto those with spectrum in
`ℂ ∖ (-∞, 0]`). Here
the series of `T / (e^T - 1)` takes the place of the functional calculus and gives an explicit
bound. In particular it applies to the unitary group of a Hilbert space
(`‖w‖ < π`, [Lar19, §5.1.1]). For an invariant norm `ν` on a Banach–Lie subgroup whose exponential
is that of `A`, it gives the hypothesis `hbd` of `MBLieGroup.IsExp.isExpBall_of_norm_le` when
`ν` is comparable with the norm of `A`: `‖y‖ ≤ c ν(y)`, and each `{ν ≤ r}` with `r < R` lies in a
ball `{‖x‖ ≤ r'}` with `r' < π`. Without a comparison `hbd` can fail: on `ℓ^∞` with
`ν(y) = supₙ |yₙ| / (n + 1)`, `δ(exp)_0` is the identity and `‖eₙ‖ = 1`, `ν(eₙ) = 1 / (n + 1)`.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [G. Larotonda, *Estructuras geométricas para las variedades de Banach*][Lar26]
* [D. Beltiță, *Smooth Homogeneous Structures in Operator Theory*][Bel06]
* [H. Upmeier, *Symmetric Banach Manifolds and Jordan C\*-Algebras*][Upm85]
-/

@[expose] public section

open Set Filter Finset MeasureTheory Real
open scoped Topology Nat

noncomputable section

namespace LocallyConvex.LieGroups.UnitGroup

universe u

/-! ### Bernoulli numbers -/

/-- `∑_{k + l = n} (B_k / k!) (1 / (l + 1)!) = δ_{n 0}`: the Taylor series of `T / (e^T - 1)`
inverts that of `(e^T - 1) / T`. -/
theorem sum_antidiagonal_bernoulli (n : ℕ) :
    ∑ kl ∈ antidiagonal n, ((bernoulli kl.1 : ℝ) / kl.1 !) * (1 / ((kl.2 + 1)! : ℝ)) =
      if n = 0 then 1 else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h := congrArg (fun q : ℚ ↦ (q : ℝ) / ((n + 1)! : ℝ)) (sum_bernoulli (n + 1))
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Finset.sum_div] at h
  convert h using 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 1 by omega)
    rw [show n + 1 - k = n - k + 1 by omega] at e
    rw [← e]
    push_cast
    have h1 : (k ! : ℝ) ≠ 0 := by positivity
    have h2 : ((n - k + 1)! : ℝ) ≠ 0 := by positivity
    have h3 : ((n + 1).choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    field_simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [show n ≠ 0 by omega]

/-- **`|Bₙ| / n! ≤ 4 / (2π)ⁿ`**, from `|B_{2k}| / (2k)! = 2 ζ(2k) / (2π)^{2k} ≤ 2 ζ(2) / (2π)^{2k}`
and `B_{2k+1} = 0` for `k ≥ 1`. -/
theorem abs_bernoulli_div_factorial_le (n : ℕ) :
    |(bernoulli n : ℝ)| / n ! ≤ 4 / (2 * π) ^ n := by
  have hπ := pi_pos
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    have hS := hasSum_zeta_nat hk.ne'
    set S := (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * π ^ (2 * k) *
      bernoulli (2 * k) / (2 * k)!
    have hS0 : 0 ≤ S := hS.nonneg fun n ↦ by positivity
    have hS1 : S ≤ π ^ 2 / 6 := by
      refine hasSum_le (fun m ↦ ?_) hS hasSum_zeta_two
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [hk.ne']
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ hm1 (by omega))
    have e2 : (2 : ℝ) ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have key : (2 * π) ^ (2 * k) * (|(bernoulli (2 * k) : ℝ)| / (2 * k)!) = 2 * S := by
      rw [← abs_of_nonneg hS0]
      simp only [S, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hπ, Nat.abs_cast, abs_two]
      rw [mul_pow, e2]
      ring
    have hpos : 0 < (2 * π) ^ (2 * k) := by positivity
    rw [le_div_iff₀ hpos, mul_comm, key]
    have : π ^ 2 ≤ 12 := by nlinarith [pi_lt_d2]
    linarith
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
      rw [le_div_iff₀ (by positivity)]
      linarith [pi_lt_four]
    · rw [bernoulli_eq_bernoulli'_of_ne_one (by omega),
        bernoulli'_eq_zero_of_odd (by exact odd_two_mul_add_one k) (by omega)]
      simp only [Rat.cast_zero, abs_zero, zero_div]
      positivity

/-! ### Operators -/

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- `T_x y = y x - x y`, i.e. `T_x = -ad x`. -/
def negAd (x : A) : A →L[ℝ] A :=
  (ContinuousLinearMap.mul ℝ A).flip x - ContinuousLinearMap.mul ℝ A x

omit [CompleteSpace A] in
@[simp] theorem negAd_apply (x y : A) : negAd x y = y * x - x * y := rfl

omit [CompleteSpace A] in
theorem norm_negAd_le (x : A) : ‖negAd x‖ ≤ 2 * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
    rw [negAd_apply]
    calc ‖y * x - x * y‖ ≤ ‖y‖ * ‖x‖ + ‖x‖ * ‖y‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = 2 * ‖x‖ * ‖y‖ := by ring

omit [CompleteSpace A] in
theorem smul_mul_smul_clm (a b : ℝ) (X Y : A →L[ℝ] A) : (a • X) * (b • Y) = (a * b) • (X * Y) := by
  ext v
  simp [smul_smul, mul_comm]

omit [CompleteSpace A] in
theorem smul_pow_clm (s : ℝ) (T : A →L[ℝ] A) (n : ℕ) : (s • T) ^ n = s ^ n • T ^ n := by
  induction n with
  | zero => ext v; simp
  | succ n ih => rw [pow_succ, ih, smul_mul_smul_clm, ← pow_succ, ← pow_succ]

omit [CompleteSpace A] in
theorem norm_pow_le_clm (T : A →L[ℝ] A) (n : ℕ) : ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  rcases n with _ | n
  · simpa [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' T n.succ_pos

open NormedSpace in
/-- **Conjugation by `e^{-s x}` is `e^{s T_x}`**: `e^{-s x} y e^{s x} = e^{s T_x} y`. -/
theorem exp_mul_mul_exp (x y : A) (s : ℝ) :
    exp (-(s • x)) * y * exp (s • x) = exp (s • negAd x) y := by
  set T := negAd x
  set w : ℝ → A := fun s ↦ exp (s • -x) * y * exp (s • x)
  have hw : ∀ s, HasDerivAt w (T (w s)) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-x) s
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) x s
    have h := (h1.mul (hasDerivAt_const s y)).mul h2
    convert h using 1
    have c1 : Commute x (exp (s • -x)) := by
      rw [smul_neg]; exact ((Commute.refl x).smul_right s).neg_right.exp_right
    have c2 : Commute x (exp (s • x)) := ((Commute.refl x).smul_right s).exp_right
    simp only [T, w, negAd_apply, Pi.mul_apply, mul_zero, add_zero]
    rw [mul_neg, ← c1.eq, mul_assoc (exp (s • -x) * y), ← c2.eq]
    noncomm_ring
  set u : ℝ → A := fun s ↦ exp (s • -T) (w s)
  have hu : ∀ s, HasDerivAt u 0 s := by
    intro s
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-T) s).clm_apply (hw s)
    convert h using 1
    simp
  have hconst : ∀ s, u s = y := by
    intro s
    have := is_const_of_deriv_eq_zero (fun t ↦ (hu t).differentiableAt)
      (fun t ↦ (hu t).deriv) s 0
    rw [this]
    simp [u, w]
  have hinv : exp (s • T) * exp (s • -T) = 1 := by
    have hb : ∀ B : A →L[ℝ] A, B ∈ Metric.eball (0 : A →L[ℝ] A) (expSeries ℝ (A →L[ℝ] A)).radius :=
      fun B ↦ by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _
    rw [smul_neg, ← exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.refl _).neg_right (hb _)
      (hb _), add_neg_cancel, NormedSpace.exp_zero]
  have : w s = exp (s • T) (u s) := by
    change w s = (exp (s • T) * exp (s • -T)) (w s)
    rw [hinv]
    rfl
  rw [hconst] at this
  rw [← this, ← smul_neg]

/-! ### `δ(exp)` as a function of `T_x` -/

/-- `Φ(T) = ∑ Tⁿ / (n + 1)! = ∫₀¹ e^{s T} ds`, the entire function `(e^T - 1) / T` of `T`. -/
def expIntegral (T : A →L[ℝ] A) : A →L[ℝ] A := ∑' n : ℕ, ((n + 1)! : ℝ)⁻¹ • T ^ n

/-- `P(T) = ∑ Bₙ Tⁿ / n!`, the Taylor series of `T / (e^T - 1)`, convergent for `‖T‖ < 2π`. -/
def bernoulliOp (T : A →L[ℝ] A) : A →L[ℝ] A := ∑' n : ℕ, ((bernoulli n : ℝ) / n !) • T ^ n

omit [CompleteSpace A] in
theorem summable_norm_expIntegral (T : A →L[ℝ] A) :
    Summable fun n : ℕ ↦ ‖((n + 1)! : ℝ)⁻¹ • T ^ n‖ := by
  refine (Real.summable_pow_div_factorial ‖T‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le n.le_succ))
    (norm_pow_le_clm T n) (norm_nonneg _) (by positivity)

omit [CompleteSpace A] in
theorem norm_bernoulli_smul_pow_le (T : A →L[ℝ] A) (n : ℕ) :
    ‖((bernoulli n : ℝ) / n !) • T ^ n‖ ≤ 4 * (‖T‖ / (2 * π)) ^ n := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  calc |(bernoulli n : ℝ)| / n ! * ‖T ^ n‖ ≤ 4 / (2 * π) ^ n * ‖T‖ ^ n :=
        mul_le_mul (abs_bernoulli_div_factorial_le n) (norm_pow_le_clm T n) (norm_nonneg _)
          (by positivity)
    _ = 4 * (‖T‖ / (2 * π)) ^ n := by rw [div_pow]; ring

omit [CompleteSpace A] in
theorem summable_norm_bernoulliOp {T : A →L[ℝ] A} (hT : ‖T‖ < 2 * π) :
    Summable fun n : ℕ ↦ ‖((bernoulli n : ℝ) / n !) • T ^ n‖ := by
  have hq : ‖T‖ / (2 * π) < 1 := (div_lt_one (by positivity)).mpr hT
  exact ((summable_geometric_of_lt_one (by positivity) hq).mul_left 4).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_bernoulli_smul_pow_le T)

/-- `Φ(T) = ∫₀¹ e^{s T} ds`. -/
theorem hasSum_integral_exp (T : A →L[ℝ] A) :
    HasSum (fun n : ℕ ↦ ((n + 1)! : ℝ)⁻¹ • T ^ n) (∫ s in (0 : ℝ)..1, NormedSpace.exp (s • T)) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := 1)
    (F := fun (n : ℕ) (s : ℝ) ↦ ((n ! : ℝ)⁻¹ * s ^ n) • T ^ n)
    (f := fun s ↦ NormedSpace.exp (s • T)) (fun n _ ↦ ‖T‖ ^ n / n !)
    (fun n ↦ (by fun_prop : Continuous fun s : ℝ ↦ ((n ! : ℝ)⁻¹ * s ^ n) • T ^ n)
      |>.aestronglyMeasurable)
    (fun n ↦ ae_of_all _ fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n ! : ℝ)⁻¹),
        abs_pow, abs_of_pos hs.1, div_eq_inv_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc s ^ n * ‖T ^ n‖ ≤ 1 * ‖T‖ ^ n :=
            mul_le_mul (pow_le_one₀ hs.1.le hs.2) (norm_pow_le_clm T n) (norm_nonneg _)
              zero_le_one
        _ = ‖T‖ ^ n := one_mul _)
    (ae_of_all _ fun _ _ ↦ Real.summable_pow_div_factorial ‖T‖)
    intervalIntegrable_const
    (ae_of_all _ fun s _ ↦ by
      have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • T)
      simpa only [smul_pow_clm, smul_smul] using this)
  convert h using 1
  funext n
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_pow,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring_nf

theorem continuous_exp_smul (T : A →L[ℝ] A) : Continuous fun s : ℝ ↦ NormedSpace.exp (s • T) :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_exp_smul_const (𝕂 := ℝ) T s).continuousAt

/-- **`δ(exp)_x = Φ(T_x)`**: `e^{-x} exp_{*x}(y) = ∑ T_xⁿ y / (n + 1)!`. -/
theorem dexp_eq (x y : A) :
    MBLieGroup.IsExp.dexp (expUnit (A := A)) x y = expIntegral (negAd x) y := by
  set T := negAd x
  refine ((isExp_exp (A := A)).hasWeakIntegral_dexp x y).unique fun ℓ ↦ ?_
  have hAd : ∀ s : ℝ, MBLieGroup.AdAction (expUnit (A := A) (-(s • x)), y) =
      NormedSpace.exp (s • T) y := by
    intro s
    have h := Ad_apply (expUnit (A := A) (-(s • x))) (MBLieGroup.LieAlg.toModel.symm y)
    rw [LinearEquiv.apply_symm_apply] at h
    change MBLieGroup.LieAlg.toModel _ = _
    rw [h, (isExp_exp (A := A)).exp_neg, inv_inv, val_expUnit, ← (isExp_exp (A := A)).exp_neg,
      val_expUnit]
    exact exp_mul_mul_exp x y s
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • T)) volume 0 1 :=
    (continuous_exp_smul T).intervalIntegrable _ _
  simp_rw [hAd]
  rw [expIntegral, (hasSum_integral_exp T).tsum_eq,
    ContinuousLinearMap.intervalIntegral_apply hint y,
    ℓ.intervalIntegral_comp_comm ((continuous_exp_smul T).clm_apply continuous_const
      |>.intervalIntegrable _ _)]

/-! ### The inverse and the uniform bound -/

omit [CompleteSpace A] in
theorem sum_antidiagonal_smul_pow (T : A →L[ℝ] A) (a b : ℕ → ℝ) (n : ℕ) :
    ∑ kl ∈ antidiagonal n, (a kl.1 • T ^ kl.1) * (b kl.2 • T ^ kl.2) =
      (∑ kl ∈ antidiagonal n, a kl.1 * b kl.2) • T ^ n := by
  have h : ∀ kl ∈ antidiagonal n, (a kl.1 • T ^ kl.1) * (b kl.2 • T ^ kl.2) =
      (a kl.1 * b kl.2) • T ^ n := fun kl hkl ↦ by
    rw [mem_antidiagonal] at hkl
    rw [smul_mul_smul_clm, ← pow_add, hkl]
  rw [Finset.sum_congr rfl h]
  ext v
  simp [Finset.sum_smul]

omit [CompleteSpace A] in
theorem tsum_ite_smul_pow (T : A →L[ℝ] A) :
    ∑' n : ℕ, (if n = 0 then (1 : ℝ) else 0) • T ^ n = 1 := by
  rw [tsum_eq_single 0 fun n hn ↦ by simp only [hn, ite_false]; ext v; simp]
  ext v
  simp

/-- Two absolutely convergent power series in `T` whose coefficients multiply to `1` give
inverse operators. -/
theorem tsum_smul_pow_mul_eq_one (T : A →L[ℝ] A) (a b : ℕ → ℝ)
    (ha : Summable fun n ↦ ‖a n • T ^ n‖) (hb : Summable fun n ↦ ‖b n • T ^ n‖)
    (hab : ∀ n, ∑ kl ∈ antidiagonal n, a kl.1 * b kl.2 = if n = 0 then 1 else 0) :
    (∑' n, a n • T ^ n) * (∑' n, b n • T ^ n) = 1 := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb]
  simp_rw [sum_antidiagonal_smul_pow, hab]
  exact tsum_ite_smul_pow T

/-- **The Bernoulli series inverts `Φ(T)`** for `‖T‖ < 2π`. -/
theorem bernoulliOp_mul_expIntegral {T : A →L[ℝ] A} (hT : ‖T‖ < 2 * π) :
    bernoulliOp T * expIntegral T = 1 :=
  tsum_smul_pow_mul_eq_one T (fun k ↦ (bernoulli k : ℝ) / k !) (fun l ↦ ((l + 1)! : ℝ)⁻¹)
    (summable_norm_bernoulliOp hT) (summable_norm_expIntegral T) fun n ↦ by
      have := sum_antidiagonal_bernoulli n
      simp only [one_div] at this
      exact this

theorem expIntegral_mul_bernoulliOp {T : A →L[ℝ] A} (hT : ‖T‖ < 2 * π) :
    expIntegral T * bernoulliOp T = 1 :=
  tsum_smul_pow_mul_eq_one T (fun l ↦ ((l + 1)! : ℝ)⁻¹) (fun k ↦ (bernoulli k : ℝ) / k !)
    (summable_norm_expIntegral T) (summable_norm_bernoulliOp hT) fun n ↦ by
      rw [← sum_antidiagonal_bernoulli n, ← Finset.Nat.sum_antidiagonal_swap]
      simp only [Prod.fst_swap, Prod.snd_swap, one_div, mul_comm]

omit [CompleteSpace A] in
theorem norm_bernoulliOp_le {T : A →L[ℝ] A} (hT : ‖T‖ < 2 * π) :
    ‖bernoulliOp T‖ ≤ 4 / (1 - ‖T‖ / (2 * π)) := by
  have hq : ‖T‖ / (2 * π) < 1 := (div_lt_one (by positivity)).mpr hT
  have hg := (summable_geometric_of_lt_one (by positivity) hq).mul_left 4
  have hs := summable_norm_bernoulliOp hT
  calc ‖bernoulliOp T‖ ≤ ∑' n : ℕ, ‖((bernoulli n : ℝ) / n !) • T ^ n‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, 4 * (‖T‖ / (2 * π)) ^ n := hs.tsum_le_tsum (norm_bernoulli_smul_pow_le T) hg
    _ = 4 / (1 - ‖T‖ / (2 * π)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq, ← div_eq_mul_inv]

/-- **`δ(exp)_x` is invertible for `‖x‖ < π`**, with inverse `P(T_x)`. -/
theorem bernoulliOp_dexp {x : A} (hx : ‖x‖ < π) (y : A) :
    bernoulliOp (negAd x) (MBLieGroup.IsExp.dexp (expUnit (A := A)) x y) = y := by
  have hT : ‖negAd x‖ < 2 * π := (norm_negAd_le x).trans_lt (by linarith)
  rw [dexp_eq]
  change (bernoulliOp (negAd x) * expIntegral (negAd x)) y = y
  rw [bernoulliOp_mul_expIntegral hT]
  rfl

theorem dexp_bernoulliOp {x : A} (hx : ‖x‖ < π) (y : A) :
    MBLieGroup.IsExp.dexp (expUnit (A := A)) x (bernoulliOp (negAd x) y) = y := by
  have hT : ‖negAd x‖ < 2 * π := (norm_negAd_le x).trans_lt (by linarith)
  rw [dexp_eq]
  change (expIntegral (negAd x) * bernoulliOp (negAd x)) y = y
  rw [expIntegral_mul_bernoulliOp hT]
  rfl

/-- **The uniform bound on `(e^{-x} exp_{*x})⁻¹`** ([Lar19, §4]): for `‖x‖ ≤ r < π`,
`‖y‖ ≤ 4π / (π - r) · ‖δ(exp)_x y‖`. -/
theorem norm_le_dexp {r : ℝ} (hr : r < π) {x : A} (hx : ‖x‖ ≤ r) (y : A) :
    ‖y‖ ≤ 4 * π / (π - r) * ‖MBLieGroup.IsExp.dexp (expUnit (A := A)) x y‖ := by
  have hπ := pi_pos
  have hr0 : 0 ≤ r := (norm_nonneg x).trans hx
  have hT : ‖negAd x‖ ≤ 2 * r := (norm_negAd_le x).trans (by linarith)
  have hT' : ‖negAd x‖ < 2 * π := hT.trans_lt (by linarith)
  have hq : ‖negAd x‖ / (2 * π) ≤ r / π := by
    rw [div_le_div_iff₀ (by positivity) hπ]; nlinarith
  have hq1 : r / π < 1 := (div_lt_one hπ).mpr hr
  calc ‖y‖ = ‖bernoulliOp (negAd x) (MBLieGroup.IsExp.dexp (expUnit (A := A)) x y)‖ := by
        rw [bernoulliOp_dexp (hx.trans_lt hr)]
    _ ≤ ‖bernoulliOp (negAd x)‖ * ‖MBLieGroup.IsExp.dexp (expUnit (A := A)) x y‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 4 / (1 - r / π) * ‖MBLieGroup.IsExp.dexp (expUnit (A := A)) x y‖ := by
        refine mul_le_mul_of_nonneg_right ((norm_bernoulliOp_le hT').trans ?_) (norm_nonneg _)
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    _ = 4 * π / (π - r) * ‖MBLieGroup.IsExp.dexp (expUnit (A := A)) x y‖ := by
        congr 1
        field_simp

/-- The bound in the form of the hypothesis `hbd` of `MBLieGroup.IsExp.isExpBall_of_norm_le`
with `R = π`. -/
theorem exists_norm_le_dexp :
    ∀ r < π, ∃ C, ∀ w : A, ‖w‖ ≤ r → ∀ y : A,
      ‖y‖ ≤ C * ‖MBLieGroup.IsExp.dexp (expUnit (A := A)) w y‖ :=
  fun _ hr ↦ ⟨_, fun _ hw y ↦ norm_le_dexp hr hw y⟩

end LocallyConvex.LieGroups.UnitGroup
