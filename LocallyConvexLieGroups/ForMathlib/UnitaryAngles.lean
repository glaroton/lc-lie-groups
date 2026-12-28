/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.ForMathlib.SchattenSingular
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The `p`-norm of the arguments of the eigenvalues of a unitary operator

Let `u` be a unitary operator of a complex Hilbert space `H` with a Hilbert basis of
eigenvectors, of eigenvalues `μⱼ`. We bound the variation of `(∑ⱼ |arg μⱼ|ᵖ)^{1/p}`, `1 ≤ p < ∞`,
by the `p`-Schatten norm. It is the main step of the proof that the one-parameter groups are
minimizing in the `p`-Schatten unitary groups (`Metric/UnitarySchattenRadius.lean`).

For `0 < c < 1` let `H_c(ρ) = (2/c) arcsin(c ρ / 2)` (`chordAngle`). For `|z| = 1`,
`H_c(|z - 1|) → |arg z|` as `c → 1` (`tendsto_chordAngle`). Let

  `N_c(u) = sup (∑ₖ H_c(|⟨aₖ, u aₖ⟩ - 1|)ᵖ)^{1/p}`

over the finite orthonormal families `(aₖ)` (`angleNorm`).

## Main results

* `angleNorm_le_tsum`, `le_angleNorm`: `N_c(u) = (∑ⱼ H_c(|μⱼ - 1|)ᵖ)^{1/p}`, as two inequalities.
* `angleNorm_le_add`: for `u`, `u'` unitary with `‖u - u'‖_p ≤ 1`, `u'` with a Hilbert basis of
  eigenvectors, `N_c(u') ≤ N_c(u) + ‖u - u'‖_p + 2 (1 - c²)^{-1/2} ‖u - u'‖_p²`.
* `le_add_integral_of_local_le`: an estimate of this type, summed over the partitions of an
  interval, bounds the variation along a curve by its length.

## Proof

The function `H_c` is increasing and convex on `[0, 2]`, and `H_c(0) = 0`. For a unit vector `a`,
`⟨a, u a⟩ - 1 = ∑ⱼ |⟨bⱼ, a⟩|² (μⱼ - 1)`, so by Jensen's inequality
`H_c(|⟨a, u a⟩ - 1|)ᵖ ≤ ∑ⱼ |⟨bⱼ, a⟩|² H_c(|μⱼ - 1|)ᵖ`; summing over an orthonormal family gives
`angleNorm_le_tsum`.

For `angleNorm_le_add` let `a` be a unit eigenvector of `u'`, `u' a = μ a`, and `T = u - u'`.
Then `⟨a, u a⟩ = μ (1 + w)` with `w = ⟨u' a, T a⟩`, and `Re w = -‖T a‖² / 2`, because `u` and `u'`
are isometric. Hence `1 + w` is at distance at most `2 ‖T a‖²` from `e^{iσ}`, `σ = Im w`. The
function `α ↦ H_c(|e^{iα} - 1|)` is `1`-Lipschitz, and `H_c` is Lipschitz on `[0, 2]` with
constant `(1 - c²)^{-1/2}`, so

  `H_c(|μ - 1|) ≤ |⟨u' a, T a⟩| + H_c(|⟨a, u a⟩ - 1|) + 2 (1 - c²)^{-1/2} ⟨a, T* T a⟩`.

The `p`-norms of the three terms, for `a` in a basis of eigenvectors of `u'`, are bounded by
`‖T‖_p`, `N_c(u)` and `2 (1 - c²)^{-1/2} ‖T* T‖_p`.

## Subtleties

* The regularization `c < 1` is needed: `ρ ↦ 2 arcsin(ρ / 2)` is not Lipschitz at `ρ = 2`, that
  is, at the eigenvalue `-1`.
* The unitaries `u` and `u'` do not commute, and nothing is said on the eigenvalues of a
  product; Thompson's formula `e^x e^y = e^{u x u* + v y v*}`, used in [ALV14], is not needed.
* The proof is for the `p`-norms: it uses Minkowski's inequality in `ℓᵖ` and the variational
  formula of the `p`-Schatten norm.

## References

* [ALV14] J. Antezana, G. Larotonda, A. Varela, *Optimal paths for symmetric actions in the
  unitary group*, Comm. Math. Phys. 328 (2014), 481–497.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace

noncomputable section

namespace LocallyConvex.LieGroups

universe u

/-! ### The regularized angle -/

/-- `H_c(ρ) = (2/c) arcsin(c ρ / 2)`. For `c = 1` and `ρ = |z - 1|`, `|z| = 1`, it is `|arg z|`. -/
def chordAngle (c ρ : ℝ) : ℝ := 2 / c * Real.arcsin (c * ρ / 2)

@[simp] theorem chordAngle_zero (c : ℝ) : chordAngle c 0 = 0 := by simp [chordAngle]

theorem continuous_chordAngle (c : ℝ) : Continuous (chordAngle c) := by
  unfold chordAngle
  exact continuous_const.mul (Real.continuous_arcsin.comp (by fun_prop))

variable {c : ℝ}

theorem monotone_chordAngle (hc : 0 < c) : Monotone (chordAngle c) := fun x y hxy ↦ by
  unfold chordAngle
  refine mul_le_mul_of_nonneg_left (Real.monotone_arcsin ?_) (by positivity)
  gcongr

theorem chordAngle_nonneg (hc : 0 < c) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ chordAngle c ρ := by
  rw [← chordAngle_zero c]
  exact monotone_chordAngle hc hρ

theorem hasDerivAt_chordAngle (hc : 0 < c) (hc1 : c < 1) {ρ : ℝ} (h0 : 0 ≤ ρ) (h2 : ρ ≤ 2) :
    HasDerivAt (chordAngle c) (1 / √(1 - (c * ρ / 2) ^ 2)) ρ := by
  have h1 : c * ρ / 2 < 1 := by nlinarith
  have h3 : 0 ≤ c * ρ / 2 := by positivity
  have h := (Real.hasDerivAt_arcsin (by linarith) h1.ne).comp ρ
    (((hasDerivAt_id ρ).const_mul c).div_const 2)
  have h' := h.const_mul (2 / c)
  refine h'.congr_deriv ?_
  field_simp

/-- `H_c` is convex on `[0, 2]`. -/
theorem convexOn_chordAngle (hc : 0 < c) (hc1 : c < 1) :
    ConvexOn ℝ (Icc 0 2) (chordAngle c) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 2) (continuous_chordAngle c).continuousOn
    ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_chordAngle hc hc1 hx.1.le hx.2.le).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    rw [(hasDerivAt_chordAngle hc hc1 hx.1.le hx.2.le).deriv,
      (hasDerivAt_chordAngle hc hc1 hy.1.le hy.2.le).deriv]
    have h1 : c * y / 2 < 1 := by nlinarith [hy.2]
    have h0 : 0 ≤ c * x / 2 := by have := hx.1.le; positivity
    have h2 : c * x / 2 ≤ c * y / 2 := by gcongr
    refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by nlinarith)) (Real.sqrt_le_sqrt ?_)
    nlinarith

/-- `H_c` is Lipschitz on `[0, 2]`, with constant `(1 - c²)^{-1/2}`. -/
theorem chordAngle_le_add (hc : 0 < c) (hc1 : c < 1) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 2) : chordAngle c y ≤ chordAngle c x + 1 / √(1 - c ^ 2) * (y - x) := by
  have h := (convex_Icc (0 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := chordAngle c) (f' := fun ρ ↦ 1 / √(1 - (c * ρ / 2) ^ 2)) (C := 1 / √(1 - c ^ 2))
    (fun ρ (hρ : ρ ∈ Icc (0 : ℝ) 2) ↦
      (hasDerivAt_chordAngle hc hc1 hρ.1 hρ.2).hasDerivWithinAt)
    (fun ρ (hρ : ρ ∈ Icc (0 : ℝ) 2) ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      have h0 : 0 ≤ c * ρ / 2 := by have := hρ.1; positivity
      have h1 : c * ρ / 2 ≤ c := by nlinarith [hρ.2]
      refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by nlinarith)) (Real.sqrt_le_sqrt ?_)
      nlinarith)
    ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 hxy)] at h
  linarith [le_abs_self (chordAngle c y - chordAngle c x)]

/-- `H_c(|e^{iα} - 1|) = |(2/c) arcsin(c sin(α/2))|`. -/
theorem chordAngle_norm_exp_sub_one (hc : 0 < c) (α : ℝ) :
    chordAngle c ‖Complex.exp (α * Complex.I) - 1‖ =
      |2 / c * Real.arcsin (c * Real.sin (α / 2))| := by
  have harc : ∀ x : ℝ, Real.arcsin |x| = |Real.arcsin x| := fun x ↦ by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.arcsin_nonneg.2 h)]
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.arcsin_nonpos.2 h), Real.arcsin_neg]
  rw [mul_comm (α : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one, chordAngle, abs_mul,
    abs_of_pos (by positivity : 0 < 2 / c), ← harc, abs_mul, abs_of_pos hc, Real.norm_eq_abs,
    abs_mul, abs_two]
  congr 2
  ring

/-- `α ↦ (2/c) arcsin(c sin(α/2))` is `1`-Lipschitz. -/
theorem abs_arcsin_sin_sub_le (hc : 0 < c) (hc1 : c < 1) (α β : ℝ) :
    |2 / c * Real.arcsin (c * Real.sin (β / 2)) - 2 / c * Real.arcsin (c * Real.sin (α / 2))| ≤
      |β - α| := by
  have hlt : ∀ x : ℝ, |c * Real.sin (x / 2)| < 1 := fun x ↦ by
    rw [abs_mul, abs_of_pos hc]
    nlinarith [Real.abs_sin_le_one (x / 2), abs_nonneg (Real.sin (x / 2))]
  have hd : ∀ x : ℝ, HasDerivAt (fun x ↦ 2 / c * Real.arcsin (c * Real.sin (x / 2)))
      (Real.cos (x / 2) / √(1 - (c * Real.sin (x / 2)) ^ 2)) x := fun x ↦ by
    have hx := abs_lt.1 (hlt x)
    have h := ((Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).comp x
      (((Real.hasDerivAt_sin (x / 2)).comp x ((hasDerivAt_id x).div_const 2)).const_mul c))
    refine (h.const_mul (2 / c)).congr_deriv ?_
    field_simp
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun x _ ↦ (hd x).hasDerivWithinAt) (fun x _ ↦ by
      have hx := abs_lt.1 (hlt x)
      have hpos : 0 < 1 - (c * Real.sin (x / 2)) ^ 2 := by nlinarith
      rw [norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_le_one (Real.sqrt_pos.2 hpos), Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      have h1 := Real.sin_sq_add_cos_sq (x / 2)
      have h2 : c ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.sin (x / 2)))])
    (mem_univ α) (mem_univ β)
  simpa only [Real.norm_eq_abs, one_mul] using h

/-- The regularized angle of `μ`, compared with that of `μ z`, for `z` close to `e^{iσ}`. -/
theorem chordAngle_le_of_norm_sub_exp_le (hc : 0 < c) (hc1 : c < 1) {μ z : ℂ} {σ ε : ℝ}
    (hμ : ‖μ‖ = 1) (hε : ‖z - Complex.exp (σ * Complex.I)‖ ≤ ε) :
    chordAngle c ‖μ - 1‖ ≤ |σ| + chordAngle c ‖μ * z - 1‖ + 1 / √(1 - c ^ 2) * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hμe : μ = Complex.exp (μ.arg * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I μ
    rw [hμ, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hrot : μ * Complex.exp (σ * Complex.I) =
      Complex.exp (((μ.arg + σ : ℝ) : ℂ) * Complex.I) := by
    nth_rw 1 [hμe]
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have h1 : chordAngle c ‖μ - 1‖ ≤ |σ| + chordAngle c ‖μ * Complex.exp (σ * Complex.I) - 1‖ := by
    rw [hrot]
    nth_rw 1 [hμe]
    rw [chordAngle_norm_exp_sub_one hc, chordAngle_norm_exp_sub_one hc]
    have h := abs_arcsin_sin_sub_le hc hc1 (μ.arg + σ) μ.arg
    rw [show μ.arg - (μ.arg + σ) = -σ by ring, abs_neg] at h
    have h' := abs_sub_abs_le_abs_sub (2 / c * Real.arcsin (c * Real.sin (μ.arg / 2)))
      (2 / c * Real.arcsin (c * Real.sin ((μ.arg + σ) / 2)))
    linarith
  have h2 : ‖μ * Complex.exp (σ * Complex.I) - 1‖ ≤ ‖μ * z - 1‖ + ε := by
    have e : μ * Complex.exp (σ * Complex.I) - 1 =
        (μ * z - 1) - μ * (z - Complex.exp (σ * Complex.I)) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hμ, one_mul]
    linarith
  have h3 : ‖μ * Complex.exp (σ * Complex.I) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hμ, Complex.norm_exp_ofReal_mul_I, norm_one]
    norm_num
  have hK : 0 ≤ 1 / √(1 - c ^ 2) := by positivity
  have h4 : chordAngle c ‖μ * Complex.exp (σ * Complex.I) - 1‖ ≤
      chordAngle c ‖μ * z - 1‖ + 1 / √(1 - c ^ 2) * ε := by
    rcases le_total ‖μ * Complex.exp (σ * Complex.I) - 1‖ ‖μ * z - 1‖ with h | h
    · have := monotone_chordAngle hc h
      have := mul_nonneg hK hε0
      linarith
    · refine (chordAngle_le_add hc hc1 (norm_nonneg _) h h3).trans ?_
      have := mul_le_mul_of_nonneg_left (show ‖μ * Complex.exp (σ * Complex.I) - 1‖ -
        ‖μ * z - 1‖ ≤ ε by linarith) hK
      linarith
  linarith

/-- `H_c(|e^{iθ} - 1|) → |θ|` as `c → 1`, for `|θ| ≤ π`. -/
theorem tendsto_chordAngle {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    Tendsto (fun c ↦ chordAngle c ‖Complex.exp (θ * Complex.I) - 1‖) (𝓝[<] 1) (𝓝 |θ|) := by
  have hcont : ContinuousAt (fun c ↦ chordAngle c ‖Complex.exp (θ * Complex.I) - 1‖) 1 := by
    unfold chordAngle
    refine ContinuousAt.mul (continuousAt_const.div continuousAt_id one_ne_zero) ?_
    exact Real.continuous_arcsin.continuousAt.comp (by fun_prop)
  have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  refine h.trans (le_of_eq ?_)
  congr 1
  have hθ' := abs_le.1 hθ
  rw [chordAngle_norm_exp_sub_one one_pos, one_mul,
    Real.arcsin_sin (by linarith [hθ'.1]) (by linarith [hθ'.2])]
  congr 1
  ring

/-! ### The functional `N_c` -/

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `N_c(u) = sup (∑ₖ H_c(|⟨aₖ, u aₖ⟩ - 1|)ᵖ)^{1/p}`, over the finite orthonormal families
`(aₖ)`. -/
def angleNorm (p c : ℝ) (u : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (a : Fin n → H) (_ : Orthonormal ℂ a),
    (∑ k, ENNReal.ofReal (chordAngle c ‖⟪a k, u (a k)⟫_ℂ - 1‖) ^ p) ^ (1 / p)

variable {p : ℝ}

theorem le_angleNorm {κ : Type*} [Fintype κ] (u : H →L[ℂ] H) {a : κ → H}
    (ha : Orthonormal ℂ a) :
    (∑ k, ENNReal.ofReal (chordAngle c ‖⟪a k, u (a k)⟫_ℂ - 1‖) ^ p) ^ (1 / p) ≤
      angleNorm p c u := by
  have h : (∑ k, ENNReal.ofReal (chordAngle c ‖⟪a ((Fintype.equivFin κ).symm k),
      u (a ((Fintype.equivFin κ).symm k))⟫_ℂ - 1‖) ^ p) ^ (1 / p) ≤ angleNorm p c u :=
    le_iSup_of_le (Fintype.card κ) (le_iSup_of_le (fun k ↦ a ((Fintype.equivFin κ).symm k))
      (le_iSup_of_le (ha.comp _ (Fintype.equivFin κ).symm.injective) le_rfl))
  refine le_of_eq_of_le ?_ h
  congr 1
  exact (Equiv.sum_comp (Fintype.equivFin κ).symm
    fun k ↦ ENNReal.ofReal (chordAngle c ‖⟪a k, u (a k)⟫_ℂ - 1‖) ^ p).symm

theorem angleNorm_one (hp : 0 < p) : angleNorm p c (1 : H →L[ℂ] H) = 0 := by
  refine le_antisymm (iSup_le fun n ↦ iSup_le fun a ↦ iSup_le fun ha ↦ ?_) bot_le
  have h : ∀ k, ⟪a k, (1 : H →L[ℂ] H) (a k)⟫_ℂ - 1 = 0 := fun k ↦ by
    change ⟪a k, a k⟫_ℂ - 1 = 0
    rw [inner_self_eq_norm_sq_to_K, ha.1 k]
    simp
  simp only [h, norm_zero, chordAngle_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp,
    Finset.sum_const_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp), le_refl]

section Eigen

variable {ι : Type*} (b : HilbertBasis ι ℂ H) {u : H →L[ℂ] H} {μ : ι → ℂ}

/-- **Jensen's inequality** for `H_c` and the weights `|⟨bⱼ, a⟩|²`, `(bⱼ)` a Hilbert basis of
eigenvectors of `u`. -/
theorem ofReal_chordAngle_inner_le (hc : 0 < c) (hc1 : c < 1) (hμ : ∀ j, ‖μ j‖ = 1)
    (hu : ∀ j, u (b j) = μ j • b j) {a : H} (ha : ‖a‖ = 1) :
    ENNReal.ofReal (chordAngle c ‖⟪a, u a⟫_ℂ - 1‖) ≤
      ∑' j, (‖⟪b j, a⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 * ENNReal.ofReal (chordAngle c ‖μ j - 1‖) := by
  classical
  have hρ : ∀ j, ‖μ j - 1‖ ∈ Icc (0 : ℝ) 2 := fun j ↦
    ⟨norm_nonneg _, (norm_sub_le _ _).trans (by rw [hμ, norm_one]; norm_num)⟩
  have hsum : HasSum (fun j ↦ ((‖⟪b j, a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * (μ j - 1)) (⟪a, u a⟫_ℂ - 1) := by
    have h := ((innerSL ℂ a).comp (u - 1)).hasSum (b.hasSum_repr a)
    have e1 : ((innerSL ℂ a).comp (u - 1)) a = ⟪a, u a⟫_ℂ - 1 := by
      change ⟪a, u a - a⟫_ℂ = _
      rw [inner_sub_right, inner_self_eq_norm_sq_to_K, ha]
      simp
    rw [e1] at h
    refine h.congr_fun fun j ↦ ?_
    change _ = ⟪a, u (b.repr a j • b j) - b.repr a j • b j⟫_ℂ
    rw [map_smul, hu, ← smul_sub, b.repr_apply_apply,
      show μ j • b j - b j = (μ j - 1) • b j by rw [sub_smul, one_smul], smul_smul,
      inner_smul_right, ← inner_conj_symm a (b j)]
    have := Complex.mul_conj' ⟪b j, a⟫_ℂ
    push_cast
    rw [← this]
    ring
  have hw : ∀ F : Finset ι, ∑ j ∈ F, ‖⟪b j, a⟫_ℂ‖ ^ 2 ≤ 1 := fun F ↦ by
    have := Orthonormal.sum_inner_products_le a b.orthonormal (s := F)
    rwa [ha, one_pow] at this
  have hF : ∀ F : Finset ι, ENNReal.ofReal (chordAngle c
      ‖∑ j ∈ F, ((‖⟪b j, a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * (μ j - 1)‖) ≤
      ∑' j, (‖⟪b j, a⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 * ENNReal.ofReal (chordAngle c ‖μ j - 1‖) := fun F ↦ by
    have h1 : ‖∑ j ∈ F, ((‖⟪b j, a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * (μ j - 1)‖ ≤
        ∑ j ∈ F, ‖⟪b j, a⟫_ℂ‖ ^ 2 * ‖μ j - 1‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 := (convexOn_chordAngle hc hc1).map_add_sum_le (t := F)
      (w := fun j ↦ ‖⟪b j, a⟫_ℂ‖ ^ 2) (p := fun j ↦ ‖μ j - 1‖) (q := 0)
      (v := 1 - ∑ j ∈ F, ‖⟪b j, a⟫_ℂ‖ ^ 2) (fun j _ ↦ by positivity) (by ring)
      (fun j _ ↦ hρ j) (by linarith [hw F]) (by simp)
    simp only [smul_eq_mul, mul_zero, zero_add, chordAngle_zero] at h2
    refine (ENNReal.ofReal_le_ofReal ((monotone_chordAngle hc h1).trans h2)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      mul_nonneg (by positivity) (chordAngle_nonneg hc (norm_nonneg _))]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) (_root_.sum_le_tsum F)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm_eq_coe_nnnorm']
  have hlim : Tendsto (fun F : Finset ι ↦ ENNReal.ofReal (chordAngle c
      ‖∑ j ∈ F, ((‖⟪b j, a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * (μ j - 1)‖)) atTop
      (𝓝 (ENNReal.ofReal (chordAngle c ‖⟪a, u a⟫_ℂ - 1‖))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (((continuous_chordAngle c).tendsto _).comp ((continuous_norm.tendsto _).comp hsum))
  exact le_of_tendsto hlim (Eventually.of_forall hF)

/-- `N_c(u) ≤ (∑ⱼ H_c(|μⱼ - 1|)ᵖ)^{1/p}` for a unitary `u` with a Hilbert basis of eigenvectors, of
eigenvalues `μⱼ`; the opposite inequality is `le_angleNorm`. -/
theorem angleNorm_le_tsum (hc : 0 < c) (hc1 : c < 1) (hp : 1 ≤ p) (hμ : ∀ j, ‖μ j‖ = 1)
    (hu : ∀ j, u (b j) = μ j • b j) :
    angleNorm p c u ≤ (∑' j, ENNReal.ofReal (chordAngle c ‖μ j - 1‖) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine iSup_le fun n ↦ iSup_le fun a ↦ iSup_le fun ha ↦
    ENNReal.rpow_le_rpow ?_ (by positivity)
  have hbo : ∀ j k, j ≠ k → ⟪b j, b k⟫_ℂ = 0 := fun j k h ↦ b.orthonormal.2 h
  calc ∑ k, ENNReal.ofReal (chordAngle c ‖⟪a k, u (a k)⟫_ℂ - 1‖) ^ p
      ≤ ∑ k, ∑' j, (‖⟪b j, a k⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal (chordAngle c ‖μ j - 1‖) ^ p := Finset.sum_le_sum fun k _ ↦
        (ENNReal.rpow_le_rpow (ofReal_chordAngle_inner_le b hc hc1 hμ hu (ha.1 k)) hp0.le).trans
          (rpow_tsum_mul_le_tsum_mul_rpow hp _ _ (tsum_nnnorm_inner_sq_le_one hbo
            (fun j ↦ (b.orthonormal.1 j).le) (ha.1 k).le))
    _ = ∑' j, (∑ k, (‖⟪b j, a k⟫_ℂ‖₊ : ℝ≥0∞) ^ 2) *
          ENNReal.ofReal (chordAngle c ‖μ j - 1‖) ^ p := by
        rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
        simp only [Finset.sum_mul]
    _ ≤ ∑' j, ENNReal.ofReal (chordAngle c ‖μ j - 1‖) ^ p := by
        refine tsum_le_tsum fun j ↦ mul_le_of_le_one_left' ?_
        have h := sum_nnnorm_inner_sq_le_one Finset.univ (fun k l hkl ↦ ha.2 hkl)
          (fun k ↦ (ha.1 k).le) (b.orthonormal.1 j).le
        refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ ↦ ?_) h
        rw [show ‖⟪b j, a k⟫_ℂ‖₊ = ‖⟪a k, b j⟫_ℂ‖₊ from NNReal.eq (norm_inner_symm _ _)]

end Eigen

variable [CompleteSpace H]

/-- **The basic estimate**: for unitary operators `u`, `u'` with `‖u - u'‖_p ≤ 1`, such that `u'`
has a Hilbert basis of eigenvectors,
`N_c(u') ≤ N_c(u) + ‖u - u'‖_p + 2 (1 - c²)^{-1/2} ‖u - u'‖_p²`. -/
theorem angleNorm_le_add (hc : 0 < c) (hc1 : c < 1) (hp : 1 ≤ p) {u u' : H →L[ℂ] H}
    (hu : u ∈ unitary (H →L[ℂ] H)) (hu' : u' ∈ unitary (H →L[ℂ] H))
    {ι : Type*} (b : HilbertBasis ι ℂ H) {μ : ι → ℂ} (hμ : ∀ j, ‖μ j‖ = 1)
    (hb : ∀ j, u' (b j) = μ j • b j) (h1 : schattenENorm p (u - u') ≤ 1) :
    angleNorm p c u' ≤ angleNorm p c u + schattenENorm p (u - u') +
      ENNReal.ofReal (2 / √(1 - c ^ 2)) * schattenENorm p (u - u') ^ 2 := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hnu : ∀ x, ‖u x‖ = ‖x‖ := fun x ↦ Unitary.norm_map ⟨u, hu⟩ x
  have hnu' : ∀ x, ‖u' x‖ = ‖x‖ := fun x ↦ Unitary.norm_map ⟨u', hu'⟩ x
  set T := u - u' with hT
  set K : ℝ := 2 / √(1 - c ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hTop : (‖T‖₊ : ℝ≥0∞) ≤ schattenENorm p T := nnnorm_le_schattenENorm hp0 T
  have hT1 : ‖T‖ ≤ 1 := by exact_mod_cast hTop.trans h1
  -- the pointwise estimate
  have key : ∀ j, ENNReal.ofReal (chordAngle c ‖⟪b j, u' (b j)⟫_ℂ - 1‖) ≤
      ENNReal.ofReal (chordAngle c ‖⟪b j, u (b j)⟫_ℂ - 1‖) +
        (‖⟪u' (b j), T (b j)⟫_ℂ‖₊ : ℝ≥0∞) +
        ENNReal.ofReal K * ‖⟪b j, (star T * T) (b j)⟫_ℂ‖₊ := fun j ↦ by
    have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
    have hself : ∀ x : H, ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have e0 : ⟪b j, u' (b j)⟫_ℂ = μ j := by
      rw [hb, inner_smul_right, hself, hbj]
      simp
    set z : ℂ := ⟪u' (b j), u (b j)⟫_ℂ with hz
    have hμz : μ j * z = ⟪b j, u (b j)⟫_ℂ := by
      rw [hz, hb, inner_smul_left, ← mul_assoc, Complex.mul_conj', hμ]
      simp
    set w : ℂ := ⟪u' (b j), T (b j)⟫_ℂ with hw
    have hzw : z = 1 + w := by
      have e : T (b j) = u (b j) - u' (b j) := rfl
      rw [hw, e, inner_sub_right, hself, hnu', hbj]
      simp [hz]
    have hTb : ‖T (b j)‖ ≤ 1 := by
      have := T.le_opNorm (b j)
      rw [hbj, mul_one] at this
      exact this.trans hT1
    have hwn : ‖w‖ ≤ ‖T (b j)‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) (u' (b j)) (T (b j))
      rwa [hnu', hbj, one_mul] at this
    have hwre : w.re = -(‖T (b j)‖ ^ 2 / 2) := by
      have h := norm_add_sq (𝕜 := ℂ) (u' (b j)) (T (b j))
      have e : u' (b j) + T (b j) = u (b j) := by
        change u' (b j) + (u (b j) - u' (b j)) = _
        abel
      rw [e, hnu, hnu', hbj] at h
      change 1 ^ 2 = 1 ^ 2 + 2 * w.re + ‖T (b j)‖ ^ 2 at h
      linarith
    have him : |w.im| ≤ ‖T (b j)‖ := (Complex.abs_im_le_norm w).trans hwn
    have hε : ‖z - Complex.exp (w.im * Complex.I)‖ ≤ 2 * ‖T (b j)‖ ^ 2 := by
      have hn : ‖(w.im : ℂ) * Complex.I‖ = |w.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h2 := Complex.norm_exp_sub_one_sub_id_le (x := (w.im : ℂ) * Complex.I)
        (by rw [hn]; exact him.trans hTb)
      rw [hn] at h2
      have e : z - Complex.exp (w.im * Complex.I) = (w.re : ℂ) -
          (Complex.exp (w.im * Complex.I) - 1 - w.im * Complex.I) := by
        rw [hzw]
        nth_rw 1 [← Complex.re_add_im w]
        ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, hwre, abs_neg, abs_of_nonneg (by positivity)]
      have h3 : |w.im| ^ 2 ≤ ‖T (b j)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) him 2
      nlinarith [sq_nonneg ‖T (b j)‖]
    have h := chordAngle_le_of_norm_sub_exp_le hc hc1 (hμ j) hε
    rw [hμz] at h
    have hTT : ‖⟪b j, (star T * T) (b j)⟫_ℂ‖ = ‖T (b j)‖ ^ 2 := by
      have e : ⟪b j, (star T * T) (b j)⟫_ℂ = ⟪T (b j), T (b j)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        exact ContinuousLinearMap.adjoint_inner_right T (b j) (T (b j))
      rw [e, hself, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e0, ← ofReal_norm_eq_coe_nnnorm', ← ofReal_norm_eq_coe_nnnorm', hTT,
      ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_add (chordAngle_nonneg hc (norm_nonneg _))
        (norm_nonneg _), ← ENNReal.ofReal_add (add_nonneg (chordAngle_nonneg hc (norm_nonneg _))
        (norm_nonneg _)) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (h.trans ?_)
    have h4 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have h5 : 1 / √(1 - c ^ 2) * (2 * ‖T (b j)‖ ^ 2) = K * ‖T (b j)‖ ^ 2 := by
      rw [hK]
      ring
    linarith
  -- Minkowski, for finitely many vectors of the basis
  refine (angleNorm_le_tsum b hc hc1 hp hμ hb).trans ?_
  rw [one_div, ENNReal.rpow_inv_le_iff hp0, tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff hp0, ← one_div, ← Finset.sum_coe_sort F]
  have hbF : Orthonormal ℂ fun k : F ↦ b k := b.orthonormal.comp _ Subtype.val_injective
  have hbF' : Orthonormal ℂ fun k : F ↦ u' (b k) := by
    refine ⟨fun k ↦ (hnu' _).trans (hbF.1 k), fun k l hkl ↦ ?_⟩
    change ⟪u' (b k), u' (b l)⟫_ℂ = 0
    rw [hb, hb, inner_smul_left, inner_smul_right]
    have h0 : ⟪b k, b l⟫_ℂ = 0 := hbF.2 hkl
    rw [h0, mul_zero, mul_zero]
  have hbμ : ∀ j, ⟪b j, u' (b j)⟫_ℂ = μ j := fun j ↦ by
    rw [hb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
    simp
  calc (∑ k : F, ENNReal.ofReal (chordAngle c ‖μ k - 1‖) ^ p) ^ (1 / p)
      ≤ (∑ k : F, ((ENNReal.ofReal (chordAngle c ‖⟪b k, u (b k)⟫_ℂ - 1‖) +
          (‖⟪u' (b k), T (b k)⟫_ℂ‖₊ : ℝ≥0∞)) +
          ENNReal.ofReal K * ‖⟪b k, (star T * T) (b k)⟫_ℂ‖₊) ^ p) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ ↦
          ENNReal.rpow_le_rpow ?_ hp0.le) (by positivity)
        rw [← hbμ]
        exact key k
    _ ≤ (∑ k : F, (ENNReal.ofReal (chordAngle c ‖⟪b k, u (b k)⟫_ℂ - 1‖) +
          (‖⟪u' (b k), T (b k)⟫_ℂ‖₊ : ℝ≥0∞)) ^ p) ^ (1 / p) +
          (∑ k : F, (ENNReal.ofReal K * ‖⟪b k, (star T * T) (b k)⟫_ℂ‖₊) ^ p) ^ (1 / p) :=
        ENNReal.Lp_add_le _ _ _ hp
    _ ≤ (angleNorm p c u + schattenENorm p T) +
          ENNReal.ofReal K * schattenENorm p T ^ 2 := by
        refine add_le_add ((ENNReal.Lp_add_le _ _ _ hp).trans (add_le_add
          (le_angleNorm u hbF) (rpow_sum_le_schattenENorm T hbF hbF'))) ?_
        have h3 := rpow_sum_le_schattenENorm (p := p) (star T * T) hbF hbF
        have h4 : schattenENorm p (star T * T) ≤ schattenENorm p T ^ 2 := by
          refine (schattenENorm_mul_le hp (star T) T).trans ?_
          rw [show ‖star T‖₊ = ‖T‖₊ from NNReal.eq (norm_star T), sq]
          exact mul_le_mul' hTop le_rfl
        simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
        exact mul_le_mul' le_rfl (h3.trans h4)

/-! ### From local to global -/

omit [CompleteSpace H] in
/-- If `f(t) ≤ f(s) + ℓ + K ℓ²` for `ℓ = ∫ₛᵗ v ≤ 1`, then `f(c) ≤ f(a) + ∫ₐᶜ v`: sum over a
partition and refine. -/
theorem le_add_integral_of_local_le {f : ℝ → ℝ≥0∞} {v : ℝ → ℝ} (hv : Continuous v)
    (hv0 : ∀ t, 0 ≤ v t) {K : ℝ} (hK : 0 ≤ K) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ s t, s ≤ t → ∫ r in s..t, v r ≤ 1 →
      f t ≤ f s + ENNReal.ofReal ((∫ r in s..t, v r) + K * (∫ r in s..t, v r) ^ 2)) :
    f c ≤ f a + ENNReal.ofReal (∫ r in a..c, v r) := by
  have hint : ∀ s t, IntervalIntegrable v MeasureTheory.volume s t :=
    fun s t ↦ hv.intervalIntegrable s t
  have hpos : ∀ s t, s ≤ t → 0 ≤ ∫ r in s..t, v r := fun s t hst ↦
    intervalIntegral.integral_nonneg hst fun r _ ↦ hv0 r
  have key : ∀ ε : ℝ, 0 < ε → f c ≤ f a + ENNReal.ofReal ((1 + ε) * ∫ r in a..c, v r) := by
    intro ε hε
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hv.continuousOn (s := Icc a c))
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (left_mem_Icc.2 hac))
    set δ : ℝ := min 1 (ε / (K + 1)) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    have hKδ : K * δ ≤ ε := by
      have h1 : K * δ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK
      have h2 : K * (ε / (K + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      exact h1.trans h2
    obtain ⟨n, hn⟩ := exists_nat_gt (M * (c - a) / δ)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt
      (div_nonneg (mul_nonneg hM0 (sub_nonneg.2 hac)) hδ0.le) hn
    set η : ℝ := (c - a) / n with hη
    have hη0 : 0 ≤ η := div_nonneg (sub_nonneg.2 hac) hn0.le
    have hηn : n * η = c - a := by rw [hη]; field_simp
    have hMη : M * η ≤ δ := by
      rw [hη, mul_div_assoc', div_le_iff₀ hn0]
      rw [div_lt_iff₀ hδ0] at hn
      linarith
    have hstep : ∀ i : ℕ, i ≤ n →
        f (a + i * η) ≤ f a + ENNReal.ofReal ((1 + ε) * ∫ r in a..(a + i * η), v r) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
        have hst : a + i * η ≤ a + ((i + 1 : ℕ) : ℝ) * η := by
          push_cast
          nlinarith
        have ht : a + ((i + 1 : ℕ) : ℝ) * η ≤ c := by
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hi' hη0]
        have hs : a ≤ a + i * η := by
          have : (0 : ℝ) ≤ i * η := by positivity
          linarith
        have hℓ : ∫ r in (a + i * η)..(a + ((i + 1 : ℕ) : ℝ) * η), v r ≤ δ := by
          have h1 := intervalIntegral.integral_mono_on hst (hint _ _)
            (intervalIntegrable_const (c := M)) fun r hr ↦
              (le_abs_self (v r)).trans (hM r ⟨hs.trans hr.1, hr.2.trans ht⟩)
          rw [intervalIntegral.integral_const, smul_eq_mul] at h1
          refine h1.trans (le_of_eq_of_le ?_ hMη)
          push_cast
          ring
        have h0 := hpos _ _ hst
        have h2 := h _ _ hst (hℓ.trans (min_le_left _ _))
        refine h2.trans ((add_le_add_left (ih (Nat.le_of_succ_le hi)) _).trans ?_)
        rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hpos _ _ hs))
          (by positivity)]
        refine add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint a (a + i * η)) (hint (a + i * η) (a + ((i + 1 : ℕ) : ℝ) * η))]
        have h3 := mul_le_mul_of_nonneg_left hℓ hK
        nlinarith [mul_le_mul_of_nonneg_right (h3.trans hKδ) h0]
    have hend := hstep n le_rfl
    rwa [hηn, add_sub_cancel] at hend
  have hlim : Tendsto (fun ε : ℝ ↦ f a + ENNReal.ofReal ((1 + ε) * ∫ r in a..c, v r))
      (𝓝[>] 0) (𝓝 (f a + ENNReal.ofReal (∫ r in a..c, v r))) := by
    refine Tendsto.const_add _ ((ENNReal.continuous_ofReal.tendsto _).comp ?_)
    have h1 : Continuous fun ε : ℝ ↦ (1 + ε) * ∫ r in a..c, v r := by fun_prop
    have h2 := h1.tendsto 0
    rw [add_zero, one_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε ↦ key ε hε)

end LocallyConvex.LieGroups
