/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.ForMathlib.SchmidtBasis

/-!
# The Schatten norms in terms of the singular values

The `p`-Schatten norm of `ForMathlib/Schatten.lean` is defined by a variational formula,
without singular values. This file identifies it with the classical expression: for `1 ≤ p`
and every bounded operator `T` of a complex Hilbert space,

  `‖T‖_p = (∑ₙ sₙ(T)ᵖ)^{1/p}`,

where `sₙ(T)` are the singular values of `ForMathlib/SingularValues.lean`, both sides possibly
infinite ([Sim15, Propositions 3.6.5 and 3.7.2]).

## Main results

* `schattenENorm_rpow_eq_tsum_basis`: `‖T‖_pᵖ = ∑ₖ ‖T bₖ‖ᵖ` for a Hilbert basis `(bₖ)` such
  that the vectors `T bₖ` are mutually orthogonal (a Schmidt basis; `‖T‖_pᵖ = tr |T|ᵖ`).
* `tsum_singularValue_rpow_eq_tsum_basis`: `∑ₙ sₙ(T)ᵖ = ∑ₖ ‖T bₖ‖ᵖ` for such a basis.
* `schattenENorm_eq_top_of_not_isCompactOperator`: an operator which is not compact has
  infinite `p`-Schatten norm, `0 < p`; `Schatten.isCompactOperator`: the operators of `B_p(H)`
  are compact.
* `schattenENorm_rpow_eq_tsum_singularValue`, `schattenENorm_eq_rpow_tsum_singularValue`:
  `‖T‖_pᵖ = ∑ₙ sₙ(T)ᵖ` for every bounded `T` and `1 ≤ p`.
* `Schatten.summable_singularValue_rpow`, `Schatten.norm_rpow_eq_tsum`: for `T ∈ B_p(H)`, the
  series `∑ₙ sₙ(T)ᵖ` converges to `‖T‖_pᵖ`.

## Proof

For a Schmidt basis `(bₖ)` of `T`:

* `∑ₖ ‖T bₖ‖ᵖ ≤ ‖T‖_pᵖ`, taking `eₖ = bₖ` and `fₖ = T bₖ / ‖T bₖ‖` in the variational formula.
* `∑ᵢ |⟨fᵢ, T eᵢ⟩|ᵖ ≤ ∑ₖ ‖T bₖ‖ᵖ` for orthonormal families `(eᵢ)`, `(fᵢ)`: expanding `eᵢ` in the
  basis, `|⟨fᵢ, T eᵢ⟩| ≤ ∑ₖ wᵢₖ ‖T bₖ‖` with
  `wᵢₖ = (|⟨bₖ, eᵢ⟩|² + |⟨hₖ, fᵢ⟩|²)/2` and `hₖ = T bₖ / ‖T bₖ‖`. By Bessel's inequality the rows
  and the columns of `(wᵢₖ)` add up to at most `1`, and Jensen's inequality for `t ↦ tᵖ`
  (`rpow_tsum_mul_le_tsum_mul_rpow`) gives the claim
  (`sum_rpow_le_tsum_rpow_of_substochastic`).
* The comparison of `∑ₖ ‖T bₖ‖ᵖ` with `∑ₙ sₙ(T)ᵖ` is in `ForMathlib/SchmidtBasis.lean`.

A compact operator has a Schmidt basis. If `T` is not compact, its singular values are bounded
below by some `c > 0`, so `∑ₙ sₙ(T)ᵖ = ∞`; and there are orthonormal sequences `(eₙ)`, `(fₙ)`
with `|⟨fₙ, T eₙ⟩| ≥ c/2` (`exists_unit_inner_ge`), so `‖T‖_p = ∞`.

## Subtleties

* The identity holds for every bounded operator, with value `∞` on both sides when `T` is not
  in `B_p(H)`; in particular when `T` is not compact.
* `1 ≤ p` is used in Jensen's inequality. For `0 < p < 1` the variational formula is not the
  Schatten quasi-norm; the statements with hypothesis `0 < p` (the lower bound
  `∑ₖ ‖T bₖ‖ᵖ ≤ ‖T‖_pᵖ`, the comparison with `∑ₙ sₙ(T)ᵖ` and the compactness) hold there.
* The Hilbert space need not be separable.

## References

* [Sim15] B. Simon, *Operator Theory. A Comprehensive Course in Analysis, Part 4*, Amer. Math.
  Soc., 2015, §3.5–§3.7.
* [GK69] I. C. Gohberg, M. G. Kreĭn, *Introduction to the theory of linear nonselfadjoint
  operators*, Transl. Math. Monogr. 18, Amer. Math. Soc., 1969, Chapter II, §2.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace

noncomputable section

namespace LocallyConvex.LieGroups

universe u v

/-! ### Jensen's inequality for substochastic weights -/

/-- Jensen's inequality for `t ↦ tᵖ` and weights of sum at most `1`. -/
theorem rpow_tsum_mul_le_tsum_mul_rpow {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (w μ : ι → ℝ≥0∞)
    (hw : ∑' k, w k ≤ 1) : (∑' k, w k * μ k) ^ p ≤ ∑' k, w k * μ k ^ p := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
  set q : ℝ := Real.conjExponent p with hq
  have hq0 : 0 < q := hpq.symm.pos
  rw [← ENNReal.le_rpow_inv_iff hp0, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hwk : ∀ k, w k = w k ^ (1 / p) * w k ^ (1 / q) := fun k ↦ by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), one_div, one_div,
      hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
  have h1 : ∑ k ∈ s, w k * μ k = ∑ k ∈ s, (w k ^ (1 / p) * μ k) * w k ^ (1 / q) :=
    Finset.sum_congr rfl fun k _ ↦ by
      nth_rw 1 [hwk k]
      ring
  have h2 : ∑ k ∈ s, (w k ^ (1 / p) * μ k) ^ p = ∑ k ∈ s, w k * μ k ^ p :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have h3 : ∑ k ∈ s, (w k ^ (1 / q)) ^ q = ∑ k ∈ s, w k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  rw [h1]
  refine (ENNReal.inner_le_Lp_mul_Lq s _ _ hpq).trans ?_
  rw [h2, h3, one_div]
  calc (∑ k ∈ s, w k * μ k ^ p) ^ p⁻¹ * (∑ k ∈ s, w k) ^ (1 / q)
      ≤ (∑' k, w k * μ k ^ p) ^ p⁻¹ * 1 :=
        mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) (by positivity))
          (ENNReal.rpow_le_one ((sum_le_tsum s).trans hw) (by positivity))
    _ = (∑' k, w k * μ k ^ p) ^ p⁻¹ := mul_one _

/-- If `cᵢ ≤ ∑ₖ wᵢₖ μₖ` for a matrix `(wᵢₖ)` whose rows and columns add up to at most `1`,
then `∑ᵢ cᵢᵖ ≤ ∑ₖ μₖᵖ`, `1 ≤ p`. -/
theorem sum_rpow_le_tsum_rpow_of_substochastic {ι κ : Type*} [Fintype κ] {p : ℝ}
    (hp : 1 ≤ p) (c : κ → ℝ≥0∞) (μ : ι → ℝ≥0∞) (w : κ → ι → ℝ≥0∞)
    (hrow : ∀ i, ∑' k, w i k ≤ 1) (hcol : ∀ k, ∑ i, w i k ≤ 1)
    (hc : ∀ i, c i ≤ ∑' k, w i k * μ k) : ∑ i, c i ^ p ≤ ∑' k, μ k ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  calc ∑ i, c i ^ p ≤ ∑ i, ∑' k, w i k * μ k ^ p :=
        Finset.sum_le_sum fun i _ ↦ (ENNReal.rpow_le_rpow (hc i) hp0).trans
          (rpow_tsum_mul_le_tsum_mul_rpow hp _ _ (hrow i))
    _ = ∑' k, ∑ i, w i k * μ k ^ p :=
        (Summable.tsum_finsetSum fun i _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' k, μ k ^ p := tsum_le_tsum fun k ↦ by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left' (hcol k)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem ofReal_norm_eq_coe_nnnorm' {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = (‖x‖₊ : ℝ≥0∞) := by
  rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]

/-- Bessel's inequality for mutually orthogonal vectors of norm at most `1`, in `ℝ≥0∞`. -/
theorem sum_nnnorm_inner_sq_le_one {κ : Type*} (s : Finset κ) {v : κ → H}
    (hv : ∀ j k, j ≠ k → ⟪v j, v k⟫_ℂ = 0) (hv1 : ∀ k, ‖v k‖ ≤ 1) {x : H} (hx : ‖x‖ ≤ 1) :
    ∑ k ∈ s, (‖⟪v k, x⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 ≤ 1 := by
  have h := sum_norm_inner_sq_le_one s hv hv1 hx
  have h' : ∑ k ∈ s, ‖⟪v k, x⟫_ℂ‖₊ ^ 2 ≤ (1 : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact h
  exact_mod_cast h'

/-- Bessel's inequality for mutually orthogonal vectors of norm at most `1`, in `ℝ≥0∞`. -/
theorem tsum_nnnorm_inner_sq_le_one {κ : Type*} {v : κ → H}
    (hv : ∀ j k, j ≠ k → ⟪v j, v k⟫_ℂ = 0) (hv1 : ∀ k, ‖v k‖ ≤ 1) {x : H} (hx : ‖x‖ ≤ 1) :
    ∑' k, (‖⟪v k, x⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 ≤ 1 := by
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ sum_nnnorm_inner_sq_le_one s hv hv1 hx

variable [CompleteSpace H] {p : ℝ}

/-! ### The Schatten norm in a Schmidt basis -/

section Basis

variable {ι : Type v} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
  (hb : ∀ j k, j ≠ k → ⟪T (b j), T (b k)⟫_ℂ = 0)
include hb

omit [CompleteSpace H] in
/-- `∑ᵢ |⟨fᵢ, T eᵢ⟩|ᵖ ≤ ∑ₖ ‖T bₖ‖ᵖ` for finite orthonormal families `(eᵢ)`, `(fᵢ)`. -/
theorem sum_nnnorm_inner_rpow_le_tsum (hp : 1 ≤ p) {κ : Type*} [Fintype κ] {e f : κ → H}
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) :
    ∑ i, (‖⟪f i, T (e i)⟫_ℂ‖₊ : ℝ≥0∞) ^ p ≤ ∑' k, (‖T (b k)‖₊ : ℝ≥0∞) ^ p := by
  set h : ι → H := fun k ↦ ((‖T (b k)‖⁻¹ : ℝ) : ℂ) • T (b k) with hh
  have hho : ∀ j k, j ≠ k → ⟪h j, h k⟫_ℂ = 0 := fun j k hjk ↦ by
    simp only [hh]
    rw [inner_smul_left, inner_smul_right, hb j k hjk, mul_zero, mul_zero]
  have hh1 : ∀ k, ‖h k‖ ≤ 1 := fun k ↦ by
    simp only [hh]
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hTb : ∀ k, T (b k) = ((‖T (b k)‖ : ℝ) : ℂ) • h k := fun k ↦ by
    simp only [hh]
    by_cases h0 : T (b k) = 0
    · simp [h0]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0),
        Complex.ofReal_one, one_smul]
  have hsym : ∀ x y : H, ‖⟪x, y⟫_ℂ‖₊ = ‖⟪y, x⟫_ℂ‖₊ := fun x y ↦
    NNReal.eq (norm_inner_symm x y)
  have he1 : ∀ i, ‖e i‖ ≤ 1 := fun i ↦ (he.1 i).le
  have hf1 : ∀ i, ‖f i‖ ≤ 1 := fun i ↦ (hf.1 i).le
  have hb1 : ∀ k, ‖b k‖ ≤ 1 := fun k ↦ (b.orthonormal.1 k).le
  have heo : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℂ = 0 := fun i j hij ↦ he.2 hij
  have hfo : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0 := fun i j hij ↦ hf.2 hij
  have hbo : ∀ j k, j ≠ k → ⟪b j, b k⟫_ℂ = 0 := fun j k hjk ↦ b.orthonormal.2 hjk
  have htwo : ((1 : ℝ≥0∞) + 1) * 2⁻¹ = 1 := by
    rw [one_add_one_eq_two, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  set w : κ → ι → ℝ≥0∞ := fun i k ↦
    ((‖⟪b k, e i⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 + (‖⟪h k, f i⟫_ℂ‖₊ : ℝ≥0∞) ^ 2) * 2⁻¹ with hw
  refine sum_rpow_le_tsum_rpow_of_substochastic hp _ (fun k ↦ (‖T (b k)‖₊ : ℝ≥0∞)) w
    (fun i ↦ ?_) (fun k ↦ ?_) fun i ↦ ?_
  · simp only [hw]
    rw [ENNReal.tsum_mul_right, tsum_add]
    refine le_trans ?_ htwo.le
    gcongr
    · exact tsum_nnnorm_inner_sq_le_one hbo hb1 (he1 i)
    · exact tsum_nnnorm_inner_sq_le_one hho hh1 (hf1 i)
  · simp only [hw]
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
    have h1 : ∑ i, (‖⟪b k, e i⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 ≤ 1 := by
      simp only [hsym (b k)]
      exact sum_nnnorm_inner_sq_le_one Finset.univ heo he1 (hb1 k)
    have h2 : ∑ i, (‖⟪h k, f i⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 ≤ 1 := by
      simp only [hsym (h k)]
      exact sum_nnnorm_inner_sq_le_one Finset.univ hfo hf1 (hh1 k)
    refine le_trans ?_ htwo.le
    gcongr
  · have hsum : HasSum (fun k ↦ ((innerSL ℂ (f i)).comp T) (b.repr (e i) k • b k))
        (((innerSL ℂ (f i)).comp T) (e i)) :=
      ((innerSL ℂ (f i)).comp T).hasSum (b.hasSum_repr (e i))
    change (‖((innerSL ℂ (f i)).comp T) (e i)‖₊ : ℝ≥0∞) ≤ _
    rw [← enorm_eq_nnnorm]
    refine hsum.enorm_le_of_bounded CompleteLattice.summable.hasSum fun k ↦ ?_
    have h1 : ⟪f i, T (b k)⟫_ℂ = ((‖T (b k)‖ : ℝ) : ℂ) * ⟪f i, h k⟫_ℂ := by
      conv_lhs => rw [hTb k]
      rw [inner_smul_right]
    have h2 : ‖((‖T (b k)‖ : ℝ) : ℂ)‖₊ = ‖T (b k)‖₊ := NNReal.eq (by simp)
    have hnn : ‖((innerSL ℂ (f i)).comp T) (b.repr (e i) k • b k)‖₊ =
        ‖⟪b k, e i⟫_ℂ‖₊ * ‖⟪h k, f i⟫_ℂ‖₊ * ‖T (b k)‖₊ := by
      change ‖⟪f i, T (b.repr (e i) k • b k)⟫_ℂ‖₊ = _
      rw [map_smul, inner_smul_right, b.repr_apply_apply, h1, nnnorm_mul, nnnorm_mul, h2,
        hsym (f i) (h k)]
      ring
    have hxz : ‖⟪b k, e i⟫_ℂ‖₊ * ‖⟪h k, f i⟫_ℂ‖₊ ≤
        (‖⟪b k, e i⟫_ℂ‖₊ ^ 2 + ‖⟪h k, f i⟫_ℂ‖₊ ^ 2) * 2⁻¹ := by
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [sq_nonneg (‖⟪b k, e i⟫_ℂ‖ - ‖⟪h k, f i⟫_ℂ‖)]
    have h3 := ENNReal.coe_le_coe.2 hxz
    rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_pow,
      ENNReal.coe_inv_two] at h3
    rw [enorm_eq_nnnorm, hnn, ENNReal.coe_mul, ENNReal.coe_mul]
    exact mul_le_mul' h3 le_rfl

omit [CompleteSpace H] in
/-- `∑ₖ ‖T bₖ‖ᵖ ≤ ‖T‖_pᵖ`. -/
theorem tsum_basis_rpow_le_schattenENorm_rpow (hp : 0 < p) :
    ∑' k, (‖T (b k)‖₊ : ℝ≥0∞) ^ p ≤ schattenENorm p T ^ p := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have h := rpow_sum_nnnorm_le_schattenENorm (p := p) hp T (e := fun k : F ↦ b k)
    (b.orthonormal.comp _ Subtype.val_injective)
    (fun k l hkl ↦ hb _ _ fun h' ↦ hkl (Subtype.ext h'))
  have h' := ENNReal.rpow_le_rpow h hp.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h'
  rwa [Finset.sum_coe_sort F (fun k ↦ (‖T (b k)‖₊ : ℝ≥0∞) ^ p)] at h'

omit [CompleteSpace H] in
/-- `‖T‖_pᵖ ≤ ∑ₖ ‖T bₖ‖ᵖ`, `1 ≤ p`. -/
theorem schattenENorm_rpow_le_tsum_basis (hp : 1 ≤ p) :
    schattenENorm p T ^ p ≤ ∑' k, (‖T (b k)‖₊ : ℝ≥0∞) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [← ENNReal.le_rpow_inv_iff hp0]
  refine schattenENorm_le fun n e f he hf ↦ ?_
  unfold schattenSum
  rw [one_div]
  exact ENNReal.rpow_le_rpow (sum_nnnorm_inner_rpow_le_tsum b hb hp he hf)
    (inv_nonneg.2 hp0.le)

omit [CompleteSpace H] in
/-- **The `p`-Schatten norm in a Schmidt basis**: `‖T‖_pᵖ = ∑ₖ ‖T bₖ‖ᵖ` for a Hilbert basis
`(bₖ)` such that the vectors `T bₖ` are mutually orthogonal, `1 ≤ p`. -/
theorem schattenENorm_rpow_eq_tsum_basis (hp : 1 ≤ p) :
    schattenENorm p T ^ p = ∑' k, (‖T (b k)‖₊ : ℝ≥0∞) ^ p :=
  le_antisymm (schattenENorm_rpow_le_tsum_basis b hb hp)
    (tsum_basis_rpow_le_schattenENorm_rpow b hb (zero_lt_one.trans_le hp))

omit [CompleteSpace H] in
/-- `∑ₖ ‖T bₖ‖ᵖ ≤ ∑ₙ sₙ(T)ᵖ`. -/
theorem tsum_basis_rpow_le_tsum_singularValue (hp : 0 < p) :
    ∑' k, (‖T (b k)‖₊ : ℝ≥0∞) ^ p ≤ ∑' n, ENNReal.ofReal (singularValue T n) ^ p := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have hφ : Monotone fun t : ℝ ↦ ENNReal.ofReal t ^ p := fun s t hst ↦
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hst) hp.le
  have h := sum_basis_le_sum_singularValue b hb hφ F
  simp only [ofReal_norm_eq_coe_nnnorm'] at h
  exact h.trans (sum_le_tsum _)

omit [CompleteSpace H] in
/-- `∑_{n < N} sₙ(T)ᵖ ≤ ∑ₖ ‖T bₖ‖ᵖ`. -/
theorem sum_singularValue_rpow_le_tsum_basis (hp : 0 < p) (N : ℕ) :
    ∑ n ∈ Finset.range N, ENNReal.ofReal (singularValue T n) ^ p ≤
      ∑' k, (‖T (b k)‖₊ : ℝ≥0∞) ^ p := by
  set S0 : ℝ≥0∞ := ∑ n ∈ Finset.range N, ENNReal.ofReal (singularValue T n) ^ p with hS0
  have key : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ENNReal.ofReal r ^ p * S0 ≤ ∑' k, (‖T (b k)‖₊ : ℝ≥0∞) ^ p := fun r hr0 hr1 ↦ by
    obtain ⟨F, -, hle⟩ := exists_finset_sum_singularValue_le b hb hp hr0 hr1 N
    simp only [ofReal_norm_eq_coe_nnnorm'] at hle
    refine le_trans (le_of_eq ?_) (hle.trans (sum_le_tsum F))
    rw [hS0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ENNReal.ofReal_mul hr0, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have hcont : Tendsto (fun r : ℝ ↦ ENNReal.ofReal r ^ p * S0) (𝓝[<] 1) (𝓝 (1 * S0)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
    have hc : Continuous fun r : ℝ ↦ ENNReal.ofReal r ^ p :=
      ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
    exact (hc.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
  rw [← one_mul S0]
  refine le_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr using key r hr.1.le hr.2

omit [CompleteSpace H] in
/-- `∑ₙ sₙ(T)ᵖ = ∑ₖ ‖T bₖ‖ᵖ` for a Hilbert basis `(bₖ)` such that the vectors `T bₖ` are
mutually orthogonal. -/
theorem tsum_singularValue_rpow_eq_tsum_basis (hp : 0 < p) :
    ∑' n, ENNReal.ofReal (singularValue T n) ^ p = ∑' k, (‖T (b k)‖₊ : ℝ≥0∞) ^ p := by
  refine le_antisymm ?_ (tsum_basis_rpow_le_tsum_singularValue b hb hp)
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N ↦ sum_singularValue_rpow_le_tsum_basis b hb hp N

end Basis

/-! ### Operators which are not compact -/

omit [CompleteSpace H] in
/-- If the singular values of `T` are at least `c > 0`, then for finite-dimensional subspaces
`E`, `F` there are unit vectors `x ⊥ E` and `y ⊥ F` with `|⟨y, T x⟩| ≥ c/2`. -/
theorem exists_unit_inner_ge {T : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hT : ∀ n, c ≤ singularValue T n) (E F : Submodule ℂ H) [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ F] :
    ∃ x ∈ Eᗮ, ∃ y ∈ Fᗮ, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ c / 2 ≤ ‖⟪y, T x⟫_ℂ‖ := by
  obtain ⟨m, hm⟩ := exists_starProjection_mem_rankLE E
  obtain ⟨m', hm'⟩ := exists_starProjection_mem_rankLE F
  set P : H →L[ℂ] H := Eᗮ.starProjection with hP
  set Q : H →L[ℂ] H := Fᗮ.starProjection with hQ
  have hG : F.starProjection * T + Q * T * E.starProjection ∈ rankLE (m' + m) :=
    rankLE_add (rankLE_mul_right hm' T) (rankLE_mul_left _ hm)
  have heq : T - (F.starProjection * T + Q * T * E.starProjection) = Q * T * P := by
    rw [hP, hQ, Submodule.starProjection_orthogonal', Submodule.starProjection_orthogonal']
    noncomm_ring
  have hnorm : c ≤ ‖Q * T * P‖ := by
    rw [← heq]
    exact (hT _).trans (singularValue_le_norm_sub T hG)
  obtain ⟨x0, hx0⟩ : ∃ x0, c / 2 * ‖x0‖ < ‖(Q * T * P) x0‖ := by
    by_contra hcon
    push Not at hcon
    have h1 := ContinuousLinearMap.opNorm_le_bound _ (by positivity) hcon
    linarith
  set x1 : H := P x0 with hx1
  set y1 : H := Q (T x1) with hy1
  have hy1' : (Q * T * P) x0 = y1 := rfl
  rw [hy1'] at hx0
  have hy1pos : 0 < ‖y1‖ := lt_of_le_of_lt (by positivity) hx0
  have hx1le : ‖x1‖ ≤ ‖x0‖ := (P.le_opNorm x0).trans
    (mul_le_of_le_one_left (norm_nonneg _) Eᗮ.starProjection_norm_le)
  have hx1pos : 0 < ‖x1‖ := by
    rw [norm_pos_iff]
    intro h0
    have h1 : y1 = 0 := by rw [hy1, h0, map_zero, map_zero]
    rw [h1, norm_zero] at hy1pos
    exact lt_irrefl _ hy1pos
  have hx1mem : x1 ∈ Eᗮ := Submodule.starProjection_apply_mem _ x0
  have hy1mem : y1 ∈ Fᗮ := Submodule.starProjection_apply_mem _ _
  have hinner : ⟪y1, T x1⟫_ℂ = ((‖y1‖ ^ 2 : ℝ) : ℂ) := by
    have hQy : Q y1 = y1 := Submodule.starProjection_eq_self_iff.2 hy1mem
    have h1 : ⟪y1, T x1⟫_ℂ = ⟪y1, y1⟫_ℂ := by
      conv_lhs => rw [← hQy]
      exact Submodule.inner_starProjection_left_eq_right _ _ _
    rw [h1, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  refine ⟨((‖x1‖⁻¹ : ℝ) : ℂ) • x1, Submodule.smul_mem _ _ hx1mem,
    ((‖y1‖⁻¹ : ℝ) : ℂ) • y1, Submodule.smul_mem _ _ hy1mem, ?_, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hx1pos.ne']
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hy1pos.ne']
  · rw [map_smul, inner_smul_left, inner_smul_right, hinner]
    have hval : ‖(starRingEnd ℂ) ((‖y1‖⁻¹ : ℝ) : ℂ) *
        (((‖x1‖⁻¹ : ℝ) : ℂ) * ((‖y1‖ ^ 2 : ℝ) : ℂ))‖ = ‖y1‖ / ‖x1‖ := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      field_simp
    rw [hval, le_div_iff₀ hx1pos]
    exact (mul_le_mul_of_nonneg_left hx1le (by positivity)).trans hx0.le

/-- **An operator which is not compact has infinite `p`-Schatten norm**, `0 < p`. -/
theorem schattenENorm_eq_top_of_not_isCompactOperator {T : H →L[ℂ] H}
    (hT : ¬ IsCompactOperator T) (hp : 0 < p) : schattenENorm p T = ⊤ := by
  classical
  obtain ⟨c, hc, hcs⟩ := exists_pos_le_singularValue hT
  have hstep : ∀ s : Finset (H × H),
      (∀ z ∈ s, ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 ∧ c / 2 ≤ ‖⟪z.2, T z.1⟫_ℂ‖) →
      ∃ y : H × H, (‖y.1‖ = 1 ∧ ‖y.2‖ = 1 ∧ c / 2 ≤ ‖⟪y.2, T y.1⟫_ℂ‖) ∧
        ∀ z ∈ s, ⟪z.1, y.1⟫_ℂ = 0 ∧ ⟪z.2, y.2⟫_ℂ = 0 := by
    intro s _
    obtain ⟨x, hx, y, hy, hx1, hy1, hxy⟩ := exists_unit_inner_ge hc hcs
      (Submodule.span ℂ ((s.image Prod.fst : Finset H) : Set H))
      (Submodule.span ℂ ((s.image Prod.snd : Finset H) : Set H))
    refine ⟨(x, y), ⟨hx1, hy1, hxy⟩, fun z hz ↦ ⟨?_, ?_⟩⟩
    · exact (Submodule.mem_orthogonal _ _).1 hx _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)))
    · exact (Submodule.mem_orthogonal _ _).1 hy _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)))
  obtain ⟨g, hg, hgr⟩ := exists_seq_of_forall_finset_exists
    (fun z : H × H ↦ ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 ∧ c / 2 ≤ ‖⟪z.2, T z.1⟫_ℂ‖)
    (fun z y : H × H ↦ ⟪z.1, y.1⟫_ℂ = 0 ∧ ⟪z.2, y.2⟫_ℂ = 0) hstep
  have he : Orthonormal ℂ fun n ↦ (g n).1 := by
    refine ⟨fun n ↦ (hg n).1, fun m n hmn ↦ ?_⟩
    rcases lt_or_gt_of_ne hmn with h | h
    · exact (hgr m n h).1
    · exact inner_eq_zero_symm.1 (hgr n m h).1
  have hf : Orthonormal ℂ fun n ↦ (g n).2 := by
    refine ⟨fun n ↦ (hg n).2.1, fun m n hmn ↦ ?_⟩
    rcases lt_or_gt_of_ne hmn with h | h
    · exact (hgr m n h).2
    · exact inner_eq_zero_symm.1 (hgr n m h).2
  by_contra htop
  have hX : schattenENorm p T ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le htop
  have hd : ENNReal.ofReal (c / 2) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hd hX
  have h1 := rpow_sum_le_schattenENorm (p := p) T
    (he.comp (Fin.val : Fin N → ℕ) Fin.val_injective) (hf.comp _ Fin.val_injective)
  have h2 := ENNReal.rpow_le_rpow h1 hp.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h2
  have h3 : (N : ℝ≥0∞) * ENNReal.ofReal (c / 2) ^ p ≤ schattenENorm p T ^ p := by
    refine le_trans ?_ h2
    calc (N : ℝ≥0∞) * ENNReal.ofReal (c / 2) ^ p
        = ∑ _i : Fin N, ENNReal.ofReal (c / 2) ^ p := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (by
          rw [← ofReal_norm_eq_coe_nnnorm']
          exact ENNReal.ofReal_le_ofReal (hg i).2.2) hp.le
  exact absurd h3 (not_le.2 hN)

/-- An operator of finite `p`-Schatten norm is compact, `0 < p`. -/
theorem isCompactOperator_of_schattenENorm_ne_top {T : H →L[ℂ] H} (hp : 0 < p)
    (h : schattenENorm p T ≠ ⊤) : IsCompactOperator T :=
  by_contra fun hT ↦ h (schattenENorm_eq_top_of_not_isCompactOperator hT hp)

/-- **The operators of `B_p(H)` are compact.** -/
theorem Schatten.isCompactOperator [Fact (1 ≤ p)] (T : Schatten H p) :
    IsCompactOperator T.toCLM :=
  isCompactOperator_of_schattenENorm_ne_top (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
    T.schattenENorm_lt_top.ne

/-! ### The Schatten norm and the singular values -/

/-- **The `p`-Schatten norm in terms of the singular values**: `‖T‖_pᵖ = ∑ₙ sₙ(T)ᵖ` for every
bounded operator `T` and `1 ≤ p`, both sides possibly infinite
([Sim15, Propositions 3.6.5 and 3.7.2]). -/
theorem schattenENorm_rpow_eq_tsum_singularValue (hp : 1 ≤ p) (T : H →L[ℂ] H) :
    schattenENorm p T ^ p = ∑' n, ENNReal.ofReal (singularValue T n) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_cases hT : IsCompactOperator T
  · obtain ⟨ι, b, hb⟩ := exists_hilbertBasis_orthogonal_image hT
    rw [schattenENorm_rpow_eq_tsum_basis b hb hp, tsum_singularValue_rpow_eq_tsum_basis b hb hp0]
  · obtain ⟨c, hc, hcs⟩ := exists_pos_le_singularValue hT
    rw [schattenENorm_eq_top_of_not_isCompactOperator hT hp0, ENNReal.top_rpow_of_pos hp0]
    symm
    refine top_unique ?_
    have h1 : ∑' _n : ℕ, ENNReal.ofReal c ^ p = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hc) ENNReal.ofReal_ne_top).ne'
    rw [← h1]
    exact tsum_le_tsum fun n ↦
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hcs n)) hp0.le

/-- `‖T‖_p = (∑ₙ sₙ(T)ᵖ)^{1/p}` for every bounded operator `T` and `1 ≤ p`. -/
theorem schattenENorm_eq_rpow_tsum_singularValue (hp : 1 ≤ p) (T : H →L[ℂ] H) :
    schattenENorm p T = (∑' n, ENNReal.ofReal (singularValue T n) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [← schattenENorm_rpow_eq_tsum_singularValue hp, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

section Schatten

variable [Fact (1 ≤ p)]

theorem Schatten.tsum_ofReal_singularValue_rpow (T : Schatten H p) :
    ∑' n, ENNReal.ofReal (singularValue T.toCLM n ^ p) = ENNReal.ofReal (‖T‖ ^ p) := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg T) hp0.le, Schatten.ofReal_norm,
    schattenENorm_rpow_eq_tsum_singularValue hp]
  exact tsum_congr fun n ↦
    (ENNReal.ofReal_rpow_of_nonneg (singularValue_nonneg _ n) hp0.le).symm

/-- For `T ∈ B_p(H)` the series `∑ₙ sₙ(T)ᵖ` converges. -/
theorem Schatten.summable_singularValue_rpow (T : Schatten H p) :
    Summable fun n ↦ singularValue T.toCLM n ^ p := by
  have h := ENNReal.summable_toReal
    (f := fun n ↦ ENNReal.ofReal (singularValue T.toCLM n ^ p))
    (by rw [Schatten.tsum_ofReal_singularValue_rpow]; exact ENNReal.ofReal_ne_top)
  exact h.congr fun n ↦
    ENNReal.toReal_ofReal (Real.rpow_nonneg (singularValue_nonneg _ n) p)

/-- **The norm of `B_p(H)` is the `ℓᵖ` norm of the singular values**:
`‖T‖_pᵖ = ∑ₙ sₙ(T)ᵖ`. -/
theorem Schatten.norm_rpow_eq_tsum (T : Schatten H p) :
    ‖T‖ ^ p = ∑' n, singularValue T.toCLM n ^ p := by
  have h := ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ Real.rpow_nonneg (singularValue_nonneg T.toCLM n) p)
    (Schatten.summable_singularValue_rpow T)
  rw [Schatten.tsum_ofReal_singularValue_rpow] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun n ↦
    Real.rpow_nonneg (singularValue_nonneg T.toCLM n) p),
    ENNReal.toReal_ofReal (by positivity)] at h'
  exact h'.symm

end Schatten

end LocallyConvex.LieGroups
