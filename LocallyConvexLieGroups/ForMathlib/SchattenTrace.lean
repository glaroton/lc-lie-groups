/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.ForMathlib.SchattenHolder

/-!
# The trace and the duality of the Schatten norms

For a bounded operator `T` of a complex Hilbert space `H` with `‖T‖₁ < ∞` and a Hilbert basis
`(bₖ)`, the series `∑ₖ ⟨bₖ, T bₖ⟩` converges absolutely and its sum does not depend on the
basis ([Sim15, Theorem 3.6.7]): it is the trace of `T`. This file defines the trace, proves
its basic properties and the duality of the Schatten norms: for conjugate exponents `p`, `q`,

  `‖S‖_p = sup {|tr(S T)| : ‖T‖_q ≤ 1}`,

stated as: `‖S‖_p` is the least constant `c` with `|tr(S T)| ≤ c ‖T‖_q` for all `T`.

## Main results

* `tsum_enorm_inner_basis_le`: `∑ₖ |⟨bₖ, T bₖ⟩| ≤ ‖T‖₁` for every Hilbert basis.
* `tsum_inner_basis_eq`: `∑ₖ ⟨bₖ, T bₖ⟩` does not depend on the Hilbert basis, if `‖T‖₁ < ∞`.
* `opTrace`: the trace, defined with a fixed Hilbert basis; `opTrace_eq_tsum`,
  `hasSum_opTrace`: it is computed in any Hilbert basis.
* `enorm_opTrace_le`: `|tr T| ≤ ‖T‖₁`; `opTrace_add`, `opTrace_smul`.
* `opTrace_mul_comm`: `tr(S T) = tr(T S)` for `S` bounded and `‖T‖₁ < ∞`.
* `opTrace_mul_diagOp`: `tr(S D) = ∑ᵢ βᵢ ⟨fᵢ, S eᵢ⟩` for `D = ∑ᵢ βᵢ ⟨fᵢ, ·⟩ eᵢ`.
* `enorm_opTrace_mul_le`: `|tr(S T)| ≤ ‖S‖_p ‖T‖_q` for conjugate exponents.
* `schattenENorm_le_of_enorm_opTrace_mul_le`, `isLeast_schattenENorm`: the duality.

## Proof

Let `(aⱼ)` be a Schmidt basis of `T` (`ForMathlib/SchmidtBasis.lean`), so that
`‖T‖₁ = ∑ⱼ ‖T aⱼ‖`. For a Hilbert basis `(bₖ)`, the double family
`⟨aⱼ, bₖ⟩ ⟨bₖ, T aⱼ⟩` is absolutely summable, since by the Cauchy–Schwarz and Bessel
inequalities `∑ₖ |⟨aⱼ, bₖ⟩ ⟨bₖ, T aⱼ⟩| ≤ ‖T aⱼ‖`. Summing first over `k` gives
`∑ⱼ ⟨aⱼ, T aⱼ⟩` and summing first over `j` gives `∑ₖ ⟨bₖ, T bₖ⟩` (Parseval's identity). The
same argument with the family `⟨S* aₖ, aₗ⟩ ⟨aₗ, T aₖ⟩` gives `tr(S T) = tr(T S)`.

For the duality, `|tr(S T)| ≤ ‖S T‖₁ ≤ ‖S‖_p ‖T‖_q` by Hölder's inequality
(`ForMathlib/SchattenHolder.lean`). Conversely, for finite orthonormal families `(eᵢ)`,
`(fᵢ)` let `xᵢ = ⟨fᵢ, S eᵢ⟩`, `N = ∑ᵢ |xᵢ|ᵖ` and `D = ∑ᵢ βᵢ ⟨fᵢ, ·⟩ eᵢ` with
`βᵢ xᵢ = |xᵢ|ᵖ`, `|βᵢ| ≤ |xᵢ|^{p-1}`. Then `tr(S D) = N` and `‖D‖_q ≤ N^{1/q}`, so
`N ≤ c N^{1/q}` and `N^{1/p} ≤ c`.

## Subtleties

* `opTrace T` is defined for every bounded `T`, as the sum of the series in a fixed Hilbert
  basis; it is the trace only if `‖T‖₁ < ∞`. For other operators the series may diverge (the
  value is then `0`) or converge to a number which depends on the basis.
* For a Hilbert basis `(bₖ)` which is not a Schmidt basis of `T`, `∑ₖ ‖T bₖ‖` may be infinite
  even if `‖T‖₁ < ∞`; the absolute summability used in the proofs needs the Schmidt basis.
* `tr(S T) = tr(T S)` is proved for `S` bounded and `‖T‖₁ < ∞`. The case `S ∈ B_p(H)`,
  `T ∈ B_q(H)` with conjugate exponents ([Sim15, Theorem 3.7.4]) is not formalized.
* In the duality only operators `T` of finite rank are used, so the supremum can be taken
  over them. The exponents satisfy `1 < p, q < ∞`; the dualities of `B_1(H)` with `B(H)` and
  of the compact operators with `B_1(H)` are not formalized.
* The identification of the dual space of `B_p(H)` with `B_q(H)` ([Sim15, Theorem 3.7.5])
  needs in addition that every bounded functional is of the form `tr(S ·)`; this is not
  formalized.
* The Hilbert space need not be separable.

## References

* [Sim15] B. Simon, *Operator Theory. A Comprehensive Course in Analysis, Part 4*, Amer. Math.
  Soc., 2015, §3.6–§3.7.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace

noncomputable section

namespace LocallyConvex.LieGroups

universe u v

/-- A double family of complex numbers which is absolutely summable can be summed in any
order. -/
theorem tsum_comm_of_tsum_enorm_ne_top {α β : Type*} (f : α → β → ℂ)
    (h : ∑' a, ∑' b, ‖f a b‖ₑ ≠ ⊤) : ∑' a, ∑' b, f a b = ∑' b, ∑' a, f a b := by
  have hs : Summable (Function.uncurry f) := Summable.of_enorm (by
    rw [tsum_prod']
    exact h)
  exact hs.tsum_comm.symm

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bessel's inequality in `ℝ≥0∞`. -/
theorem tsum_nnnorm_inner_sq_le {κ : Type*} {v : κ → H} (hv : Orthonormal ℂ v) (x : H) :
    ∑' k, (‖⟪v k, x⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 ≤ (‖x‖₊ : ℝ≥0∞) ^ 2 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have h := Orthonormal.sum_inner_products_le x hv (s := s)
  have h' : ∑ k ∈ s, ‖⟪v k, x⟫_ℂ‖₊ ^ 2 ≤ ‖x‖₊ ^ 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact h
  exact_mod_cast h'

/-- `∑ₖ |⟨x, bₖ⟩ ⟨bₖ, y⟩| ≤ ‖x‖ ‖y‖` for an orthonormal family `(bₖ)`. -/
theorem tsum_enorm_inner_mul_inner_le {κ : Type*} {v : κ → H} (hv : Orthonormal ℂ v)
    (x y : H) : ∑' k, ‖⟪x, v k⟫_ℂ * ⟪v k, y⟫_ℂ‖ₑ ≤ ‖x‖₊ * ‖y‖₊ := by
  have hsym : ∀ x y : H, ‖⟪x, y⟫_ℂ‖₊ = ‖⟪y, x⟫_ℂ‖₊ := fun x y ↦
    NNReal.eq (norm_inner_symm x y)
  have hsq : ∀ z : H, (∑' k, (‖⟪v k, z⟫_ℂ‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ‖z‖₊ :=
    fun z ↦ by
      have h := tsum_nnnorm_inner_sq_le hv z
      simp only [← ENNReal.rpow_two] at h
      refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
      rw [← ENNReal.rpow_mul]
      norm_num
  calc ∑' k, ‖⟪x, v k⟫_ℂ * ⟪v k, y⟫_ℂ‖ₑ
      = ∑' k, (‖⟪v k, x⟫_ℂ‖₊ : ℝ≥0∞) * ‖⟪v k, y⟫_ℂ‖₊ := tsum_congr fun k ↦ by
        rw [enorm_eq_nnnorm, nnnorm_mul, ENNReal.coe_mul, hsym x (v k)]
    _ ≤ (∑' k, (‖⟪v k, x⟫_ℂ‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∑' k, (‖⟪v k, y⟫_ℂ‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        tsum_mul_le_rpow_tsum_mul_rpow_tsum Real.HolderConjugate.two_two _ _
    _ ≤ ‖x‖₊ * ‖y‖₊ := mul_le_mul' (hsq x) (hsq y)

variable [CompleteSpace H]

/-! ### The trace in a Hilbert basis -/

section Basis

variable {ι : Type*} (b : HilbertBasis ι ℂ H)

omit [CompleteSpace H] in
/-- `∑ₖ |⟨bₖ, T bₖ⟩| ≤ ‖T‖₁` for every Hilbert basis `(bₖ)`. -/
theorem tsum_enorm_inner_basis_le (T : H →L[ℂ] H) :
    ∑' k, ‖⟪b k, T (b k)⟫_ℂ‖ₑ ≤ schattenENorm 1 T := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have hb' : Orthonormal ℂ fun k : F ↦ b k := b.orthonormal.comp _ Subtype.val_injective
  have h := rpow_sum_le_schattenENorm (p := 1) T hb' hb'
  simp only [ENNReal.rpow_one, div_one] at h
  rw [Finset.sum_coe_sort F (fun k ↦ (‖⟪b k, T (b k)⟫_ℂ‖₊ : ℝ≥0∞))] at h
  simpa only [enorm_eq_nnnorm] using h

omit [CompleteSpace H] in
/-- For `‖T‖₁ < ∞` the series `∑ₖ ⟨bₖ, T bₖ⟩` converges. -/
theorem summable_inner_basis {T : H →L[ℂ] H} (hT : schattenENorm 1 T ≠ ⊤) :
    Summable fun k ↦ ⟪b k, T (b k)⟫_ℂ :=
  Summable.of_enorm (ne_top_of_le_ne_top hT (tsum_enorm_inner_basis_le b T))

omit [CompleteSpace H] in
/-- The trace in a Hilbert basis equals the trace in a Schmidt basis. -/
theorem tsum_inner_basis_eq_of_orthogonal_image {ι' : Type*} (a : HilbertBasis ι' ℂ H)
    {T : H →L[ℂ] H} (ha : ∀ j k, j ≠ k → ⟪T (a j), T (a k)⟫_ℂ = 0)
    (hT : schattenENorm 1 T ≠ ⊤) :
    ∑' k, ⟪b k, T (b k)⟫_ℂ = ∑' j, ⟪a j, T (a j)⟫_ℂ := by
  set f : ι' → ι → ℂ := fun j k ↦ ⟪a j, b k⟫_ℂ * ⟪b k, T (a j)⟫_ℂ with hf
  have hnorm : ∀ j, (‖a j‖₊ : ℝ≥0∞) = 1 := fun j ↦ by
    rw [← ofReal_norm_eq_coe_nnnorm', a.orthonormal.1 j, ENNReal.ofReal_one]
  have habs : ∑' j, ∑' k, ‖f j k‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hT ?_
    calc ∑' j, ∑' k, ‖f j k‖ₑ ≤ ∑' j, (‖T (a j)‖₊ : ℝ≥0∞) := tsum_le_tsum fun j ↦ by
          refine (tsum_enorm_inner_mul_inner_le b.orthonormal (a j) (T (a j))).trans_eq ?_
          rw [hnorm, one_mul]
      _ = schattenENorm 1 T := by
          have h := schattenENorm_rpow_eq_tsum_basis a ha le_rfl
          simp only [ENNReal.rpow_one] at h
          exact h.symm
  have h1 : ∀ j, ∑' k, f j k = ⟪a j, T (a j)⟫_ℂ := fun j ↦
    (b.hasSum_inner_mul_inner (a j) (T (a j))).tsum_eq
  have h2 : ∀ k, ∑' j, f j k = ⟪b k, T (b k)⟫_ℂ := fun k ↦ by
    have hsum : HasSum (fun j ↦ ((innerSL ℂ (b k)).comp T) (a.repr (b k) j • a j))
        (((innerSL ℂ (b k)).comp T) (b k)) :=
      ((innerSL ℂ (b k)).comp T).hasSum (a.hasSum_repr (b k))
    have hfun : (fun j ↦ f j k) =
        fun j ↦ ((innerSL ℂ (b k)).comp T) (a.repr (b k) j • a j) := funext fun j ↦ by
      rw [map_smul, smul_eq_mul, a.repr_apply_apply]
      rfl
    rw [hfun]
    exact hsum.tsum_eq
  calc ∑' k, ⟪b k, T (b k)⟫_ℂ = ∑' k, ∑' j, f j k := (tsum_congr h2).symm
    _ = ∑' j, ∑' k, f j k := (tsum_comm_of_tsum_enorm_ne_top f habs).symm
    _ = ∑' j, ⟪a j, T (a j)⟫_ℂ := tsum_congr h1

/-- **The trace does not depend on the Hilbert basis**: `∑ₖ ⟨bₖ, T bₖ⟩ = ∑ₖ ⟨cₖ, T cₖ⟩` for
Hilbert bases `(bₖ)`, `(cₖ)` and `‖T‖₁ < ∞` ([Sim15, Theorem 3.6.7]). -/
theorem tsum_inner_basis_eq {ι' : Type*} (c : HilbertBasis ι' ℂ H) {T : H →L[ℂ] H}
    (hT : schattenENorm 1 T ≠ ⊤) :
    ∑' k, ⟪b k, T (b k)⟫_ℂ = ∑' k, ⟪c k, T (c k)⟫_ℂ := by
  obtain ⟨κ, a, ha⟩ := exists_hilbertBasis_orthogonal_image
    (isCompactOperator_of_schattenENorm_ne_top zero_lt_one hT)
  rw [tsum_inner_basis_eq_of_orthogonal_image b a ha hT,
    tsum_inner_basis_eq_of_orthogonal_image c a ha hT]

end Basis

/-! ### The trace -/

variable (H) in
/-- A Hilbert basis of `H`, fixed once and for all. -/
def stdHilbertBasis : HilbertBasis (↥(exists_hilbertBasis ℂ H).choose) ℂ H :=
  (exists_hilbertBasis ℂ H).choose_spec.choose

/-- **The trace** of a bounded operator `T`: the sum of `⟨bₖ, T bₖ⟩` over a fixed Hilbert
basis. For `‖T‖₁ < ∞` it can be computed in any Hilbert basis (`opTrace_eq_tsum`); for other
operators it has no meaning. -/
def opTrace (T : H →L[ℂ] H) : ℂ :=
  ∑' k, ⟪stdHilbertBasis H k, T (stdHilbertBasis H k)⟫_ℂ

theorem opTrace_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    (hT : schattenENorm 1 T ≠ ⊤) : opTrace T = ∑' k, ⟪b k, T (b k)⟫_ℂ :=
  tsum_inner_basis_eq _ b hT

/-- For `‖T‖₁ < ∞` and every Hilbert basis `(bₖ)`, the series `∑ₖ ⟨bₖ, T bₖ⟩` converges to
the trace of `T`. -/
theorem hasSum_opTrace {ι : Type*} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    (hT : schattenENorm 1 T ≠ ⊤) : HasSum (fun k ↦ ⟪b k, T (b k)⟫_ℂ) (opTrace T) := by
  rw [opTrace_eq_tsum b hT]
  exact (summable_inner_basis b hT).hasSum

/-- `|tr T| ≤ ‖T‖₁`. -/
theorem enorm_opTrace_le (T : H →L[ℂ] H) : ‖opTrace T‖ₑ ≤ schattenENorm 1 T := by
  by_cases hT : schattenENorm 1 T = ⊤
  · rw [hT]
    exact le_top
  refine le_trans ?_ (tsum_enorm_inner_basis_le (stdHilbertBasis H) T)
  exact (hasSum_opTrace (stdHilbertBasis H) hT).enorm_le_of_bounded
    CompleteLattice.summable.hasSum fun k ↦ le_rfl

@[simp] theorem opTrace_zero : opTrace (0 : H →L[ℂ] H) = 0 := by
  simp [opTrace]

theorem opTrace_add {S T : H →L[ℂ] H} (hS : schattenENorm 1 S ≠ ⊤)
    (hT : schattenENorm 1 T ≠ ⊤) : opTrace (S + T) = opTrace S + opTrace T := by
  unfold opTrace
  rw [← (summable_inner_basis _ hS).tsum_add (summable_inner_basis _ hT)]
  exact tsum_congr fun k ↦ by rw [add_apply, inner_add_right]

theorem opTrace_smul (c : ℂ) (T : H →L[ℂ] H) : opTrace (c • T) = c * opTrace T := by
  unfold opTrace
  rw [← tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [smul_apply, inner_smul_right]

/-- `tr(S D) = ∑ᵢ βᵢ ⟨fᵢ, S eᵢ⟩` for the operator `D = ∑ᵢ βᵢ ⟨fᵢ, ·⟩ eᵢ` of finite rank. -/
theorem opTrace_mul_diagOp {κ : Type*} [Fintype κ] (S : H →L[ℂ] H) (β : κ → ℂ)
    (e f : κ → H) : opTrace (S * diagOp β e f) = ∑ i, β i * ⟪f i, S (e i)⟫_ℂ := by
  unfold opTrace
  set b := stdHilbertBasis H with hb
  have hterm : ∀ i, HasSum (fun k ↦ β i * (⟪f i, b k⟫_ℂ * ⟪b k, S (e i)⟫_ℂ))
      (β i * ⟪f i, S (e i)⟫_ℂ) := fun i ↦
    (b.hasSum_inner_mul_inner (f i) (S (e i))).mul_left (β i)
  have h := hasSum_sum (s := Finset.univ) fun i _ ↦ hterm i
  rw [← h.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  change ⟪b k, S (diagOp β e f (b k))⟫_ℂ = _
  rw [diagOp_apply, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, inner_smul_right]
  ring

/-- **The trace is cyclic**: `tr(S T) = tr(T S)` for `S` bounded and `‖T‖₁ < ∞`. -/
theorem opTrace_mul_comm (S : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : schattenENorm 1 T ≠ ⊤) :
    opTrace (S * T) = opTrace (T * S) := by
  obtain ⟨κ, a, ha⟩ := exists_hilbertBasis_orthogonal_image
    (isCompactOperator_of_schattenENorm_ne_top zero_lt_one hT)
  have hST : schattenENorm 1 (S * T) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hT)
      (schattenENorm_mul_le le_rfl S T)
  have hTS : schattenENorm 1 (T * S) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hT)
      (schattenENorm_mul_le' le_rfl T S)
  rw [opTrace_eq_tsum a hST, opTrace_eq_tsum a hTS]
  set f : κ → κ → ℂ := fun k l ↦ ⟪star S (a k), a l⟫_ℂ * ⟪a l, T (a k)⟫_ℂ with hf
  have hadj : ∀ x y : H, ⟪star S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := fun x y ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hSa : ∀ k, (‖star S (a k)‖₊ : ℝ≥0∞) ≤ ‖S‖₊ := fun k ↦ by
    have h : ‖star S (a k)‖ ≤ ‖S‖ := by
      have h' := (star S).le_opNorm (a k)
      rwa [norm_star, a.orthonormal.1 k, mul_one] at h'
    rw [← ofReal_norm_eq_coe_nnnorm', ← ofReal_norm_eq_coe_nnnorm']
    exact ENNReal.ofReal_le_ofReal h
  have habs : ∑' k, ∑' l, ‖f k l‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := ‖S‖₊)) hT) ?_
    calc ∑' k, ∑' l, ‖f k l‖ₑ ≤ ∑' k, (‖S‖₊ : ℝ≥0∞) * ‖T (a k)‖₊ := tsum_le_tsum fun k ↦
          (tsum_enorm_inner_mul_inner_le a.orthonormal (star S (a k)) (T (a k))).trans
            (mul_le_mul' (hSa k) le_rfl)
      _ = ‖S‖₊ * schattenENorm 1 T := by
          have h := schattenENorm_rpow_eq_tsum_basis a ha le_rfl
          simp only [ENNReal.rpow_one] at h
          rw [ENNReal.tsum_mul_left, h]
  have h1 : ∀ k, ∑' l, f k l = ⟪a k, (S * T) (a k)⟫_ℂ := fun k ↦ by
    rw [(a.hasSum_inner_mul_inner (star S (a k)) (T (a k))).tsum_eq, hadj]
    rfl
  have h2 : ∀ l, ∑' k, f k l = ⟪a l, (T * S) (a l)⟫_ℂ := fun l ↦ by
    have hsum : HasSum (fun k ↦ ((innerSL ℂ (a l)).comp T) (a.repr (S (a l)) k • a k))
        (((innerSL ℂ (a l)).comp T) (S (a l))) :=
      ((innerSL ℂ (a l)).comp T).hasSum (a.hasSum_repr (S (a l)))
    have hfun : (fun k ↦ f k l) =
        fun k ↦ ((innerSL ℂ (a l)).comp T) (a.repr (S (a l)) k • a k) := funext fun k ↦ by
      rw [map_smul, smul_eq_mul, a.repr_apply_apply, ← hadj]
      rfl
    rw [hfun]
    exact hsum.tsum_eq
  calc ∑' k, ⟪a k, (S * T) (a k)⟫_ℂ = ∑' k, ∑' l, f k l := (tsum_congr h1).symm
    _ = ∑' l, ∑' k, f k l := tsum_comm_of_tsum_enorm_ne_top f habs
    _ = ∑' l, ⟪a l, (T * S) (a l)⟫_ℂ := tsum_congr h2

/-! ### Duality -/

/-- `|tr(S T)| ≤ ‖S‖_p ‖T‖_q` for conjugate exponents `p`, `q`
([Sim15, Theorem 3.7.4]). -/
theorem enorm_opTrace_mul_le {p q : ℝ} (hpq : p.HolderConjugate q) (S T : H →L[ℂ] H) :
    ‖opTrace (S * T)‖ₑ ≤ schattenENorm p S * schattenENorm q T :=
  (enorm_opTrace_le _).trans (schattenENorm_one_mul_le_mul hpq S T)

/-- If `|tr(S T)| ≤ c ‖T‖_q` for all `T` (of finite rank), then `‖S‖_p ≤ c`, for conjugate
exponents `p`, `q`. -/
theorem schattenENorm_le_of_enorm_opTrace_mul_le {p q : ℝ} (hpq : p.HolderConjugate q)
    {S : H →L[ℂ] H} {c : ℝ≥0∞}
    (h : ∀ T : H →L[ℂ] H, ‖opTrace (S * T)‖ₑ ≤ c * schattenENorm q T) :
    schattenENorm p S ≤ c := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hp1 : 1 < p := hpq.lt
  have hq1 : 1 ≤ q := hpq.symm.lt.le
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.2 hp1.ne'
  have hpm : (p - 1) * q = p := by
    rw [hpq.conjugate_eq]
    field_simp
  refine schattenENorm_le fun n e f he hf ↦ ?_
  unfold schattenSum
  set X : Fin n → ℂ := fun i ↦ ⟪f i, S (e i)⟫_ℂ with hX
  set N : ℝ≥0∞ := ∑ i, (‖X i‖₊ : ℝ≥0∞) ^ p with hN
  rcases eq_or_ne N 0 with hN0 | hN0
  · rw [hN0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact bot_le
  have hNtop : N ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ ↦
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top
  set β : Fin n → ℂ := fun i ↦
    (starRingEnd ℂ) (X i) / (‖X i‖ : ℂ) * ((‖X i‖ ^ (p - 1) : ℝ) : ℂ) with hβ
  have hθ : ∀ i, (starRingEnd ℂ) (X i) / (‖X i‖ : ℂ) * X i = (‖X i‖ : ℂ) := fun i ↦ by
    by_cases h0 : X i = 0
    · simp [h0]
    · have hn : ((‖X i‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
      ring
  have hβX : ∀ i, β i * X i = ((‖X i‖ ^ (p - 1) * ‖X i‖ : ℝ) : ℂ) := fun i ↦ by
    have h1 : β i * X i =
        (starRingEnd ℂ) (X i) / (‖X i‖ : ℂ) * X i * ((‖X i‖ ^ (p - 1) : ℝ) : ℂ) := by
      simp only [hβ]
      ring
    rw [h1, hθ]
    push_cast
    ring
  have hβle : ∀ i, (‖β i‖₊ : ℝ≥0∞) ≤ (‖X i‖₊ : ℝ≥0∞) ^ (p - 1) := fun i ↦ by
    have h1 : ‖β i‖ ≤ ‖X i‖ ^ (p - 1) := by
      simp only [hβ]
      rw [norm_mul, norm_div, RCLike.norm_conj, Complex.norm_real, Complex.norm_real,
        norm_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (div_self_le_one _)
    rw [← ofReal_norm_eq_coe_nnnorm', ← ofReal_norm_eq_coe_nnnorm',
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
    exact ENNReal.ofReal_le_ofReal h1
  set D : H →L[ℂ] H := diagOp β e f with hD
  have hDq : schattenENorm q D ≤ N ^ (1 / q) := by
    rw [one_div, ENNReal.le_rpow_inv_iff hq0]
    refine (schattenENorm_diagOp_rpow_le hq1 β he hf).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (ENNReal.rpow_le_rpow (hβle i) hq0.le).trans_eq ?_
    rw [← ENNReal.rpow_mul, hpm]
  have htr : ‖opTrace (S * D)‖ₑ = N := by
    have hsum : ∑ i, β i * ⟪f i, S (e i)⟫_ℂ =
        ((∑ i, ‖X i‖ ^ (p - 1) * ‖X i‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hβX i
    rw [hD, opTrace_mul_diagOp, hsum, enorm_eq_nnnorm, ← ofReal_norm_eq_coe_nnnorm',
      Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 := ENNReal.rpow_add_of_nonneg (x := (‖X i‖₊ : ℝ≥0∞)) (p - 1) 1 (by linarith)
      zero_le_one
    rw [sub_add_cancel, ENNReal.rpow_one] at h2
    rw [ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
      ofReal_norm_eq_coe_nnnorm']
    exact h2.symm
  have h4 : N ≤ c * N ^ (1 / q) := by
    have h' := (h D).trans (mul_le_mul' le_rfl hDq)
    rwa [htr] at h'
  have h5 : N ^ (1 / p) = N * (N ^ (1 / q))⁻¹ := by
    have e1 : 1 / p = 1 + -(1 / q) := by
      rw [one_div, one_div]
      linarith [hpq.inv_add_inv_eq_one]
    rw [e1, ENNReal.rpow_add _ _ hN0 hNtop, ENNReal.rpow_one, ENNReal.rpow_neg]
  rw [h5, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul h4

/-- **Duality of the Schatten norms**: for conjugate exponents `p`, `q`, `‖S‖_p` is the least
`c ∈ [0, ∞]` such that `|tr(S T)| ≤ c ‖T‖_q` for all bounded `T`
(`‖S‖_p = sup {|tr(S T)| : ‖T‖_q ≤ 1}`, [Sim15, Theorem 3.7.4]). -/
theorem isLeast_schattenENorm {p q : ℝ} (hpq : p.HolderConjugate q) (S : H →L[ℂ] H) :
    IsLeast {c : ℝ≥0∞ | ∀ T : H →L[ℂ] H, ‖opTrace (S * T)‖ₑ ≤ c * schattenENorm q T}
      (schattenENorm p S) :=
  ⟨fun T ↦ enorm_opTrace_mul_le hpq S T,
    fun _ hc ↦ schattenENorm_le_of_enorm_opTrace_mul_le hpq hc⟩

end LocallyConvex.LieGroups
