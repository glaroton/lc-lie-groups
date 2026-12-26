/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.ForMathlib.SingularValues
public import LocallyConvexLieGroups.ForMathlib.SchattenTwoCompact

/-!
# Schmidt bases of compact operators and singular values

A compact operator `T` of a complex Hilbert space `H` has a Hilbert basis `(bₖ)` such that the
vectors `T bₖ` are mutually orthogonal (`exists_hilbertBasis_orthogonal_image`): a basis of
eigenvectors of `T* T`. The numbers `‖T bₖ‖` are then the eigenvalues of `|T|`, with
multiplicity, in no particular order. This file compares them with the singular values
`sₙ(T)` of `ForMathlib/SingularValues.lean`, without ordering the family `(‖T bₖ‖)`.

Let `(bₖ)` be a Hilbert basis with `T bⱼ ⊥ T bₖ` for `j ≠ k`.

* `le_singularValue_of_basis`: if `c ≤ ‖T bₖ‖` for `n + 1` indices `k`, then `c ≤ sₙ(T)`.
* `singularValue_le_of_basis`: if `‖T bₖ‖ ≤ c` for all `k` but at most `n` of them, then
  `sₙ(T) ≤ c`.

Together they say that `sₙ(T)` is the `(n+1)`-th largest of the numbers `‖T bₖ‖`
([GK69, Chapter II, Theorem 2.1], due to Allahverdiev, for compact operators). Two
consequences for sums:

* `sum_basis_le_sum_singularValue`: `∑_{k ∈ F} φ(‖T bₖ‖) ≤ ∑_{n < |F|} φ(sₙ(T))` for `φ`
  monotone and `F` finite.
* `exists_finset_sum_singularValue_le`: for `0 ≤ r < 1` and each `N` there is a finite `F` with
  `∑_{n < N} (r sₙ(T))ᵖ ≤ ∑_{k ∈ F} ‖T bₖ‖ᵖ`.

## Subtleties

* The second statement has the factor `r < 1` because the supremum of `‖T bₖ‖` over the
  complement of a finite set is not shown to be attained (it is, for `T` compact; this is not
  needed for the sums).
* None of the comparison statements assumes that `T` is compact: only the basis is used. Such
  a basis exists for compact operators, and for some operators which are not compact
  (diagonal operators, for instance).
* The Hilbert space need not be separable.

## References

* [GK69] I. C. Gohberg, M. G. Kreĭn, *Introduction to the theory of linear nonselfadjoint
  operators*, Transl. Math. Monogr. 18, Amer. Math. Soc., 1969, Chapter II, §2.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace

noncomputable section

namespace LocallyConvex.LieGroups

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Orthogonal families -/

/-- Pythagoras: `‖∑ₖ aₖ vₖ‖² = ∑ₖ |aₖ|² ‖vₖ‖²` for mutually orthogonal vectors `vₖ`. -/
theorem norm_sq_sum_smul_of_orthogonal {κ : Type*} (s : Finset κ) {v : κ → H}
    (hv : ∀ j k, j ≠ k → ⟪v j, v k⟫_ℂ = 0) (a : κ → ℂ) :
    ‖∑ k ∈ s, a k • v k‖ ^ 2 = ∑ k ∈ s, ‖a k‖ ^ 2 * ‖v k‖ ^ 2 := by
  classical
  have h : ⟪∑ k ∈ s, a k • v k, ∑ k ∈ s, a k • v k⟫_ℂ =
      ((∑ k ∈ s, ‖a k‖ ^ 2 * ‖v k‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ← mul_assoc,
        Complex.conj_mul']
      push_cast
      rfl
    · intro k _ hkj
      rw [inner_smul_left, inner_smul_right, hv j k (Ne.symm hkj), mul_zero, mul_zero]
    · intro hj'
      exact absurd hj hj'
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), h]
  exact Complex.ofReal_re _

/-- Bessel's inequality for mutually orthogonal vectors of norm at most `1`. -/
theorem sum_norm_inner_sq_le_one {κ : Type*} (s : Finset κ) {v : κ → H}
    (hv : ∀ j k, j ≠ k → ⟪v j, v k⟫_ℂ = 0) (hv1 : ∀ k, ‖v k‖ ≤ 1) {x : H} (hx : ‖x‖ ≤ 1) :
    ∑ k ∈ s, ‖⟪v k, x⟫_ℂ‖ ^ 2 ≤ 1 := by
  set A : ℝ := ∑ k ∈ s, ‖⟪v k, x⟫_ℂ‖ ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ by positivity
  set y : H := ∑ k ∈ s, ⟪v k, x⟫_ℂ • v k with hy
  have h1 : ⟪y, x⟫_ℂ = (A : ℂ) := by
    rw [hy, sum_inner, hA, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, Complex.conj_mul']
    push_cast
    rfl
  have h2 : ‖y‖ ^ 2 ≤ A := by
    rw [hy, norm_sq_sum_smul_of_orthogonal s hv]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h3 : ‖v k‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hv1 k)
    exact mul_le_of_le_one_right (by positivity) h3
  have h3 : A ≤ ‖y‖ := by
    have h4 := norm_inner_le_norm (𝕜 := ℂ) y x
    rw [h1, Complex.norm_real, Real.norm_of_nonneg hA0] at h4
    exact h4.trans (mul_le_of_le_one_right (norm_nonneg y) hx)
  by_contra hcon
  push Not at hcon
  nlinarith [norm_nonneg y, mul_le_mul h3 h3 hA0 (norm_nonneg y),
    mul_pos (lt_trans zero_lt_one hcon) (sub_pos.2 hcon)]

/-! ### Existence of a Schmidt basis -/

/-- **A compact operator has a Schmidt basis**: a Hilbert basis `(bₖ)` such that the vectors
`T bₖ` are mutually orthogonal. It is a basis of eigenvectors of the compact self-adjoint
operator `T* T`. -/
theorem exists_hilbertBasis_orthogonal_image [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsCompactOperator T) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H), ∀ j k, j ≠ k → ⟪T (b j), T (b k)⟫_ℂ = 0 := by
  set A : H →L[ℂ] H := star T * T with hA
  have hAc : IsCompactOperator A := hT.clm_comp (star T)
  have hS : star (Complex.I • A) = -(Complex.I • A) := by
    rw [star_smul, hA, star_mul, star_star]
    simp
  obtain ⟨ι, b, θ, hb⟩ := exists_hilbertBasis_eigen_of_isCompactOperator
    (T := Complex.I • A) (hAc.smul Complex.I) hS
  refine ⟨ι, b, fun j k hjk ↦ ?_⟩
  have h1 : A (b k) = (θ k : ℂ) • b k := by
    have h3 : A (b k) = (-Complex.I) • (Complex.I • A) (b k) := by
      change A (b k) = (-Complex.I) • Complex.I • A (b k)
      rw [smul_smul]
      simp
    rw [h3, hb k, smul_smul]
    congr 1
    linear_combination (-(θ k : ℂ)) * Complex.I_mul_I
  have h4 : ⟪T (b j), T (b k)⟫_ℂ = ⟪b j, A (b k)⟫_ℂ := by
    change _ = ⟪b j, star T (T (b k))⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [h4, h1, inner_smul_right, b.orthonormal.2 hjk, mul_zero]

/-! ### Comparison with the singular values -/

section Basis

variable {ι : Type v} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}

/-- If the vectors `S bₖ` are mutually orthogonal and `‖S bₖ‖ ≤ c` for all `k`, then
`‖S‖ ≤ c`. -/
theorem opNorm_le_of_orthogonal_image {S : H →L[ℂ] H}
    (hS : ∀ j k, j ≠ k → ⟪S (b j), S (b k)⟫_ℂ = 0) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ k, ‖S (b k)‖ ≤ c) : ‖S‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound S hc fun x ↦ ?_
  have hsum : Tendsto (fun F : Finset ι ↦ ∑ k ∈ F, b.repr x k • b k) atTop (𝓝 x) :=
    b.hasSum_repr x
  have h1 : Tendsto (fun F : Finset ι ↦ ‖S (∑ k ∈ F, b.repr x k • b k)‖) atTop (𝓝 ‖S x‖) :=
    ((S.continuous.tendsto x).comp hsum).norm
  have h2 : Tendsto (fun F : Finset ι ↦ c * ‖∑ k ∈ F, b.repr x k • b k‖) atTop
      (𝓝 (c * ‖x‖)) := hsum.norm.const_mul c
  refine le_of_tendsto_of_tendsto' h1 h2 fun F ↦ ?_
  have h3 : ‖S (∑ k ∈ F, b.repr x k • b k)‖ ^ 2 ≤
      (c * ‖∑ k ∈ F, b.repr x k • b k‖) ^ 2 := by
    rw [map_sum, mul_pow,
      norm_sq_sum_smul_of_orthogonal F (fun j k hjk ↦ b.orthonormal.2 hjk)]
    simp only [map_smul]
    rw [norm_sq_sum_smul_of_orthogonal F hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [b.orthonormal.1 k, one_pow, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hle k) 2)
      (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

/-- The truncation of `T` to the span of `(bₖ)_{k ∈ F}` has rank at most the cardinal of
`F`. -/
theorem finiteRankTrunc_mem_rankLE (T : H →L[ℂ] H) (F : Finset ι) :
    finiteRankTrunc b T F ∈ rankLE F.card := by
  classical
  unfold finiteRankTrunc
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_mem_rankLE _
  | insert j F hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.add_comm]
    refine rankLE_add ?_ ih
    rw [mem_rankLE]
    have hle : LinearMap.range (((ContinuousLinearMap.toSpanSingleton ℂ (T (b j))).comp
        (innerSL ℂ (b j)) : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ Submodule.span ℂ {T (b j)} := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.mem_span_singleton.2 ⟨⟪b j, x⟫_ℂ, rfl⟩
    refine (Submodule.rank_mono hle).trans ((rank_span_le _).trans ?_)
    rw [Cardinal.mk_singleton, Nat.cast_one]

variable (hb : ∀ j k, j ≠ k → ⟪T (b j), T (b k)⟫_ℂ = 0)
include hb

/-- If `‖T bₖ‖ ≤ c` for all `k` outside a set of at most `n` indices, then `sₙ(T) ≤ c`. -/
theorem singularValue_le_of_basis {F : Finset ι} {n : ℕ} (hF : F.card ≤ n) {c : ℝ}
    (hc : 0 ≤ c) (hle : ∀ k ∉ F, ‖T (b k)‖ ≤ c) : singularValue T n ≤ c := by
  classical
  refine (singularValue_le_norm_sub T
    (rankLE_mono hF (finiteRankTrunc_mem_rankLE b T F))).trans ?_
  have happ : ∀ k, (T - finiteRankTrunc b T F) (b k) = if k ∈ F then 0 else T (b k) :=
    fun k ↦ by
      rw [_root_.sub_apply, finiteRankTrunc_apply_basis]
      by_cases hk : k ∈ F <;> simp [hk]
  refine opNorm_le_of_orthogonal_image b (fun j k hjk ↦ ?_) hc fun k ↦ ?_
  · rw [happ, happ]
    split_ifs
    · exact inner_zero_left _
    · exact inner_zero_left _
    · exact inner_zero_right _
    · exact hb j k hjk
  · rw [happ]
    split_ifs with hk
    · rw [norm_zero]
      exact hc
    · exact hle k hk

/-- If `c ≤ ‖T bₖ‖` for `n + 1` indices `k`, then `c ≤ sₙ(T)`: an operator of rank at most `n`
vanishes at some unit vector of the span of these `bₖ`. -/
theorem le_singularValue_of_basis {F : Finset ι} {n : ℕ} (hF : F.card = n + 1) {c : ℝ}
    (hc : 0 ≤ c) (hle : ∀ k ∈ F, c ≤ ‖T (b k)‖) : c ≤ singularValue T n := by
  classical
  refine le_singularValue fun G hG ↦ ?_
  set L : (F → ℂ) →ₗ[ℂ] H := Fintype.linearCombination ℂ (fun k : F ↦ b k) with hL
  have hninj : ¬ Function.Injective ((G : H →ₗ[ℂ] H).comp L) := fun hinj ↦ by
    have hfin : Module.Finite ℂ (LinearMap.range (G : H →ₗ[ℂ] H)) :=
      Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hG Cardinal.natCast_lt_aleph0)
    have h1 : Module.finrank ℂ (LinearMap.range ((G : H →ₗ[ℂ] H).comp L)) = n + 1 := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, hF]
    have h2 : Module.finrank ℂ (LinearMap.range ((G : H →ₗ[ℂ] H).comp L)) ≤
        Module.finrank ℂ (LinearMap.range (G : H →ₗ[ℂ] H)) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range L _)
    have h3 : Module.finrank ℂ (LinearMap.range (G : H →ₗ[ℂ] H)) ≤ n :=
      Module.finrank_le_of_rank_le hG
    omega
  obtain ⟨a, ha, ha0⟩ : ∃ a : F → ℂ, G (L a) = 0 ∧ a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hninj ((injective_iff_map_eq_zero _).2 hcon)
  have hx : L a = ∑ k : F, a k • b k := Fintype.linearCombination_apply ℂ _ a
  have hb' : ∀ j k : F, j ≠ k → ⟪T (b j), T (b k)⟫_ℂ = 0 := fun j k h ↦
    hb _ _ fun h' ↦ h (Subtype.ext h')
  have hbo : ∀ j k : F, j ≠ k → ⟪(b j : H), b k⟫_ℂ = 0 := fun j k h ↦
    b.orthonormal.2 fun h' ↦ h (Subtype.ext h')
  have hnx : ‖L a‖ ^ 2 = ∑ k : F, ‖a k‖ ^ 2 := by
    rw [hx, norm_sq_sum_smul_of_orthogonal Finset.univ hbo]
    simp [b.orthonormal.1]
  have hnTx : ‖T (L a)‖ ^ 2 = ∑ k : F, ‖a k‖ ^ 2 * ‖T (b k)‖ ^ 2 := by
    rw [hx, map_sum]
    simp only [map_smul]
    exact norm_sq_sum_smul_of_orthogonal Finset.univ hb' a
  have hxpos : 0 < ‖L a‖ := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ha0
    have h1 : 0 < ‖L a‖ ^ 2 := by
      rw [hnx]
      exact Finset.sum_pos' (fun i _ ↦ by positivity)
        ⟨k, Finset.mem_univ k, by have := norm_pos_iff.2 hk; positivity⟩
    exact lt_of_le_of_ne (norm_nonneg _) fun h ↦ by
      rw [← h] at h1
      simp at h1
  have hkey : (c * ‖L a‖) ^ 2 ≤ ‖T (L a)‖ ^ 2 := by
    rw [mul_pow, hnx, hnTx, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc (hle k k.2) 2) (by positivity)
  have hkey' : c * ‖L a‖ ≤ ‖T (L a)‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hkey
  have h5 : ‖T (L a)‖ ≤ ‖T - G‖ * ‖L a‖ := by
    have h6 := (T - G).le_opNorm (L a)
    rwa [_root_.sub_apply, ha, sub_zero] at h6
  exact le_of_mul_le_mul_right (hkey'.trans h5) hxpos

/-- `∑_{k ∈ F} φ(‖T bₖ‖) ≤ ∑_{n < |F|} φ(sₙ(T))` for `φ` monotone. -/
theorem sum_basis_le_sum_singularValue {φ : ℝ → ℝ≥0∞} (hφ : Monotone φ) (F : Finset ι) :
    ∑ k ∈ F, φ ‖T (b k)‖ ≤ ∑ n ∈ Finset.range F.card, φ (singularValue T n) := by
  classical
  induction hn : F.card generalizing F with
  | zero =>
    rw [Finset.card_eq_zero.1 hn]
    simp
  | succ n ih =>
    have hne : F.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image F (fun k ↦ ‖T (b k)‖) hne
    rw [← Finset.add_sum_erase F _ hk0, Finset.sum_range_succ, add_comm]
    refine add_le_add (ih (F.erase k0) (by rw [Finset.card_erase_of_mem hk0, hn]; rfl)) ?_
    exact hφ (le_singularValue_of_basis b hb hn (norm_nonneg _) hmin)

/-- For `0 ≤ r < 1` and each `N` there are at most `N` indices `k` whose `‖T bₖ‖ᵖ` add up to
at least `∑_{n < N} (r sₙ(T))ᵖ`. -/
theorem exists_finset_sum_singularValue_le {p : ℝ} (hp : 0 < p) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (N : ℕ) :
    ∃ F : Finset ι, F.card ≤ N ∧
      ∑ n ∈ Finset.range N, ENNReal.ofReal (r * singularValue T n) ^ p ≤
        ∑ k ∈ F, ENNReal.ofReal ‖T (b k)‖ ^ p := by
  classical
  induction N with
  | zero => exact ⟨∅, le_rfl, by simp⟩
  | succ N ih =>
    obtain ⟨F, hF, hle⟩ := ih
    by_cases h : ∃ k ∉ F, r * singularValue T N ≤ ‖T (b k)‖
    · obtain ⟨k, hk, hkle⟩ := h
      refine ⟨insert k F, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hk]
        omega
      · rw [Finset.sum_range_succ, Finset.sum_insert hk, add_comm]
        exact add_le_add (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hkle) hp.le) hle
    · push Not at h
      have h1 : singularValue T N ≤ r * singularValue T N :=
        singularValue_le_of_basis b hb hF (mul_nonneg hr0 (singularValue_nonneg T N))
          fun k hk ↦ (h k hk).le
      have h2 : singularValue T N = 0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne (singularValue_nonneg T N) (Ne.symm hne)
        nlinarith [mul_pos (sub_pos.2 hr1) hpos]
      refine ⟨F, hF.trans (Nat.le_succ N), ?_⟩
      rw [Finset.sum_range_succ, h2, mul_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hp, add_zero]
      exact hle

end Basis

end LocallyConvex.LieGroups
