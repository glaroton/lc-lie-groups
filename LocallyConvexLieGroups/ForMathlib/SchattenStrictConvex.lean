/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.ForMathlib.HilbertSchmidt
public import LocallyConvexLieGroups.ForMathlib.SchattenSingular
public import LocallyConvexLieGroups.ForMathlib.UnitaryLog
public import Mathlib.Analysis.Convex.StrictConvexSpace

/-!
# Strict convexity of the `p`-Schatten norm on the skew-adjoint operators

For `1 < p < ∞` the `p`-Schatten norm is strictly convex. We prove it on the real space of the
skew-adjoint operators of `B_p(H)`, which is the Lie algebra of the `p`-Schatten unitary group.

## Main results

* `Schatten.exists_pinching`: for `x ∈ B_p(H)` skew-adjoint and `(aₖ)` a Hilbert basis,
  `∑ₖ |⟨aₖ, x aₖ⟩|ᵖ ≤ ‖x‖_pᵖ`, with equality only if every `aₖ` is an eigenvector of `x`.
* `Schatten.eq_of_norm_add_eq_two`: if `‖x‖_p = ‖y‖_p = 1` and `‖x + y‖_p = 2`, then `x = y`.
* `Schatten.strictConvexSpace_skewAdjoint`: the skew-adjoint part of `B_p(H)` is a strictly
  convex space.
* `Schatten.eq_of_exp_eq`: the logarithm of operator norm less than `π` is the only one of
  minimal `p`-norm.

## Proof

Let `x bⱼ = i ηⱼ bⱼ` for a Hilbert basis `(bⱼ)`. Then `⟨a, x a⟩ = i ∑ⱼ |⟨bⱼ, a⟩|² ηⱼ` for a unit
vector `a`, and Jensen's inequality for `t ↦ |t|ᵖ` gives the first item; if the equality holds,
then `ηⱼ` is constant where `⟨bⱼ, a⟩ ≠ 0`, that is, `a` is an eigenvector. For the second item take
for `(aₖ)` a basis of eigenvectors of `x + y`: all the inequalities in
`‖(x + y) / 2‖_pᵖ = ∑ₖ |⟨aₖ, (x + y) aₖ⟩ / 2|ᵖ ≤ (‖x‖_pᵖ + ‖y‖_pᵖ) / 2` are equalities.

## Subtleties

* For `p = 1` the statement is false.
* The strict convexity of `B_p(H)` itself, without skew-adjointness, is true but it is not
  proved here; neither is uniform convexity (Clarkson's inequalities).
* `Schatten.strictConvexSpace_skewAdjoint` is a theorem and not an instance, because `1 < p` is a
  hypothesis; the class argument is `Fact (1 ≤ p)`.

## References

* [Sim15] B. Simon, *Operator Theory. A Comprehensive Course in Analysis, Part 4*, Amer. Math.
  Soc., 2015 (the `p`-Schatten norms).
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal InnerProductSpace

noncomputable section

namespace LocallyConvex.LieGroups

universe u

/-! ### Jensen's inequality for `|t|ᵖ`, and its equality case -/

section Real

variable {p : ℝ}

/-- The graph of `t ↦ |t|ᵖ`, `p > 1`, is strictly above a line through each of its points. -/
theorem exists_lt_abs_rpow (hp : 1 < p) (m : ℝ) :
    ∃ c : ℝ, ∀ t, t ≠ m → |m| ^ p + c * (t - m) < |t| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [abs_zero, Real.zero_rpow hp0.ne', zero_mul, add_zero]
    exact Real.rpow_pos_of_pos (abs_pos.2 ht) p
  refine ⟨p * |m| ^ p / m, fun t ht ↦ ?_⟩
  have hs : t / m - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, div_eq_one_iff_eq hm]
    exact ht
  have key : 1 + p * (t / m - 1) < |t / m| ^ p := by
    rcases le_or_gt (-1) (t / m - 1) with h | h
    · have h1 := one_add_mul_self_lt_rpow_one_add h hs hp
      rw [add_sub_cancel] at h1
      rwa [abs_of_nonneg (show 0 ≤ t / m by linarith)]
    · have h1 : 0 ≤ |t / m| ^ p := by positivity
      nlinarith
  have hmp : 0 < |m| ^ p := Real.rpow_pos_of_pos (abs_pos.2 hm) p
  have h2 := mul_lt_mul_of_pos_left key hmp
  rw [abs_div, Real.div_rpow (abs_nonneg _) (abs_nonneg _), mul_div_cancel₀ _ hmp.ne'] at h2
  refine lt_of_eq_of_lt ?_ h2
  field_simp

theorem exists_le_abs_rpow (hp : 1 < p) (m : ℝ) :
    ∃ c : ℝ, (∀ t, |m| ^ p + c * (t - m) ≤ |t| ^ p) ∧
      ∀ t, |m| ^ p + c * (t - m) = |t| ^ p → t = m := by
  obtain ⟨c, hc⟩ := exists_lt_abs_rpow hp m
  refine ⟨c, fun t ↦ ?_, fun t ht ↦ by_contra fun h ↦ (hc t h).ne ht⟩
  rcases eq_or_ne t m with rfl | h
  · simp
  · exact (hc t h).le

/-- **Jensen's inequality for `|t|ᵖ`, `p > 1`, with its equality case**, for infinite convex
combinations. -/
theorem abs_rpow_le_of_hasSum (hp : 1 < p) {ι : Type*} {w η : ι → ℝ} {m S : ℝ}
    (hw : ∀ j, 0 ≤ w j) (h1 : HasSum w 1) (hm : HasSum (fun j ↦ w j * η j) m)
    (hS : HasSum (fun j ↦ w j * |η j| ^ p) S) :
    |m| ^ p ≤ S ∧ (|m| ^ p = S → ∀ j, w j = 0 ∨ η j = m) := by
  obtain ⟨c, hc, hc'⟩ := exists_le_abs_rpow hp m
  have hsum : HasSum (fun j ↦ w j * (|η j| ^ p - (|m| ^ p + c * (η j - m)))) (S - |m| ^ p) := by
    have h := (hS.sub (h1.mul_left (|m| ^ p))).sub ((hm.sub (h1.mul_left m)).mul_left c)
    rw [mul_one, mul_one, sub_self, mul_zero, sub_zero] at h
    exact h.congr_fun fun j ↦ by ring
  have hnn : ∀ j, 0 ≤ w j * (|η j| ^ p - (|m| ^ p + c * (η j - m))) := fun j ↦
    mul_nonneg (hw j) (sub_nonneg.2 (hc _))
  refine ⟨sub_nonneg.1 (hsum.nonneg hnn), fun e j ↦ ?_⟩
  rw [← e, sub_self] at hsum
  have h := congrFun ((hasSum_zero_iff_of_nonneg hnn).1 hsum) j
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (hc' _ (sub_eq_zero.1 h).symm)

/-- `|(s + t) / 2|ᵖ ≤ (|s|ᵖ + |t|ᵖ) / 2`, with equality only for `s = t`, if `p > 1`. -/
theorem abs_half_add_rpow_le (hp : 1 < p) (s t : ℝ) :
    |(s + t) / 2| ^ p ≤ (|s| ^ p + |t| ^ p) / 2 ∧
      (|(s + t) / 2| ^ p = (|s| ^ p + |t| ^ p) / 2 → s = t) := by
  obtain ⟨c, hc, hc'⟩ := exists_le_abs_rpow hp ((s + t) / 2)
  have h1 := hc s
  have h2 := hc t
  refine ⟨by linarith, fun e ↦ ?_⟩
  have h3 := hc' s (by linarith)
  linarith

end Real

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Skew-adjoint operators and their eigenvectors -/

/-- `⟨b, T a⟩ = i η ⟨b, a⟩` for `T` skew-adjoint with `T b = i η b`. -/
theorem inner_apply_of_skew {T : H →L[ℂ] H} (hT : star T = -T) {b : H} {η : ℝ}
    (hb : T b = ((η : ℂ) * Complex.I) • b) (a : H) :
    ⟪b, T a⟫_ℂ = ((η : ℂ) * Complex.I) * ⟪b, a⟫_ℂ := by
  have h1 : ⟪b, T a⟫_ℂ = ⟪star T b, a⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left T a b).symm
  rw [h1, hT, neg_apply, hb, inner_neg_left, inner_smul_left]
  simp

/-- `⟨b, e^T a⟩ = e^{iη} ⟨b, a⟩` for `T` skew-adjoint with `T b = i η b`. -/
theorem inner_exp_apply_of_skew {T : H →L[ℂ] H} (hT : star T = -T) {b : H} {η : ℝ}
    (hb : T b = ((η : ℂ) * Complex.I) • b) (a : H) :
    ⟪b, NormedSpace.exp T a⟫_ℂ = Complex.exp (η * Complex.I) * ⟪b, a⟫_ℂ := by
  have h1 : ⟪b, NormedSpace.exp T a⟫_ℂ = ⟪star (NormedSpace.exp T) b, a⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left _ a b).symm
  have h2 : (-T) b = (((-η : ℝ) : ℂ) * Complex.I) • b := by
    rw [neg_apply, hb, ← neg_smul]
    push_cast
    ring_nf
  rw [h1, NormedSpace.star_exp, hT, exp_apply_of_apply_eq_smul _ h2, inner_smul_left,
    ← Complex.exp_conj]
  simp

omit [CompleteSpace H] in
/-- Two vectors with the same coordinates in a Hilbert basis are equal. -/
theorem HilbertBasis.eq_of_inner_eq {ι : Type*} (b : HilbertBasis ι ℂ H) {v w : H}
    (h : ∀ j, ⟪b j, v⟫_ℂ = ⟪b j, w⟫_ℂ) : v = w :=
  b.repr.injective (lp.ext (funext fun j ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply, h j]))

omit [CompleteSpace H] in
/-- Parseval's identity, as a series of real numbers. -/
theorem HilbertBasis.hasSum_norm_inner_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun j ↦ ‖⟪b j, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x)
  have e : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [e] at h
  refine h.congr_fun fun j ↦ ?_
  change _ = (⟪x, b j⟫_ℂ * ⟪b j, x⟫_ℂ).re
  rw [← inner_conj_symm x (b j), Complex.conj_mul']
  simp [← Complex.ofReal_pow]

namespace Schatten

variable {p : ℝ} [Fact (1 ≤ p)]

/-- `∑ⱼ ‖x bⱼ‖ᵖ = ‖x‖_pᵖ` for a Hilbert basis `(bⱼ)` of eigenvectors of `x`, as a series of real
numbers. -/
theorem hasSum_abs_rpow {ι : Type*} (x : Schatten H p) (b : HilbertBasis ι ℂ H) {η : ι → ℝ}
    (hb : ∀ j, x.toCLM (b j) = ((η j : ℂ) * Complex.I) • b j) :
    HasSum (fun j ↦ |η j| ^ p) (‖x‖ ^ p) := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hn : ∀ j, ‖x.toCLM (b j)‖ = |η j| := fun j ↦ by
    rw [hb j, norm_smul, b.orthonormal.1 j, mul_one, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  have h := schattenENorm_rpow_eq_tsum_basis (T := x.toCLM) b (fun j k hjk ↦ by
    rw [hb j, hb k, inner_smul_left, inner_smul_right, b.orthonormal.2 hjk, mul_zero,
      mul_zero]) hp
  have e : ∀ j, (‖x.toCLM (b j)‖₊ : ℝ≥0∞) ^ p = ENNReal.ofReal (|η j| ^ p) := fun j ↦ by
    rw [← ofReal_norm_eq_coe_nnnorm', hn, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0]
  rw [← Schatten.ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0] at h
  simp only [e] at h
  have h2 := ENNReal.hasSum_toReal (f := fun j ↦ ENNReal.ofReal (|η j| ^ p))
    (h ▸ ENNReal.ofReal_ne_top)
  rw [← ENNReal.tsum_toReal_eq fun j ↦ ENNReal.ofReal_ne_top, ← h,
    ENNReal.toReal_ofReal (by positivity)] at h2
  exact h2.congr_fun fun j ↦ (ENNReal.toReal_ofReal (by positivity)).symm

/-- **The diagonal of a skew-adjoint operator in a Hilbert basis**: for `x ∈ B_p(H)`
skew-adjoint, `1 < p < ∞`, and a Hilbert basis `(aₖ)`, `∑ₖ |⟨aₖ, x aₖ⟩|ᵖ ≤ ‖x‖_pᵖ`, term by term
with a series `B` of sum `‖x‖_pᵖ`, and `aₖ` is an eigenvector of `x` if there is equality at
`k`. -/
theorem exists_pinching (hp : 1 < p) {x : Schatten H p} (hx : star x = -x) {κ : Type*}
    (a : HilbertBasis κ ℂ H) :
    ∃ B : κ → ℝ, HasSum B (‖x‖ ^ p) ∧
      (∀ k, |(⟪a k, x.toCLM (a k)⟫_ℂ).im| ^ p ≤ B k) ∧
      ∀ k, |(⟪a k, x.toCLM (a k)⟫_ℂ).im| ^ p = B k →
        x.toCLM (a k) = (((⟪a k, x.toCLM (a k)⟫_ℂ).im : ℂ) * Complex.I) • a k := by
  have hs : star x.toCLM = -x.toCLM := congrArg Schatten.toCLM hx
  obtain ⟨ι, b, η, hb⟩ := exists_hilbertBasis_eigen_of_isCompactOperator x.isCompactOperator hs
  have hη := x.hasSum_abs_rpow b hb
  set w : κ → ι → ℝ := fun k j ↦ ‖⟪b j, a k⟫_ℂ‖ ^ 2 with hw
  have hw0 : ∀ k j, 0 ≤ w k j := fun k j ↦ by positivity
  have hw1 : ∀ k, HasSum (w k) 1 := fun k ↦ by
    have h := HilbertBasis.hasSum_norm_inner_sq b (a k)
    rwa [a.orthonormal.1 k, one_pow] at h
  have hw2 : ∀ j, HasSum (fun k ↦ w k j) 1 := fun j ↦ by
    have h := HilbertBasis.hasSum_norm_inner_sq a (b j)
    rw [b.orthonormal.1 j, one_pow] at h
    exact h.congr_fun fun k ↦ by rw [hw]; simp only [norm_inner_symm (b j) (a k)]
  have hwle : ∀ k j, w k j ≤ 1 := fun k j ↦ le_hasSum (hw1 k) j fun i _ ↦ hw0 k i
  have hsm : ∀ k, Summable fun j ↦ w k j * |η j| ^ p := fun k ↦
    hη.summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hw0 k j) (by positivity))
      fun j ↦ mul_le_of_le_one_left (by positivity) (hwle k j)
  have hdbl : HasSum (fun q : ι × κ ↦ w q.2 q.1 * |η q.1| ^ p) (‖x‖ ^ p) := by
    have hin : ∀ j, HasSum (fun k ↦ w k j * |η j| ^ p) (|η j| ^ p) := fun j ↦ by
      simpa using (hw2 j).mul_right (|η j| ^ p)
    have hsum : Summable fun q : ι × κ ↦ w q.2 q.1 * |η q.1| ^ p :=
      (summable_prod_of_nonneg fun q ↦ mul_nonneg (hw0 _ _) (by positivity)).2
        ⟨fun j ↦ (hin j).summable, hη.summable.congr fun j ↦ (hin j).tsum_eq.symm⟩
    have h := hsum.hasSum.prod_fiberwise hin
    rw [hη.unique h]
    exact hsum.hasSum
  have hm : ∀ k, HasSum (fun j ↦ w k j * η j) (⟪a k, x.toCLM (a k)⟫_ℂ).im := fun k ↦ by
    have h := b.hasSum_inner_mul_inner (a k) (x.toCLM (a k))
    refine (Complex.imCLM.hasSum h).congr_fun fun j ↦ ?_
    change _ = (⟪a k, b j⟫_ℂ * ⟪b j, x.toCLM (a k)⟫_ℂ).im
    rw [inner_apply_of_skew hs (hb j), ← inner_conj_symm (a k) (b j),
      show (starRingEnd ℂ) ⟪b j, a k⟫_ℂ * ((η j : ℂ) * Complex.I * ⟪b j, a k⟫_ℂ) =
        ((starRingEnd ℂ) ⟪b j, a k⟫_ℂ * ⟪b j, a k⟫_ℂ) * ((η j : ℂ) * Complex.I) by ring,
      Complex.conj_mul', hw]
    simp [← Complex.ofReal_pow]
  refine ⟨fun k ↦ ∑' j, w k j * |η j| ^ p, ?_, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · exact ((Equiv.prodComm κ ι).hasSum_iff.2 hdbl).prod_fiberwise fun k ↦ (hsm k).hasSum
  · exact (abs_rpow_le_of_hasSum hp (hw0 k) (hw1 k) (hm k) (hsm k).hasSum).1
  · refine HilbertBasis.eq_of_inner_eq b fun j ↦ ?_
    rw [inner_apply_of_skew hs (hb j), inner_smul_right]
    rcases (abs_rpow_le_of_hasSum hp (hw0 k) (hw1 k) (hm k) (hsm k).hasSum).2 hk j with h | h
    · have h0 : ⟪b j, a k⟫_ℂ = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
      rw [h0, mul_zero, mul_zero]
    · rw [h]

/-- **The `p`-Schatten norm is strictly convex on the skew-adjoint operators**, for `1 < p < ∞`:
two elements of the unit sphere whose sum has norm `2` are equal. -/
theorem eq_of_norm_add_eq_two (hp : 1 < p) {x y : Schatten H p} (hx : star x = -x)
    (hy : star y = -y) (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) (hxy : ‖x + y‖ = 2) : x = y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hz : star (x + y) = -(x + y) := by rw [star_add, hx, hy, neg_add]
  obtain ⟨κ, a, ω, ha⟩ := exists_hilbertBasis_eigen_of_isCompactOperator
    (x + y).isCompactOperator (congrArg Schatten.toCLM hz)
  obtain ⟨B, hB, hBle, hBeq⟩ := exists_pinching hp hx a
  obtain ⟨C, hC, hCle, hCeq⟩ := exists_pinching hp hy a
  set s : κ → ℝ := fun k ↦ (⟪a k, x.toCLM (a k)⟫_ℂ).im
  set t : κ → ℝ := fun k ↦ (⟪a k, y.toCLM (a k)⟫_ℂ).im
  have hω : ∀ k, ω k = s k + t k := fun k ↦ by
    have h : ⟪a k, (x + y).toCLM (a k)⟫_ℂ = (ω k : ℂ) * Complex.I := by
      rw [ha k, inner_smul_right, inner_self_eq_norm_sq_to_K, a.orthonormal.1 k]
      simp
    have h2 : ⟪a k, (x + y).toCLM (a k)⟫_ℂ =
        ⟪a k, x.toCLM (a k)⟫_ℂ + ⟪a k, y.toCLM (a k)⟫_ℂ := by
      rw [← inner_add_right]
      rfl
    have h3 := congrArg Complex.im (h.symm.trans h2)
    simpa using h3
  have hA : HasSum (fun k ↦ |(s k + t k) / 2| ^ p) 1 := by
    have h := ((x + y).hasSum_abs_rpow a ha).div_const (2 ^ p)
    rw [hxy, div_self (by positivity)] at h
    refine h.congr_fun fun k ↦ ?_
    rw [hω k, abs_div, Real.div_rpow (abs_nonneg _) (abs_nonneg _), abs_two]
  have hD : HasSum (fun k ↦ (B k + C k) / 2) 1 := by
    have h := (hB.add hC).div_const 2
    rwa [hx1, hy1, Real.one_rpow, one_add_one_eq_two, div_self two_ne_zero] at h
  have hle : ∀ k, |(s k + t k) / 2| ^ p ≤ (B k + C k) / 2 := fun k ↦ by
    have h1 := (abs_half_add_rpow_le hp (s k) (t k)).1
    have h2 := hBle k
    have h3 := hCle k
    linarith
  have heq : ∀ k, |(s k + t k) / 2| ^ p = (B k + C k) / 2 := fun k ↦ by
    have h := hD.sub hA
    rw [sub_self] at h
    have h2 := congrFun ((hasSum_zero_iff_of_nonneg fun k ↦ sub_nonneg.2 (hle k)).1 h) k
    exact (sub_eq_zero.1 h2).symm
  refine Schatten.ext (ContinuousLinearMap.ext_on
    (s := range a) ?_ ?_)
  · have h := a.dense_span
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact h
  · rintro _ ⟨k, rfl⟩
    have h1 := abs_half_add_rpow_le hp (s k) (t k)
    have h2 := hBle k
    have h3 := hCle k
    have h4 := heq k
    have hst : s k = t k := h1.2 (le_antisymm h1.1 (by linarith [h1.1]))
    rw [hBeq k (le_antisymm h2 (by linarith [h1.1])),
      hCeq k (le_antisymm h3 (by linarith [h1.1]))]
    change ((s k : ℂ) * Complex.I) • a k = ((t k : ℂ) * Complex.I) • a k
    rw [hst]

/-- **The skew-adjoint part of `B_p(H)` is a strictly convex space**, for `1 < p < ∞`. -/
theorem strictConvexSpace_skewAdjoint (hp : 1 < p) :
    StrictConvexSpace ℝ (skewAdjoint.submodule ℝ (Schatten H p)) :=
  StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hne h ↦
    hne (Subtype.ext (eq_of_norm_add_eq_two hp x.2 y.2 hx hy h))

/-- **The logarithm of norm less than `π` is the only one of minimal `p`-norm**: if `x`, `y` are
skew-adjoint in `B_p(H)`, `e^x = e^y`, `‖x‖ < π` (the operator norm) and `‖y‖_p ≤ ‖x‖_p`, then
`y = x`. -/
theorem eq_of_exp_eq {x y : Schatten H p} (hx : star x = -x) (hy : star y = -y)
    (hπ : ‖x.toCLM‖ < Real.pi) (he : NormedSpace.exp x.toCLM = NormedSpace.exp y.toCLM)
    (hle : ‖y‖ ≤ ‖x‖) : y = x := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hsx : star x.toCLM = -x.toCLM := congrArg Schatten.toCLM hx
  obtain ⟨ι, c, θ, hc⟩ := exists_hilbertBasis_eigen_of_isCompactOperator x.isCompactOperator hsx
  obtain ⟨κ, b, ω, hb⟩ := exists_hilbertBasis_eigen_of_isCompactOperator y.isCompactOperator
    (congrArg Schatten.toCLM hy)
  have hθπ : ∀ j, |θ j| < Real.pi := fun j ↦ by
    have h := x.toCLM.le_opNorm (c j)
    rw [hc j, norm_smul, c.orthonormal.1 j, mul_one, mul_one, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans_lt hπ
  have harg : ∀ r : ℝ, |r| < Real.pi → (Complex.exp (r * Complex.I)).arg = r := fun r hr ↦
    Complex.arg_exp_mul_I r ▸ (toIocMod_eq_self _).2
      ⟨(abs_lt.1 hr).1, by linarith [(abs_lt.1 hr).2]⟩
  -- the eigenvectors of `y` are eigenvectors of `x`
  set τ : κ → ℝ := fun k ↦ (Complex.exp (ω k * Complex.I)).arg with hτ
  have hxb : ∀ k, x.toCLM (b k) = ((τ k : ℂ) * Complex.I) • b k := fun k ↦ by
    refine HilbertBasis.eq_of_inner_eq c fun j ↦ ?_
    have h1 := inner_exp_apply_of_skew hsx (hc j) (b k)
    rw [he, exp_apply_of_apply_eq_smul _ (hb k), inner_smul_right] at h1
    rw [inner_apply_of_skew hsx (hc j), inner_smul_right]
    rcases eq_or_ne ⟪c j, b k⟫_ℂ 0 with h0 | h0
    · rw [h0, mul_zero, mul_zero]
    · have h2 : τ k = θ j := by rw [hτ]; simp only [mul_right_cancel₀ h0 h1, harg _ (hθπ j)]
      rw [h2]
  have hτle : ∀ k, |τ k| ≤ |ω k| ∧ (|τ k| = |ω k| → τ k = ω k) := fun k ↦ by
    have hτπ : |τ k| < Real.pi := by
      have h := x.toCLM.le_opNorm (b k)
      rw [hxb k, norm_smul, b.orthonormal.1 k, mul_one, mul_one, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs] at h
      exact h.trans_lt hπ
    rcases lt_or_ge |ω k| Real.pi with h | h
    · have e : τ k = ω k := harg _ h
      exact ⟨by rw [e], fun _ ↦ e⟩
    · exact ⟨(hτπ.trans_le h).le, fun e ↦ absurd e (hτπ.trans_le h).ne⟩
  have hsub := (y.hasSum_abs_rpow b hb).sub (x.hasSum_abs_rpow b hxb)
  have hnn : ∀ k, 0 ≤ |ω k| ^ p - |τ k| ^ p := fun k ↦
    sub_nonneg.2 (Real.rpow_le_rpow (abs_nonneg _) (hτle k).1 hp0.le)
  have h0 : ‖y‖ ^ p - ‖x‖ ^ p = 0 := le_antisymm
    (sub_nonpos.2 (Real.rpow_le_rpow (norm_nonneg _) hle hp0.le)) (hsub.nonneg hnn)
  rw [h0] at hsub
  refine Schatten.ext (ContinuousLinearMap.ext_on (s := range b) ?_ ?_)
  · rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact b.dense_span
  · rintro _ ⟨k, rfl⟩
    have h1 := sub_eq_zero.1 (congrFun ((hasSum_zero_iff_of_nonneg hnn).1 hsub) k)
    have h2 := (Real.rpow_left_inj (abs_nonneg _) (abs_nonneg _) hp0.ne').1 h1
    rw [hb k, hxb k, (hτle k).2 h2.symm]

end Schatten

end LocallyConvex.LieGroups
