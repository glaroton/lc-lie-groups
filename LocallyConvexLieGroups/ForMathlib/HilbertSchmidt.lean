/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Algebra.Star.NonUnitalSubalgebra

/-!
# Hilbert–Schmidt operators

Let `H` be a complex Hilbert space with a Hilbert basis `b`. A bounded operator `T` is
Hilbert–Schmidt if `∑ ‖T bᵢ‖² < ∞`. The Hilbert–Schmidt operators are a two-sided `*`-ideal of
`B(H)`, and a Banach `*`-algebra with the norm `‖T‖₂ = (∑ ‖T bᵢ‖²)^{1/2}`, which dominates the
operator norm and is unitarily invariant. Mathlib has no Schatten classes; this file has what is
needed for `Metric/UnitaryHilbertSchmidt.lean`.

## Main definitions

* `hsSq b T`: `∑ ‖T bᵢ‖²` in `[0, ∞]`.
* `IsHilbertSchmidt b T`, `hsSubalgebra b`, `HilbertSchmidt b`: the Hilbert–Schmidt operators,
  as a non-unital star subalgebra of `B(H)` and as a type with the Hilbert–Schmidt norm.
* `HilbertSchmidt.incl b`: the inclusion in `B(H)`.

## Main results

* `hsSq_star`: `∑ ‖T* bᵢ‖² = ∑ ‖T bᵢ‖²`, by Parseval's identity.
* `hsSq_mul_le`, `hsSq_mul_le'`: `‖S T‖₂ ≤ ‖S‖ ‖T‖₂` and `‖T S‖₂ ≤ ‖T‖₂ ‖S‖`.
* `hsSq_unitary_conj`: `‖u T u*‖₂ = ‖T‖₂` for `u` unitary.
* `HilbertSchmidt.opNorm_le`: `‖T‖ ≤ ‖T‖₂`.
* Instances: `NonUnitalNormedRing`, `NormedSpace ℝ`, `StarRing`, `NormedStarGroup` and
  `CompleteSpace` on `HilbertSchmidt b`.

## Implementation notes

* The norm is induced by `T ↦ (T bᵢ)ᵢ`, with values in Mathlib's `ℓ²(ι, H)`.
* The definitions depend on the basis `b`. That `hsSq b T` does not depend on `b` is not
  proved (it is not needed for the metric results).
* Only the real scalar multiplication is declared on `HilbertSchmidt b`, which is what the
  unitary group needs; the inner product `⟨S, T⟩ = tr(T* S)` is not defined.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace

noncomputable section

namespace LocallyConvex.LieGroups

universe u v

variable {ι : Type v} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The square of the Hilbert–Schmidt norm of `T` with respect to the Hilbert basis `b`,
`∑ ‖T bᵢ‖²`, in `[0, ∞]`. -/
def hsSq (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i, (‖T (b i)‖₊ : ℝ≥0∞) ^ 2

variable (b : HilbertBasis ι ℂ H)

omit [CompleteSpace H] in
/-- Parseval's identity, in `[0, ∞]`. -/
theorem tsum_nnnorm_inner_sq (x : H) :
    ∑' i, (‖⟪b i, x⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 = (‖x‖₊ : ℝ≥0∞) ^ 2 := by
  have h := b.hasSum_inner_mul_inner x x
  have h1 : HasSum (fun i ↦ ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    have h2 := (Complex.reCLM.hasSum h)
    have e : ∀ i, Complex.reCLM (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ) = ‖⟪b i, x⟫_ℂ‖ ^ 2 := fun i ↦ by
      rw [← inner_conj_symm x (b i), Complex.reCLM_apply, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have e' : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
      rw [Complex.reCLM_apply, ← inner_self_eq_norm_sq (𝕜 := ℂ) x]
      rfl
    simpa only [Function.comp_def, e, e'] using h2
  have h3 : ∀ i, (‖⟪b i, x⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖⟪b i, x⟫_ℂ‖ ^ 2) := fun i ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_eq_nnnorm]
  simp only [h3]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) h1.summable, h1.tsum_eq,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_eq_nnnorm]

/-- **The Hilbert–Schmidt norm of the adjoint**: `∑ ‖T* bᵢ‖² = ∑ ‖T bᵢ‖²`. -/
theorem hsSq_star (T : H →L[ℂ] H) : hsSq b (star T) = hsSq b T := by
  unfold hsSq
  calc ∑' i, (‖star T (b i)‖₊ : ℝ≥0∞) ^ 2
      = ∑' i, ∑' j, (‖⟪b j, star T (b i)⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 := by
        simp only [tsum_nnnorm_inner_sq b]
    _ = ∑' j, ∑' i, (‖⟪b j, star T (b i)⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 := tsum_comm
    _ = ∑' j, ∑' i, (‖⟪b i, T (b j)⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 := by
        refine tsum_congr fun j ↦ tsum_congr fun i ↦ ?_
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          ← inner_conj_symm, RCLike.nnnorm_conj]
    _ = ∑' j, (‖T (b j)‖₊ : ℝ≥0∞) ^ 2 := by simp only [tsum_nnnorm_inner_sq b]

omit [CompleteSpace H] in
/-- `∑ ‖S T bᵢ‖² ≤ ‖S‖² ∑ ‖T bᵢ‖²`. -/
theorem hsSq_mul_le (S T : H →L[ℂ] H) : hsSq b (S * T) ≤ (‖S‖₊ : ℝ≥0∞) ^ 2 * hsSq b T := by
  unfold hsSq
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ ?_
  rw [← mul_pow, ← ENNReal.coe_mul]
  exact pow_le_pow_left' (ENNReal.coe_le_coe.2 (S.le_opNNNorm _)) 2

/-- `∑ ‖T S bᵢ‖² ≤ ‖S‖² ∑ ‖T bᵢ‖²`. -/
theorem hsSq_mul_le' (T S : H →L[ℂ] H) : hsSq b (T * S) ≤ (‖S‖₊ : ℝ≥0∞) ^ 2 * hsSq b T := by
  rw [← hsSq_star b (T * S), star_mul, ← hsSq_star b T, ← nnnorm_star S]
  exact hsSq_mul_le b _ _

/-- **The operator norm is at most the Hilbert–Schmidt norm**: `‖T x‖² ≤ (∑ ‖T bᵢ‖²) ‖x‖²`. -/
theorem nnnorm_apply_sq_le (T : H →L[ℂ] H) (x : H) :
    (‖T x‖₊ : ℝ≥0∞) ^ 2 ≤ hsSq b T * (‖x‖₊ : ℝ≥0∞) ^ 2 := by
  have key : ∀ (S : H →L[ℂ] H) (y : H),
      (‖star S y‖₊ : ℝ≥0∞) ^ 2 ≤ hsSq b S * (‖y‖₊ : ℝ≥0∞) ^ 2 := fun S y ↦ by
    rw [← tsum_nnnorm_inner_sq b, hsSq, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun i ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, ← mul_pow,
      ← ENNReal.coe_mul]
    exact pow_le_pow_left' (ENNReal.coe_le_coe.2 (nnnorm_inner_le_nnnorm _ _)) 2
  have h := key (star T) x
  rwa [star_star, hsSq_star] at h

/-! ### The star algebra of Hilbert–Schmidt operators -/

/-- `T` is a **Hilbert–Schmidt operator**, with respect to the Hilbert basis `b`:
`∑ ‖T bᵢ‖² < ∞`. -/
def IsHilbertSchmidt (T : H →L[ℂ] H) : Prop := Memℓp (fun i ↦ T (b i)) 2

/-- `‖a‖²` in `[0, ∞]`, from the real number. -/
theorem enn_sq_eq_ofReal {E : Type*} [SeminormedAddCommGroup E] (a : E) :
    (‖a‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_eq_nnnorm]

omit [CompleteSpace H] in
/-- `T` is Hilbert–Schmidt if and only if `∑ ‖T bᵢ‖²` converges. -/
theorem isHilbertSchmidt_iff_summable {T : H →L[ℂ] H} :
    IsHilbertSchmidt b T ↔ Summable fun i ↦ ‖T (b i)‖ ^ 2 := by
  rw [IsHilbertSchmidt, memℓp_gen_iff (by norm_num)]
  simp

omit [CompleteSpace H] in
/-- `hsSq b T` as a real sum, for `T` Hilbert–Schmidt. -/
theorem hsSq_eq_ofReal_tsum {T : H →L[ℂ] H} (hT : IsHilbertSchmidt b T) :
    hsSq b T = ENNReal.ofReal (∑' i, ‖T (b i)‖ ^ 2) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity)
    ((isHilbertSchmidt_iff_summable b).1 hT)]
  exact tsum_congr fun i ↦ enn_sq_eq_ofReal _

omit [CompleteSpace H] in
/-- `T` is Hilbert–Schmidt if and only if `∑ ‖T bᵢ‖²` is finite. -/
theorem isHilbertSchmidt_iff {T : H →L[ℂ] H} : IsHilbertSchmidt b T ↔ hsSq b T ≠ ⊤ := by
  refine ⟨fun hT ↦ by rw [hsSq_eq_ofReal_tsum b hT]; exact ENNReal.ofReal_ne_top, fun h ↦ ?_⟩
  rw [isHilbertSchmidt_iff_summable]
  have h1 : hsSq b T = ∑' i, ((‖T (b i)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    unfold hsSq
    exact tsum_congr fun i ↦ by rw [ENNReal.coe_pow]
  rw [h1, ENNReal.tsum_coe_ne_top_iff_summable] at h
  have h2 := NNReal.summable_coe.2 h
  simpa using h2

/-- The Hilbert–Schmidt operators, as a non-unital star subalgebra of `B(H)`. -/
def hsSubalgebra : NonUnitalStarSubalgebra ℝ (H →L[ℂ] H) where
  carrier := {T | IsHilbertSchmidt b T}
  add_mem' ha hb := Memℓp.add ha hb
  zero_mem' := zero_memℓp
  mul_mem' {S T} _ hT := by
    have hT' : IsHilbertSchmidt b T := hT
    change IsHilbertSchmidt b (S * T)
    rw [isHilbertSchmidt_iff] at hT' ⊢
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hT') (hsSq_mul_le b S T)
  smul_mem' c {T} hT := Memℓp.const_smul hT c
  star_mem' {T} hT := by
    have hT' : IsHilbertSchmidt b T := hT
    change IsHilbertSchmidt b (star T)
    rw [isHilbertSchmidt_iff] at hT' ⊢
    rwa [hsSq_star]

/-- **The Hilbert–Schmidt operators** of `H` (with respect to the Hilbert basis `b`), with the
Hilbert–Schmidt norm. -/
def HilbertSchmidt : Type u := ↥(hsSubalgebra b)

namespace HilbertSchmidt

instance : NonUnitalRing (HilbertSchmidt b) :=
  inferInstanceAs (NonUnitalRing ↥(hsSubalgebra b))
instance : Module ℝ (HilbertSchmidt b) :=
  inferInstanceAs (Module ℝ ↥(hsSubalgebra b))
instance : IsScalarTower ℝ (HilbertSchmidt b) (HilbertSchmidt b) :=
  inferInstanceAs (IsScalarTower ℝ ↥(hsSubalgebra b) ↥(hsSubalgebra b))
instance : SMulCommClass ℝ (HilbertSchmidt b) (HilbertSchmidt b) :=
  inferInstanceAs (SMulCommClass ℝ ↥(hsSubalgebra b) ↥(hsSubalgebra b))
instance : StarRing (HilbertSchmidt b) :=
  inferInstanceAs (StarRing ↥(hsSubalgebra b))
instance : StarModule ℝ (HilbertSchmidt b) :=
  inferInstanceAs (StarModule ℝ ↥(hsSubalgebra b))

variable {b}

/-- The underlying bounded operator. -/
def toCLM (T : HilbertSchmidt b) : H →L[ℂ] H := T.1

/-- The underlying operator is Hilbert–Schmidt. -/
theorem isHilbertSchmidt (T : HilbertSchmidt b) : IsHilbertSchmidt b T.toCLM := T.2

variable (b) in
/-- The inclusion of the Hilbert–Schmidt operators in `B(H)`, as a `*`-homomorphism. -/
def incl : HilbertSchmidt b →⋆ₙₐ[ℝ] (H →L[ℂ] H) :=
  NonUnitalStarSubalgebraClass.subtype (hsSubalgebra b)

@[simp] theorem incl_apply (T : HilbertSchmidt b) : incl b T = T.toCLM := rfl

/-- The inclusion in `B(H)` is injective. -/
theorem incl_injective : Function.Injective (incl b) := Subtype.val_injective

variable (b) in
/-- `T ↦ (T bᵢ)ᵢ`, from the Hilbert–Schmidt operators to `ℓ²(ι, H)`. -/
def toL2 : HilbertSchmidt b →ₗ[ℝ] lp (fun _ : ι ↦ H) 2 where
  toFun T := ⟨fun i ↦ T.toCLM (b i), T.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toL2_apply (T : HilbertSchmidt b) (i : ι) : toL2 b T i = T.toCLM (b i) := rfl

/-- An operator is determined by its values on a Hilbert basis. -/
theorem toL2_injective : Function.Injective (toL2 b) := fun S T h ↦ by
  apply incl_injective
  refine ContinuousLinearMap.ext_on (s := range b) ?_ ?_
  · exact Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span
  · rintro _ ⟨i, rfl⟩
    exact congrArg (fun f : lp (fun _ : ι ↦ H) 2 ↦ f i) h

instance : NormedAddCommGroup (HilbertSchmidt b) :=
  NormedAddCommGroup.induced _ _ (toL2 b) toL2_injective

instance : NormedSpace ℝ (HilbertSchmidt b) := NormedSpace.induced ℝ _ _ (toL2 b)

/-- The Hilbert–Schmidt norm is the norm of `(T bᵢ)ᵢ` in `ℓ²(ι, H)`. -/
theorem norm_def (T : HilbertSchmidt b) : ‖T‖ = ‖toL2 b T‖ := rfl

/-- **The Hilbert–Schmidt norm**: `‖T‖₂² = ∑ ‖T bᵢ‖²`. -/
theorem ofReal_norm_sq (T : HilbertSchmidt b) : ENNReal.ofReal (‖T‖ ^ 2) = hsSq b T.toCLM := by
  rw [hsSq_eq_ofReal_tsum b T.isHilbertSchmidt, norm_def]
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (toL2 b T)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, toL2_apply] at h
  rw [h]

/-- Comparison of Hilbert–Schmidt norms from the comparison of the sums. -/
theorem norm_le_of_hsSq_le {S T : HilbertSchmidt b} {c : ℝ} (hc : 0 ≤ c)
    (h : hsSq b S.toCLM ≤ ENNReal.ofReal (c ^ 2) * hsSq b T.toCLM) : ‖S‖ ≤ c * ‖T‖ := by
  rw [← ofReal_norm_sq, ← ofReal_norm_sq, ← ENNReal.ofReal_mul (by positivity), ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h)

/-- Equality of Hilbert–Schmidt norms from the equality of the sums. -/
theorem norm_eq_of_hsSq_eq {S T : HilbertSchmidt b} (h : hsSq b S.toCLM = hsSq b T.toCLM) :
    ‖S‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · simpa using norm_le_of_hsSq_le (c := 1) zero_le_one (by simp [h])
  · simpa using norm_le_of_hsSq_le (c := 1) zero_le_one (by simp [h])

/-- **The operator norm is at most the Hilbert–Schmidt norm.** -/
theorem opNorm_le (T : HilbertSchmidt b) : ‖T.toCLM‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
    have h := nnnorm_apply_sq_le b T.toCLM x
    rw [enn_sq_eq_ofReal, enn_sq_eq_ofReal, ← ofReal_norm_sq,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h)

/-- `‖S T‖₂ ≤ ‖S‖ ‖T‖₂`, with the operator norm of `S`. -/
theorem norm_mul_le_opNorm_mul (S T : HilbertSchmidt b) : ‖S * T‖ ≤ ‖S.toCLM‖ * ‖T‖ :=
  norm_le_of_hsSq_le (norm_nonneg _) (by
    rw [← enn_sq_eq_ofReal]
    exact hsSq_mul_le b S.toCLM T.toCLM)

instance : NonUnitalNormedRing (HilbertSchmidt b) :=
  { (inferInstance : NormedAddCommGroup (HilbertSchmidt b)),
    (inferInstance : NonUnitalRing (HilbertSchmidt b)) with
    norm_mul_le := fun S T ↦ (norm_mul_le_opNorm_mul S T).trans
      (mul_le_mul_of_nonneg_right (opNorm_le S) (norm_nonneg _)) }

/-- `‖T*‖₂ = ‖T‖₂`. -/
theorem norm_star_eq (T : HilbertSchmidt b) : ‖star T‖ = ‖T‖ :=
  norm_eq_of_hsSq_eq (hsSq_star b T.toCLM)

instance : NormedStarGroup (HilbertSchmidt b) := ⟨fun T ↦ (norm_star_eq T).le⟩

/-- **The Hilbert–Schmidt operators are complete.** -/
instance : CompleteSpace (HilbertSchmidt b) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hiso : Isometry (toL2 b) := AddMonoidHomClass.isometry_of_norm (toL2 b) fun _ ↦ rfl
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (hiso.uniformContinuous.comp_cauchySeq hu)
  have hlip : LipschitzWith 1 (toCLM (b := b)) := LipschitzWith.of_dist_le_mul fun S T ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact opNorm_le (S - T)
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete (hlip.uniformContinuous.comp_cauchySeq hu)
  have hT' : Tendsto (fun n ↦ (u n).toCLM) atTop (𝓝 T) := hT
  have hfi : ∀ i, f i = T (b i) := fun i ↦ by
    have h1 : Tendsto (fun n ↦ (u n).toCLM (b i)) atTop (𝓝 (T (b i))) :=
      ((ContinuousLinearMap.apply ℂ H (b i)).continuous.tendsto T).comp hT'
    have h2 : Tendsto (fun n ↦ (u n).toCLM (b i)) atTop (𝓝 (f i)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
      refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hf
      exact lp.norm_apply_le_norm (by norm_num) ((toL2 b ∘ u) n - f) i
    exact tendsto_nhds_unique h2 h1
  have hmem : IsHilbertSchmidt b T := by
    have h := lp.memℓp f
    have e : (f : ι → H) = fun i ↦ T (b i) := funext hfi
    rwa [e] at h
  refine ⟨⟨T, hmem⟩, hiso.isUniformInducing.isInducing.tendsto_nhds_iff.2 ?_⟩
  have e : toL2 b ⟨T, hmem⟩ = f := lp.ext (funext fun i ↦ (hfi i).symm)
  rw [e]
  exact hf

end HilbertSchmidt

/-- `∑ ‖u T v bᵢ‖² ≤ ∑ ‖T bᵢ‖²` for contractions `u`, `v`. -/
theorem hsSq_mul_mul_le {u v : H →L[ℂ] H} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (T : H →L[ℂ] H) :
    hsSq b (u * T * v) ≤ hsSq b T := by
  have h1 : ∀ w : H →L[ℂ] H, ‖w‖ ≤ 1 → (‖w‖₊ : ℝ≥0∞) ^ 2 ≤ 1 := fun w hw ↦
    pow_le_one₀ (by positivity) (by exact_mod_cast hw)
  calc hsSq b (u * T * v) ≤ (‖v‖₊ : ℝ≥0∞) ^ 2 * hsSq b (u * T) := hsSq_mul_le' b _ _
    _ ≤ hsSq b (u * T) := mul_le_of_le_one_left (by positivity) (h1 v hv)
    _ ≤ (‖u‖₊ : ℝ≥0∞) ^ 2 * hsSq b T := hsSq_mul_le b _ _
    _ ≤ hsSq b T := mul_le_of_le_one_left (by positivity) (h1 u hu)

/-- **The Hilbert–Schmidt norm is unitarily invariant**: `∑ ‖u T u* bᵢ‖² = ∑ ‖T bᵢ‖²`. -/
theorem hsSq_unitary_conj {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    hsSq b (u * T * star u) = hsSq b T := by
  have hn : ∀ w ∈ unitary (H →L[ℂ] H), ‖w‖ ≤ 1 := fun w hw ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [ContinuousLinearMap.norm_map_of_mem_unitary hw, one_mul]
  have hu' : star u ∈ unitary (H →L[ℂ] H) := Unitary.star_mem hu
  refine le_antisymm (hsSq_mul_mul_le b (hn u hu) (hn _ hu') T) ?_
  have h := hsSq_mul_mul_le b (hn _ hu') (hn u hu) (u * T * star u)
  have e : star u * (u * T * star u) * u = T := by
    rw [← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul, mul_assoc,
      Unitary.star_mul_self_of_mem hu, mul_one]
  rwa [e] at h

end LocallyConvex.LieGroups
