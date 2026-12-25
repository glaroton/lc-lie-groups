/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.ForMathlib.Schatten
public import LocallyConvexLieGroups.ForMathlib.HilbertSchmidt
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The `2`-Schatten norm is the Hilbert–Schmidt norm

For a bounded operator `T` of a complex Hilbert space and a Hilbert basis `(bᵢ)`,

  `‖T‖₂² = ∑ᵢ ‖T bᵢ‖²`

(`schattenENorm_two_rpow`), where `‖T‖₂` is the `2`-Schatten norm of
`ForMathlib/Schatten.lean`, defined by a supremum over pairs of finite orthonormal families.
In particular the Hilbert–Schmidt norm of `ForMathlib/HilbertSchmidt.lean` does not depend on
the Hilbert basis (`hsSq_eq_hsSq`), and the Hilbert–Schmidt operators are the operators of
finite `2`-Schatten norm (`isHilbertSchmidt_iff_schattenENorm`), with the same norm
(`HilbertSchmidt.schattenENorm_two`).

## Proof

* `‖T‖₂² ≤ ∑ᵢ ‖T bᵢ‖²`: for finite orthonormal families `(eₖ)`, `(fₖ)`,
  `∑ₖ |⟨fₖ, T eₖ⟩|² ≤ ∑ₖ ‖T eₖ‖² ≤ ∑ᵢ ‖T* bᵢ‖²`, by Parseval's identity and Bessel's
  inequality (`sum_nnnorm_sq_le_hsSq`).
* `∑ᵢ ‖T bᵢ‖² ≤ ‖T‖₂²`: for a finite set `s` of indices, the Gram matrix
  `(⟨T bᵢ, T bⱼ⟩)_{i,j ∈ s}` is Hermitian; a unitary matrix that diagonalizes it gives an
  orthonormal family `(eₖ)` with the same span, such that the `T eₖ` are mutually orthogonal
  and `∑ₖ ‖T eₖ‖² = ∑_{i ∈ s} ‖T bᵢ‖²` (`exists_orthonormal_orthogonal_image`). Take
  `fₖ = T eₖ / ‖T eₖ‖` where `T eₖ ≠ 0` (`rpow_sum_nnnorm_le_schattenENorm`).

The types `Schatten H 2` and `HilbertSchmidt b` are identified by the isometric
`*`-isomorphism `schattenTwoEquiv b` (`norm_schattenTwoEquiv`).
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace LocallyConvex.LieGroups

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Families

variable {p : ℝ}

/-- The supremum in `schattenENorm` may be taken over families indexed by any finite type. -/
theorem rpow_sum_le_schattenENorm {κ : Type*} [Fintype κ] (T : H →L[ℂ] H) {e f : κ → H}
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) :
    (∑ k, (‖⟪f k, T (e k)⟫_ℂ‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) ≤ schattenENorm p T := by
  have h := le_schattenENorm (p := p) T (he.comp _ (Fintype.equivFin κ).symm.injective)
    (hf.comp _ (Fintype.equivFin κ).symm.injective)
  refine le_of_eq_of_le ?_ h
  unfold schattenSum
  congr 1
  exact (Equiv.sum_comp (Fintype.equivFin κ).symm
    fun k ↦ (‖⟪f k, T (e k)⟫_ℂ‖₊ : ℝ≥0∞) ^ p).symm

/-- If `(eₖ)` is a finite orthonormal family and the `T eₖ` are mutually orthogonal, then
`(∑ₖ ‖T eₖ‖ᵖ)^{1/p} ≤ ‖T‖_p`. -/
theorem rpow_sum_nnnorm_le_schattenENorm {κ : Type*} [Fintype κ] (hp : 0 < p) (T : H →L[ℂ] H)
    {e : κ → H} (he : Orthonormal ℂ e)
    (hT : ∀ k l, k ≠ l → ⟪T (e k), T (e l)⟫_ℂ = 0) :
    (∑ k, (‖T (e k)‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) ≤ schattenENorm p T := by
  classical
  have he' : Orthonormal ℂ fun k : {k // T (e k) ≠ 0} ↦ e k :=
    he.comp _ Subtype.val_injective
  have hf' : Orthonormal ℂ fun k : {k // T (e k) ≠ 0} ↦
      ((‖T (e k)‖⁻¹ : ℝ) : ℂ) • T (e k) := by
    refine ⟨fun k ↦ ?_, fun k l hkl ↦ ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 k.2)]
    · change ⟪((‖T (e k)‖⁻¹ : ℝ) : ℂ) • T (e k), ((‖T (e l)‖⁻¹ : ℝ) : ℂ) • T (e l)⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right, hT _ _ (fun h ↦ hkl (Subtype.ext h)), mul_zero,
        mul_zero]
  refine le_of_eq_of_le ?_ (rpow_sum_le_schattenENorm (p := p) T he' hf')
  congr 1
  have e1 : ∀ k : {k // T (e k) ≠ 0},
      ‖⟪((‖T (e k)‖⁻¹ : ℝ) : ℂ) • T (e k), T (e k)⟫_ℂ‖₊ = ‖T (e k)‖₊ := fun k ↦ by
    refine NNReal.eq ?_
    have hk : ‖T (e k)‖ ≠ 0 := norm_ne_zero_iff.2 k.2
    rw [coe_nnnorm, coe_nnnorm, inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul,
      RCLike.norm_conj, Complex.norm_real, norm_inv, norm_norm, norm_pow, RCLike.norm_ofReal,
      abs_norm]
    field_simp
  simp only [e1]
  rw [← Finset.sum_filter_of_ne (p := fun k ↦ T (e k) ≠ 0) (fun k _ hk h0 ↦ hk (by
    rw [h0, nnnorm_zero, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hp]))]
  exact Finset.sum_subtype _ (by simp) _

/-- **Diagonalization of the Gram matrix**: for a finite orthonormal family `(gₖ)` there is an
orthonormal family `(eₖ)` (with the same span) such that the `T eₖ` are mutually orthogonal and
`∑ ‖T eₖ‖² = ∑ ‖T gₖ‖²`. -/
theorem exists_orthonormal_orthogonal_image {κ : Type*} [Fintype κ]
    (T : H →L[ℂ] H) {g : κ → H} (hg : Orthonormal ℂ g) :
    ∃ e : κ → H, Orthonormal ℂ e ∧ (∀ k l, k ≠ l → ⟪T (e k), T (e l)⟫_ℂ = 0) ∧
      ∑ k, ‖T (e k)‖ ^ 2 = ∑ k, ‖T (g k)‖ ^ 2 := by
  classical
  set G : Matrix κ κ ℂ := fun i j ↦ ⟪T (g i), T (g j)⟫_ℂ with hGdef
  have hG : G.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ inner_conj_symm _ _
  set v := hG.eigenvectorBasis with hv
  have hvin : ∀ k l, ⟪v k, v l⟫_ℂ = ∑ i, conj (v k i) * v l i := fun k l ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hmul : ∀ l i, ∑ j, G i j * v l j = (hG.eigenvalues l : ℂ) * v l i := fun l i ↦ by
    have h := congrFun (hG.mulVec_eigenvectorBasis l) i
    simpa [Matrix.mulVec, dotProduct] using h
  refine ⟨fun k ↦ ∑ i, v k i • g i, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro k l
    rw [hg.inner_sum, ← hvin, orthonormal_iff_ite.1 v.orthonormal]
  have hinner : ∀ k l, ⟪T (∑ i, v k i • g i), T (∑ i, v l i • g i)⟫_ℂ =
      (hG.eigenvalues l : ℂ) * ⟪v k, v l⟫_ℂ := fun k l ↦ by
    simp only [map_sum, map_smul, sum_inner (𝕜 := ℂ), inner_sum (𝕜 := ℂ), inner_smul_left,
      inner_smul_right]
    rw [hvin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_comm _ (conj (v k i)), mul_assoc, ← hmul l i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hGdef]
    ring
  refine ⟨fun k l hkl ↦ ?_, ?_⟩
  · rw [hinner, orthonormal_iff_ite.1 v.orthonormal]
    simp [hkl]
  · have h1 : ∀ k, ((‖T (∑ i, v k i • g i)‖ ^ 2 : ℝ) : ℂ) = (hG.eigenvalues k : ℂ) := fun k ↦ by
      have h := hinner k k
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, v.orthonormal.1 k] at h
      simpa using h
    have h2 : ((∑ k, ‖T (∑ i, v k i • g i)‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k, ‖T (g k)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp only [h1]
      refine Eq.trans (b := G.trace) hG.trace_eq_sum_eigenvalues.symm ?_
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ⟪T (g k), T (g k)⟫_ℂ = _
      rw [inner_self_eq_norm_sq_to_K]
      simp
    exact_mod_cast h2

end Families

/-! ### Comparison with the Hilbert–Schmidt norm -/

section HilbertSchmidt

variable [CompleteSpace H] {ι : Type v} (b : HilbertBasis ι ℂ H)

/-- Bessel's inequality for operators: `∑ₖ ‖T eₖ‖² ≤ ∑ᵢ ‖T bᵢ‖²` for a finite orthonormal
family `(eₖ)`. -/
theorem sum_nnnorm_sq_le_hsSq {κ : Type*} [Fintype κ] (T : H →L[ℂ] H) {e : κ → H}
    (he : Orthonormal ℂ e) : ∑ k, (‖T (e k)‖₊ : ℝ≥0∞) ^ 2 ≤ hsSq b T := by
  calc ∑ k, (‖T (e k)‖₊ : ℝ≥0∞) ^ 2
      = ∑ k, ∑' j, (‖⟪b j, T (e k)⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 := by
        simp only [tsum_nnnorm_inner_sq b]
    _ = ∑' j, ∑ k, (‖⟪b j, T (e k)⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ = ∑' j, ∑ k, (‖⟪e k, star T (b j)⟫_ℂ‖₊ : ℝ≥0∞) ^ 2 := by
        refine tsum_congr fun j ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          ← inner_conj_symm, RCLike.nnnorm_conj]
    _ ≤ ∑' j, (‖star T (b j)‖₊ : ℝ≥0∞) ^ 2 := by
        refine tsum_le_tsum fun j ↦ ?_
        simp only [enn_sq_eq_ofReal]
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        exact ENNReal.ofReal_le_ofReal (he.sum_inner_products_le _ (s := Finset.univ))
    _ = hsSq b T := hsSq_star b T

/-- **The `2`-Schatten norm is the Hilbert–Schmidt norm**:
`‖T‖₂² = ∑ᵢ ‖T bᵢ‖²` for every Hilbert basis `(bᵢ)`. -/
theorem schattenENorm_two_rpow (T : H →L[ℂ] H) : schattenENorm 2 T ^ (2 : ℝ) = hsSq b T := by
  have h2 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x ↦ by
    rw [← ENNReal.rpow_mul]
    norm_num
  refine le_antisymm ?_ ?_
  · have h : schattenENorm 2 T ≤ hsSq b T ^ (1 / 2 : ℝ) :=
      schattenENorm_le fun n e f he hf ↦ by
        refine ENNReal.rpow_le_rpow ((Finset.sum_le_sum fun i _ ↦ ?_).trans
          (sum_nnnorm_sq_le_hsSq b T he)) (by norm_num)
        rw [ENNReal.rpow_two]
        gcongr
        have h := norm_inner_le_norm (𝕜 := ℂ) (f i) (T (e i))
        rw [hf.1 i, one_mul] at h
        exact_mod_cast h
    have h' := ENNReal.rpow_le_rpow (z := 2) h (by norm_num)
    rwa [h2] at h'
  · classical
    unfold hsSq
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    obtain ⟨e, he, hT, hsum⟩ := exists_orthonormal_orthogonal_image T
      (b.orthonormal.comp (fun k : s ↦ (k : ι)) Subtype.val_injective)
    have h := ENNReal.rpow_le_rpow (z := 2)
      (rpow_sum_nnnorm_le_schattenENorm (p := 2) (by norm_num) T he hT) (by norm_num)
    rw [h2] at h
    refine le_of_eq_of_le ?_ h
    rw [← Finset.sum_coe_sort s fun i ↦ (‖T (b i)‖₊ : ℝ≥0∞) ^ 2]
    simp only [ENNReal.rpow_two, enn_sq_eq_ofReal]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, hsum]
    rfl

/-- **The Hilbert–Schmidt norm does not depend on the Hilbert basis.** -/
theorem hsSq_eq_hsSq {ι' : Type*} (b' : HilbertBasis ι' ℂ H) (T : H →L[ℂ] H) :
    hsSq b T = hsSq b' T := by
  rw [← schattenENorm_two_rpow b, ← schattenENorm_two_rpow b']

/-- `T` is Hilbert–Schmidt if and only if its `2`-Schatten norm is finite. -/
theorem isHilbertSchmidt_iff_schattenENorm {T : H →L[ℂ] H} :
    IsHilbertSchmidt b T ↔ schattenENorm 2 T < ⊤ := by
  rw [isHilbertSchmidt_iff, ← schattenENorm_two_rpow b, lt_top_iff_ne_top, ne_eq, ne_eq,
    ENNReal.rpow_eq_top_iff_of_pos (by norm_num)]

/-- The norm of a Hilbert–Schmidt operator is its `2`-Schatten norm. -/
theorem HilbertSchmidt.schattenENorm_two (T : HilbertSchmidt b) :
    schattenENorm 2 T.toCLM = ENNReal.ofReal ‖T‖ := by
  have h := HilbertSchmidt.ofReal_norm_sq T
  rw [← schattenENorm_two_rpow b, ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_two] at h
  exact (ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0) h).symm

/-- `1 ≤ 2`, so that `Schatten H 2` makes sense. -/
instance fact_one_le_two_real : Fact ((1 : ℝ) ≤ 2) := ⟨one_le_two⟩

/-- **The `2`-Schatten operators are the Hilbert–Schmidt operators**, as real `*`-algebras. -/
def schattenTwoEquiv : Schatten H 2 ≃⋆ₐ[ℝ] HilbertSchmidt b where
  toFun T := (⟨T.toCLM, (isHilbertSchmidt_iff_schattenENorm b).2 T.schattenENorm_lt_top⟩ :
    ↥(hsSubalgebra b))
  invFun T := Schatten.mk T.toCLM ((isHilbertSchmidt_iff_schattenENorm b).1 T.isHilbertSchmidt)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toCLM_schattenTwoEquiv (T : Schatten H 2) :
    (schattenTwoEquiv b T).toCLM = T.toCLM := rfl

/-- The identification of `Schatten H 2` with the Hilbert–Schmidt operators is isometric. -/
theorem norm_schattenTwoEquiv (T : Schatten H 2) : ‖schattenTwoEquiv b T‖ = ‖T‖ := by
  have h := HilbertSchmidt.schattenENorm_two b (schattenTwoEquiv b T)
  rw [toCLM_schattenTwoEquiv, ← Schatten.ofReal_norm] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).1 h).symm

/-- The identification of `Schatten H 2` with the Hilbert–Schmidt operators is an isometry. -/
theorem isometry_schattenTwoEquiv : Isometry (schattenTwoEquiv b) :=
  AddMonoidHomClass.isometry_of_norm (schattenTwoEquiv b) (norm_schattenTwoEquiv b)

end HilbertSchmidt

end LocallyConvex.LieGroups
