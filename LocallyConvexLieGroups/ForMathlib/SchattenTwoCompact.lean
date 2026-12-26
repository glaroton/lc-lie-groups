/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.ForMathlib.SchattenTwo
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Hilbert–Schmidt operators are compact; compact skew-adjoint operators are diagonalizable

* `isCompactOperator_of_hsSq_ne_top`, `Schatten.isCompactOperator_toCLM`: an operator `T` with
  `∑ᵢ ‖T bᵢ‖² < ∞` for a Hilbert basis `(bᵢ)` is compact. It is the limit in the operator norm
  of the finite rank operators `v ↦ ∑_{j ∈ F} ⟨bⱼ, v⟩ T bⱼ` (`finiteRankTrunc`), since
  `‖T - T_F‖² ≤ ∑_{i ∉ F} ‖T bᵢ‖²` (`ofReal_opNorm_sq_le_hsSq`).
* `exists_hilbertBasis_eigen_of_isCompactOperator`: a compact skew-adjoint operator `T` of a
  complex Hilbert space has a Hilbert basis `(bⱼ)` of eigenvectors, `T bⱼ = i θⱼ bⱼ` with `θⱼ`
  real. This is the spectral theorem of Mathlib for the compact self-adjoint operator `i T`
  (`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`), with a Hilbert basis
  chosen in each eigenspace.

The Hilbert space need not be separable.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace

noncomputable section

namespace LocallyConvex.LieGroups

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Compact

variable {ι : Type v} (b : HilbertBasis ι ℂ H)

/-- The finite rank operator `v ↦ ∑_{j ∈ F} ⟨bⱼ, v⟩ T bⱼ`, the restriction of `T` to the span of
`(bⱼ)_{j ∈ F}`. -/
def finiteRankTrunc (T : H →L[ℂ] H) (F : Finset ι) : H →L[ℂ] H :=
  ∑ j ∈ F, (ContinuousLinearMap.toSpanSingleton ℂ (T (b j))).comp (innerSL ℂ (b j))

omit [CompleteSpace H] in
/-- `T_F bᵢ = T bᵢ` for `i ∈ F`, and `0` otherwise. -/
theorem finiteRankTrunc_apply_basis [DecidableEq ι] (T : H →L[ℂ] H) (F : Finset ι) (i : ι) :
    finiteRankTrunc b T F (b i) = if i ∈ F then T (b i) else 0 := by
  simp only [finiteRankTrunc, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply,
    orthonormal_iff_ite.1 b.orthonormal, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq']

omit [CompleteSpace H] in
/-- The truncations have finite rank, so they are compact. -/
theorem isCompactOperator_finiteRankTrunc (T : H →L[ℂ] H) (F : Finset ι) :
    IsCompactOperator (finiteRankTrunc b T F) := by
  classical
  unfold finiteRankTrunc
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | insert j F hj ih =>
    rw [Finset.sum_insert hj]
    refine IsCompactOperator.add ?_ ih
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (b j))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (T (b j)))

/-- `‖T‖² ≤ ∑ᵢ ‖T bᵢ‖²`. -/
theorem ofReal_opNorm_sq_le_hsSq (T : H →L[ℂ] H) : ENNReal.ofReal (‖T‖ ^ 2) ≤ hsSq b T := by
  by_cases hT : hsSq b T = ⊤
  · rw [hT]
    exact le_top
  have h2 : schattenENorm 2 T < ⊤ := (isHilbertSchmidt_iff_schattenENorm b).1
    ((isHilbertSchmidt_iff b).2 hT)
  have h3 := Schatten.opNorm_le (Schatten.mk T h2)
  rw [← schattenENorm_two_rpow b, ENNReal.rpow_two,
    show schattenENorm 2 T = ENNReal.ofReal ‖Schatten.mk T h2‖ from
      (Schatten.ofReal_norm (Schatten.mk T h2)).symm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h3 2)

/-- **Hilbert–Schmidt operators are compact**: they are limits in the operator norm of
operators of finite rank. -/
theorem isCompactOperator_of_hsSq_ne_top {T : H →L[ℂ] H} (hT : hsSq b T ≠ ⊤) :
    IsCompactOperator T := by
  classical
  have hle : ∀ F : Finset ι, ENNReal.ofReal (‖T - finiteRankTrunc b T F‖ ^ 2) ≤
      ∑' i : {x // x ∉ F}, (‖T (b i)‖₊ : ℝ≥0∞) ^ 2 := fun F ↦ by
    refine (ofReal_opNorm_sq_le_hsSq b _).trans (le_of_eq ?_)
    rw [show (∑' i : {x // x ∉ F}, (‖T (b i)‖₊ : ℝ≥0∞) ^ 2) =
      ∑' i, ({x | x ∉ F} : Set ι).indicator (fun i ↦ (‖T (b i)‖₊ : ℝ≥0∞) ^ 2) i from
        tsum_subtype ({x | x ∉ F} : Set ι) fun i ↦ (‖T (b i)‖₊ : ℝ≥0∞) ^ 2]
    unfold hsSq
    refine tsum_congr fun i ↦ ?_
    rw [_root_.sub_apply, finiteRankTrunc_apply_basis]
    by_cases hi : i ∈ F <;> simp [Set.indicator, hi]
  have h0 := ENNReal.tendsto_tsum_compl_atTop_zero hT
  have h1 : Tendsto (fun F : Finset ι ↦ ENNReal.ofReal (‖T - finiteRankTrunc b T F‖ ^ 2))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le) hle
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have h3 : Tendsto (fun F : Finset ι ↦ ‖T - finiteRankTrunc b T F‖) atTop (𝓝 0) := by
    have h4 := (Real.continuous_sqrt.tendsto _).comp h2
    simp only [Function.comp_def, ENNReal.toReal_zero, Real.sqrt_zero] at h4
    refine h4.congr fun F ↦ ?_
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have h5 : Tendsto (fun F : Finset ι ↦ finiteRankTrunc b T F) atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine h3.congr fun F ↦ ?_
    rw [norm_sub_rev]
  exact isCompactOperator_of_tendsto h5
    (Eventually.of_forall fun F ↦ isCompactOperator_finiteRankTrunc b T F)

end Compact

/-- The `2`-Schatten operators are compact. -/
theorem Schatten.isCompactOperator_toCLM (T : Schatten H 2) : IsCompactOperator T.toCLM := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  exact isCompactOperator_of_hsSq_ne_top b
    ((isHilbertSchmidt_iff b).1 ((isHilbertSchmidt_iff_schattenENorm b).2 T.schattenENorm_lt_top))

/-- **Compact skew-adjoint operators are diagonalizable**: there is a Hilbert basis `(bⱼ)` of
eigenvectors, `T bⱼ = i θⱼ bⱼ` with `θⱼ` real. -/
theorem exists_hilbertBasis_eigen_of_isCompactOperator {T : H →L[ℂ] H}
    (hc : IsCompactOperator T) (hT : star T = -T) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (θ : ι → ℝ),
      ∀ j, T (b j) = ((θ j : ℂ) * Complex.I) • b j := by
  set S : H →L[ℂ] H := Complex.I • T with hS
  have hSc : IsCompactOperator S := hc.smul Complex.I
  have hSa : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, hS, star_smul, hT]
    simp
  have hSs : (S : H →ₗ[ℂ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hSa
  have hmem : ∀ (μ : ℂ) (x : H), x ∈ Module.End.eigenspace (S : Module.End ℂ H) μ ↔
      S x = μ • x := fun μ x ↦ Module.End.mem_eigenspace_iff
  have hcl : ∀ μ : ℂ, IsClosed
      ((Module.End.eigenspace (S : Module.End ℂ H) μ : Submodule ℂ H) : Set H) := fun μ ↦ by
    have : ((Module.End.eigenspace (S : Module.End ℂ H) μ : Submodule ℂ H) : Set H) =
        {x | S x = μ • x} := Set.ext fun x ↦ hmem μ x
    rw [this]
    exact isClosed_eq S.continuous (continuous_const_smul μ)
  have hcompl : ∀ μ : ℂ, CompleteSpace (Module.End.eigenspace (S : Module.End ℂ H) μ) :=
    fun μ ↦ (hcl μ).completeSpace_coe
  have hex := fun μ : ℂ ↦
    exists_hilbertBasis ℂ (Module.End.eigenspace (S : Module.End ℂ H) μ)
  choose w bμ _ using hex
  set v : (Σ μ : ℂ, ↥(w μ)) → H := fun a ↦ ((bμ a.1 a.2 :
    Module.End.eigenspace (S : Module.End ℂ H) a.1) : H) with hv
  have hvo : Orthonormal ℂ v :=
    hSs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun μ ↦ (bμ μ).orthonormal
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal'] at hx
    have hker : ∀ (μ : ℂ) (u : Module.End.eigenspace (S : Module.End ℂ H) μ),
        ⟪x, (u : H)⟫_ℂ = 0 := fun μ u ↦ by
      set f : Module.End.eigenspace (S : Module.End ℂ H) μ →L[ℂ] ℂ :=
        (innerSL ℂ x).comp (Module.End.eigenspace (S : Module.End ℂ H) μ).subtypeL with hf
      have hle : (⊤ : Submodule ℂ (Module.End.eigenspace (S : Module.End ℂ H) μ)) ≤
          LinearMap.ker (f : Module.End.eigenspace (S : Module.End ℂ H) μ →ₗ[ℂ] ℂ) := by
        rw [← (bμ μ).dense_span]
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
          (ContinuousLinearMap.isClosed_ker f)
        rintro _ ⟨i, rfl⟩
        exact hx _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
      exact hle (Submodule.mem_top (x := u))
    have hx' : x ∈ (⨆ μ, Module.End.eigenspace (S : Module.End ℂ H) μ)ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.iSup_induction _ (motive := fun u ↦ ⟪x, u⟫_ℂ = 0) hu
        (fun μ u hu ↦ hker μ ⟨u, hu⟩) (inner_zero_right x) fun u₁ u₂ h₁ h₂ ↦ ?_
      rw [inner_add_right, h₁, h₂, add_zero]
    rwa [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hSc hSs] at hx'
  refine ⟨_, HilbertBasis.mkOfOrthogonalEqBot hvo hsp, fun a ↦ -a.1.re, fun a ↦ ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hSv : S (v a) = a.1 • v a := (hmem a.1 (v a)).1 (bμ a.1 a.2).2
  have hne : v a ≠ 0 := hvo.ne_zero a
  have hreal : (starRingEnd ℂ) a.1 = a.1 := hSs.conj_eigenvalue_eq_self
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨(bμ a.1 a.2).2, hne⟩)
  have hre : a.1 = (a.1.re : ℂ) := (Complex.conj_eq_iff_re.1 hreal).symm
  have hTS : T (v a) = (-Complex.I) • S (v a) := by
    change T (v a) = (-Complex.I) • Complex.I • T (v a)
    rw [smul_smul]
    simp
  rw [hTS, hSv, smul_smul]
  congr 1
  rw [Complex.ofReal_neg]
  nth_rw 1 [hre]
  ring

end LocallyConvex.LieGroups
