/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.ForMathlib.SchattenTrace

/-!
# The dual of the `p`-Schatten operators

For conjugate exponents `1 < p, q < ∞`, every bounded linear functional `φ` of `B_p(H)` is of
the form `φ(T) = tr(B T)` for a unique bounded operator `B` with `‖B‖_q = ‖φ‖`
([Sim15, Theorem 3.7.5]).

## Main definitions and results

* `Schatten.instModuleComplex`, `Schatten.instNormedSpaceComplex`: `B_p(H)` is a complex normed
  space.
* `schattenENorm_smulRight_le`: `‖⟨y, ·⟩ x‖_p ≤ ‖x‖ ‖y‖`; `Schatten.rankOne`: the operator
  `⟨y, ·⟩ x` of rank one, as an element of `B_p(H)`.
* `Schatten.traceDual`: the functional `T ↦ tr(B T)` of `B_p(H)`, for `‖B‖_q < ∞`;
  `Schatten.enorm_traceDual`: its norm is `‖B‖_q`.
* `Schatten.dualOp`: the bounded operator `B` with `⟨y, B x⟩ = φ(⟨y, ·⟩ x)`;
  `Schatten.schattenENorm_dualOp_le`: `‖B‖_q ≤ ‖φ‖`; `Schatten.apply_eq_opTrace`:
  `φ(T) = tr(B T)` for all `T ∈ B_p(H)`.
* `Schatten.exists_traceDual_eq`: every bounded functional of `B_p(H)` is `tr(B ·)` with
  `‖B‖_q ≤ ‖φ‖`; `Schatten.eq_of_opTrace_mul_eq`: `B` is unique.

## Proof

By `schattenENorm_smulRight_le` the sesquilinear form `(x, y) ↦ φ(⟨y, ·⟩ x)` is bounded by
`‖φ‖ ‖x‖ ‖y‖`, which gives `B`. By linearity `φ(D) = tr(B D)` for the operators
`D = ∑ᵢ βᵢ ⟨fᵢ, ·⟩ eᵢ` of finite rank, hence `|tr(B D)| ≤ ‖φ‖ ‖D‖_p` and `‖B‖_q ≤ ‖φ‖` by the
duality of the Schatten norms (`ForMathlib/SchattenTrace.lean`). For `T ∈ B_p(H)` and a Schmidt
basis `(aₖ)` of `T`, the operators `T P_F` are of this form and converge to `T` in the
`p`-norm; both `φ` and `tr(B ·)` are continuous for this norm.

## Subtleties

* `B_p(H)` was defined as a real star subalgebra (`ForMathlib/Schatten.lean`); the complex
  scalar multiplication is added here. With it there are two real module structures on
  `B_p(H)` (the original one, and the restriction of the complex one); they are equal by
  definition.
* The exponents satisfy `1 < p, q < ∞`. The dual of `B_1(H)` is `B(H)` and the dual of the
  compact operators is `B_1(H)`; these are not formalized.
* The map `B ↦ tr(B ·)` is not packaged as an isometric isomorphism `B_q(H) ≃ B_p(H)*`; its
  linearity, norm, injectivity and surjectivity are the statements above.
* Reflexivity of `B_p(H)` follows from the duality applied twice, with the cyclicity of the
  trace; it is not formalized.

## References

* [Sim15] B. Simon, *Operator Theory. A Comprehensive Course in Analysis, Part 4*, Amer. Math.
  Soc., 2015, §3.7.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace

noncomputable section

namespace LocallyConvex.LieGroups

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Operators of finite rank -/

omit [CompleteSpace H] in
theorem mul_diagOp {κ : Type*} [Fintype κ] (T : H →L[ℂ] H) (β : κ → ℂ) (e f : κ → H) :
    T * diagOp β e f = diagOp β (fun i ↦ T (e i)) f := by
  ext x
  change T (diagOp β e f x) = _
  rw [diagOp_apply, diagOp_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _

omit [CompleteSpace H] in
theorem mul_basisProj {κ : Type*} (T : H →L[ℂ] H) (a : HilbertBasis κ ℂ H) (F : Finset κ) :
    T * basisProj a F = diagOp (fun _ : F ↦ (1 : ℂ)) (fun k ↦ T (a k)) (fun k ↦ a k) :=
  mul_diagOp _ _ _ _

omit [CompleteSpace H] in
/-- **The `p`-norm of an operator of rank one**: `‖⟨y, ·⟩ x‖_ρ ≤ ‖x‖ ‖y‖`. -/
theorem schattenENorm_smulRight_le {ρ : ℝ} (hρ : 1 ≤ ρ) (x y : H) :
    schattenENorm ρ ((innerSL ℂ y).smulRight x) ≤ ‖x‖₊ * ‖y‖₊ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  by_cases hx : x = 0
  · have h0 : (innerSL ℂ y).smulRight x = 0 := by
      ext z
      simp [hx]
    rw [h0, schattenENorm_zero hρ0]
    exact bot_le
  by_cases hy : y = 0
  · have h0 : (innerSL ℂ y).smulRight x = 0 := by
      ext z
      simp [hy]
    rw [h0, schattenENorm_zero hρ0]
    exact bot_le
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  set e : Unit → H := fun _ ↦ ((‖x‖⁻¹ : ℝ) : ℂ) • x with he
  set f : Unit → H := fun _ ↦ ((‖y‖⁻¹ : ℝ) : ℂ) • y with hf
  set β : Unit → ℂ := fun _ ↦ ((‖x‖ * ‖y‖ : ℝ) : ℂ) with hβ
  have he1 : Orthonormal ℂ e := orthonormal_subsingleton_iff.2 fun _ ↦ by
    rw [he, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hx']
  have hf1 : Orthonormal ℂ f := orthonormal_subsingleton_iff.2 fun _ ↦ by
    rw [hf, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hy']
  have heq : (innerSL ℂ y).smulRight x = diagOp β e f := by
    ext z
    rw [diagOp_apply, Fintype.sum_unique]
    simp only [he, hf, hβ, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_left, smul_smul, Complex.conj_ofReal]
    congr 1
    have hxc : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx'
    have hyc : ((‖y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy'
    push_cast
    field_simp
  have h := schattenENorm_diagOp_rpow_le hρ β he1 hf1
  rw [Fintype.sum_unique, ENNReal.rpow_le_rpow_iff hρ0] at h
  rw [heq]
  refine h.trans_eq ?_
  rw [hβ, ← ENNReal.coe_mul]
  congr 1
  rw [← NNReal.coe_inj]
  simp

namespace Schatten

variable {p : ℝ} [Fact (1 ≤ p)]

/-! ### The complex structure of `B_p(H)` -/

instance instSMulComplex : SMul ℂ (Schatten H p) :=
  ⟨fun c T ↦ mk (c • T.toCLM)
    ((schattenENorm_smul_le (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) c T.toCLM).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top T.schattenENorm_lt_top))⟩

@[simp] theorem toCLM_smul_complex (c : ℂ) (T : Schatten H p) :
    (c • T).toCLM = c • T.toCLM := rfl

@[simp] theorem toCLM_add (S T : Schatten H p) : (S + T).toCLM = S.toCLM + T.toCLM := rfl

theorem ext {S T : Schatten H p} (h : S.toCLM = T.toCLM) : S = T := Subtype.ext h

instance instModuleComplex : Module ℂ (Schatten H p) where
  one_smul T := ext (one_smul ℂ T.toCLM)
  mul_smul c d T := ext (mul_smul c d T.toCLM)
  smul_zero c := ext (smul_zero c)
  smul_add c S T := ext (smul_add c S.toCLM T.toCLM)
  add_smul c d T := ext (add_smul c d T.toCLM)
  zero_smul T := ext (zero_smul ℂ T.toCLM)

instance instNormedSpaceComplex : NormedSpace ℂ (Schatten H p) where
  norm_smul_le c T := by
    refine norm_le_of_le (by positivity) ?_
    change schattenENorm p (c • T.toCLM) ≤ _
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    refine (schattenENorm_smul_le (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) _ _).trans
      (le_of_eq ?_)
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]

/-- The extended norm of `B_p(H)` is the `p`-Schatten norm. -/
theorem enorm_eq (T : Schatten H p) : ‖T‖ₑ = schattenENorm p T.toCLM := by
  rw [← _root_.ofReal_norm, ofReal_norm]

/-! ### Operators of finite rank in `B_p(H)` -/

variable (p) in
/-- The operator `⟨y, ·⟩ x` of rank one, as an element of `B_p(H)`. -/
def rankOne (x y : H) : Schatten H p :=
  mk ((innerSL ℂ y).smulRight x)
    ((schattenENorm_smulRight_le (Fact.out : 1 ≤ p) x y).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top))

@[simp] theorem toCLM_rankOne_apply (x y z : H) :
    (rankOne p x y).toCLM z = ⟪y, z⟫_ℂ • x := rfl

theorem norm_rankOne_le (x y : H) : ‖rankOne p x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine norm_le_of_le (by positivity) ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_coe_nnnorm',
    ofReal_norm_eq_coe_nnnorm']
  exact schattenENorm_smulRight_le (Fact.out : 1 ≤ p) x y

theorem rankOne_add_left (x x' y : H) :
    rankOne p (x + x') y = rankOne p x y + rankOne p x' y :=
  ext (by ext z; simp [smul_add])

theorem rankOne_smul_left (c : ℂ) (x y : H) : rankOne p (c • x) y = c • rankOne p x y :=
  ext (by
    ext z
    change ⟪y, z⟫_ℂ • c • x = c • ⟪y, z⟫_ℂ • x
    exact smul_comm _ _ _)

theorem rankOne_add_right (x y y' : H) :
    rankOne p x (y + y') = rankOne p x y + rankOne p x y' :=
  ext (by ext z; simp [inner_add_left, add_smul])

theorem rankOne_smul_right (c : ℂ) (x y : H) :
    rankOne p x (c • y) = (starRingEnd ℂ) c • rankOne p x y :=
  ext (by ext z; simp [inner_smul_left, mul_smul])

variable (p) in
/-- The operator `∑ᵢ βᵢ ⟨fᵢ, ·⟩ eᵢ` of finite rank, as an element of `B_p(H)`. -/
def diag {κ : Type*} [Fintype κ] (β : κ → ℂ) (e f : κ → H) : Schatten H p :=
  ∑ i, β i • rankOne p (e i) (f i)

theorem toCLM_diag {κ : Type*} [Fintype κ] (β : κ → ℂ) (e f : κ → H) :
    (diag p β e f).toCLM = diagOp β e f := by
  unfold diag diagOp
  rw [← incl_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ rfl

/-! ### The functional `tr(B ·)` -/

variable {q : ℝ}

/-- The functional `T ↦ tr(B T)` of `B_p(H)`, for `‖B‖_q < ∞` and conjugate exponents. -/
def traceDual (hpq : p.HolderConjugate q) (B : H →L[ℂ] H) (hB : schattenENorm q B ≠ ⊤) :
    StrongDual ℂ (Schatten H p) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ opTrace (B * T.toCLM)
      map_add' := fun S T ↦ by
        rw [toCLM_add, mul_add, opTrace_add
          (ne_top_of_le_ne_top (ENNReal.mul_ne_top hB S.schattenENorm_lt_top.ne)
            (schattenENorm_one_mul_le_mul hpq.symm B _))
          (ne_top_of_le_ne_top (ENNReal.mul_ne_top hB T.schattenENorm_lt_top.ne)
            (schattenENorm_one_mul_le_mul hpq.symm B _))]
      map_smul' := fun c T ↦ by
        rw [toCLM_smul_complex, mul_smul_comm, opTrace_smul]
        rfl }
    (schattenENorm q B).toReal (fun T ↦ by
      have h := enorm_opTrace_mul_le hpq.symm B T.toCLM
      rw [← enorm_eq] at h
      have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hB enorm_ne_top) h
      rwa [ENNReal.toReal_mul, toReal_enorm, toReal_enorm] at h')

@[simp] theorem traceDual_apply (hpq : p.HolderConjugate q) (B : H →L[ℂ] H)
    (hB : schattenENorm q B ≠ ⊤) (T : Schatten H p) :
    traceDual hpq B hB T = opTrace (B * T.toCLM) := rfl

/-- **The norm of the functional `tr(B ·)` of `B_p(H)` is `‖B‖_q`.** -/
theorem enorm_traceDual (hpq : p.HolderConjugate q) (B : H →L[ℂ] H)
    (hB : schattenENorm q B ≠ ⊤) : ‖traceDual hpq B hB‖ₑ = schattenENorm q B := by
  refine le_antisymm ?_ ?_
  · rw [← _root_.ofReal_norm, ← ENNReal.ofReal_toReal hB]
    exact ENNReal.ofReal_le_ofReal
      (LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _)
  · refine schattenENorm_le_of_enorm_opTrace_mul_diagOp_le hpq.symm fun n β e f _ _ ↦ ?_
    rw [← toCLM_diag (p := p), ← traceDual_apply hpq B hB, ← enorm_eq]
    exact (traceDual hpq B hB).le_opENorm _

/-- `tr(B ⟨y, ·⟩ x) = ⟨y, B x⟩`. -/
theorem opTrace_mul_rankOne (B : H →L[ℂ] H) (x y : H) :
    opTrace (B * (rankOne p x y).toCLM) = ⟪y, B x⟫_ℂ := by
  have h : (rankOne p x y).toCLM =
      diagOp (fun _ : Unit ↦ (1 : ℂ)) (fun _ ↦ x) (fun _ ↦ y) := by
    ext z
    rw [diagOp_apply, Fintype.sum_unique, one_mul]
    rfl
  rw [h, opTrace_mul_diagOp, Fintype.sum_unique, one_mul]

/-- The operator `B` is determined by the functional `tr(B ·)` of `B_p(H)`. -/
theorem eq_of_opTrace_mul_eq {B B' : H →L[ℂ] H}
    (h : ∀ T : Schatten H p, opTrace (B * T.toCLM) = opTrace (B' * T.toCLM)) : B = B' := by
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [← opTrace_mul_rankOne (p := p), ← opTrace_mul_rankOne (p := p), h]

/-! ### Every bounded functional is of the form `tr(B ·)` -/

/-- The bounded sesquilinear form `(y, x) ↦ φ(⟨y, ·⟩ x)` of a bounded functional `φ` of
`B_p(H)`. -/
def dualForm (φ : StrongDual ℂ (Schatten H p)) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun y x ↦ φ (rankOne p x y))
      (fun y y' x ↦ by rw [rankOne_add_right, map_add])
      (fun c y x ↦ by rw [rankOne_smul_right, map_smul])
      (fun y x x' ↦ by rw [rankOne_add_left, map_add])
      (fun c y x ↦ by rw [rankOne_smul_left, map_smul]; rfl))
    ‖φ‖ (fun y x ↦ by
      refine (φ.le_opNorm _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [mul_comm]
      exact norm_rankOne_le x y)

/-- The bounded operator `B` with `⟨y, B x⟩ = φ(⟨y, ·⟩ x)`, for a bounded functional `φ` of
`B_p(H)`. -/
def dualOp (φ : StrongDual ℂ (Schatten H p)) : H →L[ℂ] H :=
  ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin (dualForm φ))

theorem inner_dualOp (φ : StrongDual ℂ (Schatten H p)) (x y : H) :
    ⟪y, dualOp φ x⟫_ℂ = φ (rankOne p x y) := by
  unfold dualOp
  rw [ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

/-- `φ(D) = tr(B D)` for the operators `D` of finite rank. -/
theorem apply_diag (φ : StrongDual ℂ (Schatten H p)) {κ : Type*} [Fintype κ] (β : κ → ℂ)
    (e f : κ → H) : φ (diag p β e f) = opTrace (dualOp φ * diagOp β e f) := by
  rw [opTrace_mul_diagOp]
  unfold diag
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, inner_dualOp, smul_eq_mul]

/-- `‖B‖_q ≤ ‖φ‖` for the operator `B` of a bounded functional `φ` of `B_p(H)`. -/
theorem schattenENorm_dualOp_le (hpq : p.HolderConjugate q)
    (φ : StrongDual ℂ (Schatten H p)) : schattenENorm q (dualOp φ) ≤ ‖φ‖ₑ :=
  schattenENorm_le_of_enorm_opTrace_mul_diagOp_le hpq.symm fun n β e f _ _ ↦ by
    rw [← apply_diag, ← toCLM_diag (p := p), ← enorm_eq]
    exact φ.le_opENorm _

/-- **Every bounded functional of `B_p(H)` is a trace**: `φ(T) = tr(B T)` for all
`T ∈ B_p(H)`, where `B` is the operator with `⟨y, B x⟩ = φ(⟨y, ·⟩ x)`
([Sim15, Theorem 3.7.5]). -/
theorem apply_eq_opTrace (hpq : p.HolderConjugate q) (φ : StrongDual ℂ (Schatten H p))
    (T : Schatten H p) : φ T = opTrace (dualOp φ * T.toCLM) := by
  have hp1 : 1 ≤ p := Fact.out
  have hB : schattenENorm q (dualOp φ) ≠ ⊤ :=
    ne_top_of_le_ne_top enorm_ne_top (schattenENorm_dualOp_le hpq φ)
  obtain ⟨κ, a, ha⟩ := exists_hilbertBasis_orthogonal_image T.isCompactOperator
  have key : ∀ F : Finset κ, ‖φ T - opTrace (dualOp φ * T.toCLM)‖ₑ ≤
      ‖φ‖ₑ * schattenENorm p (T.toCLM - T.toCLM * basisProj a F) +
        schattenENorm q (dualOp φ) * schattenENorm p (T.toCLM - T.toCLM * basisProj a F) :=
    fun F ↦ by
    set D : Schatten H p :=
      diag p (fun _ : F ↦ (1 : ℂ)) (fun k ↦ T.toCLM (a k)) (fun k ↦ a k) with hD
    have hDT : D.toCLM = T.toCLM * basisProj a F := by
      rw [hD, toCLM_diag, mul_basisProj]
    have hR : schattenENorm p (T.toCLM - T.toCLM * basisProj a F) = ‖T - D‖ₑ := by
      rw [enorm_eq, toCLM_sub, hDT]
    have hRtop : schattenENorm p (T.toCLM - T.toCLM * basisProj a F) ≠ ⊤ := by
      rw [hR]
      exact enorm_ne_top
    have h1 : schattenENorm 1 (dualOp φ * (T.toCLM - T.toCLM * basisProj a F)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top hB hRtop)
        (schattenENorm_one_mul_le_mul hpq.symm _ _)
    have h2 : schattenENorm 1 (dualOp φ * (T.toCLM * basisProj a F)) ≠ ⊤ := by
      rw [← hDT]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hB D.schattenENorm_lt_top.ne)
        (schattenENorm_one_mul_le_mul hpq.symm _ _)
    have e1 : dualOp φ * T.toCLM = dualOp φ * (T.toCLM - T.toCLM * basisProj a F) +
        dualOp φ * (T.toCLM * basisProj a F) := by
      rw [← mul_add, sub_add_cancel]
    have hφD : φ D = opTrace (dualOp φ * (T.toCLM * basisProj a F)) := by
      rw [hD, apply_diag, mul_basisProj]
    have hφT : φ T = φ (T - D) + φ D := by
      rw [← map_add, sub_add_cancel]
    have hdiff : φ T - opTrace (dualOp φ * T.toCLM) =
        φ (T - D) - opTrace (dualOp φ * (T.toCLM - T.toCLM * basisProj a F)) := by
      rw [e1, opTrace_add h1 h2, ← hφD, hφT]
      ring
    rw [hdiff, hR]
    refine enorm_sub_le.trans (add_le_add (φ.le_opENorm _) ?_)
    rw [← hR]
    exact enorm_opTrace_mul_le hpq.symm _ _
  have hr := tendsto_schattenENorm_sub_mul_basisProj a ha hp1 T.schattenENorm_lt_top.ne
  have hlim := (ENNReal.Tendsto.const_mul hr (Or.inr (enorm_ne_top (x := φ)))).add
    (ENNReal.Tendsto.const_mul hr (Or.inr hB))
  rw [mul_zero, mul_zero, add_zero] at hlim
  have h0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim key
  exact sub_eq_zero.1 (enorm_eq_zero.1 (le_antisymm h0 bot_le))

/-- **The dual of `B_p(H)` is `B_q(H)`**: for conjugate exponents `p`, `q`, every bounded
functional `φ` of `B_p(H)` is `T ↦ tr(B T)` for a bounded operator `B` with `‖B‖_q = ‖φ‖`
([Sim15, Theorem 3.7.5]). -/
theorem exists_traceDual_eq (hpq : p.HolderConjugate q) (φ : StrongDual ℂ (Schatten H p)) :
    ∃ (B : H →L[ℂ] H) (hB : schattenENorm q B ≠ ⊤),
      traceDual hpq B hB = φ ∧ schattenENorm q B = ‖φ‖ₑ := by
  have hB : schattenENorm q (dualOp φ) ≠ ⊤ :=
    ne_top_of_le_ne_top enorm_ne_top (schattenENorm_dualOp_le hpq φ)
  have h : traceDual hpq (dualOp φ) hB = φ :=
    ContinuousLinearMap.ext fun T ↦ (apply_eq_opTrace hpq φ T).symm
  refine ⟨dualOp φ, hB, h, ?_⟩
  rw [← enorm_traceDual hpq (dualOp φ) hB, h]

end Schatten

end LocallyConvex.LieGroups
