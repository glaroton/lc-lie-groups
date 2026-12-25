/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.UnitaryExp
public import LocallyConvexLieGroups.Metric.UnitGroupBound
public import LocallyConvexLieGroups.Metric.LocalMinimalityBanach
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

/-!
# The exponential ball of radius `π` in the unitary group

Let `A` be a Banach `*`-algebra and `U(A)` its unitary group, with exponential function
`X ↦ e^X` on the skew-adjoint elements `𝔲(A)`.

* `UnitaryGroup.coe_dexp`: the logarithmic derivative of the exponential function of `U(A)` is
  the one of the unit group, `dexp_X Y = ∫₀¹ e^{-sX} Y e^{sX} ds`.
* `UnitaryGroup.norm_le_dexp`: hence `‖Y‖ ≤ 4π/(π - r) ‖dexp_X Y‖` for `‖X‖ ≤ r < π`.
* `UnitaryGroup.coe_Ad`: the adjoint representation is `Ad(u) X = u X u*`, because the Cayley
  transform commutes with unitary conjugation (`UnitaryGroup.cay_conj`).

For a C⋆-algebra `A` (for instance `B(H)`):

* `UnitaryGroup.log`: the logarithm `u ↦ i arg(u)`, with the principal branch of the argument
  (Mathlib's `Unitary.argSelfAdjoint`, by the continuous functional calculus);
  `UnitaryGroup.image_exp_ball`: `exp({‖X‖ < π}) = {‖u - 1‖ < 2}`, and `log ∘ exp = id` there.
* `UnitaryGroup.exists_hasFDerivAt_chart_exp`: in the chart at `1`, the derivative of the
  exponential function at `X` is invertible when `‖X‖ < π`. Its inverse involves the Bernoulli
  series of `UnitGroup.bernoulliOp`, which preserves the skew-adjoint elements.
* `UnitaryGroup.contDiffOn_log_chart`, `UnitaryGroup.contDiffMBOn_log_comp`: by the inverse
  function theorem the logarithm is smooth, and `C¹` curves in `{‖u - 1‖ < 2}` have `C¹`
  logarithms.
* `UnitaryGroup.isExpBall`: **the hypotheses of [Lar19, Theorem 4.11] hold in `U(A)` with the
  operator norm and `R = π`**, so the results of `Metric/LocalMinimality.lean` and the following
  files apply to the unitary group of a C⋆-algebra with its bi-invariant operator norm
  (`UnitaryGroup.isAdInvariant`: `‖u X u*‖ = ‖X‖`).
* `UnitaryGroup.dist_one_exp`, `UnitaryGroup.ballTwo_eq`, `UnitaryGroup.dist_one_eq_norm_log`:
  `d(1, e^X) = ‖X‖` for `‖X‖ < π`, the metric ball of radius `π` around `1` is `{‖u - 1‖ < 2}`,
  and there `d(1, u) = ‖log u‖`.

## References

* [Lar19] G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their
  homogeneous spaces*, Forum Math. 31 (2019).
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u

/-- If a map `f` into a closed submodule `S` agrees near `x` with a map `g` of the ambient space
that is Fréchet differentiable at `x`, then the directional derivatives of `f` are given by the
derivative of `g`. -/
theorem coe_dMB_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Submodule ℝ F} (hS : IsClosed (S : Set F)) {f : S → S} {g : F → F} {g' : F →L[ℝ] F}
    {x : S} (hg : HasFDerivAt g g' (x : F)) (hfg : ∀ᶠ z in 𝓝 x, (f z : F) = g z) (y : S) :
    ((dMB f (x, y) : S) : F) = g' y := by
  -- the difference quotients of `g` along the line through `x` in the direction `y`
  have hline : HasDerivAt (fun t : ℝ ↦ (x : F) + t • (y : F)) (y : F) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y : F)).const_add (x : F)
  have hc : HasDerivAt (fun t : ℝ ↦ g ((x : F) + t • (y : F))) (g' y) 0 := by
    have hg0 : HasFDerivAt g g' ((x : F) + (0 : ℝ) • (y : F)) := by simpa using hg
    exact hg0.comp_hasDerivAt (0 : ℝ) hline
  have hlim := hc.tendsto_slope_zero
  -- near `t = 0` they are the difference quotients of `f`
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (f (x + t • y) : F) = g ((x : F) + t • (y : F)) := by
    have hcont : Continuous fun t : ℝ ↦ x + t • y := continuous_const.add
      (continuous_id.smul continuous_const)
    have := hcont.tendsto 0
    simp only [zero_smul, add_zero] at this
    filter_upwards [this.eventually hfg] with t ht
    simpa using ht
  have hx : (f x : F) = g x := by simpa using hev.self_of_nhds
  have hq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • ((f (x + t • y) : F) - (f x : F)) =
      t⁻¹ • (g ((x : F) + (0 + t) • (y : F)) - g ((x : F) + (0 : ℝ) • (y : F))) := by
    filter_upwards [nhdsWithin_le_nhds hev] with t ht
    rw [ht, hx, zero_add, zero_smul, add_zero]
  have hlim' : Tendsto (fun t : ℝ ↦ t⁻¹ • ((f (x + t • y) : F) - (f x : F))) (𝓝[≠] 0)
      (𝓝 (g' y)) := hlim.congr' (hq.mono fun t ht ↦ ht.symm)
  -- the limit lies in `S`
  have hmem : g' y ∈ S := hS.mem_of_tendsto hlim' (Eventually.of_forall fun t ↦
    S.smul_mem _ (S.sub_mem (f _).2 (f _).2))
  have hd : HasDirDerivAt f x y ⟨g' y, hmem⟩ :=
    hasDirDerivAt_of_coe (y := ⟨g' y, hmem⟩) (by simpa [HasDirDerivAt] using hlim')
  rw [hd.dMB_eq]

namespace UnitGroup

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

open NormedSpace in
/-- **The derivative of the exponential series**: `d exp(x) y = e^x ∫₀¹ e^{-sx} y e^{sx} ds`,
written with `Φ(T_x) = ∫₀¹ e^{s T_x} ds`. It follows from the integral formula
`NormedSpace.hasFDerivAt_exp_integral`, which depends on Mathlib only. -/
theorem hasFDerivAt_exp (x : A) :
    HasFDerivAt (exp : A → A)
      ((ContinuousLinearMap.mul ℝ A (exp x)).comp (expIntegral (negAd x))) x := by
  have hD := hasFDerivAt_exp_integral x
  convert hD using 1
  ext y
  have hint : IntervalIntegrable (fun s : ℝ ↦ exp (s • negAd x)) MeasureTheory.volume 0 1 :=
    (continuous_exp_smul (negAd x)).intervalIntegrable _ _
  change exp x * expIntegral (negAd x) y = expDeriv x y
  rw [← hD.fderiv, fderiv_exp_apply', expIntegral, (hasSum_integral_exp (negAd x)).tsum_eq,
    ContinuousLinearMap.intervalIntegral_apply hint y]
  simp only [exp_mul_mul_exp]

end UnitGroup

namespace UnitaryGroup

open Cayley

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [StarModule ℝ A] [ContinuousStar A]

theorem val_exp_inv (X : skewAdjoint.submodule ℝ A) :
    val (exp X)⁻¹ = NormedSpace.exp (-(X : A)) := by
  rw [val_inv, val_exp, NormedSpace.star_exp, skewAdjoint.mem_iff.mp X.2]

/-- **The logarithmic derivative of the exponential function of `U(A)`** is the one of the unit
group of `A`: `dexp_X Y = ∫₀¹ e^{-sX} Y e^{sX} ds`. -/
theorem coe_dexp (X Y : skewAdjoint.submodule ℝ A) :
    ((MBLieGroup.IsExp.dexp (exp (A := A)) X Y : skewAdjoint.submodule ℝ A) : A) =
      MBLieGroup.IsExp.dexp (UnitGroup.expUnit (A := A)) (X : A) (Y : A) := by
  set x : A := (X : A)
  -- the map `z ↦ 2 cay(e^{-x} e^z)` of `A`, and its derivative at `x`
  have hE := UnitGroup.hasFDerivAt_exp x
  have hM : HasFDerivAt (fun z : A ↦ NormedSpace.exp (-x) * NormedSpace.exp z)
      ((ContinuousLinearMap.mul ℝ A (NormedSpace.exp (-x))).comp
        ((ContinuousLinearMap.mul ℝ A (NormedSpace.exp x)).comp (UnitGroup.expIntegral
          (UnitGroup.negAd x)))) x :=
    ((ContinuousLinearMap.mul ℝ A (NormedSpace.exp (-x))).hasFDerivAt).comp x hE
  have h1 : NormedSpace.exp (-x) * NormedSpace.exp x = 1 := by
    rw [← UnitGroup.exp_add' (Commute.neg_left (Commute.refl x)), neg_add_cancel,
      NormedSpace.exp_zero]
  have hcay := hasFDerivAt_cay_one (A := A)
  rw [← h1] at hcay
  have hG := (hcay.comp x hM).const_smul (2 : ℝ)
  change ((dMB (fun z ↦ chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A)
    ((exp X)⁻¹ * exp z)) (X, Y) : skewAdjoint.submodule ℝ A) : A) = _
  rw [coe_dMB_of_eventuallyEq isClosed_skewAdjoint hG ?_ Y]
  · rw [UnitGroup.dexp_eq]
    change (2 : ℝ) • ((2⁻¹ : ℝ) • (NormedSpace.exp (-x) * (NormedSpace.exp x *
      UnitGroup.expIntegral (UnitGroup.negAd x) Y))) = _
    rw [smul_smul, ← mul_assoc, h1, one_mul]
    norm_num
  -- near `X`, the chart at `1` is the scaled Cayley transform
  have hopen : IsOpen {z : A | IsUnit (NormedSpace.exp (-x) * NormedSpace.exp z + 1)} :=
    Units.isOpen.preimage ((continuous_const.mul (UnitGroup.contDiff_exp 0).continuous).add
      continuous_const)
  have hX : x ∈ {z : A | IsUnit (NormedSpace.exp (-x) * NormedSpace.exp z + 1)} := by
    change IsUnit (NormedSpace.exp (-x) * NormedSpace.exp x + 1)
    rw [h1]
    exact (twoUnit : Aˣ).isUnit
  have hc : Continuous fun z : skewAdjoint.submodule ℝ A ↦ (z : A) := continuous_subtype_val
  filter_upwards [hc.continuousAt.preimage_mem_nhds (hopen.mem_nhds hX)] with z hz
  have hu : IsUnit (val ((exp X)⁻¹ * exp z) + 1) := by
    rw [val_mul, val_exp_inv, val_exp]; exact hz
  rw [coe_chartAt_one hu, val_mul, val_exp_inv, val_exp]
  rfl

/-- A unitary, as a unit of `A`. -/
def toUnit (u : UnitaryGroup A) : Aˣ :=
  ⟨val u, star (val u), Unitary.mul_star_self_of_mem (val_mem u),
    Unitary.star_mul_self_of_mem (val_mem u)⟩

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
theorem conj_add_one (u : UnitaryGroup A) (v : Aˣ) :
    ((toUnit u * v * (toUnit u)⁻¹ : Aˣ) : A) = val u * ((v : A) - 1) * star (val u) + 1 := by
  change val u * (v : A) * star (val u) = _
  rw [mul_sub, sub_mul, mul_one, Unitary.mul_star_self_of_mem (val_mem u), sub_add_cancel]

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
theorem isUnit_conj_add_one (u : UnitaryGroup A) {c : A} (hc : IsUnit (c + 1)) :
    IsUnit (val u * c * star (val u) + 1) := by
  obtain ⟨v, hv⟩ := hc
  have h := conj_add_one u v
  rw [hv, add_sub_cancel_right] at h
  rw [← h]
  exact Units.isUnit _

omit [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
/-- **The Cayley transform commutes with unitary conjugation.** -/
theorem cay_conj (u : UnitaryGroup A) {c : A} (hc : IsUnit (c + 1)) :
    cay (val u * c * star (val u)) = val u * cay c * star (val u) := by
  obtain ⟨v, hv⟩ := hc
  have h := conj_add_one u v
  rw [hv, add_sub_cancel_right] at h
  rw [cay, cay, ← h, Ring.inverse_unit, ← hv, Ring.inverse_unit, mul_inv_rev, mul_inv_rev,
    inv_inv]
  change 1 - (2 : ℝ) • (val u * ((↑v⁻¹ : A) * star (val u))) =
    val u * (1 - (2 : ℝ) • (↑v⁻¹ : A)) * star (val u)
  rw [mul_sub, sub_mul, mul_one, Unitary.mul_star_self_of_mem (val_mem u), mul_smul_comm,
    smul_mul_assoc, mul_assoc]

omit [ContinuousStar A] in
theorem isUnit_of_mem_chartAt_one_source {q : UnitaryGroup A}
    (hq : q ∈ (chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A)).source) :
    IsUnit (val q + 1) := by
  have h : IsUnit (star (1 : A) * val q + 1) := hq.1.2
  rwa [star_one, one_mul] at h

/-- **The adjoint representation of `U(A)` is conjugation**: `Ad(u) X = u X u*`. -/
theorem coe_Ad (g : UnitaryGroup A) (X : skewAdjoint.submodule ℝ A) :
    ((MBLieGroup.LieAlg.toModel (MBLieGroup.Ad (skewAdjoint.submodule ℝ A) g X) :
      skewAdjoint.submodule ℝ A) : A) = val g * X * star (val g) := by
  set ψ := chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A)
  change ((dMB (MBLieGroup.IsHom.localRep (E := skewAdjoint.submodule ℝ A)
    (F := skewAdjoint.submodule ℝ A) (MBLieGroup.conjHom g))
    (ψ 1, X) : skewAdjoint.submodule ℝ A) : A) = _
  set L : A →L[ℝ] A := ContinuousLinearMap.mulLeftRight ℝ A (val g) (star (val g))
  rw [coe_dMB_of_eventuallyEq isClosed_skewAdjoint L.hasFDerivAt ?_ X]
  · rfl
  have ht : ψ.target ∈ 𝓝 (ψ 1) := ψ.open_target.mem_nhds
    (ψ.map_source (_root_.mem_chart_source _ (1 : UnitaryGroup A)))
  filter_upwards [ht] with z hz
  have hq := isUnit_of_mem_chartAt_one_source (ψ.map_target hz)
  have hz' : (z : A) = (2 : ℝ) • cay (val (ψ.symm z)) := by
    rw [← coe_chartAt_one hq, ψ.right_inv hz]
  change ((ψ (g * ψ.symm z * g⁻¹) : skewAdjoint.submodule ℝ A) : A) = val g * z * star (val g)
  rw [coe_chartAt_one (by rw [val_mul, val_mul, val_inv]; exact isUnit_conj_add_one g hq),
    val_mul, val_mul, val_inv, cay_conj g hq, hz', mul_smul_comm, smul_mul_assoc]

/-- **The bound of [Lar19, Theorem 4.11] for `U(A)`**: `‖Y‖ ≤ 4π/(π - r) ‖dexp_X Y‖` for
`‖X‖ ≤ r < π`. -/
theorem norm_le_dexp {r : ℝ} (hr : r < Real.pi) {X : skewAdjoint.submodule ℝ A} (hX : ‖X‖ ≤ r)
    (Y : skewAdjoint.submodule ℝ A) :
    ‖Y‖ ≤ 4 * Real.pi / (Real.pi - r) * ‖MBLieGroup.IsExp.dexp (exp (A := A)) X Y‖ := by
  have h := UnitGroup.norm_le_dexp hr (x := (X : A)) hX (Y : A)
  rwa [← coe_dexp] at h

end UnitaryGroup

/-! ### Operators preserving the skew-adjoint elements -/

namespace UnitaryGroup

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [StarModule ℝ A] [ContinuousStar A]

variable (A) in
/-- The operators of `A` that map the skew-adjoint elements into themselves. -/
def stab : Submodule ℝ (A →L[ℝ] A) where
  carrier := {T | ∀ y ∈ skewAdjoint.submodule ℝ A, T y ∈ skewAdjoint.submodule ℝ A}
  add_mem' hS hT y hy := Submodule.add_mem _ (hS y hy) (hT y hy)
  zero_mem' _ _ := Submodule.zero_mem _
  smul_mem' c _ hT y hy := Submodule.smul_mem _ c (hT y hy)

omit [CompleteSpace A] in
theorem isClosed_stab : IsClosed (stab A : Set (A →L[ℝ] A)) := by
  have h : (stab A : Set (A →L[ℝ] A)) = ⋂ y : skewAdjoint.submodule ℝ A,
      (fun T : A →L[ℝ] A ↦ T y) ⁻¹' (skewAdjoint.submodule ℝ A : Set A) := by
    ext T
    simp only [mem_iInter, mem_preimage, SetLike.mem_coe, Subtype.forall]
    rfl
  rw [h]
  exact isClosed_iInter fun y ↦ isClosed_skewAdjoint.preimage (continuous_eval_const _)

omit [CompleteSpace A] [ContinuousStar A] in
theorem negAd_mem_stab (X : skewAdjoint.submodule ℝ A) : UnitGroup.negAd (X : A) ∈ stab A := by
  intro y hy
  have hX := skewAdjoint.mem_iff.mp X.2
  have hy' := skewAdjoint.mem_iff.mp hy
  change star (y * X - X * y) = -(y * X - X * y)
  rw [star_sub, star_mul, star_mul, hX, hy']
  noncomm_ring

omit [CompleteSpace A] [ContinuousStar A] in
theorem pow_mem_stab {T : A →L[ℝ] A} (hT : T ∈ stab A) (n : ℕ) : T ^ n ∈ stab A := by
  induction n with
  | zero => intro y hy; simpa using hy
  | succ n ih =>
    intro y hy
    rw [pow_succ]
    exact ih _ (hT y hy)

omit [CompleteSpace A] in
theorem bernoulliOp_mem_stab (X : skewAdjoint.submodule ℝ A) :
    UnitGroup.bernoulliOp (UnitGroup.negAd (X : A)) ∈ stab A :=
  tsum_mem isClosed_stab (fun n ↦ Submodule.smul_mem _ _
    (pow_mem_stab (negAd_mem_stab X) n)) _

end UnitaryGroup

/-! ### The derivative of the exponential function in the chart at `1` -/

namespace UnitaryGroup

open Cayley

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [StarModule ℝ A] [ContinuousStar A]

/-- The projection `a ↦ (a - a*)/2` onto the skew-adjoint elements. -/
def skewProj : A →L[ℝ] skewAdjoint.submodule ℝ A :=
  ContinuousLinearMap.codRestrict ((2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ A -
    (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap)) _ fun a ↦ by
      change star ((2⁻¹ : ℝ) • (a - star a)) = -((2⁻¹ : ℝ) • (a - star a))
      rw [star_smul, star_sub, star_star, star_trivial, ← smul_neg, neg_sub]

omit [CompleteSpace A] in
/-- `skewProj` is a projection onto the skew-adjoint elements. -/
theorem skewProj_coe (X : skewAdjoint.submodule ℝ A) : skewProj (X : A) = X := by
  apply Subtype.ext
  change (2⁻¹ : ℝ) • ((X : A) - star (X : A)) = X
  rw [skewAdjoint.mem_iff.mp X.2, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

/-- **The derivative of the exponential function in the chart at `1` is invertible on the ball
of radius `π`**, at the points `X` with `e^X + 1` invertible. In `A` the derivative is
`Y ↦ 4 (e^X + 1)⁻¹ e^X K Y (e^X + 1)⁻¹`, with
`K = ∫₀¹ e^{-sX} (·) e^{sX} ds`, and its inverse is
`Z ↦ B((e^X + 1)* Z (e^X + 1) / 4)`, with `B` the Bernoulli series of `K`, which preserves the
skew-adjoint elements. -/
theorem exists_hasFDerivAt_chart_exp_of_isUnit {X₀ : skewAdjoint.submodule ℝ A}
    (hX₀ : ‖X₀‖ < Real.pi) (hunit : IsUnit (NormedSpace.exp (X₀ : A) + 1)) :
    ∃ f₀' : skewAdjoint.submodule ℝ A ≃L[ℝ] skewAdjoint.submodule ℝ A,
      HasFDerivAt (fun X ↦ chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A) (exp X))
        (f₀' : skewAdjoint.submodule ℝ A →L[ℝ] skewAdjoint.submodule ℝ A) X₀ ∧
      ∀ n : ℕ, ContDiffAt ℝ n
        (fun X ↦ chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A) (exp X)) X₀ := by
  set u : A := NormedSpace.exp (X₀ : A) with hu_def
  have hun : u ∈ unitary A := val_mem (exp X₀)
  obtain ⟨w, hw⟩ : IsUnit (u + 1) := hunit
  set K := UnitGroup.expIntegral (UnitGroup.negAd (X₀ : A))
  set B := UnitGroup.bernoulliOp (UnitGroup.negAd (X₀ : A))
  have hT2 : ‖UnitGroup.negAd (X₀ : A)‖ < 2 * Real.pi := by
    have h : ‖(X₀ : A)‖ < Real.pi := hX₀
    exact (UnitGroup.norm_negAd_le _).trans_lt (by linarith)
  have hKB : ∀ v, K (B v) = v := fun v ↦ by
    simpa using congrArg (fun T : A →L[ℝ] A ↦ T v) (UnitGroup.expIntegral_mul_bernoulliOp hT2)
  have hBK : ∀ v, B (K v) = v := fun v ↦ by
    simpa using congrArg (fun T : A →L[ℝ] A ↦ T v) (UnitGroup.bernoulliOp_mul_expIntegral hT2)
  -- the derivative of `H a = 2 cay(e^a)` at `X₀`
  have hE := UnitGroup.hasFDerivAt_exp (X₀ : A)
  have hI : HasFDerivAt (fun a : A ↦ Ring.inverse (NormedSpace.exp a + 1))
      ((-ContinuousLinearMap.mulLeftRight ℝ A ↑w⁻¹ ↑w⁻¹).comp
        ((ContinuousLinearMap.mul ℝ A u).comp K)) (X₀ : A) := by
    have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) w
    rw [hw] at h1
    exact h1.comp (X₀ : A) (hE.add_const 1)
  set T : A →L[ℝ] A := (2 : ℝ) • -((2 : ℝ) • ((-ContinuousLinearMap.mulLeftRight ℝ A ↑w⁻¹ ↑w⁻¹).comp
        ((ContinuousLinearMap.mul ℝ A u).comp K))) with hT_def
  have hH : HasFDerivAt (fun a : A ↦ (2 : ℝ) • cay (NormedSpace.exp a)) T (X₀ : A) :=
    ((hI.const_smul (2 : ℝ)).const_sub 1).const_smul (2 : ℝ)
  have hTv : ∀ v, T v = (4 : ℝ) • (↑w⁻¹ * (u * K v) * ↑w⁻¹) := fun v ↦ by
    simp only [T, smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
      ContinuousLinearMap.mul_apply', smul_neg, neg_neg, smul_smul]
    norm_num
  -- the algebra of `w = u + 1`
  have hsw : star (w : A) = star u * w := by
    rw [hw, mul_add, Unitary.star_mul_self_of_mem hun, mul_one, star_add, star_one, add_comm]
  have h1 : u * star (w : A) = w := by
    rw [hw, star_add, star_one, mul_add, Unitary.mul_star_self_of_mem hun, mul_one, add_comm]
  have h2 : star (w : A) * ↑w⁻¹ * u = 1 := by
    rw [hsw, mul_assoc (star u), Units.mul_inv, mul_one, Unitary.star_mul_self_of_mem hun]
  set g : A →L[ℝ] A := B.comp ((4⁻¹ : ℝ) • ContinuousLinearMap.mulLeftRight ℝ A (star (w : A)) w)
    with hg_def
  have hgv : ∀ v, g v = B ((4⁻¹ : ℝ) • (star (w : A) * v * w)) := fun v ↦ by
    simp only [g, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.mulLeftRight_apply]
  have hTg : ∀ v, T (g v) = v := fun v ↦ by
    rw [hgv, hTv, hKB]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    norm_num
    calc (↑w⁻¹ * (u * (star (w : A) * v * w)) * ↑w⁻¹ : A)
        = ↑w⁻¹ * (u * star (w : A)) * v * (w * ↑w⁻¹) := by simp only [mul_assoc]
      _ = v := by rw [h1, Units.inv_mul, Units.mul_inv, one_mul, mul_one]
  have hgT : ∀ v, g (T v) = v := fun v ↦ by
    rw [hTv, hgv]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    norm_num
    calc B (star (w : A) * (↑w⁻¹ * (u * K v) * ↑w⁻¹) * w)
        = B (star (w : A) * ↑w⁻¹ * u * K v * (↑w⁻¹ * w)) := by simp only [mul_assoc]
      _ = v := by rw [h2, Units.inv_mul, one_mul, mul_one, hBK]
  -- the map `G X = P(2 cay(e^X))` of `𝔲(A)`, which is the chart near `X₀`
  set ι := (skewAdjoint.submodule ℝ A).subtypeL
  set G : skewAdjoint.submodule ℝ A → skewAdjoint.submodule ℝ A :=
    fun X ↦ skewProj ((2 : ℝ) • cay (NormedSpace.exp (X : A)))
  have hG : HasFDerivAt G (skewProj.comp (T.comp ι)) X₀ :=
    skewProj.hasFDerivAt.comp X₀ (hH.comp X₀ ι.hasFDerivAt)
  have hGc : ∀ n : ℕ, ContDiffAt ℝ n G X₀ := fun n ↦ by
    have hinv : ContDiffAt ℝ n (fun a : A ↦ Ring.inverse (NormedSpace.exp a + 1)) (X₀ : A) := by
      have h := contDiffAt_ringInverse ℝ (n := n) w
      rw [hw] at h
      exact h.comp (f := fun a : A ↦ NormedSpace.exp a + 1) _
        ((UnitGroup.contDiff_exp n).contDiffAt.add contDiffAt_const)
    have hc : ContDiffAt ℝ n (fun a : A ↦ (2 : ℝ) • cay (NormedSpace.exp a)) (X₀ : A) :=
      (contDiffAt_const.sub (hinv.const_smul (2 : ℝ))).const_smul (2 : ℝ)
    exact skewProj.contDiff.contDiffAt.comp X₀ (hc.comp X₀ ι.contDiff.contDiffAt)
  have hN : ∀ᶠ X : skewAdjoint.submodule ℝ A in 𝓝 X₀, IsUnit (NormedSpace.exp (X : A) + 1) := by
    have hopen : IsOpen {X : skewAdjoint.submodule ℝ A | IsUnit (NormedSpace.exp (X : A) + 1)} :=
      Units.isOpen.preimage (((UnitGroup.contDiff_exp 0).continuous.comp
        continuous_subtype_val).add continuous_const)
    exact hopen.mem_nhds ⟨w, hw⟩
  have hcoe : ∀ X : skewAdjoint.submodule ℝ A, IsUnit (NormedSpace.exp (X : A) + 1) →
      ((chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A) (exp X) :
        skewAdjoint.submodule ℝ A) : A) = (2 : ℝ) • cay (NormedSpace.exp (X : A)) := fun X hX ↦ by
    rw [coe_chartAt_one (by rwa [val_exp]), val_exp]
  have hev : ∀ᶠ X in 𝓝 X₀,
      chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A) (exp X) = G X := by
    filter_upwards [hN] with X hX
    rw [← skewProj_coe (chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A) (exp X)),
      hcoe X hX]
  -- the derivative `D`, read in `A`, is `T`
  set D := skewProj.comp (T.comp ι)
  have hDT : ∀ y : skewAdjoint.submodule ℝ A, (D y : A) = T y := by
    have h1' : HasFDerivAt (fun X ↦ (G X : A)) (ι.comp D) X₀ := ι.hasFDerivAt.comp X₀ hG
    have h2' : HasFDerivAt (fun X ↦ (G X : A)) (T.comp ι) X₀ := by
      refine (hH.comp X₀ ι.hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hev, hN] with X hX hX'
      rw [← hX, hcoe X hX']
      rfl
    intro y
    exact congrArg (fun L : skewAdjoint.submodule ℝ A →L[ℝ] A ↦ L y) (h1'.unique h2')
  -- its inverse
  have hmem : ∀ z : skewAdjoint.submodule ℝ A, g z ∈ skewAdjoint.submodule ℝ A := fun z ↦ by
    rw [hgv]
    refine bernoulliOp_mem_stab X₀ _ (Submodule.smul_mem _ _ ?_)
    change star (star (w : A) * z * w) = -(star (w : A) * z * w)
    rw [star_mul, star_mul, star_star, skewAdjoint.mem_iff.mp z.2]
    noncomm_ring
  set g' : skewAdjoint.submodule ℝ A →L[ℝ] skewAdjoint.submodule ℝ A :=
    (g.comp ι).codRestrict _ hmem
  have hleft : Function.LeftInverse g' D := fun y ↦ by
    apply Subtype.ext
    change g (D y : A) = y
    rw [hDT, hgT]
  have hright : Function.RightInverse g' D := fun z ↦ by
    apply Subtype.ext
    rw [hDT]
    exact hTg z
  refine ⟨ContinuousLinearEquiv.equivOfInverse D g' hleft hright, ?_, fun n ↦ ?_⟩
  · exact hG.congr_of_eventuallyEq hev
  · exact (hGc n).congr_of_eventuallyEq hev

end UnitaryGroup

/-! ### The logarithm of a C⋆-algebra -/

namespace UnitaryGroup

open Complex Cayley

variable {A : Type u} [CStarAlgebra A]

instance : CompleteSpace (skewAdjoint.submodule ℝ A) := isClosed_skewAdjoint.completeSpace_coe

/-- `X ↦ -iX`, from the skew-adjoint to the self-adjoint elements. -/
def toSelfAdjoint (X : skewAdjoint.submodule ℝ A) : selfAdjoint A :=
  ⟨(-I) • (X : A), isSelfAdjoint_smul_of_mem_skewAdjoint (by simp [skewAdjoint.mem_iff]) X.2⟩

/-- `x ↦ ix`, from the self-adjoint to the skew-adjoint elements. -/
def ofSelfAdjoint (x : selfAdjoint A) : skewAdjoint.submodule ℝ A :=
  ⟨I • (x : A), x.2.smul_mem_skewAdjoint conj_I⟩

theorem ofSelfAdjoint_toSelfAdjoint (X : skewAdjoint.submodule ℝ A) :
    ofSelfAdjoint (toSelfAdjoint X) = X := by
  apply Subtype.ext
  change I • ((-I) • (X : A)) = X
  rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]

theorem norm_toSelfAdjoint (X : skewAdjoint.submodule ℝ A) : ‖toSelfAdjoint X‖ = ‖X‖ := by
  change ‖(-I) • (X : A)‖ = ‖(X : A)‖
  rw [norm_smul, norm_neg, norm_I, one_mul]

theorem norm_ofSelfAdjoint (x : selfAdjoint A) : ‖ofSelfAdjoint x‖ = ‖x‖ := by
  change ‖I • (x : A)‖ = ‖(x : A)‖
  rw [norm_smul, norm_I, one_mul]

theorem val_exp_ofSelfAdjoint (x : selfAdjoint A) :
    val (exp (ofSelfAdjoint x)) = (selfAdjoint.expUnitary x : A) := rfl

theorem val_exp_eq (X : skewAdjoint.submodule ℝ A) :
    val (exp X) = (selfAdjoint.expUnitary (toSelfAdjoint X) : A) := by
  rw [← val_exp_ofSelfAdjoint, ofSelfAdjoint_toSelfAdjoint]

/-- The element `u` of `U(A)` as an element of Mathlib's `unitary A`. -/
def toUnitary (u : UnitaryGroup A) : unitary A := ⟨val u, val_mem u⟩

theorem continuous_toUnitary : Continuous (toUnitary (A := A)) := continuous_id

/-- **The logarithm of `U(A)`**, `u ↦ i arg(u)` with the principal branch of the argument
(Mathlib's `Unitary.argSelfAdjoint`). It inverts the exponential on `{‖u - 1‖ < 2}`. -/
def log (u : UnitaryGroup A) : skewAdjoint.submodule ℝ A :=
  ofSelfAdjoint (Unitary.argSelfAdjoint (toUnitary u))

/-- The image of the ball of radius `π`: `{u | ‖u - 1‖ < 2}`. -/
def ballTwo : Set (UnitaryGroup A) := {u | ‖val u - 1‖ < 2}

theorem isOpen_ballTwo : IsOpen (ballTwo (A := A)) :=
  isOpen_lt (continuous_norm.comp ((continuous_subtype_val (p := (· ∈ (unitary A : Set A)))).sub
    continuous_const)) continuous_const

theorem norm_exp_sub_one {X : skewAdjoint.submodule ℝ A} (hX : ‖X‖ < Real.pi) :
    exp X ∈ ballTwo := by
  have hmem : toSelfAdjoint X ∈ (Unitary.openPartialHomeomorph (A := A)).target := by
    change toSelfAdjoint X ∈ Metric.ball 0 Real.pi
    rw [mem_ball_zero_iff, norm_toSelfAdjoint]
    exact hX
  have h := (Unitary.openPartialHomeomorph (A := A)).map_target hmem
  change selfAdjoint.expUnitary (toSelfAdjoint X) ∈ Metric.ball (1 : unitary A) 2 at h
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at h
  change ‖val (exp X) - 1‖ < 2
  rw [val_exp_eq]
  exact h

/-- **`‖e^X - 1‖ = 2 sin(‖X‖/2)`** for a skew-adjoint `X` with `‖X‖ ≤ π`. -/
theorem norm_val_exp_sub_one_eq {X : skewAdjoint.submodule ℝ A} (hX : ‖X‖ ≤ Real.pi) :
    ‖val (exp X) - 1‖ = 2 * Real.sin (‖X‖ / 2) := by
  have h := selfAdjoint.norm_sq_expUnitary_sub_one (x := toSelfAdjoint X)
    (by rwa [norm_toSelfAdjoint])
  rw [norm_toSelfAdjoint, ← val_exp_eq] at h
  have hs : 0 ≤ Real.sin (‖X‖ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [norm_nonneg X])
  have hc : Real.cos ‖X‖ = 2 * Real.cos (‖X‖ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    congr 1
    ring
  have h1 := Real.sin_sq_add_cos_sq (‖X‖ / 2)
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [h, hc]
  nlinarith

theorem norm_log_lt {u : UnitaryGroup A} (hu : u ∈ ballTwo) : ‖log u‖ < Real.pi := by
  have hmem : toUnitary u ∈ (Unitary.openPartialHomeomorph (A := A)).source := by
    change toUnitary u ∈ Metric.ball (1 : unitary A) 2
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    exact hu
  have h := (Unitary.openPartialHomeomorph (A := A)).map_source hmem
  change Unitary.argSelfAdjoint (toUnitary u) ∈ Metric.ball 0 Real.pi at h
  rw [mem_ball_zero_iff] at h
  rw [log, norm_ofSelfAdjoint]
  exact h

theorem log_exp {X : skewAdjoint.submodule ℝ A} (hX : ‖X‖ < Real.pi) : log (exp X) = X := by
  have h : toUnitary (exp X) = selfAdjoint.expUnitary (toSelfAdjoint X) :=
    Subtype.ext (val_exp_eq X)
  rw [log, h, argSelfAdjoint_expUnitary (by rwa [norm_toSelfAdjoint]),
    ofSelfAdjoint_toSelfAdjoint]

theorem exp_log {u : UnitaryGroup A} (hu : u ∈ ballTwo) : exp (log u) = u := by
  have h := expUnitary_argSelfAdjoint (u := toUnitary u) (show ‖val u - 1‖ < 2 from hu)
  apply Subtype.ext
  change val (exp (log u)) = val u
  rw [log, val_exp_ofSelfAdjoint]
  exact congrArg Subtype.val h

theorem image_exp_ball :
    exp '' {X : skewAdjoint.submodule ℝ A | ‖X‖ < Real.pi} = ballTwo := by
  ext u
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact norm_exp_sub_one hX
  · intro hu
    exact ⟨log u, norm_log_lt hu, exp_log hu⟩

theorem continuousOn_log : ContinuousOn (log (A := A)) ballTwo := by
  have hof : Continuous (ofSelfAdjoint (A := A)) :=
    ((continuous_const_smul I).comp continuous_subtype_val).subtype_mk _
  refine hof.comp_continuousOn (Unitary.continuousOn_argSelfAdjoint.comp
    continuous_toUnitary.continuousOn fun u hu ↦ ?_)
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
  exact hu

theorem continuous_exp : Continuous (exp (A := A)) :=
  ((UnitGroup.contDiff_exp 0).continuous.comp continuous_subtype_val).subtype_mk _

theorem isUnit_add_one {u : UnitaryGroup A} (hu : u ∈ ballTwo) : IsUnit (val u + 1) := by
  have hs := (Unitary.spectrum_subset_slitPlane_iff_norm_lt_two (val_mem u)).mpr hu
  have h1 : (-1 : ℂ) ∉ spectrum ℂ (val u) := fun h ↦ by
    have := hs h
    rw [show (-1 : ℂ) = -((1 : ℝ) : ℂ) by simp, neg_ofReal_mem_slitPlane] at this
    exact absurd this (by norm_num)
  rw [spectrum.notMem_iff, map_neg, map_one, ← neg_add', add_comm] at h1
  exact (IsUnit.neg_iff _).mp h1

end UnitaryGroup

/-! ### Smoothness of the logarithm -/

namespace UnitaryGroup

open Complex Cayley

variable {A : Type u} [CStarAlgebra A]

theorem ballTwo_subset_source :
    ballTwo ⊆ (chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A)).source := fun u hu ↦ by
  change val u ∈ (chart (1 : (unitary A : Set A))).source
  refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
  change IsUnit (star (1 : A) * val u + 1)
  rw [star_one, one_mul]
  exact isUnit_add_one hu

/-- **The derivative of the exponential function in the chart at `1` is invertible on the ball
of radius `π`**, in a C⋆-algebra. -/
theorem exists_hasFDerivAt_chart_exp {X₀ : skewAdjoint.submodule ℝ A}
    (hX₀ : ‖X₀‖ < Real.pi) :
    ∃ f₀' : skewAdjoint.submodule ℝ A ≃L[ℝ] skewAdjoint.submodule ℝ A,
      HasFDerivAt (fun X ↦ chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A) (exp X))
        (f₀' : skewAdjoint.submodule ℝ A →L[ℝ] skewAdjoint.submodule ℝ A) X₀ ∧
      ∀ n : ℕ, ContDiffAt ℝ n
        (fun X ↦ chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A) (exp X)) X₀ :=
  exists_hasFDerivAt_chart_exp_of_isUnit hX₀ (isUnit_add_one (norm_exp_sub_one hX₀))

/-- The exponential function read in the chart at `1`, as a partial homeomorphism from
`ψ({‖u - 1‖ < 2})` onto the ball of radius `π`, with inverse `log ∘ ψ⁻¹`. -/
def logChart : OpenPartialHomeomorph (skewAdjoint.submodule ℝ A) (skewAdjoint.submodule ℝ A) where
  toFun z := log ((chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A)).symm z)
  invFun X := chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A) (exp X)
  source := chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A) '' ballTwo
  target := {X | ‖X‖ < Real.pi}
  map_source' := by
    rintro _ ⟨u, hu, rfl⟩
    rw [OpenPartialHomeomorph.left_inv _ (ballTwo_subset_source hu)]
    exact norm_log_lt hu
  map_target' X hX := ⟨exp X, norm_exp_sub_one hX, rfl⟩
  left_inv' := by
    rintro _ ⟨u, hu, rfl⟩
    rw [OpenPartialHomeomorph.left_inv _ (ballTwo_subset_source hu), exp_log hu]
  right_inv' X hX := by
    rw [OpenPartialHomeomorph.left_inv _ (ballTwo_subset_source (norm_exp_sub_one hX)),
      log_exp hX]
  open_source := OpenPartialHomeomorph.isOpen_image_of_subset_source _ isOpen_ballTwo
    ballTwo_subset_source
  open_target := isOpen_lt continuous_norm continuous_const
  continuousOn_toFun := by
    refine continuousOn_log.comp ((chartAt _ (1 : UnitaryGroup A)).continuousOn_symm.mono ?_) ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact OpenPartialHomeomorph.map_source _ (ballTwo_subset_source hu)
    · rintro _ ⟨u, hu, rfl⟩
      rwa [OpenPartialHomeomorph.left_inv _ (ballTwo_subset_source hu)]
  continuousOn_invFun := (chartAt _ (1 : UnitaryGroup A)).continuousOn.comp
    continuous_exp.continuousOn fun _ hX ↦ ballTwo_subset_source (norm_exp_sub_one hX)

/-- **The logarithm is smooth in the chart at `1`**, by the inverse function theorem. -/
theorem contDiffOn_log_chart (n : ℕ) :
    ContDiffOn ℝ n (fun z ↦ log ((chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A)).symm z))
      (chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A) '' ballTwo) := by
  rintro _ ⟨u, hu, rfl⟩
  have hX := norm_log_lt hu
  obtain ⟨f₀', hD, hC⟩ := exists_hasFDerivAt_chart_exp hX
  have hpt : (logChart (A := A)).symm.symm
      (chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A) u) = log u := by
    change log ((chartAt _ (1 : UnitaryGroup A)).symm (chartAt _ (1 : UnitaryGroup A) u)) = _
    rw [OpenPartialHomeomorph.left_inv _ (ballTwo_subset_source hu)]
  have h := (logChart (A := A)).symm.contDiffAt_symm (n := n) (f₀' := f₀') ⟨u, hu, rfl⟩
    (by rw [hpt]; exact hD) (by rw [hpt]; exact hC n)
  exact h.contDiffWithinAt

/-- **`C¹` curves in `{‖u - 1‖ < 2}` have `C¹` logarithms.** -/
theorem contDiffMBOn_log_comp (γ : ℝ → UnitaryGroup A)
    (hγ : IsCkCurve (skewAdjoint.submodule ℝ A) 1 γ) :
    ContDiffMBOn 1 (fun t ↦ log (γ t))
      (γ ⁻¹' (exp '' {X : skewAdjoint.submodule ℝ A | ‖X‖ < Real.pi})) := by
  rw [image_exp_ball]
  set ψ := chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A)
  have hU : IsOpen (γ ⁻¹' ballTwo) := isOpen_ballTwo.preimage hγ.1
  have hW : IsOpen (ψ '' ballTwo) :=
    ψ.isOpen_image_of_subset_source isOpen_ballTwo ballTwo_subset_source
  have hL := ContDiffOn.contDiffMBOn hW (contDiffOn_log_chart (A := A) 1)
  have hψγ : ContDiffMBOn 1 (ψ ∘ γ) (γ ⁻¹' ballTwo) :=
    (hγ.2 ⟨ψ, chart_mem_atlas _ _⟩).mono (preimage_mono ballTwo_subset_source)
  have h := ContDiffMBOn.comp hU hW hL hψγ fun t ht ↦ ⟨γ t, ht, rfl⟩
  refine ContDiffMBOn.congr_of_isOpen hU (fun t ht ↦ ?_) h
  change log (ψ.symm (ψ (γ t))) = log (γ t)
  rw [ψ.left_inv (ballTwo_subset_source ht)]

/-- **The operator norm is `Ad`-invariant on `U(A)`**: `‖u X u*‖ = ‖X‖`. -/
theorem isAdInvariant :
    MBLieGroup.IsAdInvariant (UnitaryGroup A)
      (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A)) :=
  fun g X ↦ by
    change ‖((MBLieGroup.LieAlg.toModel (MBLieGroup.Ad (skewAdjoint.submodule ℝ A) g X) :
      skewAdjoint.submodule ℝ A) : A)‖ = ‖(X : A)‖
    rw [coe_Ad, CStarRing.norm_mul_coe_unitary _ ⟨star (val g), Unitary.star_mem (val_mem g)⟩,
      CStarRing.norm_coe_unitary_mul ⟨val g, val_mem g⟩]

/-- **[Lar19, Theorem 4.11] applies to the unitary group of a C⋆-algebra with the operator norm,
with `R = π`**: the exponential ball `exp({‖X‖ < π}) = {‖u - 1‖ < 2}`, with the logarithm `log`,
satisfies `IsExpBall`. -/
theorem isExpBall :
    MBLieGroup.IsExpBall (skewAdjoint.submodule ℝ A) (MBLieGroup.normFinsler _) exp log
      Real.pi :=
  isExp_exp.isExpBall_of_norm_le Real.pi_pos
    (by
      change IsOpen (exp '' {X : skewAdjoint.submodule ℝ A | ‖X‖ < Real.pi})
      rw [image_exp_ball]
      exact isOpen_ballTwo)
    (fun _ hX ↦ log_exp hX) contDiffMBOn_log_comp
    (fun _ hr ↦ ⟨_, fun _ hw Y ↦ norm_le_dexp hr hw Y⟩)

/-- **[Lar19, Theorem 4.11(2)] in `U(A)`**: for `‖X‖ < π`, the distance from `1` to `e^X` for the
bi-invariant Finsler metric given by the operator norm is `‖X‖`. -/
theorem dist_one_exp {X : skewAdjoint.submodule ℝ A} (hX : ‖X‖ < Real.pi) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))).dist 1 (exp X) =
      ENNReal.ofReal ‖X‖ :=
  isExpBall.dist_exp isExp_exp isAdInvariant hX

/-- **The metric ball of radius `π` around `1` is `{‖u - 1‖ < 2}`**, and there
`d(1, u) = ‖log u‖`. -/
theorem ballTwo_eq :
    ballTwo = {u : UnitaryGroup A | (MBLieGroup.leftFinsler
      (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))).dist 1 u < ENNReal.ofReal Real.pi} := by
  rw [← image_exp_ball]
  exact isExpBall.image_ball_eq isExp_exp isAdInvariant le_rfl

theorem dist_one_eq_norm_log {u : UnitaryGroup A} (hu : u ∈ ballTwo) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))).dist 1 u =
      ENNReal.ofReal ‖log u‖ := by
  conv_lhs => rw [← exp_log hu]
  exact dist_one_exp (norm_log_lt hu)

end UnitaryGroup

end LocallyConvex.LieGroups
