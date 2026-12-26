/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientSmoothMaps
public import LocallyConvexLieGroups.Metric.UnitaryOrbit
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The quotient metric of the unitary orbit of a symmetry is the metric of the ambient norm

Let `A` be a unital C⋆-algebra, `s ∈ U(A)` a symmetry and `Z(s)` its centralizer in `U(A)`. The
quotient metric of the operator norm on `U(A) / Z(s)` is, on the velocity of `π ∘ u` for a
`C¹` curve `u` of unitaries with `X = u⁻¹ u'`,

`inf {‖X - Z‖ : Z* = -Z, Z s = s Z} = ‖(X - s X s) / 2‖ = (1/2) ‖(u s u*)'‖`.

Hence the orbit map `u Z(s) ↦ u s u*` is, up to the factor `1/2`, isometric from the quotient
metric to the metric that the orbit inherits from the norm of `A`: the length of a curve of
the orbit for the quotient metric is half of its length as a curve of `A`.

## Main results

* `UnitaryGroup.hasDerivAt_val`, `UnitaryGroup.hasDerivAt_val_velocity`: a `C¹` curve of
  unitaries is differentiable in `A`, with `u' = u X` (for every Banach `*`-algebra `A`).
* `UnitaryGroup.hasDerivAt_val_mul_mul_star`: `(u a u*)' = u (X a - a X) u*`.
* `UnitaryGroup.quotSeminorm_centralizer`: `inf {‖X - Z‖ : Z ∈ 𝔨} = ‖(X - s X s*) / 2‖`.
* `UnitaryGroup.quotientMetric_velocity_proj_centralizer`,
  `UnitaryGroup.quotientMetric_velocity_proj_centralizer_eq`: the speed of `π ∘ u`.
* `UnitaryGroup.quotientMetric_velocity_proj_mul_exp`, `UnitaryGroup.dist_proj_mul_exp_le`: for
  `X` anticommuting with `s` the curve `t ↦ π(u e^{tX})` has constant speed `‖X‖`, and
  `d(π(u), π(u e^X)) ≤ ‖X‖`.
* `UnitaryGroup.orbitMap_proj_mul_exp`: in the orbit this curve is `t ↦ u e^{2tX} s u*`.

## Subtleties

* The statements are for the operator norm of `A`. For a unitarily invariant norm the quotient
  norm of `𝔲(A) / 𝔨` is in general not the norm of the component in `𝔪`.
* The statements hold for every slice of `Z(s)`: `ker π_{*1}` does not depend on the slice
  (`UnitaryGroup.lieKer_centralizer_eq`).
* The speed is computed for curves `π ∘ u` with `u` a `C¹` curve of `U(A)`; every `C¹` curve
  of the quotient is locally of this form ([Lar19, Remark 3.2]).
* Only the upper bound `d(π(u), π(u e^X)) ≤ ‖X‖` is proved here; the equality for
  `‖X‖ ≤ π/2` ([PR87]) is not.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [H. Porta, L. Recht, *Minimality of geodesics in Grassmann manifolds*][PR87]
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.UnitaryGroup

open Cayley

universe u

section Banach

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [StarModule ℝ A] [ContinuousStar A]

omit [ContinuousStar A] in
/-- **A curve of unitaries with logarithmic derivative `X` satisfies `u' = u X`** in `A`, a
Banach `*`-algebra. -/
theorem hasDerivAt_val {γ : ℝ → UnitaryGroup A} {X : skewAdjoint.submodule ℝ A} {t : ℝ}
    (h : MBLieGroup.HasLogDerivAt (skewAdjoint.submodule ℝ A) γ X t) :
    HasDerivAt (fun r ↦ val (γ r)) (val (γ t) * (X : A)) t := by
  set w : ℝ → A := fun r ↦ val ((γ t)⁻¹ * γ r) with hw
  set c : ℝ → A := fun r ↦ ((chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A)
    ((γ t)⁻¹ * γ r) : skewAdjoint.submodule ℝ A) : A) with hc
  have hwt : w t = 1 := by
    change val ((γ t)⁻¹ * γ t) = 1
    rw [inv_mul_cancel]
    rfl
  have hwc : ContinuousAt w t := by
    have h1 : ContinuousAt (fun r ↦ val (γ r)) t :=
      (continuousOn_univ.mp (smoothMBM_val (A := A) 0).1).continuousAt.comp h.1
    exact continuousAt_const.mul h1
  have htwo : (2⁻¹ : ℝ) • ((1 : A) + 1) = 1 := by
    rw [← two_smul ℝ (1 : A), smul_smul]
    norm_num
  have h2u : IsUnit ((1 : A) + 1) := (twoUnit : Aˣ).isUnit
  have hunit : ∀ᶠ r in 𝓝 t, IsUnit (w r + 1) := by
    have hopen : IsOpen {a : A | IsUnit (a + 1)} :=
      Units.isOpen.preimage (continuous_id.add continuous_const)
    exact hwc.eventually (hopen.mem_nhds (by rw [mem_ofPred_eq, hwt]; exact h2u))
  -- the Cayley chart: `w - 1 = c (w + 1) / 2`
  have hkey : ∀ r, IsUnit (w r + 1) → w r - 1 = c r * ((2⁻¹ : ℝ) • (w r + 1)) := by
    intro r hr
    have e1 : c r = (2 : ℝ) • cay (w r) := coe_chartAt_one hr
    obtain ⟨v, hv⟩ := hr
    rw [e1, cay, ← hv, Ring.inverse_unit, smul_mul_smul_comm, sub_mul, one_mul, smul_mul_assoc,
      Units.inv_mul, mul_inv_cancel₀ (two_ne_zero), one_smul, hv, two_smul]
    abel
  have hc0 : c t = 0 := by
    have h1 := hkey t (by rw [hwt]; exact h2u)
    rw [hwt, sub_self, htwo, mul_one] at h1
    exact h1.symm
  have hcd : HasDerivAt c (X : A) t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h2 := h.2
    unfold HasDirDerivAt at h2
    have h3 := (continuous_subtype_val.tendsto X).comp h2
    simpa only [Function.comp_def, Submodule.coe_smul, AddSubgroupClass.coe_sub, smul_eq_mul,
      mul_one] using h3
  have hsh : Tendsto (fun r : ℝ ↦ t + r) (𝓝[≠] 0) (𝓝 t) := by
    have h1 : Tendsto (fun r : ℝ ↦ t + r) (𝓝 0) (𝓝 (t + 0)) :=
      (continuous_const.add continuous_id).tendsto 0
    rw [add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hwd : HasDerivAt w (X : A) t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hw2 : Tendsto (fun r : ℝ ↦ (2⁻¹ : ℝ) • (w (t + r) + 1)) (𝓝[≠] 0)
        (𝓝 ((2⁻¹ : ℝ) • (w t + 1))) := ((hwc.tendsto.comp hsh).add_const 1).const_smul _
    have hprod := hcd.tendsto_slope_zero.mul hw2
    rw [hwt, htwo, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hsh.eventually hunit] with r hr
    rw [hc0, sub_zero, smul_mul_assoc, ← hkey _ hr, hwt]
  refine (hwd.const_mul (val (γ t))).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  simp only [hw, ← val_mul, mul_inv_cancel_left]

/-- The derivative in `A` of a `C¹` curve of `U(A)`. -/
theorem hasDerivAt_val_velocity {γ : ℝ → UnitaryGroup A}
    (hγ : IsCkCurve (skewAdjoint.submodule ℝ A) 1 γ) (t : ℝ) :
    HasDerivAt (fun r ↦ val (γ r))
      (val (γ t) * (MBLieGroup.leftTriv (skewAdjoint.submodule ℝ A)
        (velocity (skewAdjoint.submodule ℝ A) γ t) : A)) t :=
  hasDerivAt_val (MBLieGroup.hasLogDerivAt_leftTriv_velocity hγ t)

/-- `(u a u*)' = u (X a - a X) u*`, with `X = u⁻¹ u'`. -/
theorem hasDerivAt_val_mul_mul_star {γ : ℝ → UnitaryGroup A}
    (hγ : IsCkCurve (skewAdjoint.submodule ℝ A) 1 γ) (a : A) (t : ℝ) :
    HasDerivAt (fun r ↦ val (γ r) * a * star (val (γ r)))
      (val (γ t) * ((MBLieGroup.leftTriv (skewAdjoint.submodule ℝ A)
        (velocity (skewAdjoint.submodule ℝ A) γ t) : A) * a -
        a * (MBLieGroup.leftTriv (skewAdjoint.submodule ℝ A)
          (velocity (skewAdjoint.submodule ℝ A) γ t) : A)) * star (val (γ t))) t := by
  have h := hasDerivAt_val_velocity hγ t
  set X := MBLieGroup.leftTriv (skewAdjoint.submodule ℝ A)
    (velocity (skewAdjoint.submodule ℝ A) γ t)
  have hX : star (X : A) = -(X : A) := skewAdjoint.mem_iff.mp X.2
  refine ((h.mul_const a).mul h.star).congr_deriv ?_
  rw [star_mul, hX]
  noncomm_ring

end Banach

variable {A : Type u} [CStarAlgebra A]

/-- **The quotient norm of `𝔲(A) / 𝔨`** for the operator norm, `𝔨` the skew-adjoint elements
commuting with the symmetry `s`: `inf {‖X - Z‖ : Z ∈ 𝔨} = ‖(X - s X s*) / 2‖`. -/
theorem quotSeminorm_centralizer {s : UnitaryGroup A} (hs : s * s = 1)
    (X : skewAdjoint.submodule ℝ A) :
    MBLieGroup.quotSeminorm (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))
      (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).fixedSpace X =
      ‖(1 / 2 : ℝ) • ((X : A) - val s * X * star (val s))‖ := by
  set hσ := MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s
  have haa : val s * val s = 1 := congrArg val hs
  have hbb : star (val s) * star (val s) = 1 := by rw [← star_mul, haa, star_one]
  have hσσ : hσ.lieEnd (hσ.lieEnd X) = X := by
    rw [Subtype.ext_iff, coe_lieEnd_conjHom, coe_lieEnd_conjHom]
    calc val s * (val s * (X : A) * star (val s)) * star (val s)
        = (val s * val s) * X * (star (val s) * star (val s)) := by simp only [mul_assoc]
      _ = X := by rw [haa, hbb, one_mul, mul_one]
  have hP : (1 / 2 : ℝ) • (X - hσ.lieEnd X) ∈ hσ.antiFixedSpace := by
    rw [MBLieGroup.IsHom.mem_antiFixedSpace, hσ.lieEnd_smul, ← smul_neg, neg_sub]
    congr 1
    have e : X - hσ.lieEnd X = X + (-1 : ℝ) • hσ.lieEnd X := by
      rw [neg_one_smul, sub_eq_add_neg]
    rw [e, hσ.lieEnd_add, hσ.lieEnd_smul, hσσ, neg_one_smul, sub_eq_add_neg, add_comm]
  have hQ : (1 / 2 : ℝ) • (X + hσ.lieEnd X) ∈ hσ.fixedSpace := by
    rw [MBLieGroup.IsHom.mem_fixedSpace, hσ.lieEnd_smul, hσ.lieEnd_add, hσσ, add_comm]
  have e : X = (1 / 2 : ℝ) • (X - hσ.lieEnd X) + (1 / 2 : ℝ) • (X + hσ.lieEnd X) := by
    rw [← smul_add, sub_add_add_cancel, ← two_smul ℝ X, smul_smul]
    norm_num
  conv_lhs => rw [e]
  rw [MBLieGroup.quotSeminorm_add_mem _ hQ, ← isMinimalVector_of_mem_antiFixedSpace hP]
  change ‖(((1 / 2 : ℝ) • (X - hσ.lieEnd X) : skewAdjoint.submodule ℝ A) : A)‖ = _
  rw [Submodule.coe_smul, AddSubgroupClass.coe_sub, coe_lieEnd_conjHom]

variable {F : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]

/-- **The speed of `π ∘ u` in `U(A) / Z(s)`** for the quotient metric of the operator norm is
`‖(X - s X s*) / 2‖`, with `X = u⁻¹ u'`. -/
theorem quotientMetric_velocity_proj_centralizer {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1)
    {V : Set F} {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    {γ : ℝ → UnitaryGroup A} (hγ : IsCkCurve (skewAdjoint.submodule ℝ A) 1 γ) (t : ℝ) :
    (hS.quotientMetric (isAdInvariant.isAdInvariantOn
      (K := Subgroup.centralizer {s₀}))).toFun (velocity F (hS.proj ∘ γ) t) =
      ‖(1 / 2 : ℝ) • ((MBLieGroup.leftTriv (skewAdjoint.submodule ℝ A)
        (velocity (skewAdjoint.submodule ℝ A) γ t) : A) -
        val s₀ * (MBLieGroup.leftTriv (skewAdjoint.submodule ℝ A)
          (velocity (skewAdjoint.submodule ℝ A) γ t) : A) * star (val s₀))‖ := by
  rw [hS.quotientMetric_velocity_proj _ hγ t, lieKer_centralizer_eq hs hS]
  exact quotSeminorm_centralizer hs _

/-- **The quotient metric of the unitary orbit is half of the ambient metric**: if
`p_t = u_t s u_t*`, the speed of `π ∘ u` in `U(A) / Z(s)` for the quotient metric of the
operator norm is `(1/2) ‖p'‖`. -/
theorem quotientMetric_velocity_proj_centralizer_eq {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1)
    {V : Set F} {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    {γ : ℝ → UnitaryGroup A} (hγ : IsCkCurve (skewAdjoint.submodule ℝ A) 1 γ) (t : ℝ) {p' : A}
    (hp : HasDerivAt (fun r ↦ val (γ r) * val s₀ * star (val (γ r))) p' t) :
    (hS.quotientMetric (isAdInvariant.isAdInvariantOn
      (K := Subgroup.centralizer {s₀}))).toFun (velocity F (hS.proj ∘ γ) t) =
      (1 / 2 : ℝ) * ‖p'‖ := by
  rw [quotientMetric_velocity_proj_centralizer hs hS hγ t,
    hp.unique (hasDerivAt_val_mul_mul_star hγ (val s₀) t), norm_smul,
    Real.norm_of_nonneg (by norm_num),
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (val_mem (γ t))),
    CStarRing.norm_mem_unitary_mul _ (val_mem (γ t))]
  set X : A := (MBLieGroup.leftTriv (skewAdjoint.submodule ℝ A)
    (velocity (skewAdjoint.submodule ℝ A) γ t) : A)
  have hba : star (val s₀) * val s₀ = 1 := Unitary.star_mul_self_of_mem (val_mem s₀)
  have e : X * val s₀ - val s₀ * X = (X - val s₀ * X * star (val s₀)) * val s₀ := by
    rw [sub_mul, mul_assoc (val s₀ * X), hba, mul_one]
  rw [e, CStarRing.norm_mul_mem_unitary _ (val_mem s₀)]

/-- **The orbit map is isometric up to the factor `1/2`**: the speed of `π ∘ u` in
`U(A) / Z(s)` for the quotient metric of the operator norm is half of the norm of the
derivative in `A` of its image by the orbit map. -/
theorem quotientMetric_velocity_proj_orbitMap {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1)
    {V : Set F} {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    {γ : ℝ → UnitaryGroup A} (hγ : IsCkCurve (skewAdjoint.submodule ℝ A) 1 γ) (t : ℝ) {p' : A}
    (hp : HasDerivAt (fun r ↦ orbitMap s₀ (hS.proj (γ r))) p' t) :
    (hS.quotientMetric (isAdInvariant.isAdInvariantOn
      (K := Subgroup.centralizer {s₀}))).toFun (velocity F (hS.proj ∘ γ) t) =
      (1 / 2 : ℝ) * ‖p'‖ :=
  quotientMetric_velocity_proj_centralizer_eq hs hS hγ t hp

/-! ### The curves `t ↦ u e^{tX}`, `X ∈ 𝔪` -/

omit [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- `t ↦ u e^{tX}` is a `C¹` curve of `U(A)`. -/
theorem isCkCurve_mul_exp (g : UnitaryGroup A) (X : skewAdjoint.submodule ℝ A) :
    IsCkCurve (skewAdjoint.submodule ℝ A) 1 fun t : ℝ ↦ g * exp (t • X) := by
  have hΓ : ContDiffMBOn 1 (fun t : ℝ ↦ t • X) univ :=
    ContDiffOn.contDiffMBOn isOpen_univ (contDiff_id.smul contDiff_const).contDiffOn
  exact ((isCkCurve_self hΓ).comp ((isExp_exp (A := A)).smooth 1)).comp
    (MBLieGroup.smoothMBM_mul_left (E := skewAdjoint.submodule ℝ A) g 1)

omit [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- `u⁻¹ u' = X` for `u_t = u e^{tX}`. -/
theorem leftTriv_velocity_mul_exp (g : UnitaryGroup A) (X : skewAdjoint.submodule ℝ A)
    (t : ℝ) :
    MBLieGroup.leftTriv (skewAdjoint.submodule ℝ A)
      (velocity (skewAdjoint.submodule ℝ A) (fun r : ℝ ↦ g * exp (r • X)) t) = X := by
  have := MBLieGroup.isTopologicalGroup (skewAdjoint.submodule ℝ A) (UnitaryGroup A)
  exact MBLieGroup.leftTriv_velocity (isCkCurve_mul_exp g X)
    (((isExp_exp (A := A)).hasLogDerivAt_smul X t).mul_left g)

/-- **The curves `t ↦ π(u e^{tX})`, `X` anticommuting with `s`, have constant speed `‖X‖`** for
the quotient metric of `U(A) / Z(s)`. -/
theorem quotientMetric_velocity_proj_mul_exp {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1)
    {V : Set F} {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    (g : UnitaryGroup A) {X : skewAdjoint.submodule ℝ A}
    (hX : val s₀ * X * star (val s₀) = -(X : A)) (t : ℝ) :
    (hS.quotientMetric (isAdInvariant.isAdInvariantOn
      (K := Subgroup.centralizer {s₀}))).toFun
        (velocity F (hS.proj ∘ fun r : ℝ ↦ g * exp (r • X)) t) = ‖X‖ := by
  rw [quotientMetric_velocity_proj_centralizer hs hS (isCkCurve_mul_exp g X) t,
    leftTriv_velocity_mul_exp, hX, sub_neg_eq_add, ← two_smul ℝ (X : A), smul_smul]
  norm_num

/-- **`d(π(u), π(u e^X)) ≤ ‖X‖`** for `X` anticommuting with `s` and the quotient distance of
`U(A) / Z(s)`. -/
theorem dist_proj_mul_exp_le {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1)
    {V : Set F} {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    (g : UnitaryGroup A) {X : skewAdjoint.submodule ℝ A}
    (hX : val s₀ * X * star (val s₀) = -(X : A)) :
    (hS.quotientMetric (isAdInvariant.isAdInvariantOn
      (K := Subgroup.centralizer {s₀}))).dist (hS.proj g) (hS.proj (g * exp X)) ≤
      ENNReal.ofReal ‖X‖ := by
  have hγ := (isCkCurve_mul_exp g X).comp (hS.smoothMBM_proj 1)
  have h := (hS.quotientMetric (isAdInvariant.isAdInvariantOn
    (K := Subgroup.centralizer {s₀}))).dist_le hγ zero_le_one
  have e0 : exp ((0 : ℝ) • X) = (1 : UnitaryGroup A) := by
    rw [zero_smul]
    exact (isExp_exp (A := A)).exp_zero
  have h' : (hS.quotientMetric (isAdInvariant.isAdInvariantOn
      (K := Subgroup.centralizer {s₀}))).dist
      (hS.proj (g * exp ((0 : ℝ) • X))) (hS.proj (g * exp ((1 : ℝ) • X))) ≤
        ENNReal.ofReal ‖X‖ := by
    refine h.trans_eq (congrArg ENNReal.ofReal ?_)
    refine (intervalIntegral.integral_congr fun t _ ↦
      quotientMetric_velocity_proj_mul_exp hs hS g hX t).trans ?_
    simp
  rwa [e0, mul_one, one_smul] at h'

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- **The curves `t ↦ π(u e^{tX})` in the orbit**: for `X` anticommuting with `s`, the image of
`π(u e^X)` by the orbit map is `u e^{2X} s u*`. -/
theorem orbitMap_proj_mul_exp {s₀ : UnitaryGroup A} {V : Set F} {s : F → UnitaryGroup A}
    {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    (g : UnitaryGroup A) {X : skewAdjoint.submodule ℝ A}
    (hX : val s₀ * X * star (val s₀) = -(X : A)) :
    orbitMap s₀ (hS.proj (g * exp X)) =
      val g * NormedSpace.exp ((2 : ℝ) • (X : A)) * val s₀ * star (val g) := by
  let y : Aˣ := ⟨val s₀, star (val s₀), Unitary.mul_star_self_of_mem (val_mem s₀),
    Unitary.star_mul_self_of_mem (val_mem s₀)⟩
  have h1 : NormedSpace.exp (val s₀ * -(X : A) * star (val s₀)) =
      val s₀ * NormedSpace.exp (-(X : A)) * star (val s₀) :=
    (NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ)
      (MulSemiringAction.toRingHom (ConjAct Aˣ) A (ConjAct.toConjAct y))
      (continuous_const_smul (ConjAct.toConjAct y)) (-(X : A)) (UnitGroup.mem_eball _)).symm
  rw [mul_neg, neg_mul, hX, neg_neg] at h1
  have h2 : val s₀ * NormedSpace.exp (-(X : A)) = NormedSpace.exp (X : A) * val s₀ := by
    rw [h1, mul_assoc, Unitary.star_mul_self_of_mem (val_mem s₀), mul_one]
  change val (g * exp X) * val s₀ * star (val (g * exp X)) = _
  rw [val_mul, val_exp, star_mul, NormedSpace.star_exp, skewAdjoint.mem_iff.mp X.2]
  calc val g * NormedSpace.exp (X : A) * val s₀ * (NormedSpace.exp (-(X : A)) * star (val g))
      = val g * NormedSpace.exp (X : A) * (val s₀ * NormedSpace.exp (-(X : A))) *
          star (val g) := by simp only [mul_assoc]
    _ = val g * (NormedSpace.exp (X : A) * NormedSpace.exp (X : A)) * val s₀ *
          star (val g) := by rw [h2]; simp only [mul_assoc]
    _ = _ := by rw [← UnitGroup.exp_add' (Commute.refl _), ← two_smul ℝ (X : A)]

end LocallyConvex.LieGroups.UnitaryGroup
