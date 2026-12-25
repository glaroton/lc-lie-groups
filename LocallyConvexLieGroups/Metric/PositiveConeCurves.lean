/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.PositiveConeMetric
public import LocallyConvexLieGroups.Metric.PositiveConeSmooth
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Curves in the cone of positive invertible elements and the quotient metric

Let `A` be a unital C⋆-algebra and `p_t` a `C¹` curve in `A` of positive invertible elements.
Then `t ↦ p_t^{1/2}` is a `C¹` curve in `A^×`, its projection to `A^× / U(A)` is the curve
corresponding to `p` by the cone map `g U(A) ↦ g g*`, and its speed for the quotient metric of
the left-invariant metric of the operator norm is

  `(1/2) ‖p^{-1/2} p' p^{-1/2}‖`

([Lar19, Theorem 5.5, (5.5)], uniform norm). Hence the quotient distance between the points of
`A^× / U(A)` corresponding to `p_a` and `p_b` is at most
`∫_a^b (1/2) ‖p^{-1/2} p' p^{-1/2}‖ dt`.

## Main results

* `CStarAlgebra.contDiff_sqrt_comp`: `x ↦ p(x)^{1/2}` is `C^n` if `p` is `C^n` with positive
  invertible values.
* `UnitGroup.isCkCurve_toUnit_sqrt`, `UnitGroup.coneMap_proj_toUnit_sqrt`: the lift
  `t ↦ p_t^{1/2}`.
* `UnitGroup.quotientMetric_velocity_cone`: the speed formula.
* `UnitGroup.dist_cone_le`: the bound of the quotient distance by the length in the cone.
* `UnitGroup.quotientMetric_velocity_proj_mul_expUnit`, `UnitGroup.dist_proj_mul_expUnit_le`:
  for `w* = w` the curve `t ↦ π(g e^{tw})` has constant speed `‖w‖`, and
  `d(π(g), π(g e^w)) ≤ ‖w‖`.
* `UnitGroup.coneMap_proj_mul_expUnit`: in the cone this curve is `t ↦ g e^{2tw} g*`.
* `UnitGroup.dist_proj_le_norm_log`: `d(π(g), π(h)) ≤ (1/2) ‖log (k k*)‖`, `k = g⁻¹ h`.

## Subtleties

* The cone is not given a manifold structure: curves in the cone are `C¹` curves of `A` with
  positive invertible values, and they are transported to `A^× / U(A)` by the square root.
* The bound of the distance is by the length of one `C¹` curve; the equality of the quotient
  distance with the infimum of these lengths over piecewise `C¹` curves of the cone is not
  stated.
* Only the upper bounds `d(π(g), π(g e^w)) ≤ ‖w‖` and
  `d(π(g), π(h)) ≤ (1/2) ‖log (k k*)‖` are proved here; the equalities (the curves
  `t ↦ g e^{tw}` are short, [Lar19, Theorems 5.5 and 5.6]) are not.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **`x ↦ p(x)^{1/2}` is `C^n`** if `p` is `C^n` with positive invertible values. -/
theorem contDiff_sqrt_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X → A}
    {n : ℕ∞} (hp : ContDiff ℝ n p) (h0 : ∀ x, 0 ≤ p x) (hu : ∀ x, IsUnit (p x)) :
    ContDiff ℝ n fun x ↦ CFC.sqrt (p x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨g, hg, hev⟩ := exists_contDiffAt_eq_sqrt (h0 x) (hu x)
  have h1 : ContDiffAt ℝ n (g ∘ p) x :=
    (hg.of_le (by exact_mod_cast le_top)).comp x hp.contDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hp.continuous.continuousAt.eventually hev] with y hy
  exact (hy (h0 y)).symm

end CStarAlgebra

namespace LocallyConvex.LieGroups.UnitGroup

universe u

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {F : Type u}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]

omit [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- `p_t^{1/2}`, as an element of `A^×`. -/
theorem val_toUnit_sqrt {p : A} (h0 : 0 ≤ p) (hu : IsUnit p) :
    val (toUnit (CFC.sqrt p)) = CFC.sqrt p :=
  val_toUnit ((CFC.isUnit_sqrt_iff p h0).2 hu)

omit [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- **`t ↦ p_t^{1/2}` is a `C¹` curve of `A^×`**, for a `C¹` curve `p` of positive invertible
elements. -/
theorem isCkCurve_toUnit_sqrt {p : ℝ → A} (hp : ContDiff ℝ 1 p) (h0 : ∀ t, 0 ≤ p t)
    (hu : ∀ t, IsUnit (p t)) : IsCkCurve A 1 fun t ↦ toUnit (CFC.sqrt (p t)) := by
  refine isCkCurve_of_contDiff ?_
  have e : (fun t ↦ val (toUnit (CFC.sqrt (p t)))) = fun t ↦ CFC.sqrt (p t) :=
    funext fun t ↦ val_toUnit_sqrt (h0 t) (hu t)
  rw [e]
  exact CStarAlgebra.contDiff_sqrt_comp (n := 1) hp h0 hu

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- The class of `p^{1/2}` corresponds to `p` by the cone map. -/
theorem coneMap_proj_toUnit_sqrt {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    {p : A} (h0 : 0 ≤ p) (hu : IsUnit p) :
    coneMap (A := A) (hS.proj (toUnit (CFC.sqrt p))) = p := by
  change val (toUnit (CFC.sqrt p)) * star (val (toUnit (CFC.sqrt p))) = p
  rw [val_toUnit_sqrt h0 hu, (CFC.sqrt_nonneg p).isSelfAdjoint.star_eq,
    CFC.sqrt_mul_sqrt_self p h0]

/-- **[Lar19, Theorem 5.5, (5.5)]** for the uniform norm, on curves of the cone: the curve of
`A^× / U(A)` corresponding to a `C¹` curve `p` of positive invertible elements has speed
`(1/2) ‖p^{-1/2} p' p^{-1/2}‖` for the quotient metric. -/
theorem quotientMetric_velocity_cone {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    {p : ℝ → A} (hp : ContDiff ℝ 1 p) (h0 : ∀ t, 0 ≤ p t) (hu : ∀ t, IsUnit (p t)) (t : ℝ) :
    (hS.quotientMetric isAdInvariantOn_unitary).toFun
        (velocity F (hS.proj ∘ fun t ↦ toUnit (CFC.sqrt (p t))) t) =
      (1 / 2 : ℝ) * ‖Ring.inverse (CFC.sqrt (p t)) * deriv p t *
        Ring.inverse (CFC.sqrt (p t))‖ := by
  have hγ := isCkCurve_toUnit_sqrt hp h0 hu
  have e : ∀ r, val (toUnit (CFC.sqrt (p r))) * star (val (toUnit (CFC.sqrt (p r)))) = p r :=
    fun r ↦ by
      rw [val_toUnit_sqrt (h0 r) (hu r), (CFC.sqrt_nonneg (p r)).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self (p r) (h0 r)]
  have hd : HasDerivAt (fun r ↦ val (toUnit (CFC.sqrt (p r))) *
      star (val (toUnit (CFC.sqrt (p r))))) (deriv p t) t := by
    have h1 : HasDerivAt p (deriv p t) t :=
      ((hp.differentiable (by norm_num)) t).hasDerivAt
    exact h1.congr_of_eventuallyEq (Eventually.of_forall e)
  have h := quotientMetric_velocity_proj_eq hS hγ t hd
  rw [e t] at h
  exact h

/-- **The quotient distance is bounded by the length in the cone**: for a `C¹` curve `p` of
positive invertible elements and `a ≤ b`, the quotient distance between the points of
`A^× / U(A)` corresponding to `p_a` and `p_b` is at most
`∫_a^b (1/2) ‖p^{-1/2} p' p^{-1/2}‖`. -/
theorem dist_cone_le {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    {p : ℝ → A} (hp : ContDiff ℝ 1 p) (h0 : ∀ t, 0 ≤ p t) (hu : ∀ t, IsUnit (p t)) {a b : ℝ}
    (hab : a ≤ b) :
    (hS.quotientMetric isAdInvariantOn_unitary).dist (hS.proj (toUnit (CFC.sqrt (p a))))
        (hS.proj (toUnit (CFC.sqrt (p b)))) ≤
      ENNReal.ofReal (∫ t in a..b, (1 / 2 : ℝ) * ‖Ring.inverse (CFC.sqrt (p t)) * deriv p t *
        Ring.inverse (CFC.sqrt (p t))‖) := by
  have hγ := (isCkCurve_toUnit_sqrt hp h0 hu).comp (hS.smoothMBM_proj 1)
  have h := (hS.quotientMetric isAdInvariantOn_unitary).dist_le hγ hab
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  exact intervalIntegral.integral_congr fun t _ ↦
    quotientMetric_velocity_cone hS hp h0 hu t

/-! ### The curves `t ↦ g e^{tw}`, `w* = w` -/

omit [PartialOrder A] [StarOrderedRing A] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- `t ↦ g e^{tw}` is a `C¹` curve of `A^×`. -/
theorem isCkCurve_mul_expUnit (g : UnitGroup A) (w : A) :
    IsCkCurve A 1 fun t : ℝ ↦ g * expUnit (t • w) :=
  isCkCurve_of_contDiff (γ := fun t : ℝ ↦ g * expUnit (t • w))
    (contDiff_const.mul ((contDiff_exp 1).comp (contDiff_id.smul contDiff_const)))

omit [PartialOrder A] [StarOrderedRing A] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] in
/-- `g⁻¹ g' = w` for `g_t = g e^{tw}`. -/
theorem leftTriv_velocity_mul_expUnit (g : UnitGroup A) (w : A) (t : ℝ) :
    MBLieGroup.leftTriv A (velocity A (fun s : ℝ ↦ g * expUnit (s • w)) t) = w := by
  have := MBLieGroup.isTopologicalGroup A (UnitGroup A)
  exact MBLieGroup.leftTriv_velocity (isCkCurve_mul_expUnit g w)
    (((isExp_exp (A := A)).hasLogDerivAt_smul w t).mul_left g)

omit [PartialOrder A] [StarOrderedRing A] in
/-- **The curves `t ↦ π(g e^{tw})`, `w* = w`, have constant speed `‖w‖`** for the quotient
metric ([Lar19, Theorem 5.5]: in the cone they are `t ↦ g e^{2tw} g*`). -/
theorem quotientMetric_velocity_proj_mul_expUnit {V : Set F} {s : F → UnitGroup A}
    {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    (g : UnitGroup A) {w : A} (hw : star w = w) (t : ℝ) :
    (hS.quotientMetric isAdInvariantOn_unitary).toFun
        (velocity F (hS.proj ∘ fun s : ℝ ↦ g * expUnit (s • w)) t) = ‖w‖ := by
  rw [quotientMetric_velocity_proj hS (isCkCurve_mul_expUnit g w) t,
    leftTriv_velocity_mul_expUnit, hw, ← two_smul ℝ w, smul_smul]
  norm_num

omit [PartialOrder A] [StarOrderedRing A] in
/-- **`d(π(g), π(g e^w)) ≤ ‖w‖`** for `w* = w` and the quotient distance of `A^× / U(A)`. -/
theorem dist_proj_mul_expUnit_le {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    (g : UnitGroup A) {w : A} (hw : star w = w) :
    (hS.quotientMetric isAdInvariantOn_unitary).dist (hS.proj g) (hS.proj (g * expUnit w)) ≤
      ENNReal.ofReal ‖w‖ := by
  have hγ := (isCkCurve_mul_expUnit g w).comp (hS.smoothMBM_proj 1)
  have h := (hS.quotientMetric isAdInvariantOn_unitary).dist_le hγ zero_le_one
  have e0 : expUnit ((0 : ℝ) • w) = (1 : UnitGroup A) := by
    rw [zero_smul]
    exact (isExp_exp (A := A)).exp_zero
  have h' : (hS.quotientMetric isAdInvariantOn_unitary).dist
      (hS.proj (g * expUnit ((0 : ℝ) • w))) (hS.proj (g * expUnit ((1 : ℝ) • w))) ≤
        ENNReal.ofReal ‖w‖ := by
    refine h.trans_eq (congrArg ENNReal.ofReal ?_)
    refine (intervalIntegral.integral_congr fun t _ ↦
      quotientMetric_velocity_proj_mul_expUnit hS g hw t).trans ?_
    simp
  rwa [e0, mul_one, one_smul] at h'

omit [PartialOrder A] [StarOrderedRing A] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
  [LocallyConvexSpace ℝ F] [T2Space F] in
/-- **The curves `t ↦ π(g e^{tw})` in the cone**: for `w* = w`, the image of `π(g e^w)` by the
cone map is `g e^{2w} g*`. -/
theorem coneMap_proj_mul_expUnit {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    (g : UnitGroup A) {w : A} (hw : star w = w) :
    coneMap (A := A) (hS.proj (g * expUnit w)) =
      val g * NormedSpace.exp ((2 : ℝ) • w) * star (val g) := by
  change val (g * expUnit w) * star (val (g * expUnit w)) = _
  rw [val_mul, val_expUnit, star_mul, NormedSpace.star_exp, hw, two_smul,
    exp_add' (Commute.refl w)]
  simp only [mul_assoc]

/-- **`d(π(g), π(h)) ≤ (1/2) ‖log (k k*)‖`** with `k = g⁻¹ h`, for the quotient distance of
`A^× / U(A)`. In the cone, with `p = g g*` and `q = h h*`, the right hand side is
`(1/2) ‖log (p^{-1/2} q p^{-1/2})‖`, the length of the curve
`t ↦ p^{1/2} (p^{-1/2} q p^{-1/2})^t p^{1/2}` of [Lar19, Theorem 5.5]. -/
theorem dist_proj_le_norm_log {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    (g h : UnitGroup A) :
    (hS.quotientMetric isAdInvariantOn_unitary).dist (hS.proj g) (hS.proj h) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ‖CFC.log (val (g⁻¹ * h) * star (val (g⁻¹ * h)))‖) := by
  set k : UnitGroup A := g⁻¹ * h with hk
  set L : A := CFC.log (val k * star (val k)) with hLdef
  have hL : star L = L := (IsSelfAdjoint.log (a := val k * star (val k))).star_eq
  have hw : star ((1 / 2 : ℝ) • L) = (1 / 2 : ℝ) • L := by rw [star_smul, hL, star_trivial]
  obtain ⟨h0, hu⟩ := val_mul_star_nonneg k
  have hexp : NormedSpace.exp L = val k * star (val k) := CFC.exp_log _ ⟨h0, hu⟩
  have hproj : hS.proj (expUnit ((1 / 2 : ℝ) • L)) = hS.proj k :=
    (mk_eq_mk_iff (expUnit ((1 / 2 : ℝ) • L)) k).2 (by
      change NormedSpace.exp ((1 / 2 : ℝ) • L) * star (NormedSpace.exp ((1 / 2 : ℝ) • L)) =
        val k * star (val k)
      rw [NormedSpace.star_exp, hw, ← exp_add' (Commute.refl _), ← add_smul, ← hexp]
      norm_num)
  have h1 := dist_proj_mul_expUnit_le hS g hw
  have e : hS.proj (g * expUnit ((1 / 2 : ℝ) • L)) = hS.proj h := by
    rw [hS.proj_mul, hproj, ← hS.proj_mul, hk, mul_inv_cancel_left]
  rwa [e, norm_smul, Real.norm_of_nonneg (by norm_num)] at h1

end LocallyConvex.LieGroups.UnitGroup
