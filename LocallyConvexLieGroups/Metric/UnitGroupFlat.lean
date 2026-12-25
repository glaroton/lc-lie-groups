/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitGroupNorm
public import LocallyConvexLieGroups.Metric.UnitGroupUniform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The flat metric in the group of invertible elements

Let `A` be a real Banach algebra. Its group of invertible elements `A^×` is open in `A`, so
`T A^× ≃ A^× × A`, and besides the left invariant metric `|v|_g = ‖g⁻¹ v‖` there is the
**flat metric** `|v|_g = ‖v‖` ([Lar19, §5.4 (2)]), which is not left invariant. In terms of
the left trivialization `x = g⁻¹ v` it is `|v|_g = ‖g x‖`. For a `C¹` curve `γ` in `A^×`,

  `L(γ) = ∫ ‖γ̇(t)‖ dt`,

the length of `γ` as a curve in the Banach space `A`. Hence `‖h - g‖ ≤ d(g, h)`, and when the
segment from `g` to `h` consists of invertible elements, `d(g, h) = ‖h - g‖`: flat segments
are short ([Lar19, Remark 5.3]).

## Main definitions and results

* `UnitGroup.isCkCurve_of_contDiff`: a curve in `A^×` which is `C¹` in `A` is a `C¹` curve.
* `UnitGroup.flatFinsler`: the flat metric.
* `UnitGroup.flatFinsler_velocity`: `|γ̇(t)| = ‖(γ)'(t)‖`.
* `UnitGroup.ofReal_norm_val_sub_le_dist`: `‖h - g‖ ≤ d(g, h)`.
* `UnitGroup.dist_eq_of_segment`: `d(g, h) = ‖h - g‖` if the segment is in `A^×`.
* `UnitGroup.isLUniform_flatFinsler`, `UnitGroup.isRUniform_flatFinsler`: the flat metric is
  L-uniform and R-uniform with `L(g) = R(g) = ‖g‖` ([Lar19, §5.4]).

## Subtleties

* Curves are defined on all of `ℝ`, and the line through `g`, `h` leaves `A^×` in general. The
  segment is reparametrized by `t ↦ 1/2 + c arctan t`, whose range is a slightly larger open
  interval where the points of the line are still invertible.
* Uniqueness of the short paths for strictly convex norms ([Lar19, Remark 5.3]) is not
  formalized.
* The distance of the flat metric is not the restriction of the norm distance when the segment
  leaves `A^×`: only the inequality `‖h - g‖ ≤ d(g, h)` holds in general.

## References

* [Lar19] G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their
  homogeneous spaces*, Forum Math. 31 (2019), §5.4 and Remark 5.3.
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.UnitGroup

universe u

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- A curve in `A^×` which is `C¹` as a curve in `A` is a `C¹` curve of the manifold `A^×`. -/
theorem isCkCurve_of_contDiff {γ : ℝ → UnitGroup A} (h : ContDiff ℝ 1 fun t ↦ val (γ t)) :
    IsCkCurve A 1 γ := by
  refine ⟨(isOpenEmbedding_val A).continuous_iff.2 h.continuous, fun i ↦ ?_⟩
  obtain ⟨i, hi⟩ := i
  obtain rfl : i = chartAt A (1 : UnitGroup A) := hi
  exact (ContDiffOn.contDiffMBOn isOpen_univ
    (h.sub contDiff_const).contDiffOn).mono (subset_univ _)

variable (A) in
/-- **The flat metric** of `A^×`: `|v|_g = ‖v‖` ([Lar19, §5.4 (2)]), written with the left
trivialization `x = g⁻¹ v` as `‖g x‖`. -/
noncomputable def flatFinsler : FinslerMetric A (UnitGroup A) where
  toFun p := ‖val p.proj * MBLieGroup.leftTriv A p‖
  nonneg' _ := norm_nonneg _
  add_le' x v w := by
    change ‖val x * _‖ ≤ ‖val x * _‖ + ‖val x * _‖
    rw [MBLieGroup.leftTriv_add, mul_add]
    exact norm_add_le _ _
  smul_eq' x c hc v := by
    change ‖val x * _‖ = c * ‖val x * _‖
    rw [MBLieGroup.leftTriv_smul, mul_smul_comm, norm_smul, Real.norm_of_nonneg hc]
  continuous_fiber' x := by
    change Continuous fun v : A ↦
      ‖val x * MBLieGroup.leftTriv A (⟨x, v⟩ : TangentBundle A (UnitGroup A))‖
    exact continuous_norm.comp
      (continuous_const.mul (MBLieGroup.continuous_leftTriv_fiber (E := A) x))
  continuous' := continuous_norm.comp
    (((isOpenEmbedding_val A).continuous.comp
      (tangentBundleCore A (UnitGroup A)).continuous_proj).mul MBLieGroup.continuous_leftTriv)

theorem flatFinsler_apply (p : TangentBundle A (UnitGroup A)) :
    (flatFinsler A).toFun p = ‖val p.proj * MBLieGroup.leftTriv A p‖ :=
  rfl

/-- The derivative in `A` of a `C¹` curve of `A^×`. -/
theorem hasDerivAt_val_velocity {γ : ℝ → UnitGroup A} (hγ : IsCkCurve A 1 γ) (t : ℝ) :
    HasDerivAt (fun s ↦ val (γ s))
      (val (γ t) * MBLieGroup.leftTriv A (velocity A γ t)) t :=
  hasDerivAt_val (MBLieGroup.hasLogDerivAt_leftTriv_velocity hγ t)

/-- **The flat metric measures the derivative in `A`**: `|γ̇(t)| = ‖γ'(t)‖`. -/
theorem flatFinsler_velocity {γ : ℝ → UnitGroup A} (hγ : IsCkCurve A 1 γ) (t : ℝ) :
    (flatFinsler A).toFun (velocity A γ t) = ‖deriv (fun s ↦ val (γ s)) t‖ := by
  rw [(hasDerivAt_val_velocity hγ t).deriv, flatFinsler_apply]
  rfl

/-- `‖γ(b) - γ(a)‖ ≤ L(γ)` for the flat metric. -/
theorem norm_val_sub_le_length {γ : ℝ → UnitGroup A} (hγ : IsCkCurve A 1 γ) {a b : ℝ}
    (hab : a ≤ b) :
    ‖val (γ b) - val (γ a)‖ ≤ (flatFinsler A).toFinslerLengthStructure.length γ a b := by
  have hc : Continuous fun t ↦ val (γ t) * MBLieGroup.leftTriv A (velocity A γ t) :=
    ((isOpenEmbedding_val A).continuous.comp hγ.1).mul
      (MBLieGroup.continuous_leftTriv_velocity hγ)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ val (γ t))
    (a := a) (b := b) (fun t _ ↦ hasDerivAt_val_velocity hγ t) (hc.intervalIntegrable _ _)
  rw [← key]
  exact intervalIntegral.norm_integral_le_integral_norm hab

/-- `‖h - g‖ ≤ L` if `g`, `h` are joined by a piecewise `C¹` path of flat length `L`. -/
theorem norm_val_sub_le_of_reach {g h : UnitGroup A} {L : ℝ}
    (hr : (flatFinsler A).toFinslerLengthStructure.Reach g h L) : ‖val h - val g‖ ≤ L := by
  induction hr with
  | refl x => simp
  | @cons γ a b y L hγ hab hrest ih =>
    calc ‖val y - val (γ a)‖ = ‖(val (γ b) - val (γ a)) + (val y - val (γ b))‖ := by
          congr 1; abel
      _ ≤ ‖val (γ b) - val (γ a)‖ + ‖val y - val (γ b)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_val_sub_le_length hγ hab) ih

/-- **The norm distance is a lower bound for the flat distance**: `‖h - g‖ ≤ d(g, h)`. -/
theorem ofReal_norm_val_sub_le_dist (g h : UnitGroup A) :
    ENNReal.ofReal ‖val h - val g‖ ≤ (flatFinsler A).toFinslerLengthStructure.dist g h :=
  le_iInf fun L ↦ ENNReal.ofReal_le_ofReal (norm_val_sub_le_of_reach L.2)

/-- **Flat segments are short** ([Lar19, Remark 5.3]): if the segment from `g` to `h` consists
of invertible elements, then `d(g, h) = ‖h - g‖` for the flat metric. -/
theorem dist_eq_of_segment {g h : UnitGroup A}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (val g + t • (val h - val g))) :
    (flatFinsler A).toFinslerLengthStructure.dist g h = ENNReal.ofReal ‖val h - val g‖ := by
  refine le_antisymm ?_ (ofReal_norm_val_sub_le_dist g h)
  set d : A := val h - val g with hd
  -- the line is in `A^×` on a neighbourhood of `[0, 1]`
  have hSo : IsOpen {t : ℝ | IsUnit (val g + t • d)} :=
    ContinuousInverseAlgebra.isOpen_units.preimage (by fun_prop)
  obtain ⟨δ, hδ, hth⟩ := isCompact_Icc.exists_thickening_subset_open hSo hseg
  -- the reparametrization
  set c : ℝ := (1 + δ) / Real.pi with hc
  have hcpos : 0 < c := div_pos (by linarith) Real.pi_pos
  set φ : ℝ → ℝ := fun t ↦ 1 / 2 + c * Real.arctan t with hφ
  have hφd : ∀ t, HasDerivAt φ (c * (1 / (1 + t ^ 2))) t := fun t ↦
    ((Real.hasDerivAt_arctan t).const_mul c).const_add _
  have hφr : ∀ t, IsUnit (val g + φ t • d) := fun t ↦ by
    refine hth (Metric.mem_thickening_iff.2 ?_)
    have h1 : |c * Real.arctan t| < 1 / 2 + δ / 2 := by
      rw [abs_mul, abs_of_pos hcpos]
      have h2 : |Real.arctan t| < Real.pi / 2 :=
        abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
      calc c * |Real.arctan t| < c * (Real.pi / 2) := mul_lt_mul_of_pos_left h2 hcpos
        _ = 1 / 2 + δ / 2 := by rw [hc]; field_simp
    rw [abs_lt] at h1
    refine ⟨max 0 (min (φ t) 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    simp only [hφ]
    constructor
    · rcases le_total (1 / 2 + c * Real.arctan t) 0 with h0 | h0
      · rw [min_eq_left (h0.trans zero_le_one), max_eq_left h0]; linarith
      · rcases le_total (1 / 2 + c * Real.arctan t) 1 with h3 | h3
        · rw [min_eq_left h3, max_eq_right h0]; linarith
        · rw [min_eq_right h3, max_eq_right zero_le_one]; linarith
    · rcases le_total (1 / 2 + c * Real.arctan t) 0 with h0 | h0
      · rw [min_eq_left (h0.trans zero_le_one), max_eq_left h0]; linarith
      · rcases le_total (1 / 2 + c * Real.arctan t) 1 with h3 | h3
        · rw [min_eq_left h3, max_eq_right h0]; linarith
        · rw [min_eq_right h3, max_eq_right zero_le_one]; linarith
  -- the curve
  let γ : ℝ → UnitGroup A := fun t ↦ (hφr t).unit
  have hγv : ∀ t, val (γ t) = val g + φ t • d := fun t ↦ (hφr t).unit_spec
  have hγd : ∀ t, HasDerivAt (fun s ↦ val (γ s)) ((c * (1 / (1 + t ^ 2))) • d) t := fun t ↦ by
    have e : (fun s ↦ val (γ s)) = fun s ↦ val g + φ s • d := funext hγv
    rw [e]
    exact ((hφd t).smul_const d).const_add _
  have hγC : IsCkCurve A 1 γ := by
    refine isCkCurve_of_contDiff ?_
    have e : (fun s ↦ val (γ s)) = fun s ↦ val g + φ s • d := funext hγv
    rw [e]
    exact contDiff_const.add (((contDiff_const.add
      (contDiff_const.mul Real.contDiff_arctan)).of_le le_top).smul contDiff_const)
  -- the endpoints
  set b : ℝ := Real.tan (Real.pi / (2 * (1 + δ))) with hb
  have hx1 : 0 < Real.pi / (2 * (1 + δ)) := div_pos Real.pi_pos (by linarith)
  have hx2 : Real.pi / (2 * (1 + δ)) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  have hat : Real.arctan b = Real.pi / (2 * (1 + δ)) :=
    Real.arctan_tan (by linarith) hx2
  have hb0 : 0 ≤ b := (Real.tan_pos_of_pos_of_lt_pi_div_two hx1 hx2).le
  have hφb : φ b = 1 := by
    simp only [hφ, hat, hc]
    field_simp
    ring
  have hφa : φ (-b) = 0 := by
    simp only [hφ, Real.arctan_neg, hat, hc]
    field_simp
    ring
  have hγa : γ (-b) = g := (isOpenEmbedding_val A).injective (by rw [hγv, hφa, zero_smul, add_zero])
  have hγb : γ b = h := (isOpenEmbedding_val A).injective (by rw [hγv, hφb, one_smul, hd]; abel)
  -- its length
  have hlen : (flatFinsler A).toFinslerLengthStructure.length γ (-b) b = ‖d‖ := by
    have e : ∀ t, (flatFinsler A).toFun (velocity A γ t) = c * (1 / (1 + t ^ 2)) * ‖d‖ := by
      intro t
      rw [flatFinsler_velocity hγC, (hγd t).deriv, norm_smul, Real.norm_of_nonneg]
      positivity
    change ∫ t in (-b)..b, (flatFinsler A).toFun (velocity A γ t) = ‖d‖
    simp only [e]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hφd t) (Continuous.intervalIntegrable (continuous_const.mul (continuous_const.div
        (by fun_prop) fun t ↦ by positivity)) _ _), hφb, hφa, sub_zero,
      one_mul]
  have key := (flatFinsler A).toFinslerLengthStructure.dist_le hγC (show -b ≤ b by linarith)
  rwa [hγa, hγb, hlen] at key

/-! ### The flat metric is L-uniform and R-uniform -/

/-- `|g v|_{g h} = ‖g v‖`: the flat metric after a left translation. -/
theorem flatFinsler_tangentMap_mul_left (g : UnitGroup A) (p : TangentBundle A (UnitGroup A)) :
    (flatFinsler A).toFun (tangentMap A A (fun k ↦ g * k) p) =
      ‖val g * (val p.proj * MBLieGroup.leftTriv A p)‖ := by
  rw [flatFinsler_apply, MBLieGroup.leftTriv_tangentMap_mul_left, tangentMap_proj, val_mul,
    mul_assoc]

/-- `|v g|_{h g} = ‖v g‖`: the flat metric after a right translation. -/
theorem flatFinsler_tangentMap_mul_right (g : UnitGroup A)
    (p : TangentBundle A (UnitGroup A)) :
    (flatFinsler A).toFun (tangentMap A A (fun k ↦ k * g) p) =
      ‖val p.proj * MBLieGroup.leftTriv A p * val g‖ := by
  rw [flatFinsler_apply, MBLieGroup.leftTriv_tangentMap_mul_right, tangentMap_proj, val_mul]
  have h := Ad_apply g⁻¹ (MBLieGroup.LieAlg.toModel.symm (MBLieGroup.leftTriv A p))
  rw [inv_inv] at h
  change ‖val p.proj * val g * MBLieGroup.LieAlg.toModel (MBLieGroup.Ad A g⁻¹
    ((MBLieGroup.LieAlg.toModel (E := A) (G := UnitGroup A)).symm (MBLieGroup.leftTriv A p)))‖ = _
  rw [h]
  change ‖val p.proj * val g * (val g⁻¹ * MBLieGroup.leftTriv A p * val g)‖ = _
  congr 1
  have e : val g * val g⁻¹ = 1 := by rw [← val_mul, mul_inv_cancel, val_one]
  calc val p.proj * val g * (val g⁻¹ * MBLieGroup.leftTriv A p * val g)
      = val p.proj * (val g * val g⁻¹) * MBLieGroup.leftTriv A p * val g := by
        simp only [mul_assoc]
    _ = _ := by rw [e, mul_one]

variable [NormOneClass A]

/-- **The flat metric is L-uniform** with `L(g) = ‖g‖` ([Lar19, §5.4]). -/
theorem isLUniform_flatFinsler :
    MBLieGroup.IsLUniform (flatFinsler A) (fun g ↦ ‖val g‖) where
  upperSemicontinuous := (isOpenEmbedding_val A).continuous.norm.upperSemicontinuous
  map_one := by simp [val_one]
  le g p := by
    rw [flatFinsler_tangentMap_mul_left, flatFinsler_apply]
    exact norm_mul_le _ _

/-- **The flat metric is R-uniform** with `R(g) = ‖g‖` ([Lar19, §5.4]). -/
theorem isRUniform_flatFinsler :
    MBLieGroup.IsRUniform (flatFinsler A) (fun g ↦ ‖val g‖) where
  upperSemicontinuous := (isOpenEmbedding_val A).continuous.norm.upperSemicontinuous
  map_one := by simp [val_one]
  le g p := by
    rw [flatFinsler_tangentMap_mul_right, flatFinsler_apply, mul_comm ‖val g‖]
    exact norm_mul_le _ _

end LocallyConvex.LieGroups.UnitGroup
