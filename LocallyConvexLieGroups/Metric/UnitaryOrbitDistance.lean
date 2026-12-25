/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.PositiveConeMetric
public import LocallyConvexLieGroups.Metric.UnitaryOrbitMetric
public import LocallyConvexAnalysis.Calculus.MBFrechetFinite

/-!
# Curves of the quotients `U(A) / Z(s)` and `A^× / U(A)`, measured in `A`

Let `A` be a unital C⋆-algebra. The speed formulas of `Metric/UnitaryOrbitMetric.lean` and
`Metric/PositiveConeMetric.lean` are stated for curves `π ∘ g` with `g` a `C¹` curve of the
group. Since `C¹` curves of the quotient lift locally ([Lar19, Remark 3.2]), they hold for every
`C¹` curve `q` of the quotient, in terms of its image `p` in `A`:

* in `U(A) / Z(s)`, `s` a symmetry, with `p = u s u*`: the speed of `q` is `(1/2) ‖p'‖`;
* in `A^× / U(A)`, with `p = g g*`: the speed of `q` is `(1/2) ‖p^{-1/2} p' p^{-1/2}‖`
  ([Lar19, Theorem 5.5, (5.5)]).

For the orbit, the length of `q` for the quotient metric is half of the length of `p` in `A`,
and therefore the quotient distance is bounded below by half of the norm distance of `A`:

`(1/2) ‖p₁ - p₀‖ ≤ d(q₀, q₁)`.

## Main results

* `contDiff_of_isCkCurve`: a `C¹` curve of a Banach space, in the sense of manifolds, is
  Fréchet `C¹`.
* `UnitaryGroup.quotientMetric_velocity_eq`, `UnitaryGroup.length_quotientMetric_eq`.
* `UnitaryGroup.norm_orbitMap_sub_le_length`, `UnitaryGroup.ofReal_norm_orbitMap_sub_le_dist`.
* `UnitGroup.quotientMetric_velocity_eq`.

## Subtleties

* Operator norm only.
* The bound `(1/2) ‖p₁ - p₀‖ ≤ d(q₀, q₁)` compares the quotient distance with the distance of
  the ambient space `A` (the chord), not with the infimum of the lengths in `A` of the curves
  of the orbit; that the quotient distance is half of the latter follows from the formula for
  the length, but it is not stated, since the orbit is not given a length structure of its own.
* No analogous lower bound is given for the cone: there the metric is not the restriction of
  the norm of `A`.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [H. Porta, L. Recht, *Minimality of geodesics in Grassmann manifolds*][PR87]
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups

universe u

/-- A `C¹` curve of a Banach space, in the sense of manifolds, is Fréchet `C¹`. -/
theorem contDiff_of_isCkCurve {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] {c : ℝ → B}
    (hc : IsCkCurve B 1 c) : ContDiff ℝ 1 c := by
  have h : ContDiffMBOn 1 c univ := by
    have h1 := hc.2 ⟨chartAt B (0 : B), chart_mem_atlas B (0 : B)⟩
    simpa using h1
  have h2 := h.contDiffOn_of_finiteDimensional isOpen_univ
  exact contDiffOn_univ.1 (by exact_mod_cast h2)

namespace UnitaryGroup

variable {A : Type u} [CStarAlgebra A] {F : Type u} [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
  [T2Space F]

/-- The image in `A` of a `C¹` curve of `U(A) / Z(s)` is `C¹`. -/
theorem contDiff_orbitMap_comp (s₀ : UnitaryGroup A) {V : Set F} {s : F → UnitaryGroup A}
    {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    {q : ℝ → hS.Space} (hq : IsCkCurve F 1 q) : ContDiff ℝ 1 fun r ↦ orbitMap s₀ (q r) :=
  contDiff_of_isCkCurve (hq.comp (smoothMBM_orbitMap s₀ hS 1))

/-- **The speed of a `C¹` curve of `U(A) / Z(s)`** for the quotient metric of the operator norm
is half of the norm of the derivative of its image in `A`. -/
theorem quotientMetric_velocity_eq {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1) {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    {q : ℝ → hS.Space} (hq : IsCkCurve F 1 q) (t : ℝ) :
    (hS.quotientMetric (isAdInvariant.isAdInvariantOn
      (K := Subgroup.centralizer {s₀}))).toFun (velocity F q t) =
      (1 / 2 : ℝ) * ‖deriv (fun r ↦ orbitMap s₀ (q r)) t‖ := by
  obtain ⟨Λ, hΛ, hev⟩ := MBLieGroup.exists_lift_of_sections hS.hasLocalSections hq t
  have hd : HasDerivAt (fun r ↦ orbitMap s₀ (q r)) (deriv (fun r ↦ orbitMap s₀ (q r)) t) t :=
    (((contDiff_orbitMap_comp s₀ hS hq).differentiable (by norm_num)) t).hasDerivAt
  have hd' : HasDerivAt (fun r ↦ orbitMap s₀ (hS.proj (Λ r)))
      (deriv (fun r ↦ orbitMap s₀ (q r)) t) t :=
    hd.congr_of_eventuallyEq
      (hev.mono fun r hr ↦ congrArg (fun x : hS.Space ↦ orbitMap s₀ x) hr)
  have hgerm : q =ᶠ[𝓝 t] hS.proj ∘ Λ := hev.mono fun r hr ↦ hr.symm
  rw [velocity_congr hgerm]
  exact quotientMetric_velocity_proj_orbitMap hs hS hΛ t hd'

/-- **The length of a `C¹` curve of `U(A) / Z(s)`** for the quotient metric is half of the
length of its image in `A`. -/
theorem length_quotientMetric_eq {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1) {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    {q : ℝ → hS.Space} (hq : IsCkCurve F 1 q) (a b : ℝ) :
    (hS.quotientMetric (isAdInvariant.isAdInvariantOn
      (K := Subgroup.centralizer {s₀}))).length q a b =
      (1 / 2 : ℝ) * ∫ t in a..b, ‖deriv (fun r ↦ orbitMap s₀ (q r)) t‖ := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ quotientMetric_velocity_eq hs hS hq t

/-- `‖p_b - p_a‖ ≤ 2 L(q)` for a `C¹` curve `q` of `U(A) / Z(s)` with image `p` in `A`. -/
theorem norm_orbitMap_sub_le_length {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1) {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    {q : ℝ → hS.Space} (hq : IsCkCurve F 1 q) {a b : ℝ} (hab : a ≤ b) :
    ‖orbitMap s₀ (q b) - orbitMap s₀ (q a)‖ ≤
      2 * (hS.quotientMetric (isAdInvariant.isAdInvariantOn
        (K := Subgroup.centralizer {s₀}))).length q a b := by
  have hp := contDiff_orbitMap_comp s₀ hS hq
  have hc : Continuous (deriv fun r ↦ orbitMap s₀ (q r)) := hp.continuous_deriv (by norm_num)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r ↦ orbitMap s₀ (q r)) (a := a) (b := b)
    (fun t _ ↦ ((hp.differentiable (by norm_num)) t).hasDerivAt) (hc.intervalIntegrable _ _)
  rw [length_quotientMetric_eq hs hS hq a b, ← mul_assoc]
  norm_num
  rw [← key]
  exact intervalIntegral.norm_integral_le_integral_norm hab

/-- `‖ι(y) - ι(x)‖ ≤ 2 L` if `x`, `y` are joined by a piecewise `C¹` path of length `L` for
the quotient metric of `U(A) / Z(s)`. -/
theorem norm_orbitMap_sub_le_of_reach {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1) {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    {x y : hS.Space} {L : ℝ}
    (hr : (hS.quotientMetric (isAdInvariant.isAdInvariantOn
      (K := Subgroup.centralizer {s₀}))).Reach x y L) :
    ‖orbitMap s₀ y - orbitMap s₀ x‖ ≤ 2 * L := by
  induction hr with
  | refl x => simp
  | @cons γ a b y L hγ hab hrest ih =>
    calc ‖orbitMap s₀ y - orbitMap s₀ (γ a)‖
        = ‖(orbitMap s₀ (γ b) - orbitMap s₀ (γ a)) + (orbitMap s₀ y - orbitMap s₀ (γ b))‖ := by
          congr 1; abel
      _ ≤ ‖orbitMap s₀ (γ b) - orbitMap s₀ (γ a)‖ + ‖orbitMap s₀ y - orbitMap s₀ (γ b)‖ :=
          norm_add_le _ _
      _ ≤ _ := by
          rw [mul_add]
          exact add_le_add (norm_orbitMap_sub_le_length hs hS hγ hab) ih

/-- **The quotient distance of the unitary orbit dominates half of the norm distance**:
`(1/2) ‖u s u* - v s v*‖ ≤ d(u Z(s), v Z(s))`. -/
theorem ofReal_norm_orbitMap_sub_le_dist {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1) {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    (x y : hS.Space) :
    ENNReal.ofReal ((1 / 2 : ℝ) * ‖orbitMap s₀ y - orbitMap s₀ x‖) ≤
      (hS.quotientMetric (isAdInvariant.isAdInvariantOn
        (K := Subgroup.centralizer {s₀}))).dist x y :=
  le_iInf fun L ↦ ENNReal.ofReal_le_ofReal (by
    have h := norm_orbitMap_sub_le_of_reach hs hS L.2
    linarith)

/-- **A lower bound of the distance along the curves `t ↦ π(u e^{tX})`**: for `X` anticommuting
with `s` and `‖X‖ ≤ π/2`, `sin ‖X‖ ≤ d(π(u), π(u e^X))`. With `dist_proj_mul_exp_le`,
`sin ‖X‖ ≤ d(π(u), π(u e^X)) ≤ ‖X‖`. -/
theorem ofReal_sin_norm_le_dist_proj_mul_exp {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1)
    {V : Set F} {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    (g : UnitaryGroup A) {X : skewAdjoint.submodule ℝ A}
    (hX : val s₀ * X * star (val s₀) = -(X : A)) (hπ : ‖X‖ ≤ Real.pi / 2) :
    ENNReal.ofReal (Real.sin ‖X‖) ≤
      (hS.quotientMetric (isAdInvariant.isAdInvariantOn
        (K := Subgroup.centralizer {s₀}))).dist (hS.proj g) (hS.proj (g * exp X)) := by
  have key := ofReal_norm_orbitMap_sub_le_dist hs hS (hS.proj g) (hS.proj (g * exp X))
  have e0 : orbitMap s₀ (hS.proj g) = val g * val s₀ * star (val g) := rfl
  have hn : ‖(2 : ℝ) • X‖ ≤ Real.pi := by
    rw [norm_smul, Real.norm_ofNat]
    linarith
  have e1 : val g * NormedSpace.exp ((2 : ℝ) • (X : A)) * val s₀ * star (val g) -
      val g * val s₀ * star (val g) =
      val g * ((val (exp ((2 : ℝ) • X)) - 1) * val s₀) * star (val g) := by
    rw [val_exp]
    push_cast
    noncomm_ring
  have e2 : ‖val g * ((val (exp ((2 : ℝ) • X)) - 1) * val s₀) * star (val g)‖ =
      2 * Real.sin ‖X‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (val_mem g)),
      CStarRing.norm_mem_unitary_mul _ (val_mem g),
      CStarRing.norm_mul_mem_unitary _ (val_mem s₀), norm_val_exp_sub_one_eq hn, norm_smul,
      Real.norm_ofNat]
    congr 2
    ring
  rw [orbitMap_proj_mul_exp hS g hX, e0, e1, e2] at key
  refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) key
  ring

/-- **On the unitary orbit of a symmetry, the quotient distance induces the norm topology**:
`u_i s u_i* → u s u*` in norm if and only if `d(u Z(s), u_i Z(s)) → 0`. -/
theorem tendsto_orbitMap_iff_dist_tendsto_zero {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1)
    {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    {ι : Type*} {l : Filter ι} {y : ι → hS.Space} {x : hS.Space} :
    Filter.Tendsto (fun i ↦ orbitMap s₀ (y i)) l (nhds (orbitMap s₀ x)) ↔ Filter.Tendsto
      (fun i ↦ (hS.quotientMetric (isAdInvariant.isAdInvariantOn
        (K := Subgroup.centralizer {s₀}))).dist x (y i)) l (nhds 0) := by
  rw [← tendsto_iff_dist_tendsto_zero hS]
  exact (isEmbedding_orbitMap hs).isInducing.tendsto_nhds_iff.symm


end UnitaryGroup

namespace UnitGroup

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {F : Type u}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]

omit [PartialOrder A] [StarOrderedRing A] in
/-- The image in `A` of a `C¹` curve of `A^× / U(A)` is `C¹`. -/
theorem contDiff_coneMap_comp {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    {q : ℝ → hS.Space} (hq : IsCkCurve F 1 q) : ContDiff ℝ 1 fun r ↦ coneMap (A := A) (q r) :=
  contDiff_of_isCkCurve (hq.comp (smoothMBM_coneMap hS 1))

/-- **[Lar19, Theorem 5.5, (5.5)]** for the uniform norm, on every `C¹` curve `q` of
`A^× / U(A)`: with `p` the corresponding curve of positive invertible elements, the speed of
`q` for the quotient metric is `(1/2) ‖p^{-1/2} p' p^{-1/2}‖`. -/
theorem quotientMetric_velocity_eq {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    {q : ℝ → hS.Space} (hq : IsCkCurve F 1 q) (t : ℝ) :
    (hS.quotientMetric isAdInvariantOn_unitary).toFun (velocity F q t) =
      (1 / 2 : ℝ) * ‖Ring.inverse (CFC.sqrt (coneMap (A := A) (q t))) *
        deriv (fun r ↦ coneMap (A := A) (q r)) t *
        Ring.inverse (CFC.sqrt (coneMap (A := A) (q t)))‖ := by
  obtain ⟨Λ, hΛ, hev⟩ := MBLieGroup.exists_lift_of_sections hS.hasLocalSections hq t
  have hd : HasDerivAt (fun r ↦ coneMap (A := A) (q r))
      (deriv (fun r ↦ coneMap (A := A) (q r)) t) t :=
    (((contDiff_coneMap_comp hS hq).differentiable (by norm_num)) t).hasDerivAt
  have hd' : HasDerivAt (fun r ↦ val (Λ r) * star (val (Λ r)))
      (deriv (fun r ↦ coneMap (A := A) (q r)) t) t :=
    hd.congr_of_eventuallyEq
      (hev.mono fun r hr ↦ congrArg (fun x : hS.Space ↦ coneMap (A := A) x) hr)
  have hgerm : q =ᶠ[𝓝 t] hS.proj ∘ Λ := hev.mono fun r hr ↦ hr.symm
  have ht : coneMap (A := A) (q t) = val (Λ t) * star (val (Λ t)) := by
    exact (congrArg (fun x : hS.Space ↦ coneMap (A := A) x) hev.self_of_nhds).symm
  rw [velocity_congr hgerm, ht]
  exact quotientMetric_velocity_proj_eq hS hΛ t hd'

end UnitGroup

end LocallyConvex.LieGroups
