/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitaryBall

/-!
# Unitary groups of Banach `*`-algebras with a symmetric norm

Let `B` be a real Banach `*`-algebra, with unitary group `U(B)` and exponential function
`X ↦ e^X` on the skew-adjoint elements `𝔲(B)`. The norm of `B` need not be a C⋆-norm: the case
of interest is `B = ℝ 1 + I` for a symmetrically normed ideal `I` of compact operators, with the
norm of `I` ([Lar19, §5.3]; `Metric/UnitaryIdeal.lean`).

The hypotheses of [Lar19, Theorem 4.11] hold in `U(B)` with the norm of `B` and `R = π` as soon
as the exponential function is injective on the ball of radius `π` of `𝔲(B)` and `e^X + 1` is
invertible there (`UnitaryGroup.IsPiBall`). Both follow from an injective `*`-homomorphism
`j : B → A` into a C⋆-algebra with `‖j b‖ ≤ ‖b‖` and `B` inverse closed in `A`
(`UnitaryGroup.isPiBall_of_starAlgHom`).

## Main definitions

* `UnitaryGroup.IsPiBall B`: the two hypotheses on the ball of radius `π`.
* `UnitaryGroup.IsPiBall.expChart`, `UnitaryGroup.IsPiBall.log`: the exponential function in
  the chart at `1` as a partial homeomorphism, and the logarithm.

## Main results

* `UnitaryGroup.IsPiBall.isExpBall`: `IsExpBall` for `U(B)` with the norm of `B` and `R = π`.
* `UnitaryGroup.IsPiBall.dist_one_exp`: if the norm is invariant under unitary conjugation,
  `d(1, e^X) = ‖X‖` for `‖X‖ < π`.
* `UnitaryGroup.isPiBall_of_starAlgHom`: the criterion with a C⋆-algebra.

## Implementation notes

* No functional calculus is available in `B`. The logarithm is the inverse of the exponential
  function, which is an open embedding of the ball: it is injective by hypothesis, and a local
  diffeomorphism by `UnitaryGroup.exists_hasFDerivAt_chart_exp_of_isUnit`, since the Bernoulli
  series of `ad X` converges for `‖X‖ < π` in any Banach algebra.
* The radius `π` is the one of the norm of `B`. For a norm which dominates the operator norm
  it is not optimal: in the unitary groups of symmetrically normed ideals every element is
  reached by a short one-parameter group ([Lar19, §5.3.1], which refers to Andruchow–Larotonda,
  J. Funct. Anal. 255 (2008), for the `p`-Schatten norms with `p ≥ 2`, and to
  Antezana–Larotonda–Varela, Comm. Math. Phys. 328 (2014), for all symmetric norms). This is
  not formalized.

## References

* [Lar19] G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their
  homogeneous spaces*, Forum Math. 31 (2019), Theorem 4.11 and §5.3.1.
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u v

namespace UnitaryGroup

open Cayley

section Banach

variable {B : Type u} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [StarRing B]
  [StarModule ℝ B] [ContinuousStar B]

local instance : CompleteSpace (skewAdjoint.submodule ℝ B) :=
  isClosed_skewAdjoint.completeSpace_coe

omit [ContinuousStar B] in
/-- `e^X + 1` invertible means that `e^X` is in the domain of the chart at `1`. -/
theorem mem_chartAt_one_source_of_isUnit {u : UnitaryGroup B} (hu : IsUnit (val u + 1)) :
    u ∈ (chartAt (skewAdjoint.submodule ℝ B) (1 : UnitaryGroup B)).source := by
  change val u ∈ (chart (1 : (unitary B : Set B))).source
  refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
  change IsUnit (star (1 : B) * val u + 1)
  rwa [star_one, one_mul]

/-- The hypotheses on the ball of radius `π` of `𝔲(B)`: the exponential function is injective
there, and `e^X + 1` is invertible. -/
structure IsPiBall (B : Type u) [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    [StarRing B] [StarModule ℝ B] [ContinuousStar B] : Prop where
  injOn : InjOn (exp (A := B)) {X | ‖X‖ < Real.pi}
  isUnit : ∀ X : skewAdjoint.submodule ℝ B, ‖X‖ < Real.pi →
    IsUnit (NormedSpace.exp (X : B) + 1)

variable (h : IsPiBall B)

include h in
/-- `e^X` is in the domain of the chart at `1` for `‖X‖ < π`. -/
theorem IsPiBall.exp_mem_source {X : skewAdjoint.submodule ℝ B} (hX : ‖X‖ < Real.pi) :
    exp X ∈ (chartAt (skewAdjoint.submodule ℝ B) (1 : UnitaryGroup B)).source :=
  mem_chartAt_one_source_of_isUnit (h.isUnit X hX)

include h in
/-- The exponential function read in the chart at `1` is injective on the ball of radius `π`. -/
theorem IsPiBall.injOn_chart_exp :
    InjOn (fun X ↦ chartAt (skewAdjoint.submodule ℝ B) (1 : UnitaryGroup B) (exp X))
      {X | ‖X‖ < Real.pi} := fun _ hX _ hY hXY ↦
  h.injOn hX hY ((chartAt (skewAdjoint.submodule ℝ B) (1 : UnitaryGroup B)).injOn
    (h.exp_mem_source hX) (h.exp_mem_source hY) hXY)

/-- The exponential function of `U(B)` is continuous. -/
theorem continuous_exp' : Continuous (exp (A := B)) :=
  ((UnitGroup.contDiff_exp 0).continuous.comp continuous_subtype_val).subtype_mk _

/-- The exponential function read in the chart at `1`, as a partial homeomorphism defined on the
ball of radius `π`. -/
def IsPiBall.expChart :
    OpenPartialHomeomorph (skewAdjoint.submodule ℝ B) (skewAdjoint.submodule ℝ B) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (h.injOn_chart_exp.toPartialEquiv _ _)
    ((chartAt (skewAdjoint.submodule ℝ B) (1 : UnitaryGroup B)).continuousOn.comp
      continuous_exp'.continuousOn fun _ hX ↦ h.exp_mem_source hX)
    (by
      refine isOpenMap_iff_nhds_le.2 fun X ↦ ?_
      obtain ⟨f₀', hD, hC⟩ := exists_hasFDerivAt_chart_exp_of_isUnit X.2 (h.isUnit X X.2)
      have hs := (hC 1).hasStrictFDerivAt' hD (by norm_num)
      have hopen : IsOpen {X : skewAdjoint.submodule ℝ B | ‖X‖ < Real.pi} :=
        isOpen_lt continuous_norm continuous_const
      have hm := hs.map_nhds_eq_of_equiv
      rw [← map_nhds_subtype_coe_eq_nhds X.2 (hopen.mem_nhds X.2), Filter.map_map] at hm
      exact hm.ge)
    (isOpen_lt continuous_norm continuous_const)

/-- The formula for `expChart`. -/
theorem IsPiBall.expChart_apply (X : skewAdjoint.submodule ℝ B) :
    h.expChart X = chartAt (skewAdjoint.submodule ℝ B) (1 : UnitaryGroup B) (exp X) := rfl

/-- The domain of `expChart` is the ball of radius `π`. -/
theorem IsPiBall.expChart_source : h.expChart.source = {X | ‖X‖ < Real.pi} := rfl

/-- The logarithm on `exp({‖X‖ < π})` (junk elsewhere). -/
def IsPiBall.log (u : UnitaryGroup B) : skewAdjoint.submodule ℝ B :=
  h.expChart.symm (chartAt (skewAdjoint.submodule ℝ B) (1 : UnitaryGroup B) u)

/-- `log (e^X) = X` for `‖X‖ < π`. -/
theorem IsPiBall.log_exp {X : skewAdjoint.submodule ℝ B} (hX : ‖X‖ < Real.pi) :
    h.log (exp X) = X :=
  h.expChart.left_inv hX

/-- `exp({‖X‖ < π})`, in terms of the chart at `1`. -/
theorem IsPiBall.image_exp_ball :
    exp '' {X : skewAdjoint.submodule ℝ B | ‖X‖ < Real.pi} =
      (chartAt (skewAdjoint.submodule ℝ B) (1 : UnitaryGroup B)).source ∩
        chartAt (skewAdjoint.submodule ℝ B) (1 : UnitaryGroup B) ⁻¹' h.expChart.target := by
  ext u
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨h.exp_mem_source hX, h.expChart.map_source hX⟩
  · rintro ⟨hu, hu'⟩
    have hX := h.expChart.map_target hu'
    refine ⟨_, hX, ?_⟩
    refine (chartAt (skewAdjoint.submodule ℝ B) (1 : UnitaryGroup B)).injOn
      (h.exp_mem_source hX) hu ?_
    exact h.expChart.right_inv hu'

include h in
/-- `exp({‖X‖ < π})` is open in `U(B)`. -/
theorem IsPiBall.isOpen_image_exp_ball :
    IsOpen (exp '' {X : skewAdjoint.submodule ℝ B | ‖X‖ < Real.pi}) := by
  rw [h.image_exp_ball]
  exact (chartAt (skewAdjoint.submodule ℝ B) (1 : UnitaryGroup B)).isOpen_inter_preimage
    h.expChart.open_target

/-- The inverse of the exponential function in the chart at `1` is smooth, by the inverse
function theorem. -/
theorem IsPiBall.contDiffOn_expChart_symm (n : ℕ) :
    ContDiffOn ℝ n h.expChart.symm h.expChart.target := fun z hz ↦ by
  have hX : ‖h.expChart.symm z‖ < Real.pi := h.expChart.map_target hz
  obtain ⟨f₀', hD, hC⟩ := exists_hasFDerivAt_chart_exp_of_isUnit hX (h.isUnit _ hX)
  exact (h.expChart.contDiffAt_symm (n := n) (f₀' := f₀') hz hD (hC n)).contDiffWithinAt

/-- `C¹` curves in `exp({‖X‖ < π})` have `C¹` logarithms. -/
theorem IsPiBall.contDiffMBOn_log_comp (γ : ℝ → UnitaryGroup B)
    (hγ : IsCkCurve (skewAdjoint.submodule ℝ B) 1 γ) :
    ContDiffMBOn 1 (fun t ↦ h.log (γ t))
      (γ ⁻¹' (exp '' {X : skewAdjoint.submodule ℝ B | ‖X‖ < Real.pi})) := by
  set ψ := chartAt (skewAdjoint.submodule ℝ B) (1 : UnitaryGroup B)
  have hU : IsOpen (γ ⁻¹' (exp '' {X : skewAdjoint.submodule ℝ B | ‖X‖ < Real.pi})) :=
    h.isOpen_image_exp_ball.preimage hγ.1
  have hL := ContDiffOn.contDiffMBOn h.expChart.open_target (h.contDiffOn_expChart_symm 1)
  have hψγ : ContDiffMBOn 1 (ψ ∘ γ)
      (γ ⁻¹' (exp '' {X : skewAdjoint.submodule ℝ B | ‖X‖ < Real.pi})) :=
    (hγ.2 ⟨ψ, chart_mem_atlas _ _⟩).mono (preimage_mono fun u hu ↦ by
      rw [h.image_exp_ball] at hu
      exact hu.1)
  exact ContDiffMBOn.comp hU h.expChart.open_target hL hψγ fun t ht ↦ by
    have ht' : γ t ∈ exp '' {X : skewAdjoint.submodule ℝ B | ‖X‖ < Real.pi} := ht
    rw [h.image_exp_ball] at ht'
    exact ht'.2

/-- **The hypotheses of [Lar19, Theorem 4.11] hold in `U(B)` with the norm of `B` and
`R = π`**, if the exponential function is injective on the ball of radius `π` and `e^X + 1` is
invertible there. -/
theorem IsPiBall.isExpBall :
    MBLieGroup.IsExpBall (skewAdjoint.submodule ℝ B) (MBLieGroup.normFinsler _) exp h.log
      Real.pi :=
  isExp_exp.isExpBall_of_norm_le Real.pi_pos h.isOpen_image_exp_ball
    (fun _ hX ↦ h.log_exp hX) h.contDiffMBOn_log_comp
    (fun _ hr ↦ ⟨_, fun _ hw Y ↦ norm_le_dexp hr hw Y⟩)

/-- The norm of `𝔲(B)` is `Ad`-invariant if `‖u X u*‖ = ‖X‖` for `u` unitary and `X`
skew-adjoint. -/
theorem isAdInvariant_of_norm_conj
    (hAd : ∀ (u : UnitaryGroup B) (X : skewAdjoint.submodule ℝ B),
      ‖val u * (X : B) * star (val u)‖ = ‖(X : B)‖) :
    MBLieGroup.IsAdInvariant (UnitaryGroup B)
      (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ B)) :=
  fun g X ↦ by
    change ‖((MBLieGroup.LieAlg.toModel (MBLieGroup.Ad (skewAdjoint.submodule ℝ B) g X) :
      skewAdjoint.submodule ℝ B) : B)‖ = ‖(X : B)‖
    rw [coe_Ad, hAd]

include h in
/-- **One-parameter groups are short in `U(B)`** ([Lar19, Theorem 4.11(2), §5.3.1]): if the norm
of `B` is invariant under unitary conjugation, then `d(1, e^X) = ‖X‖` for `‖X‖ < π`. -/
theorem IsPiBall.dist_one_exp
    (hAd : ∀ (u : UnitaryGroup B) (X : skewAdjoint.submodule ℝ B),
      ‖val u * (X : B) * star (val u)‖ = ‖(X : B)‖)
    {X : skewAdjoint.submodule ℝ B} (hX : ‖X‖ < Real.pi) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ B))).dist 1 (exp X) =
      ENNReal.ofReal ‖X‖ :=
  (IsPiBall.isExpBall h).dist_exp isExp_exp (isAdInvariant_of_norm_conj hAd) hX

end Banach

/-! ### Banach `*`-algebras of elements of a C⋆-algebra -/

section CStar

variable {B : Type u} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [StarRing B]
  [StarModule ℝ B] [ContinuousStar B] {A : Type v} [CStarAlgebra A]

/-- **The ball of radius `π` for a stronger norm.** Let `j : B → A` be an injective
`*`-homomorphism into a C⋆-algebra with `‖j b‖ ≤ ‖b‖`, such that `b` is invertible in `B`
whenever `j b` is invertible in `A`. Then the exponential function of `U(B)` is injective on the
ball of radius `π` of `𝔲(B)`, and `e^X + 1` is invertible there. -/
theorem isPiBall_of_starAlgHom (j : B →⋆ₐ[ℝ] A) (hj : Function.Injective j)
    (hnorm : ∀ b, ‖j b‖ ≤ ‖b‖) (hunit : ∀ b, IsUnit (j b) → IsUnit b) : IsPiBall B := by
  have hc : Continuous j := AddMonoidHomClass.continuous_of_bound j 1 fun b ↦ by
    simpa using hnorm b
  let jS : skewAdjoint.submodule ℝ B → skewAdjoint.submodule ℝ A := fun X ↦
    ⟨j (X : B), by
      change star (j (X : B)) = -j (X : B)
      rw [← map_star, skewAdjoint.mem_iff.mp X.2, map_neg]⟩
  have hjS : ∀ X, ‖jS X‖ ≤ ‖X‖ := fun X ↦ hnorm (X : B)
  have hexp : ∀ X : skewAdjoint.submodule ℝ B,
      j (NormedSpace.exp (X : B)) = val (exp (jS X)) := fun X ↦ by
    let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    exact NormedSpace.map_exp j hc (X : B)
  refine ⟨fun X hX Y hY hXY ↦ ?_, fun X hX ↦ hunit _ ?_⟩
  · have h1 : exp (jS X) = exp (jS Y) := by
      apply Subtype.ext
      change val (exp (jS X)) = val (exp (jS Y))
      rw [← hexp, ← hexp]
      exact congrArg (fun u : UnitaryGroup B ↦ j (val u)) hXY
    have h2 : jS X = jS Y := by
      rw [← log_exp ((hjS X).trans_lt hX), h1, log_exp ((hjS Y).trans_lt hY)]
    exact Subtype.ext (hj (congrArg Subtype.val h2))
  · rw [map_add, map_one, hexp]
    exact isUnit_add_one (norm_exp_sub_one ((hjS X).trans_lt hX))

end CStar

end UnitaryGroup

end LocallyConvex.LieGroups
