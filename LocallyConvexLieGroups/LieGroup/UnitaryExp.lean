/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.Unitary
public import LocallyConvexLieGroups.Exponential.Basic

/-!
# The exponential function of the unitary group

For a Banach `*`-algebra `A`, the exponential series maps the skew-adjoint elements `𝔲(A)` into
the unitary group `U(A)`, and `UnitaryGroup.exp : 𝔲(A) → U(A)` is an exponential function of the
Lie group `U(A)` (`UnitaryGroup.isExp_exp`). The normalization `d(φ ∘ exp)(0) = id` holds because
the chart at `1` is the Cayley transform scaled by `2`, whose derivative at `1` is the identity.
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u

/-- A map into a submodule has a directional derivative as soon as its composition with the
inclusion has one, with value in the submodule. -/
theorem hasDirDerivAt_of_coe {X : Type*} [AddCommGroup X] [Module ℝ X] {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {S : Submodule ℝ F} {f : X → S} {x h : X}
    {y : S} (hf : HasDirDerivAt (fun z ↦ (f z : F)) x h y) : HasDirDerivAt f x h y := by
  unfold HasDirDerivAt at *
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  simpa [Function.comp_def] using hf

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [StarModule ℝ A] [ContinuousStar A]

namespace UnitaryGroup

open Cayley

omit [StarModule ℝ A] in
/-- The exponential of a skew-adjoint element is unitary. -/
theorem exp_mem_unitary {x : A} (hx : x ∈ skewAdjoint A) : NormedSpace.exp x ∈ unitary A := by
  rw [Unitary.mem_iff, NormedSpace.star_exp, skewAdjoint.mem_iff.mp hx,
    ← UnitGroup.exp_add' (Commute.refl x).neg_left, ← UnitGroup.exp_add' (Commute.refl x).neg_right,
    neg_add_cancel, add_neg_cancel, NormedSpace.exp_zero, and_self]

/-- **The exponential function of `U(A)`**: `X ↦ e^X` on skew-adjoint elements. -/
def exp (X : skewAdjoint.submodule ℝ A) : UnitaryGroup A :=
  ⟨NormedSpace.exp (X : A), exp_mem_unitary X.2⟩

@[simp] theorem val_exp (X : skewAdjoint.submodule ℝ A) :
    val (exp X) = NormedSpace.exp (X : A) := rfl


omit [ContinuousStar A] in
/-- The chart of `U(A)` at `1`, in `A`: `u ↦ 2 (u - 1)(u + 1)⁻¹` near `1`. -/
theorem coe_chartAt_one {u : UnitaryGroup A} (hu : IsUnit (val u + 1)) :
    ((chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A) u :
      skewAdjoint.submodule ℝ A) : A) = (2 : ℝ) • cay (val u) := by
  have hsrc : val u ∈ (chart (1 : (unitary A : Set A))).source := by
    refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
    change IsUnit (star (1 : A) * val u + 1)
    rwa [star_one, one_mul]
  have h := sliceChart_apply_coe (isSliceChart_chart (1 : (unitary A : Set A)))
    (1 : (unitary A : Set A)) (q := u) hsrc
  refine h.trans ?_
  change (2 : ℝ) • cay (star (1 : A) * val u) = _
  rw [star_one, one_mul]

/-- **`X ↦ e^X` is an exponential function of `U(A)`.** -/
theorem isExp_exp : MBLieGroup.IsExp (skewAdjoint.submodule ℝ A) (exp (A := A)) where
  smooth k := by
    have hA : ContMDiffMBOn (E := skewAdjoint.submodule ℝ A) (F := A) k
        (fun X : skewAdjoint.submodule ℝ A ↦ NormedSpace.exp (X : A)) univ :=
      (contMDiffMBOn_iff_contDiffMBOn isOpen_univ).mpr
        (((UnitGroup.contDiff_exp k).comp
          (skewAdjoint.submodule ℝ A).subtypeL.contDiff).contDiffOn.contDiffMBOn isOpen_univ)
    exact contMDiffMBOn_of_val_slice (X := (unitary A : Set A)) chart isSliceChart_chart
      mem_chart_source isClosed_skewAdjoint (g := exp) isOpen_univ hA
  map_add_smul X s t := by
    apply Subtype.ext
    change NormedSpace.exp (((s + t) • X : skewAdjoint.submodule ℝ A) : A) =
      NormedSpace.exp ((s • X : skewAdjoint.submodule ℝ A) : A) *
        NormedSpace.exp ((t • X : skewAdjoint.submodule ℝ A) : A)
    simp only [Submodule.coe_smul, add_smul]
    exact UnitGroup.exp_add' (((Commute.refl (X : A)).smul_left s).smul_right t)
  dMB_chart X := by
    refine (hasDirDerivAt_of_coe (y := X) ?_).dMB_eq
    set x : A := (X : A)
    -- the curve `t ↦ 2 cay(e^{t x})` in `A`
    set g : ℝ → A := fun t ↦ (2 : ℝ) • cay (NormedSpace.exp (t • x))
    have hcay := hasFDerivAt_cay_one (A := A)
    have he : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • x)) x 0 := by
      simpa using hasDerivAt_exp_smul_const' (𝕂 := ℝ) x (0 : ℝ)
    have he1 : NormedSpace.exp ((0 : ℝ) • x) = 1 := by simp
    have hg : HasDerivAt g x 0 := by
      have h := (hcay.comp_hasDerivAt_of_eq (0 : ℝ) he he1.symm).const_smul (2 : ℝ)
      convert h using 1
      · rfl
      · rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
        norm_num
    have hlim := hg.tendsto_slope_zero
    -- near `0`, the chart is given by `g`
    have hopen : IsOpen {t : ℝ | IsUnit (NormedSpace.exp (t • x) + 1)} :=
      Units.isOpen.preimage (((UnitGroup.contDiff_exp 0).continuous.comp
        (continuous_id.smul continuous_const)).add continuous_const)
    have h0 : (0 : ℝ) ∈ {t : ℝ | IsUnit (NormedSpace.exp (t • x) + 1)} := by
      change IsUnit (NormedSpace.exp ((0 : ℝ) • x) + 1)
      rw [he1]
      exact (twoUnit : Aˣ).isUnit
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        t⁻¹ • (((chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A)
          (exp (0 + t • X)) : skewAdjoint.submodule ℝ A) : A) -
          ((chartAt (skewAdjoint.submodule ℝ A) (1 : UnitaryGroup A) (exp 0) :
            skewAdjoint.submodule ℝ A) : A)) = t⁻¹ • (g (0 + t) - g 0) := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h0)] with t ht
      have h1 : IsUnit (val (exp (0 + t • X)) + 1) := by
        rw [zero_add, val_exp]; exact ht
      have h2 : IsUnit (val (exp (0 : skewAdjoint.submodule ℝ A)) + 1) := by
        rw [← zero_smul ℝ X, val_exp]; exact h0
      rw [coe_chartAt_one h1, coe_chartAt_one h2, val_exp, val_exp, zero_add, zero_add]
      simp only [g, x, Submodule.coe_smul, ZeroMemClass.coe_zero, zero_smul]
    exact hlim.congr' (hev.mono fun t ht ↦ ht.symm)

end UnitaryGroup

end LocallyConvex.LieGroups
