/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Exponential.Basic
public import LocallyConvexAnalysis.Spaces.InverseAlgebraExp

/-!
# The exponential function of the unit group of a continuous inverse algebra

Let `A` be a Mackey complete continuous inverse algebra. The exponential series
`exp x = ∑ xⁿ / n!` converges in `A` and defines a real analytic map `A → A^×` (lc-analysis,
`Spaces/InverseAlgebraExp.lean`). It is the exponential function of the Lie group `A^×`
([GN26, Example 5.6.9]).

## Main definitions

* `UnitGroup.expSumUnit x`: `exp x` as an element of `A^×`.

## Main results

* `UnitGroup.isExp_expSum`: **the exponential series is the exponential function of `A^×`**,
  for a Mackey complete continuous inverse algebra `A`.
* `UnitGroup.realAnalyticOn_expSumUnit`: this exponential function is real analytic, as a map
  into `A`.
* `UnitGroup.expSum_eq_exp`: for a real Banach algebra the series is Mathlib's `NormedSpace.exp`,
  so that `UnitGroup.isExp_expSum` contains `UnitGroup.isExp_exp`.

## Implementation notes

Without Mackey completeness there are continuous inverse algebras whose unit group has no
exponential function ([GN26, Example 5.6.8]). The analyticity is stated for the map
`x ↦ exp x` with values in `A`, in which `A^×` is open; analytic manifolds and analytic Lie
groups are not defined in these libraries.

## References

* [H. Glöckner, K.-H. Neeb, *Infinite-Dimensional Lie Groups*][GN26]
-/

@[expose] public section

open Set Filter Function
open scoped Topology Nat
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u

namespace UnitGroup

section CIA

variable {A : Type u} [Ring A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul ℝ A] [LocallyConvexSpace ℝ A]
  [T2Space A] [ContinuousInverseAlgebra A] [MackeyComplete A]

/-- `exp x = ∑ xⁿ / n!` as a unit. -/
def expSumUnit (x : A) : UnitGroup A :=
  (⟨expSum x, expSum (-x), by simpa using expSum_neg_mul (-x), expSum_neg_mul x⟩ : Aˣ)

@[simp] theorem val_expSumUnit (x : A) : val (expSumUnit x) = expSum x := rfl

/-- **The exponential series is the exponential function of the unit group of a Mackey complete
continuous inverse algebra** ([GN26, Example 5.6.9]). -/
theorem isExp_expSum : MBLieGroup.IsExp A (expSumUnit (A := A)) where
  smooth k := by
    have hc : Continuous (expSumUnit (A := A)) :=
      (isOpenEmbedding_val A).isInducing.continuous_iff.2
        (continuousOn_univ.1 (smoothMBOn_expSum 0).continuousOn)
    refine ⟨hc.continuousOn, fun x _ ↦ ?_⟩
    have hs : ContDiffMBOn k (fun y : A ↦ expSum y - 1) univ :=
      (smoothMBOn_expSum k).sub isOpen_univ (contDiffMBOn_const k 1 univ)
    exact ContDiffMBOn.congr_of_isOpen (isOpen_chartDomain isOpen_univ hc.continuousOn _ _)
      (fun _ _ ↦ rfl) (hs.mono (subset_univ _))
  map_add_smul x s t := by
    refine Units.ext ?_
    change expSum ((s + t) • x) = expSum (s • x) * expSum (t • x)
    rw [add_smul]
    exact expSum_add (((Commute.refl x).smul_left s).smul_right t)
  dMB_chart x := by
    change dMB (fun y : A ↦ expSum y - 1) (0, x) = x
    have h := hasDirDerivAt_expSum_zero x
    have h' : HasDirDerivAt (fun y : A ↦ expSum y - 1) 0 x x := by
      unfold HasDirDerivAt at h ⊢
      simpa using h
    exact h'.dMB_eq

/-- The exponential function of the unit group of a Mackey complete continuous inverse algebra
is real analytic ([GN26, Example 5.6.9]), as a map into `A`. -/
theorem realAnalyticOn_expSumUnit :
    RealAnalyticOn (fun x : A ↦ val (expSumUnit x)) univ :=
  realAnalyticOn_expSum

end CIA

section Banach

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- For a real Banach algebra, the sum of the exponential series is Mathlib's exponential. -/
theorem expSum_eq_exp (x : A) : expSum x = NormedSpace.exp x :=
  (hasSum_expSum x).unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)

end Banach

end UnitGroup

end LocallyConvex.LieGroups
