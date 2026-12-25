/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientSmoothMaps
public import LocallyConvexLieGroups.ForMathlib.SqrtSmooth

/-!
# `A^× / U(A)` and the cone of positive invertible elements: smooth local inverses

Let `A` be a unital C⋆-algebra. The map `g U(A) ↦ g g*` is a homeomorphism of `A^× / U(A)` onto
the positive invertible elements of `A` (`UnitGroup.isEmbedding_coneMap`), smooth for the
manifold structure of the quotient given by any slice (`UnitGroup.smoothMBM_coneMap`). Here we
show that its inverse `p ↦ p^{1/2} U(A)` extends, near each positive invertible element, to a
smooth map defined on an open set of `A`: the cone map has smooth local left inverses. In
particular it is an immersion, and `A^× / U(A)` is diffeomorphic to the cone
([Lar19, §5.5]).

## Main results

* `UnitGroup.toUnit`, `UnitGroup.contMDiffMBOn_of_val`: a map `f` into `A^×` is smooth if
  `val ∘ f` is (Fréchet) smooth.
* `UnitGroup.exists_smoothMBMOn_leftInverse_coneMap`: for each `q₀ ∈ A^× / U(A)` there are an
  open set `U ⊆ A` with `coneMap q₀ ∈ U` and a smooth map `σ : U → A^× / U(A)` with
  `σ (coneMap q) = q` whenever `coneMap q ∈ U`.

## Subtleties

* The cone of positive invertible elements is open in the self-adjoint part of `A`, not in `A`.
  We do not give it a manifold structure of its own: the statement is that the inverse of the
  cone map is locally the restriction of a smooth map of an open set of `A`. This is what is
  needed to transport smooth maps and curves between the cone and the quotient.
* The local extension of the square root comes from the inverse function theorem for
  `a ↦ a²` (`Sylvester.contDiffOn_sqrtOn`), not from the functional calculus.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.UnitGroup

universe u

section Banach

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

open Classical in
/-- The inverse of `val : A^× → A`, with value `1` off the invertible elements. -/
noncomputable def toUnit (a : A) : UnitGroup A :=
  show Aˣ from if h : IsUnit a then h.unit else 1

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- `toUnit a` is `a` for `a` invertible. -/
theorem val_toUnit {a : A} (h : IsUnit a) : val (toUnit a) = a := by
  have e : toUnit a = (show UnitGroup A from h.unit) := by
    unfold toUnit
    simp only [h, ↓reduceDIte]
    rfl
  rw [e]
  exact h.unit_spec

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- `toUnit` is a left inverse of `val`. -/
theorem toUnit_val (w : UnitGroup A) : toUnit (val w) = w :=
  Units.ext (val_toUnit (isUnit_val w))

/-- **A map into `A^×` is `C^k` if its composition with the inclusion `A^× → A` is smooth.** -/
theorem contMDiffMBOn_of_val {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : B → UnitGroup A} {g : B → A} {U : Set B} (hU : IsOpen U) {k : ℕ}
    (hg : ContDiffOn ℝ k g U) (hfg : ∀ b ∈ U, val (f b) = g b) :
    ContMDiffMBOn (E := B) (F := A) k f U := by
  set e := chartAt A (1 : UnitGroup A) with he
  have hsrc : e.source = univ := (isOpenEmbedding_unitChart A).toOpenPartialHomeomorph_source _
  have h1 : ContMDiffMBOn (E := B) (F := A) k (fun b ↦ g b - 1) U :=
    (contMDiffMBOn_iff_contDiffMBOn hU).2
      (ContDiffOn.contDiffMBOn hU (hg.sub contDiffOn_const))
  have hval : ∀ b ∈ U, g b - 1 = e (f b) := fun b hb ↦ by
    change g b - 1 = unitChart A (f b)
    rw [unitChart, hfg b hb]
  have h2 := ContMDiffMBOn.comp hU e.open_target
    (contMDiffMBOn_chart_symm (k := k) (chart_mem_atlas A (1 : UnitGroup A))) h1
    (fun b hb ↦ by
      rw [hval b hb]
      exact e.map_source (hsrc ▸ mem_univ _))
  refine contMDiffMBOn_congr hU h2 fun b hb ↦ ?_
  change f b = e.symm (g b - 1)
  rw [hval b hb, e.left_inv (hsrc ▸ mem_univ _)]

end Banach

variable {A : Type u} [CStarAlgebra A] {F : Type u} [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
  [T2Space F]

/-- **The cone map `g U(A) ↦ g g*` has smooth local left inverses**: near each point of its
image, the inverse `p ↦ p^{1/2} U(A)` is the restriction of a smooth map defined on an open set
of `A` ([Lar19, §5.5]). -/
theorem exists_smoothMBMOn_leftInverse_coneMap {V : Set F} {s : F → UnitGroup A}
    {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    (q₀ : hS.Space) :
    ∃ (U : Set A) (σ : A → hS.Space), IsOpen U ∧ coneMap (A := A) q₀ ∈ U ∧
      SmoothMBMOn A F σ U ∧ ∀ q : hS.Space, coneMap (A := A) q ∈ U → σ (coneMap q) = q := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨g₀, rfl⟩ := hS.proj_surjective q₀
  set p : A := val g₀ * star (val g₀) with hpdef
  have hpc : coneMap (A := A) (hS.proj g₀) = p := rfl
  obtain ⟨hp0, hpu⟩ := val_mul_star_nonneg g₀
  set κ : ℝ := (‖CFC.sqrt p‖ + 1)⁻¹ with hκdef
  have hκ : κ ≠ 0 := inv_ne_zero (by positivity)
  have hr : ‖1 - κ • CFC.sqrt p‖ < 1 := CStarAlgebra.norm_one_sub_smul_sqrt_lt_one hp0 hpu
  have hrr : CFC.sqrt p * CFC.sqrt p = p := CFC.sqrt_mul_sqrt_self p hp0
  set W : Set A := {q | ∃ a : A, ‖1 - κ • a‖ < 1 ∧ a * a = q} with hWdef
  have hW : IsOpen W := Sylvester.isOpen_image hκ
  have hsm := Sylvester.contDiffOn_sqrtOn (A := A) hκ
  have hU₁ : IsOpen (W ∩ Sylvester.sqrtOn κ ⁻¹' {a : A | IsUnit a}) :=
    hsm.continuousOn.isOpen_inter_preimage hW Units.isOpen
  set N : Set A := {q | 0 ≤ q → ‖1 - κ • CFC.sqrt q‖ < 1} with hNdef
  have hN : N ∈ 𝓝 p := by
    have hB : IsOpen {b : A | ‖1 - κ • b‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    have hsq : ContinuousWithinAt CFC.sqrt {a : A | 0 ≤ a} p := CFC.continuousOn_sqrt p hp0
    exact eventually_nhdsWithin_iff.1 (hsq.eventually (hB.mem_nhds hr))
  have hsp : Sylvester.sqrtOn κ p = CFC.sqrt p := by
    have h := Sylvester.sqrtOn_mul_self hr
    rwa [hrr] at h
  refine ⟨(W ∩ Sylvester.sqrtOn κ ⁻¹' {a : A | IsUnit a}) ∩ interior N,
    fun q ↦ hS.proj (toUnit (Sylvester.sqrtOn κ q)), hU₁.inter isOpen_interior, ?_, ?_, ?_⟩
  · rw [hpc]
    refine ⟨⟨⟨CFC.sqrt p, hr, hrr⟩, ?_⟩, mem_interior_iff_mem_nhds.2 hN⟩
    change IsUnit (Sylvester.sqrtOn κ p)
    rw [hsp]
    exact (CFC.isUnit_sqrt_iff p hp0).2 hpu
  · intro k
    have hUo := hU₁.inter (isOpen_interior (s := N))
    have h1 : ContMDiffMBOn (E := A) (F := A) k (fun q ↦ toUnit (Sylvester.sqrtOn κ q))
        ((W ∩ Sylvester.sqrtOn κ ⁻¹' {a : A | IsUnit a}) ∩ interior N) :=
      contMDiffMBOn_of_val hUo
        ((hsm.of_le (by exact_mod_cast le_top)).mono fun q hq ↦ hq.1.1)
        fun q hq ↦ val_toUnit hq.1.2
    exact ContMDiffMBOn.comp hUo isOpen_univ (hS.smoothMBM_proj k) h1 (mapsTo_univ _ _)
  · intro q hq
    obtain ⟨h, rfl⟩ := hS.proj_surjective q
    set c : A := val h * star (val h) with hcdef
    have hcc : coneMap (A := A) (hS.proj h) = c := rfl
    rw [hcc] at hq ⊢
    obtain ⟨hc0, hcu⟩ := val_mul_star_nonneg h
    have hcN : ‖1 - κ • CFC.sqrt c‖ < 1 := interior_subset hq.2 hc0
    have hsc : Sylvester.sqrtOn κ c = CFC.sqrt c := by
      have h' := Sylvester.sqrtOn_mul_self hcN
      rwa [CFC.sqrt_mul_sqrt_self c hc0] at h'
    obtain ⟨w, hw⟩ := exists_val_eq_sqrt hc0 hcu
    change hS.proj (toUnit (Sylvester.sqrtOn κ c)) = hS.proj h
    rw [hsc, ← hw, toUnit_val]
    exact (mk_eq_mk_iff w h).2 (by
      rw [hw, (CFC.sqrt_nonneg c).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self c hc0])

end LocallyConvex.LieGroups.UnitGroup
