/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.PositiveConeSmooth

/-!
# The unitary orbit of a symmetry: smooth local inverses of the orbit map

Let `A` be a unital C⋆-algebra and `s` a symmetry (`s* = s`, `s² = 1`). The orbit map
`g Z(s) ↦ g s g*` is a closed embedding of `U(A) / Z(s)` into `A`
(`UnitaryGroup.isClosedEmbedding_orbitMap`), smooth for the manifold structure of the quotient
given by any slice (`UnitaryGroup.smoothMBM_orbitMap`). Here we show that its inverse extends,
near each point of the orbit, to a smooth map defined on an open set of `A`: for `r` close to
`s`, the class of the unitary part of the polar decomposition of `(1 + r s) / 2`
([PR87], (2)). So the orbit map is a diffeomorphism onto the orbit, in the sense that its
inverse is locally the restriction of a smooth map of an open set of `A`.

## Main results

* `CStarAlgebra.exists_contDiffOn_eq_polarUnitary`: the unitary part of the polar
  decomposition is smooth near `1`.
* `UnitaryGroup.exists_smoothMBMOn_leftInverse_orbitMap`: for each `q₀ ∈ U(A) / Z(s)` there are
  an open set `U ⊆ A` with `orbitMap s q₀ ∈ U` and a smooth map `σ : U → U(A) / Z(s)` with
  `σ (orbitMap s q) = q` whenever `orbitMap s q ∈ U`.

## Subtleties

* The orbit is not given a manifold structure of its own; see `Metric/PositiveConeSmooth.lean`
  for the same choice for the cone of positive invertible elements.
* The polar decomposition is only shown to be smooth near `1`, which is what the orbit map
  needs.

## References

* [H. Porta, L. Recht, *Minimality of geodesics in Grassmann manifolds*][PR87]
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **The unitary part of the polar decomposition is smooth near `1`**: it is the restriction
of a smooth map defined on an open neighborhood of `1`. -/
theorem exists_contDiffOn_eq_polarUnitary :
    ∃ (O : Set A) (P : A → A), IsOpen O ∧ (1 : A) ∈ O ∧ ContDiffOn ℝ ∞ P O ∧
      ∀ a ∈ O, P a = polarUnitary a := by
  have h10 : (0 : A) ≤ 1 := zero_le_one
  set κ : ℝ := (‖CFC.sqrt (1 : A)‖ + 1)⁻¹ with hκdef
  have hκ : κ ≠ 0 := inv_ne_zero (by positivity)
  have hr : ‖1 - κ • CFC.sqrt (1 : A)‖ < 1 := norm_one_sub_smul_sqrt_lt_one h10 isUnit_one
  have hrr : CFC.sqrt (1 : A) * CFC.sqrt (1 : A) = 1 := CFC.sqrt_mul_sqrt_self 1 h10
  set W : Set A := {q | ∃ a : A, ‖1 - κ • a‖ < 1 ∧ a * a = q} with hWdef
  have hW : IsOpen W := Sylvester.isOpen_image hκ
  have hsm := Sylvester.contDiffOn_sqrtOn (A := A) hκ
  have hU₁ : IsOpen (W ∩ Sylvester.sqrtOn κ ⁻¹' {a : A | IsUnit a}) :=
    hsm.continuousOn.isOpen_inter_preimage hW Units.isOpen
  set N : Set A := {q | 0 ≤ q → ‖1 - κ • CFC.sqrt q‖ < 1} with hNdef
  have hN : N ∈ 𝓝 (1 : A) := by
    have hB : IsOpen {b : A | ‖1 - κ • b‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    have hsq : ContinuousWithinAt CFC.sqrt {a : A | 0 ≤ a} (1 : A) :=
      CFC.continuousOn_sqrt 1 h10
    exact eventually_nhdsWithin_iff.1 (hsq.eventually (hB.mem_nhds hr))
  have hs1 : Sylvester.sqrtOn κ (1 : A) = CFC.sqrt 1 := by
    have h := Sylvester.sqrtOn_mul_self hr
    rwa [hrr] at h
  have hm : Continuous fun a : A ↦ star a * a := continuous_star.mul continuous_id
  have hmC : ContDiff ℝ ∞ fun a : A ↦ star a * a :=
    (starL' ℝ (A := A)).toContinuousLinearMap.contDiff.mul contDiff_id
  refine ⟨(fun a : A ↦ star a * a) ⁻¹'
      ((W ∩ Sylvester.sqrtOn κ ⁻¹' {a : A | IsUnit a}) ∩ interior N),
    fun a ↦ a * Ring.inverse (Sylvester.sqrtOn κ (star a * a)),
    (hU₁.inter isOpen_interior).preimage hm, ?_, ?_, ?_⟩
  · rw [mem_preimage, star_one, mul_one]
    refine ⟨⟨⟨CFC.sqrt 1, hr, hrr⟩, ?_⟩, mem_interior_iff_mem_nhds.2 hN⟩
    change IsUnit (Sylvester.sqrtOn κ (1 : A))
    rw [hs1]
    exact (CFC.isUnit_sqrt_iff 1 h10).2 isUnit_one
  · intro a ha
    obtain ⟨u, hu⟩ : IsUnit (Sylvester.sqrtOn κ (star a * a)) := ha.1.2
    have h1 : ContDiffAt ℝ ∞ (Sylvester.sqrtOn κ) (star a * a) :=
      hsm.contDiffAt (hW.mem_nhds ha.1.1)
    have h2 : ContDiffAt ℝ ∞ (fun b : A ↦ Sylvester.sqrtOn κ (star b * b)) a :=
      ContDiffAt.comp (f := fun b : A ↦ star b * b) a h1 hmC.contDiffAt
    have h3 : ContDiffAt ℝ ∞ Ring.inverse (Sylvester.sqrtOn κ (star a * a)) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact (contDiffAt_id.mul (h3.comp a h2)).contDiffWithinAt
  · intro a ha
    have h0 : 0 ≤ star a * a := star_mul_self_nonneg a
    have hcN : ‖1 - κ • CFC.sqrt (star a * a)‖ < 1 := interior_subset ha.2 h0
    have hsc : Sylvester.sqrtOn κ (star a * a) = CFC.sqrt (star a * a) := by
      have h' := Sylvester.sqrtOn_mul_self hcN
      rwa [CFC.sqrt_mul_sqrt_self _ h0] at h'
    change a * Ring.inverse (Sylvester.sqrtOn κ (star a * a)) = polarUnitary a
    rw [hsc, polarUnitary]

end CStarAlgebra

namespace LocallyConvex.LieGroups.UnitaryGroup

universe u

variable {A : Type u} [CStarAlgebra A] {F : Type u} [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
  [T2Space F]

open Classical in
/-- The inverse of `val : U(A) → A`, with value `1` off the unitary elements. -/
noncomputable def ofVal (a : A) : UnitaryGroup A :=
  if h : a ∈ unitary A then (⟨a, h⟩ : unitary A) else 1

/-- `ofVal a` is `a` for `a` unitary. -/
theorem val_ofVal {a : A} (h : a ∈ unitary A) : val (ofVal a) = a := by
  have e : ofVal a = (⟨a, h⟩ : unitary A) := by
    unfold ofVal
    simp only [h, ↓reduceDIte]
    rfl
  rw [e]
  rfl

/-- **The orbit map has a smooth local left inverse at the base point**: for `r` close to `s`,
the class of the unitary part of the polar decomposition of `(1 + r s) / 2`. -/
theorem exists_smoothMBMOn_leftInverse_orbitMap_one {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1)
    {V : Set F} {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ) :
    ∃ (U : Set A) (σ : A → hS.Space), IsOpen U ∧ val s₀ ∈ U ∧
      SmoothMBMOn A F σ U ∧ ∀ q : hS.Space, orbitMap s₀ q ∈ U → σ (orbitMap s₀ q) = q := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨O, P, hO, h1O, hP, hPe⟩ := CStarAlgebra.exists_contDiffOn_eq_polarUnitary (A := A)
  have hs' := isSelfAdjoint_val_of_mul_self hs
  set α : A → A := fun r ↦ (1 / 2 : ℝ) • (1 + r * val s₀) with hα
  have hαc : Continuous α :=
    (continuous_const.add (continuous_id.mul continuous_const)).const_smul _
  have hαC : ContDiff ℝ ∞ α := (contDiff_const.add (contDiff_id.mul contDiff_const)).const_smul _
  have hα1 : α (val s₀) = 1 := by
    change (1 / 2 : ℝ) • (1 + val s₀ * val s₀) = (1 : A)
    rw [hs'.2, ← two_smul ℝ (1 : A), smul_smul]
    norm_num
  set U : Set A := α ⁻¹' (O ∩ {a | IsUnit a}) ∩ Metric.ball (val s₀) 2 with hUdef
  have hU : IsOpen U := ((hO.inter Units.isOpen).preimage hαc).inter Metric.isOpen_ball
  have hunit : ∀ r ∈ U, P (α r) ∈ unitary A := fun r hr ↦ by
    rw [hPe _ hr.1.1]
    exact CStarAlgebra.polarUnitary_mem_unitary hr.1.2
  refine ⟨U, fun r ↦ hS.proj (ofVal (P (α r))), hU, ?_, ?_, ?_⟩
  · refine ⟨?_, Metric.mem_ball_self two_pos⟩
    change α (val s₀) ∈ O ∩ {a | IsUnit a}
    rw [hα1]
    exact ⟨h1O, isUnit_one⟩
  · intro k
    have hA : ContMDiffMBOn (E := A) (F := A) k
        (Subtype.val ∘ fun r : A ↦ (ofVal (P (α r)) : UnitaryGroup A)) U := by
      have h1 : ContDiffOn ℝ k (fun r ↦ P (α r)) U :=
        ((hP.of_le (by exact_mod_cast le_top)).comp
          (hαC.of_le (by exact_mod_cast le_top)).contDiffOn fun r hr ↦ hr.1.1)
      refine contMDiffMBOn_congr hU ((contMDiffMBOn_iff_contDiffMBOn hU).2
        (ContDiffOn.contDiffMBOn hU h1)) fun r hr ↦ ?_
      exact val_ofVal (hunit r hr)
    have h2 : ContMDiffMBOn (E := A) (F := skewAdjoint.submodule ℝ A) k
        (fun r : A ↦ (ofVal (P (α r)) : UnitaryGroup A)) U :=
      contMDiffMBOn_of_val_slice (X := (unitary A : Set A)) chart isSliceChart_chart
        mem_chart_source isClosed_skewAdjoint hU hA
    exact ContMDiffMBOn.comp hU isOpen_univ (hS.smoothMBM_proj k) h2 (mapsTo_univ _ _)
  · intro q hq
    obtain ⟨h, rfl⟩ := hS.proj_surjective q
    set r : UnitaryGroup A := h * s₀ * h⁻¹ with hrdef
    have hcc : orbitMap s₀ (hS.proj h) = val r := rfl
    rw [hcc] at hq ⊢
    have hr2 : r * r = 1 := by
      rw [hrdef]
      calc h * s₀ * h⁻¹ * (h * s₀ * h⁻¹) = h * (s₀ * s₀) * h⁻¹ := by group
        _ = 1 := by rw [hs]; group
    have hr' := isSelfAdjoint_val_of_mul_self hr2
    have hd : ‖val r - val s₀‖ < 2 := by
      have := hq.2
      rwa [Metric.mem_ball, dist_eq_norm] at this
    obtain ⟨hu, e⟩ := symmetryIntertwiner_spec hs'.1 hs'.2 hr'.1 hr'.2 hd
    have hPu : P (α (val r)) = symmetryIntertwiner (val s₀) (val r) := hPe _ hq.1.1
    let w : UnitaryGroup A := (⟨_, hu⟩ : unitary A)
    have hw : ofVal (P (α (val r))) = w := by
      apply Subtype.ext
      change val (ofVal (P (α (val r)))) = symmetryIntertwiner (val s₀) (val r)
      rw [hPu, val_ofVal hu]
    have e' : w * s₀ = r * w := Subtype.ext e
    change hS.proj (ofVal (P (α (val r)))) = hS.proj h
    rw [hw]
    exact (mk_eq_mk_centralizer_iff s₀ w h).2 (by rw [e', mul_inv_cancel_right])

/-- **The orbit map `g Z(s) ↦ g s g*` of a symmetry has smooth local left inverses**: near each
point of the orbit, its inverse is the restriction of a smooth map defined on an open set of
`A`. -/
theorem exists_smoothMBMOn_leftInverse_orbitMap {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1)
    {V : Set F} {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    (q₀ : hS.Space) :
    ∃ (U : Set A) (σ : A → hS.Space), IsOpen U ∧ orbitMap s₀ q₀ ∈ U ∧
      SmoothMBMOn A F σ U ∧ ∀ q : hS.Space, orbitMap s₀ q ∈ U → σ (orbitMap s₀ q) = q := by
  obtain ⟨U₁, σ₁, hU₁, hsU, hσ, hleft⟩ := exists_smoothMBMOn_leftInverse_orbitMap_one hs hS
  obtain ⟨g₀, rfl⟩ := hS.proj_surjective q₀
  set c : A → A := fun r ↦ star (val g₀) * r * val g₀ with hc
  have hcC : ∀ k : ℕ, ContDiff ℝ k c := fun k ↦
    (contDiff_const.mul contDiff_id).mul contDiff_const
  have hcc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
  have key : ∀ h : UnitaryGroup A,
      c (orbitMap s₀ (hS.proj h)) = orbitMap s₀ (hS.proj (g₀⁻¹ * h)) := fun h ↦ by
      change star (val g₀) * val (h * s₀ * h⁻¹) * val g₀ = val (g₀⁻¹ * h * s₀ * (g₀⁻¹ * h)⁻¹)
      rw [← val_inv, ← val_mul, ← val_mul]
      congr 1
      group
  refine ⟨c ⁻¹' U₁, fun r ↦ hS.act g₀ (σ₁ (c r)), hU₁.preimage hcc, ?_, ?_, ?_⟩
  · change c (orbitMap s₀ (hS.proj g₀)) ∈ U₁
    rw [key, inv_mul_cancel]
    change val (1 * s₀ * 1⁻¹) ∈ U₁
    rw [one_mul, inv_one, mul_one]
    exact hsU
  · intro k
    have h1 : ContMDiffMBOn (E := A) (F := A) k c (c ⁻¹' U₁) :=
      (contMDiffMBOn_iff_contDiffMBOn (hU₁.preimage hcc)).2
        (ContDiffOn.contDiffMBOn (hU₁.preimage hcc) (hcC k).contDiffOn)
    have h2 : ContMDiffMBOn (E := A) (F := F) k (fun r ↦ (σ₁ (c r) : hS.Space))
        (c ⁻¹' U₁) :=
      ContMDiffMBOn.comp (hU₁.preimage hcc) hU₁ (hσ k) h1 fun r hr ↦ hr
    have h3 : ContMDiffMBOn (E := F) (F := F) k (fun q : hS.Space ↦ (hS.act g₀ q : hS.Space))
        univ := hS.smoothMBM_act g₀ k
    exact ContMDiffMBOn.comp (g := fun q : hS.Space ↦ (hS.act g₀ q : hS.Space))
      (f := fun r ↦ (σ₁ (c r) : hS.Space)) (hU₁.preimage hcc) isOpen_univ h3 h2
      (mapsTo_univ _ _)
  · intro q hq
    obtain ⟨h, rfl⟩ := hS.proj_surjective q
    change hS.act g₀ (σ₁ (c (orbitMap s₀ (hS.proj h)))) = hS.proj h
    have hq' : c (orbitMap s₀ (hS.proj h)) ∈ U₁ := hq
    rw [key] at hq' ⊢
    rw [hleft _ hq', ← hS.proj_mul, mul_inv_cancel_left]

end LocallyConvex.LieGroups.UnitaryGroup
