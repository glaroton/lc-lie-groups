/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.GrassmannianRestrictedHopfRinow

/-!
# Hopf–Rinow in the restricted Grassmannian: points at finite distance

Let `P` be an orthogonal projection of the infinite-dimensional Hilbert space `H`, `s = 2P - 1`,
and `d` the quotient distance on the restricted Grassmannian `U_res / Z(s)` of the seminorm
`‖[P, X]‖_p`, `1 ≤ p < ∞`. In `Metric/GrassmannianRestrictedHopfRinow.lean` the points `π(g)`
and `π(g u)` are joined by a minimizing geodesic if the eigenspaces of `s` in
`ker (u s u⁻¹ s + 1)` have the same dimension. Here we show that this holds whenever the
distance is finite ([AL08] for `p = 2`):

**two points of the restricted Grassmannian at finite distance are joined by a minimizing
geodesic** `t ↦ π(g e^{tX})`, with `X` codiagonal and operator norm `‖X‖ ≤ π/2`
(`Restricted.exists_minimizing_geodesic_of_dist_lt_top`). The same holds for `π(g)` and
`π(g u)` with `u` in the connected component of `1` in `U_res`
(`Restricted.exists_minimizing_geodesic_of_mem_connectedComponent`).

## Proof

* **The index of a compact perturbation of the identity vanishes**
  (`finrank_opKer_one_add_star`): `dim ker (1 + K) = dim ker (1 + K*)` for `K` and `K*`
  compact. If `dim ker (1 + K) < dim ker (1 + K*)`, let `F` be a finite rank operator which
  maps `ker (1 + K)` isometrically into `ker (1 + K*)`, not onto. Then `1 + K + F` is injective
  and its range is orthogonal to a nonzero vector of `ker (1 + K*)`, against the Fredholm
  alternative.
* For `a` unitary with `a - 1` compact, `Q = a P a*` and `v = a s a* s`, the eigenspaces of `s`
  in `ker (v + 1)` are `R(P) ∩ N(Q) = ker (1 + P (a* - 1) P)` and
  `N(P) ∩ R(Q) = a (ker (1 + P (a - 1) P))`, of the same dimension by the previous item
  (`finrank_symmetry_eigenspaces_eq`).
* Let `N` be the normal subgroup of `U_res` of the compact perturbations of the identity. The
  subgroup `N Z(s)` (`Restricted.compactIsotropySubgroup`) contains the domain of a slice of
  the isotropy, because `e^X ∈ N` for `X` codiagonal (a codiagonal element of the Lie algebra
  of `U_res` is `p`-Schatten). Hence it is open and closed, and a chain of `C¹` curves of
  `U_res` stays in a coset of it. The hypothesis on `u = w k` only depends on `w ∈ N`.

## Main results

* `finrank_opKer_one_add_star`: the index of `1 + K` vanishes.
* `finrank_symmetry_eigenspaces_eq`: the eigenspaces of `s` in `ker (v + 1)`.
* `Restricted.compactIsotropySubgroup`, `Restricted.compactIsotropySubgroup_mem_nhds`,
  `Restricted.inv_mul_mem_compactIsotropySubgroup_of_dist_lt_top`.
* `Restricted.exists_minimizing_geodesic_of_dist_lt_top`,
  `Restricted.exists_minimizing_geodesic_of_mem_connectedComponent`: Hopf–Rinow.

## Subtleties

* `U_res` is not connected and the distance between points of different components of the
  restricted Grassmannian is infinite: the hypothesis of finite distance cannot be removed.
* Fredholm operators and their index are not used: the index lemma is only for compact
  perturbations of the identity in a Hilbert space, and it asks that `K*` is compact too
  (true for every compact `K`, by Schauder's theorem, which is not used here).
* It follows that points at finite distance are in the same orbit of the unitary operators
  `1 + ` `p`-Schatten; that this orbit is the connected component is not stated.
* The geodesic is not unique in general; it is for `1 < p < ∞` and `‖X‖ < π/2`
  (`Metric/UnitarySchattenUnique.lean`). The completeness of the distance is in
  `Metric/GrassmannianRestrictedComplete.lean`.

## References

* [AL08] E. Andruchow, G. Larotonda, *Hopf–Rinow theorem in the Sato Grassmannian*, J. Funct.
  Anal. 255 (2008), 1692–1712.
-/

@[expose] public section

open Set Filter WithLp
open scoped Topology ENNReal InnerProductSpace
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The index of a compact perturbation of the identity vanishes -/

omit [CompleteSpace H] in
/-- A finite sum of compact operators is compact. -/
theorem isCompactOperator_sum {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H)
    (h : ∀ i ∈ s, IsCompactOperator (f i)) : IsCompactOperator (∑ i ∈ s, f i : H →L[ℂ] H) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

omit [CompleteSpace H] in
/-- The kernel of `1 + K` is finite-dimensional, for `K` compact. -/
theorem finiteDimensional_opKer_one_add {K : H →L[ℂ] H} (hK : IsCompactOperator K) :
    FiniteDimensional ℂ ↥(opKer (1 + K)) := by
  obtain ⟨K', hK', hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (K : H →ₗ[ℂ] H)) hK 1
  have hcl : IsClosed ((opKer (1 + K) : Submodule ℂ H) : Set H) :=
    isClosed_singleton.preimage (1 + K : H →L[ℂ] H).continuous
  have hcpt : IsCompact (Metric.closedBall (0 : ↥(opKer (1 + K))) 1) := by
    refine IsCompact.of_isClosed_subset
      (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hK') Metric.isClosed_closedBall
      fun x hx ↦ hsub ⟨-(x : H), ?_, ?_⟩
    · have h1 : ‖(x : H)‖ ≤ 1 := by simpa using hx
      rw [mem_closedBall_zero_iff, norm_neg]
      exact h1
    · have hx0 : (x : H) + K (x : H) = 0 := x.2
      change K (-(x : H)) = x
      rw [map_neg]
      exact neg_eq_iff_eq_neg.2 (eq_neg_of_add_eq_zero_right hx0)
  exact FiniteDimensional.of_isCompact_closedBall ℂ one_pos hcpt

/-- `dim ker (1 + K*) ≤ dim ker (1 + K)` for `K` and `K*` compact: if not, a finite rank
perturbation of `1 + K` would be injective and not surjective, against the Fredholm
alternative. -/
theorem finrank_opKer_one_add_star_le {K : H →L[ℂ] H} (hK : IsCompactOperator K)
    (hK' : IsCompactOperator (star K : H →L[ℂ] H)) :
    Module.finrank ℂ ↥(opKer (1 + star K)) ≤ Module.finrank ℂ ↥(opKer (1 + K)) := by
  classical
  have := finiteDimensional_opKer_one_add hK
  have := finiteDimensional_opKer_one_add hK'
  by_contra hlt
  push Not at hlt
  let a := stdOrthonormalBasis ℂ ↥(opKer (1 + K))
  let b := stdOrthonormalBasis ℂ ↥(opKer (1 + star K))
  obtain ⟨α, hαdef⟩ : ∃ α : Fin _ → H, α = fun i ↦ (a i : H) := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : Fin _ → H, β = fun i ↦ (b i : H) := ⟨_, rfl⟩
  have hβ : Orthonormal ℂ β := by
    rw [hβdef]
    exact b.orthonormal.comp_linearIsometry (Submodule.subtypeₗᵢ _)
  have hTβ : ∀ j, β j + star K (β j) = 0 := fun j ↦ by
    rw [hβdef]
    exact (b j).2
  obtain ⟨ι, hι⟩ : ∃ ι : Fin (Module.finrank ℂ ↥(opKer (1 + K))) →
      Fin (Module.finrank ℂ ↥(opKer (1 + star K))), ι = Fin.castLE hlt.le := ⟨_, rfl⟩
  have hιinj : Function.Injective ι := by
    rw [hι]
    exact Fin.castLE_injective hlt.le
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (Module.finrank ℂ ↥(opKer (1 + star K))), ∀ i, ι i ≠ j₀ := by
    refine ⟨⟨Module.finrank ℂ ↥(opKer (1 + K)), hlt⟩, fun i h ↦ ?_⟩
    have := congrArg Fin.val h
    rw [hι] at this
    simp only [Fin.val_castLE] at this
    exact absurd this i.2.ne
  obtain ⟨F, hF⟩ : ∃ F : H →L[ℂ] H, F = ∑ i,
      (ContinuousLinearMap.toSpanSingleton ℂ (β (ι i))).comp (innerSL ℂ (α i)) := ⟨_, rfl⟩
  have hFx : ∀ x, F x = ∑ i, ⟪α i, x⟫_ℂ • β (ι i) := fun x ↦ by
    rw [hF]
    simp
  have hFc : IsCompactOperator F := by
    rw [hF]
    exact isCompactOperator_sum _ _ fun i _ ↦
      (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (α i))).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℂ (β (ι i)))
  have hβT : ∀ j y, ⟪β j, y + K y⟫_ℂ = 0 := fun j y ↦ by
    have e : ⟪β j, K y⟫_ℂ = ⟪star K (β j), y⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [inner_add_right, e, ← inner_add_left, hTβ, inner_zero_left]
  -- `1 + K + F` is injective
  have hinj : ∀ x, x + K x + F x = 0 → x = 0 := by
    intro x hx
    have hTF : ⟪F x, x + K x⟫_ℂ = 0 := by
      rw [hFx, sum_inner]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_left, hβT, mul_zero]
    have hF0 : F x = 0 := by
      have h1 : x + K x = -F x := eq_neg_of_add_eq_zero_left hx
      rw [h1, inner_neg_right, neg_eq_zero] at hTF
      exact inner_self_eq_zero.1 hTF
    have hT0 : x + K x = 0 := by rwa [hF0, add_zero] at hx
    have hcoef : ∀ i, ⟪α i, x⟫_ℂ = 0 := fun i ↦ by
      have h1 : ⟪β (ι i), F x⟫_ℂ = 0 := by rw [hF0, inner_zero_right]
      rw [hFx, inner_sum] at h1
      simpa [inner_smul_right, orthonormal_iff_ite.1 hβ, hιinj.eq_iff] using h1
    have hx' : x ∈ opKer (1 + K) := hT0
    have h2 : (⟨x, hx'⟩ : ↥(opKer (1 + K))) = 0 := by
      rw [← a.sum_repr' ⟨x, hx'⟩]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have : ⟪a i, (⟨x, hx'⟩ : ↥(opKer (1 + K)))⟫_ℂ = ⟪α i, x⟫_ℂ := by rw [hαdef]; rfl
      rw [this, hcoef, zero_smul]
    exact congrArg Subtype.val h2
  have hKF : IsCompactOperator (K + F : H →L[ℂ] H) := hK.add hFc
  rcases IsCompactOperator.hasEigenvalue_or_mem_resolventSet hKF (μ := (-1 : ℂ))
    (by norm_num) with h | h
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have h3 : K x + F x = (-1 : ℂ) • x := hx.apply_eq_smul
    refine hx.2 (hinj x ?_)
    rw [add_assoc, h3]
    module
  · rw [spectrum.mem_resolventSet_iff] at h
    obtain ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 h).2 (β j₀)
    have hx' : -(x + K x + F x) = β j₀ := by
      rw [← hx]
      simp [Algebra.algebraMap_eq_smul_one]
      module
    have h0 : ⟪β j₀, β j₀⟫_ℂ = 0 := by
      nth_rewrite 2 [← hx']
      rw [inner_neg_right, inner_add_right, hβT, zero_add, hFx, inner_sum, neg_eq_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_right, hβ.2 (hj₀ i).symm, mul_zero]
    have h1 : ⟪β j₀, β j₀⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hβ.1 j₀]
      norm_num
    exact one_ne_zero (h1.symm.trans h0)

/-- **The index of a compact perturbation of the identity vanishes**:
`dim ker (1 + K) = dim ker (1 + K*)` for `K` and `K*` compact. -/
theorem finrank_opKer_one_add_star {K : H →L[ℂ] H} (hK : IsCompactOperator K)
    (hK' : IsCompactOperator (star K : H →L[ℂ] H)) :
    Module.finrank ℂ ↥(opKer (1 + star K)) = Module.finrank ℂ ↥(opKer (1 + K)) := by
  refine le_antisymm (finrank_opKer_one_add_star_le hK hK') ?_
  have := finrank_opKer_one_add_star_le hK' (by rwa [star_star])
  rwa [star_star] at this

/-! ### The eigenspaces of the symmetry in `ker (v + 1)` -/

/-- **The eigenspaces of `s = 2P - 1` in `ker (v + 1)` have the same dimension**, for
`v = a s a* s` with `a` a unitary compact perturbation of the identity. With `Q = a P a*`, they
are `R(P) ∩ N(Q) = ker (1 + P (a* - 1) P)` and
`N(P) ∩ R(Q) = a (ker (1 + P (a - 1) P))`, and the index of `1 + P (a - 1) P` vanishes. -/
theorem finrank_symmetry_eigenspaces_eq {a P : H →L[ℂ] H} (ha : a ∈ unitary (H →L[ℂ] H))
    (hc : IsCompactOperator (a - 1 : H →L[ℂ] H)) (hP : P * P = P) (hPs : star P = P) :
    Module.finrank ℂ ↥(opKer (a * ((2 : ℝ) • P - 1) * star a * ((2 : ℝ) • P - 1) + 1) ⊓
        opKer ((2 : ℝ) • P - 1 - 1)) =
      Module.finrank ℂ ↥(opKer (a * ((2 : ℝ) • P - 1) * star a * ((2 : ℝ) • P - 1) + 1) ⊓
        opKer ((2 : ℝ) • P - 1 + 1)) := by
  obtain ⟨S, hS⟩ : ∃ S : H →L[ℂ] H, S = (2 : ℝ) • P - 1 := ⟨_, rfl⟩
  rw [← hS]
  have hsa : ∀ x, star a (a x) = x := fun x ↦
    congrArg (fun T : H →L[ℂ] H ↦ T x) (Unitary.mem_iff.1 ha).1
  have has : ∀ x, a (star a x) = x := fun x ↦
    congrArg (fun T : H →L[ℂ] H ↦ T x) (Unitary.mem_iff.1 ha).2
  have hPP : ∀ x, P (P x) = P x := fun x ↦ congrArg (fun T : H →L[ℂ] H ↦ T x) hP
  have hSx : ∀ x, S x = (2 : ℝ) • P x - x := fun x ↦ by rw [hS]; rfl
  have hSfix : ∀ y, P y = y → S y = y := fun y h ↦ by
    rw [hSx, h]
    module
  have hSneg : ∀ y, P y = 0 → S y = -y := fun y h ↦ by rw [hSx, h, smul_zero, zero_sub]
  have hSfix' : ∀ y, S y = y → P y = y := fun y h ↦ by
    rw [hSx] at h
    have h1 := sub_eq_iff_eq_add.1 h
    rw [← two_smul ℝ y] at h1
    exact smul_right_injective H (two_ne_zero (α := ℝ)) h1
  have hSneg' : ∀ y, S y = -y → P y = 0 := fun y h ↦ by
    rw [hSx] at h
    have h1 := sub_eq_iff_eq_add.1 h
    rw [neg_add_cancel] at h1
    exact (smul_eq_zero_iff_right (two_ne_zero (α := ℝ))).1 h1
  have hvx : ∀ x, (a * S * star a * S + 1 : H →L[ℂ] H) x = a (S (star a (S x))) + x :=
    fun _ ↦ rfl
  have hmemv : ∀ x, x ∈ opKer (a * S * star a * S + 1) ↔ a (S (star a (S x))) = -x := fun x ↦ by
    change (a * S * star a * S + 1 : H →L[ℂ] H) x = 0 ↔ _
    rw [hvx]
    exact add_eq_zero_iff_eq_neg
  have hmem1 : ∀ x, x ∈ opKer (S - 1) ↔ P x = x := fun x ↦ by
    change S x - x = 0 ↔ _
    rw [sub_eq_zero]
    exact ⟨hSfix' x, hSfix x⟩
  have hmem2 : ∀ x, x ∈ opKer (S + 1) ↔ P x = 0 := fun x ↦ by
    change S x + x = 0 ↔ _
    rw [add_eq_zero_iff_eq_neg]
    exact ⟨hSneg' x, hSneg x⟩
  -- the kernel of `1 + P (c - 1) P`
  have hker : ∀ (c : H →L[ℂ] H) (z : H),
      z ∈ opKer (1 + P * (c - 1) * P) ↔ P z = z ∧ P (c z) = 0 := by
    intro c z
    change z + P (c (P z) - P z) = 0 ↔ _
    constructor
    · intro h
      have h1 : P z = z := by
        have h3 : z = -P (c (P z) - P z) := eq_neg_of_add_eq_zero_left h
        rw [h3, map_neg, hPP]
      refine ⟨h1, ?_⟩
      rw [h1, map_sub, h1] at h
      rwa [add_sub_cancel] at h
    · rintro ⟨h1, h2⟩
      rw [h1, map_sub, h2, h1, zero_sub, add_neg_cancel]
  -- compactness
  have hK : IsCompactOperator (P * (a - 1) * P : H →L[ℂ] H) := (hc.comp_clm P).clm_comp P
  have hc' : IsCompactOperator (star a - 1 : H →L[ℂ] H) := by
    have e : star a - 1 = -(star a * (a - 1)) := by
      rw [mul_sub, (Unitary.mem_iff.1 ha).1, mul_one, neg_sub]
    rw [e]
    exact (hc.clm_comp (star a)).neg
  have hK' : IsCompactOperator (star (P * (a - 1) * P) : H →L[ℂ] H) := by
    have e : star (P * (a - 1) * P) = star P * (star a - 1) * star P := by
      rw [star_mul, star_mul, star_sub, star_one, mul_assoc]
    rw [e]
    exact (hc'.comp_clm (star P)).clm_comp (star P)
  have hidx := finrank_opKer_one_add_star hK hK'
  -- the first eigenspace is `ker (1 + P (a* - 1) P)`
  have e1 : opKer (a * S * star a * S + 1) ⊓ opKer (S - 1) =
      opKer (1 + star (P * (a - 1) * P)) := by
    have e : star (P * (a - 1) * P) = P * (star a - 1) * P := by
      rw [star_mul, star_mul, star_sub, star_one, mul_assoc, hPs]
    rw [e]
    ext x
    rw [Submodule.mem_inf, hmemv, hmem1, hker]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, hSneg' _ ?_⟩
      rw [hSfix x h2] at h1
      have h3 := congrArg (fun y : H ↦ star a y) h1
      rwa [hsa, map_neg] at h3
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      rw [hSfix x h1, hSneg _ h2, map_neg, has]
  -- the second one is the image by `a` of `ker (1 + P (a - 1) P)`
  have e2 : opKer (a * S * star a * S + 1) ⊓ opKer (S + 1) =
      (opKer (1 + P * (a - 1) * P)).map (a : H →ₗ[ℂ] H) := by
    ext x
    rw [Submodule.mem_inf, hmemv, hmem2, Submodule.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨star a x, (hker a _).2 ⟨?_, by rw [has]; exact h2⟩, has x⟩
      rw [hSneg x h2, map_neg, map_neg, map_neg, neg_inj] at h1
      have h3 := congrArg (fun y : H ↦ star a y) h1
      rw [hsa] at h3
      exact hSfix' _ h3
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := (hker a z).1 hz
      refine ⟨?_, h2⟩
      change a (S (star a (S (a z)))) = -a z
      rw [hSneg _ h2, map_neg, hsa, map_neg, hSfix z h1, map_neg]
  have hinj : Function.Injective (a : H →ₗ[ℂ] H) := fun x y h ↦ by
    have := congrArg (fun y : H ↦ star a y) h
    change star a (a x) = star a (a y) at this
    rwa [hsa, hsa] at this
  rw [e1, e2, hidx]
  exact (Submodule.equivMapOfInjective (a : H →ₗ[ℂ] H) hinj _).finrank_eq

/-- `e^T - 1` is compact, for `T` compact. -/
theorem isCompactOperator_exp_sub_one {T : H →L[ℂ] H} (hT : IsCompactOperator T) :
    IsCompactOperator (NormedSpace.exp T - 1 : H →L[ℂ] H) := by
  have hs : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • T ^ n) (NormedSpace.exp T) := by
    have h := (NormedSpace.expSeries_summable' (𝕂 := ℂ) T).hasSum
    rwa [← congrFun (NormedSpace.exp_eq_tsum ℂ) T] at h
  have hs' := (hasSum_nat_add_iff' 1).2 hs
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, one_smul] at hs'
  refine (isClosed_setOfPred_isCompactOperator (𝕜₁ := ℂ) (𝕜₂ := ℂ) (σ₁₂ := RingHom.id ℂ)
    (M₁ := H) (M₂ := H)).mem_of_tendsto hs'.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  refine isCompactOperator_sum _ _ fun n _ ↦ ?_
  rw [pow_succ]
  exact (hT.clm_comp (T ^ n)).smul _

namespace Restricted

variable {p : ℝ} [Fact (1 ≤ p)] {P : selfAdjoint (H →L[ℂ] H)}

local notation "𝔲res" => skewAdjoint.submodule ℝ (Restricted p P)

/-! ### The subgroup of compact perturbations of the identity, times the isotropy -/

/-- An element of `U_res` which is a compact perturbation of the identity. -/
def IsCompactPert (w : RestrictedUnitary p P) : Prop :=
  IsCompactOperator ((UnitaryGroup.val w).toCLM - 1 : H →L[ℂ] H)

/-- The identity is a compact perturbation of the identity. -/
theorem isCompactPert_one : IsCompactPert (1 : RestrictedUnitary p P) := by
  change IsCompactOperator ((1 : H →L[ℂ] H) - 1 : H →L[ℂ] H)
  rw [sub_self]
  exact isCompactOperator_zero

/-- The compact perturbations of the identity are closed under products. -/
theorem IsCompactPert.mul {w w' : RestrictedUnitary p P} (h : IsCompactPert w)
    (h' : IsCompactPert w') : IsCompactPert (w * w') := by
  have e : (UnitaryGroup.val (w * w')).toCLM - 1 =
      ((UnitaryGroup.val w).toCLM - 1) * (UnitaryGroup.val w').toCLM +
        ((UnitaryGroup.val w').toCLM - 1) := by
    change (UnitaryGroup.val w).toCLM * (UnitaryGroup.val w').toCLM - 1 = _
    noncomm_ring
  unfold IsCompactPert
  rw [e]
  exact (IsCompactOperator.comp_clm h _).add h'

/-- The compact perturbations of the identity are closed under inverses. -/
theorem IsCompactPert.inv {w : RestrictedUnitary p P} (h : IsCompactPert w) :
    IsCompactPert w⁻¹ := by
  have hu := (Unitary.mem_iff.1 (mem_unitary_iff.1 (UnitaryGroup.val_mem w))).1
  have e : (UnitaryGroup.val w⁻¹).toCLM - 1 =
      -(star (UnitaryGroup.val w).toCLM * ((UnitaryGroup.val w).toCLM - 1)) := by
    change star (UnitaryGroup.val w).toCLM - 1 = _
    rw [mul_sub, hu, mul_one, neg_sub]
  unfold IsCompactPert
  rw [e]
  exact (IsCompactOperator.clm_comp h _).neg

/-- The compact perturbations of the identity are closed under conjugation. -/
theorem IsCompactPert.conj {w : RestrictedUnitary p P} (h : IsCompactPert w)
    (k : RestrictedUnitary p P) : IsCompactPert (k * w * k⁻¹) := by
  have hu := (Unitary.mem_iff.1 (mem_unitary_iff.1 (UnitaryGroup.val_mem k))).2
  have e : (UnitaryGroup.val (k * w * k⁻¹)).toCLM - 1 =
      (UnitaryGroup.val k).toCLM * ((UnitaryGroup.val w).toCLM - 1) *
        star (UnitaryGroup.val k).toCLM := by
    change (UnitaryGroup.val k).toCLM * (UnitaryGroup.val w).toCLM *
      star (UnitaryGroup.val k).toCLM - 1 = _
    rw [mul_sub, sub_mul, mul_one, hu]
  unfold IsCompactPert
  rw [e]
  exact (IsCompactOperator.clm_comp h _).comp_clm _

/-- **The subgroup `N Z(2P - 1)` of `U_res`**, where `N` is the normal subgroup of the compact
perturbations of the identity and `Z(2P - 1)` is the isotropy. -/
def compactIsotropySubgroup (hP : IsIdempotentElem (P : H →L[ℂ] H)) :
    Subgroup (RestrictedUnitary p P) where
  carrier := {u | ∃ w, IsCompactPert w ∧
    ∃ k ∈ Subgroup.centralizer {symmetry (p := p) hP}, u = w * k}
  mul_mem' := by
    rintro _ _ ⟨w, hw, k, hk, rfl⟩ ⟨w', hw', k', hk', rfl⟩
    exact ⟨w * (k * w' * k⁻¹), hw.mul (hw'.conj k), k * k', mul_mem hk hk', by group⟩
  one_mem' := ⟨1, isCompactPert_one, 1, one_mem _, (mul_one 1).symm⟩
  inv_mem' := by
    rintro _ ⟨w, hw, k, hk, rfl⟩
    exact ⟨k⁻¹ * w⁻¹ * k⁻¹⁻¹, hw.inv.conj k⁻¹, k⁻¹, inv_mem hk, by group⟩

/-- The exponential of a codiagonal element of the Lie algebra of `U_res` is a compact
perturbation of the identity. -/
theorem isCompactPert_exp (hP : IsIdempotentElem (P : H →L[ℂ] H)) {X : 𝔲res}
    (hX : X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace) :
    IsCompactPert (UnitaryGroup.exp X) := by
  have h := Schatten.isCompactOperator (codiag hP X hX)
  rw [codiag, Schatten.toCLM_mk] at h
  unfold IsCompactPert
  rw [UnitaryGroup.val_exp, toCLM_exp]
  exact isCompactOperator_exp_sub_one h

/-- The isotropy is in `N Z(2P - 1)`. -/
theorem mem_compactIsotropySubgroup_of_mem_centralizer (hP : IsIdempotentElem (P : H →L[ℂ] H))
    {k : RestrictedUnitary p P} (hk : k ∈ Subgroup.centralizer {symmetry (p := p) hP}) :
    k ∈ compactIsotropySubgroup hP :=
  ⟨1, isCompactPert_one, k, hk, (one_mul k).symm⟩

/-- **The hypothesis of Hopf–Rinow holds in `N Z(2P - 1)`**: for `u = w k` with `w` a compact
perturbation of the identity and `k` in the isotropy, the eigenspaces of `2P - 1` in
`ker (u s u⁻¹ s + 1)` have the same dimension. -/
theorem finrank_eq_of_mem_compactIsotropySubgroup (hP : IsIdempotentElem (P : H →L[ℂ] H))
    {u : RestrictedUnitary p P} (hu : u ∈ compactIsotropySubgroup hP) :
    Module.finrank ℂ
        ↥(opKer ((UnitaryGroup.val (u * symmetry hP * u⁻¹ * symmetry hP)).toCLM + 1) ⊓
          opKer ((2 : ℝ) • (P : H →L[ℂ] H) - 1 - 1)) =
      Module.finrank ℂ
        ↥(opKer ((UnitaryGroup.val (u * symmetry hP * u⁻¹ * symmetry hP)).toCLM + 1) ⊓
          opKer ((2 : ℝ) • (P : H →L[ℂ] H) - 1 + 1)) := by
  obtain ⟨w, hw, k, hk, rfl⟩ := hu
  have hks : symmetry hP * k = k * symmetry hP :=
    Subgroup.mem_centralizer_iff.1 hk _ (mem_singleton _)
  have e0 : k * symmetry hP * k⁻¹ = symmetry hP := by
    rw [← hks, mul_assoc, mul_inv_cancel, mul_one]
  have e : w * k * symmetry hP * (w * k)⁻¹ * symmetry hP =
      w * symmetry hP * w⁻¹ * symmetry hP := by
    calc w * k * symmetry hP * (w * k)⁻¹ * symmetry hP
        = w * (k * symmetry hP * k⁻¹) * w⁻¹ * symmetry hP := by group
      _ = w * symmetry hP * w⁻¹ * symmetry hP := by rw [e0]
  rw [e]
  exact finrank_symmetry_eigenspaces_eq (mem_unitary_iff.1 (UnitaryGroup.val_mem w)) hw hP
    P.2.star_eq

section Slice

variable {hP : IsIdempotentElem (P : H →L[ℂ] H)}
  {V : Set (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
    (symmetry (p := p) hP)).antiFixedSpace}
  {τ : RestrictedUnitary p P →
    (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
      (symmetry (p := p) hP)).antiFixedSpace}

/-- `N Z(2P - 1)` is a neighborhood of `1` in `U_res`: it contains the domain of a slice. -/
theorem compactIsotropySubgroup_mem_nhds
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ (Restricted p P))
      (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
        (symmetry (p := p) hP)).antiFixedSpace
      (Subgroup.centralizer {symmetry (p := p) hP}) V
      (fun x ↦ UnitaryGroup.exp (x : skewAdjoint.submodule ℝ (Restricted p P))) τ) :
    (compactIsotropySubgroup (p := p) hP : Set (RestrictedUnitary p P)) ∈
      𝓝 (1 : RestrictedUnitary p P) := by
  refine Filter.mem_of_superset (hS.isOpen_dom.mem_nhds hS.one_mem) ?_
  rintro g ⟨x, _, hk⟩
  exact ⟨UnitaryGroup.exp (x : skewAdjoint.submodule ℝ (Restricted p P)),
    isCompactPert_exp hP x.2, _, hk, by group⟩

/-- **A `C¹` curve of `U_res` stays in a coset of `N Z(2P - 1)`**, which is an open, hence
closed, subgroup. -/
theorem inv_mul_mem_compactIsotropySubgroup_of_isCkCurve
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ (Restricted p P))
      (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
        (symmetry (p := p) hP)).antiFixedSpace
      (Subgroup.centralizer {symmetry (p := p) hP}) V
      (fun x ↦ UnitaryGroup.exp (x : skewAdjoint.submodule ℝ (Restricted p P))) τ)
    {γ : ℝ → RestrictedUnitary p P}
    (hγ : IsCkCurve (skewAdjoint.submodule ℝ (Restricted p P)) 1 γ) (a b : ℝ) :
    (γ a)⁻¹ * γ b ∈ compactIsotropySubgroup hP := by
  have := MBLieGroup.isTopologicalGroup (skewAdjoint.submodule ℝ (Restricted p P))
    (RestrictedUnitary p P)
  have hopen := Subgroup.isOpen_of_mem_nhds _ (compactIsotropySubgroup_mem_nhds hS)
  have hclosed := Subgroup.isClosed_of_isOpen _ hopen
  have hf : Continuous fun t ↦ (γ a)⁻¹ * γ t := continuous_const.mul hγ.1
  have huniv := IsClopen.eq_univ ⟨hclosed.preimage hf, hopen.preimage hf⟩
    ⟨a, by rw [mem_preimage, inv_mul_cancel]; exact one_mem _⟩
  have hb : b ∈ (fun t ↦ (γ a)⁻¹ * γ t) ⁻¹' (compactIsotropySubgroup (p := p) hP :
      Set (RestrictedUnitary p P)) := by rw [huniv]; exact mem_univ b
  exact hb

/-- The ends of a chain of `C¹` curves of `U_res` are in the same coset of `N Z(2P - 1)`. -/
theorem inv_mul_mem_compactIsotropySubgroup_of_reach
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ (Restricted p P))
      (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
        (symmetry (p := p) hP)).antiFixedSpace
      (Subgroup.centralizer {symmetry (p := p) hP}) V
      (fun x ↦ UnitaryGroup.exp (x : skewAdjoint.submodule ℝ (Restricted p P))) τ)
    {x y : RestrictedUnitary p P} {L : ℝ}
    (h : (MBLieGroup.leftFinsler (commFinsler p P)).toFinslerLengthStructure.Reach x y L) :
    x⁻¹ * y ∈ compactIsotropySubgroup hP := by
  induction h with
  | refl x =>
    rw [inv_mul_cancel]
    exact one_mem _
  | @cons γ a b y L hγ hab _ ih =>
    have h1 := mul_mem (inv_mul_mem_compactIsotropySubgroup_of_isCkCurve hS hγ a b) ih
    rwa [show (γ a)⁻¹ * γ b * ((γ b)⁻¹ * y) = (γ a)⁻¹ * y by group] at h1

/-- **Points of the restricted Grassmannian at finite distance are in the same orbit of the
compact perturbations of the identity.** -/
theorem inv_mul_mem_compactIsotropySubgroup_of_dist_lt_top
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ (Restricted p P))
      (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
        (symmetry (p := p) hP)).antiFixedSpace
      (Subgroup.centralizer {symmetry (p := p) hP}) V
      (fun x ↦ UnitaryGroup.exp (x : skewAdjoint.submodule ℝ (Restricted p P))) τ)
    (g h : RestrictedUnitary p P)
    (hd : (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist (hS.proj g) (hS.proj h) <
      ⊤) :
    g⁻¹ * h ∈ compactIsotropySubgroup hP := by
  rw [hS.dist_quotientMetric_eq_iInf UnitaryGroup.isExp_exp (isAdInvariantOn_commFinsler hP)]
    at hd
  obtain ⟨k, hk⟩ := iInf_lt_top.1 hd
  obtain ⟨⟨L, hL⟩, _⟩ := iInf_lt_top.1 hk
  have h1 := mul_mem (inv_mul_mem_compactIsotropySubgroup_of_reach hS hL)
    (mem_compactIsotropySubgroup_of_mem_centralizer hP (inv_mem k.2))
  rwa [show g⁻¹ * (h * (k : RestrictedUnitary p P)) * (k : RestrictedUnitary p P)⁻¹ =
    g⁻¹ * h by group] at h1

variable (hH : ¬ FiniteDimensional ℂ H)

include hH in
/-- **Hopf–Rinow in the restricted Grassmannian, for the metric of the `p`-norm** ([AL08]):
**two points at finite distance are joined by a minimizing geodesic.** If the distance between
`π(g)` and `π(h)` in `U_res / Z(2P - 1)` is finite, there is `X` codiagonal with `‖X‖ ≤ π/2`
(the operator norm) such that `π(h) = π(g e^X)` and the distance is `‖[P, X]‖_p = ‖X‖_p`, the
length of `t ↦ π(g e^{tX})`. -/
theorem exists_minimizing_geodesic_of_dist_lt_top
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ (Restricted p P))
      (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
        (symmetry (p := p) hP)).antiFixedSpace
      (Subgroup.centralizer {symmetry (p := p) hP}) V
      (fun x ↦ UnitaryGroup.exp (x : skewAdjoint.submodule ℝ (Restricted p P))) τ)
    (g h : RestrictedUnitary p P)
    (hd : (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist (hS.proj g) (hS.proj h) <
      ⊤) :
    ∃ X : skewAdjoint.submodule ℝ (Restricted p P),
      X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
        (symmetry (p := p) hP)).antiFixedSpace ∧
      ‖(X : Restricted p P).toCLM‖ ≤ Real.pi / 2 ∧
      hS.proj h = hS.proj (g * UnitaryGroup.exp X) ∧
      (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist (hS.proj g) (hS.proj h) =
        ENNReal.ofReal ‖comm (X : Restricted p P)‖ := by
  have h1 := exists_minimizing_geodesic_of_finrank_eq hH hS g (g⁻¹ * h)
    (finrank_eq_of_mem_compactIsotropySubgroup hP
      (inv_mul_mem_compactIsotropySubgroup_of_dist_lt_top hS g h hd))
  rwa [mul_inv_cancel_left] at h1

include hH in
/-- **Hopf–Rinow in the connected component**: for `u` in the connected component of `1` in
`U_res`, the points `π(g)` and `π(g u)` are joined by a minimizing geodesic. -/
theorem exists_minimizing_geodesic_of_mem_connectedComponent
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ (Restricted p P))
      (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
        (symmetry (p := p) hP)).antiFixedSpace
      (Subgroup.centralizer {symmetry (p := p) hP}) V
      (fun x ↦ UnitaryGroup.exp (x : skewAdjoint.submodule ℝ (Restricted p P))) τ)
    (g : RestrictedUnitary p P) {u : RestrictedUnitary p P}
    (hu : u ∈ connectedComponent (1 : RestrictedUnitary p P)) :
    ∃ X : skewAdjoint.submodule ℝ (Restricted p P),
      X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
        (symmetry (p := p) hP)).antiFixedSpace ∧
      ‖(X : Restricted p P).toCLM‖ ≤ Real.pi / 2 ∧
      hS.proj (g * u) = hS.proj (g * UnitaryGroup.exp X) ∧
      (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist (hS.proj g)
        (hS.proj (g * u)) = ENNReal.ofReal ‖comm (X : Restricted p P)‖ := by
  have := MBLieGroup.isTopologicalGroup (skewAdjoint.submodule ℝ (Restricted p P))
    (RestrictedUnitary p P)
  have hopen := Subgroup.isOpen_of_mem_nhds _ (compactIsotropySubgroup_mem_nhds hS)
  have hclosed := Subgroup.isClosed_of_isOpen _ hopen
  have hmem : u ∈ compactIsotropySubgroup hP :=
    IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ (one_mem _) hu
  exact exists_minimizing_geodesic_of_finrank_eq hH hS g u
    (finrank_eq_of_mem_compactIsotropySubgroup hP hmem)

end Slice

end Restricted

end LocallyConvex.LieGroups
