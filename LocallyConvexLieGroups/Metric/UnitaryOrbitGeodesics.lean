/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitaryOrbit
public import LocallyConvexLieGroups.Metric.CartanEmbedding

/-!
# Minimality of geodesics in the unitary orbit of a symmetry

Let `s` be a symmetry of a unital C⋆-algebra `A`, `Z(s)` its centralizer in `U(A)`, and `X` a
skew-adjoint element with `s X s* = -X` and `‖X‖ < π/2`. Then

  `inf {d(g, g e^X k) : k ∈ Z(s)} = ‖X‖`,

so the distance of the quotient metric between `g Z(s)` and `g e^X Z(s)` is `‖X‖`, the length of
`t ↦ g e^{tX} Z(s)`: **the geodesics of the Grassmann manifold of length `< π/2` are minimizing**
([H. Porta, L. Recht, *Minimality of geodesics in Grassmann manifolds*][PR87], for the operator
norm). The proof is by the Cartan embedding `u ↦ u s u⁻¹ s`
(`MBLieGroup.IsHom.le_dist_exp_mul`), which reduces it to the minimality of `t ↦ e^{2tX}` in the
unitary group ([Lar19, Theorem 4.11] with `R = π`).

## Main results

* `UnitaryGroup.le_dist_exp_mul_centralizer`: `‖X‖ ≤ d(1, e^X k)` for `k ∈ Z(s)`.
* `UnitaryGroup.iInf_dist_exp_mul_centralizer`: `inf {d(g, g e^X k) : k ∈ Z(s)} = ‖X‖`.
* `UnitaryGroup.exists_isSlice_centralizer_dist_exp`: on the manifold `U(A) / Z(s)`, the
  distance of the quotient metric between `π(g)` and `π(g e^X)` is `‖X‖`.

## Subtleties

* Normalization: in [PR87] the Grassmann manifold is the set of symmetries with the norm of
  `A`, where `t ↦ e^{tX} s e^{-tX}` has speed `‖X s - s X‖ = 2 ‖X‖`; the statement there is for
  geodesics of length `< π`, which is `‖X‖ < π/2` for the quotient metric used here.
* The bound is for `‖X‖ < π/2` (the open condition); the case `‖X‖ = π/2` is not treated.
* Nothing is claimed on uniqueness of the minimizing curve, which fails for the operator norm.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [H. Porta, L. Recht, *Minimality of geodesics in Grassmann manifolds*][PR87]
-/

@[expose] public section

open Set
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.UnitaryGroup

universe u

variable {A : Type u} [CStarAlgebra A] {s : UnitaryGroup A} {X : skewAdjoint.submodule ℝ A}

/-- **`‖X‖ ≤ d(1, e^X k)`** for `X` anticommuting with the symmetry `s`, `‖X‖ < π/2`, and `k` in
the centralizer of `s`. -/
theorem le_dist_exp_mul_centralizer
    (hX : X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).antiFixedSpace)
    (hXn : ‖X‖ < Real.pi / 2) {k : UnitaryGroup A} (hk : k ∈ Subgroup.centralizer {s}) :
    ENNReal.ofReal ‖X‖ ≤ (MBLieGroup.leftFinsler
      (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))).dist 1 (exp X * k) := by
  have hk' : MBLieGroup.conjHom s k = k := by
    change s * k * s⁻¹ = k
    rw [Subgroup.mem_centralizer_iff.1 hk s (mem_singleton s), mul_inv_cancel_right]
  have h2 : ‖(2 : ℝ) • X‖ < Real.pi := by
    rw [norm_smul, Real.norm_ofNat]
    linarith
  exact (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).le_dist_exp_mul isExp_exp
    isExpBall isAdInvariant (fun v ↦ norm_neg v) (fun v ↦ isAdInvariant s v) hX h2 hk'

/-- **The distance from `g e^X` to the coset `g Z(s)` is `‖X‖`.** -/
theorem iInf_dist_exp_mul_centralizer
    (hX : X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).antiFixedSpace)
    (hXn : ‖X‖ < Real.pi / 2) (g : UnitaryGroup A) :
    ⨅ k : Subgroup.centralizer {s}, (MBLieGroup.leftFinsler
      (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))).dist g (g * exp X * k) =
      ENNReal.ofReal ‖X‖ := by
  have e : ∀ k : Subgroup.centralizer {s}, (MBLieGroup.leftFinsler
      (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))).dist g (g * exp X * k) =
      (MBLieGroup.leftFinsler
        (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))).dist 1 (exp X * k) := fun k ↦ by
    have h := MBLieGroup.dist_mul_left
      (ν := MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A)) g 1 (exp X * k)
    rwa [mul_one, ← mul_assoc] at h
  simp only [e]
  refine le_antisymm ?_ (le_iInf fun k ↦ le_dist_exp_mul_centralizer hX hXn k.2)
  refine (iInf_le _ (1 : Subgroup.centralizer {s})).trans ?_
  rw [Subgroup.coe_one, mul_one, dist_one_exp (hXn.trans (by linarith [Real.pi_pos]))]

/-- **The geodesics of the unitary orbit of a symmetry of length `< π/2` are minimizing**
([PR87]): on the manifold `U(A) / Z(s)` of `UnitaryGroup.exists_isSlice_centralizer`, the
distance of the quotient metric between `π(g)` and `π(g e^X)` is `‖X‖`, for `X` anticommuting
with `s` and `‖X‖ < π/2`. -/
theorem exists_isSlice_centralizer_dist_exp (hs : s * s = 1) :
    ∃ (V : Set (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).antiFixedSpace)
      (τ : UnitaryGroup A → (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).antiFixedSpace)
      (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A)
        (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).antiFixedSpace
        (Subgroup.centralizer {s}) V (fun x ↦ exp (x : skewAdjoint.submodule ℝ A)) τ),
      ∀ (g : UnitaryGroup A) (X : skewAdjoint.submodule ℝ A),
        X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).antiFixedSpace →
        ‖X‖ < Real.pi / 2 →
        (hS.quotientMetric (isAdInvariant.isAdInvariantOn (K := Subgroup.centralizer {s}))).dist
          (hS.proj g) (hS.proj (g * exp X)) = ENNReal.ofReal ‖X‖ := by
  obtain ⟨V, τ, hS, -, hd, -⟩ := exists_isSlice_centralizer hs
  exact ⟨V, τ, hS, fun g X hX hXn ↦ by
    rw [hd g (g * exp X)]
    exact iInf_dist_exp_mul_centralizer hX hXn g⟩

end LocallyConvex.LieGroups.UnitaryGroup
