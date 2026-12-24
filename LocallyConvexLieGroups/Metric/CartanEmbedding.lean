/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientLift
public import LocallyConvexLieGroups.Metric.QuotientHom
public import LocallyConvexLieGroups.Metric.LocalMinimality
public import LocallyConvexLieGroups.Metric.Uniform
public import LocallyConvexLieGroups.Metric.Exponential

/-!
# Minimality of geodesics in a symmetric quotient, by the Cartan embedding

Let `σ` be an automorphism of the Lie group `G`, and `ν` an `Ad`-invariant reversible seminorm
with `ν ∘ L(σ) = ν`, so that `σ` is an isometry of the bi-invariant distance `d`. The map
`u ↦ u σ(u)⁻¹` (the Cartan embedding of `G / G^σ`) satisfies

  `d(1, u σ(u)⁻¹) ≤ d(1, u) + d(u, u σ(u)⁻¹) = d(1, u) + d(σ(u), 1) ≤ 2 d(1, u)`.

If `L(σ) X = -X` and `σ(k) = k`, then `u = e^X k` has `u σ(u)⁻¹ = e^{2X}`. Hence, if
`d(1, e^{2X}) = ν(2X)` (which holds in the exponential ball of [Lar19, Theorem 4.11]),

  `ν(X) ≤ d(1, e^X k)` for each `k ∈ G^σ`:

the distance from `e^X` to the subgroup `G^σ` is `ν(X)`, attained at `k = 1`, and by
[Lar19, Theorem 3.26(2)] the curve `t ↦ e^{tX} G^σ` is minimizing in `G / G^σ`, of length `ν(X)`.

For the unitary orbit of a symmetry of a C⋆-algebra, with the operator norm, this is the
minimality of the geodesics of the Grassmann manifold of length `< π/2`
([H. Porta, L. Recht, *Minimality of geodesics in Grassmann manifolds*][PR87]).

## Main results

* `MBLieGroup.IsHom.dist_map_le`: a morphism with `ν ∘ L(σ) = ν` does not increase distances.
* `MBLieGroup.IsHom.dist_one_mul_inv_map_le`: `d(1, u σ(u)⁻¹) ≤ 2 d(1, u)`.
* `MBLieGroup.IsHom.le_dist_exp_mul`: `ν(X) ≤ d(1, e^X k)` for `L(σ) X = -X`, `σ(k) = k`,
  `ν(2X) < R`.
* `MBLieGroup.IsHom.iInf_dist_exp_mul_eq`: `inf {d(g, g e^X k) : σ(k) = k} = ν(X)`.

## Infinite-dimensional and asymmetric subtleties

* `ν` is `Ad`-invariant and reversible; both are used (right invariance, and `d(u, 1) = d(1, u)`).
* The exponential ball of radius `R` is a hypothesis (`IsExpBall`); the bound is for `ν(2X) < R`,
  the open condition. For the unitary group, `‖X‖ < π/2`.
* No completeness and no norm are used: the model is a locally convex space.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [H. Porta, L. Recht, *Minimality of geodesics in Grassmann manifolds*][PR87]
-/

@[expose] public section

open Set
open scoped ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.MBLieGroup.IsHom

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  {σ : G →* G} (hσ : IsHom E E σ) {ν : FinslerSeminorm E}

include hσ

/-- **A morphism whose differential preserves `ν` does not increase the distance.** -/
theorem dist_map_le (hθ : ∀ v, ν (hσ.lieMap v) = ν v) (x y : G) :
    (leftFinsler ν).dist (σ x) (σ y) ≤ (leftFinsler ν).dist x y :=
  FinslerLengthStructure.dist_map_le_of_le _ _ (hσ 1) (fun p ↦ by
    change ν (leftTriv E (tangentMap E E σ p)) ≤ ν (leftTriv E p)
    rw [hσ.leftTriv_tangentMap]
    exact (hθ _).le) x y

/-- **The Cartan embedding `u ↦ u σ(u)⁻¹` at most doubles the distance to `1`.** -/
theorem dist_one_mul_inv_map_le (hν : IsAdInvariant G ν) (hrev : ν.IsReversible)
    (hθ : ∀ v, ν (hσ.lieMap v) = ν v) (u : G) :
    (leftFinsler ν).dist 1 (u * (σ u)⁻¹) ≤ 2 * (leftFinsler ν).dist 1 u := by
  have h1 := (leftFinsler (G := G) ν).toFinslerLengthStructure.dist_triangle 1 u (u * (σ u)⁻¹)
  have h2 : (leftFinsler ν).dist u (u * (σ u)⁻¹) = (leftFinsler ν).dist 1 (σ u)⁻¹ := by
    have h := dist_mul_left (ν := ν) u 1 (σ u)⁻¹
    rwa [mul_one] at h
  have h3 : (leftFinsler ν).dist 1 (σ u)⁻¹ = (leftFinsler ν).dist (σ u) 1 := by
    have h := MBLieGroup.dist_mul_right hν (σ u) 1 (σ u)⁻¹
    rw [one_mul, inv_mul_cancel] at h
    exact h.symm
  have h4 : (leftFinsler ν).dist (σ u) 1 ≤ (leftFinsler ν).dist u 1 := by
    have h := hσ.dist_map_le hθ u 1
    rwa [map_one] at h
  have h5 : (leftFinsler ν).dist u 1 = (leftFinsler ν).dist 1 u :=
    dist_comm_of_isReversible hrev u 1
  calc (leftFinsler ν).dist 1 (u * (σ u)⁻¹)
      ≤ (leftFinsler ν).dist 1 u + (leftFinsler ν).dist u (u * (σ u)⁻¹) := h1
    _ = (leftFinsler ν).dist 1 u + (leftFinsler ν).dist (σ u) 1 := by rw [h2, h3]
    _ ≤ (leftFinsler ν).dist 1 u + (leftFinsler ν).dist 1 u := by
        rw [← h5]; exact add_le_add le_rfl h4
    _ = 2 * (leftFinsler ν).dist 1 u := (two_mul _).symm

variable {exp : E → G} {log : G → E} {R : ℝ}

/-- **The distance from `e^X` to the fixed points of `σ`**: `ν(X) ≤ d(1, e^X k)` if
`L(σ) X = -X`, `σ(k) = k` and `2X` is in the exponential ball. -/
theorem le_dist_exp_mul (hexp : IsExp E exp) (hB : IsExpBall E ν exp log R)
    (hν : IsAdInvariant G ν) (hrev : ν.IsReversible) (hθ : ∀ v, ν (hσ.lieMap v) = ν v)
    {X : E} (hX : hσ.lieMap X = -X) (hR : ν ((2 : ℝ) • X) < R) {k : G} (hk : σ k = k) :
    ENNReal.ofReal (ν X) ≤ (leftFinsler ν).dist 1 (exp X * k) := by
  have hσexp : σ (exp X) = exp (-X) := by
    have h := hexp.map_hom hexp hσ X
    rw [← hX]
    exact h
  have h2X : exp ((2 : ℝ) • X) = exp X * exp X := by
    have h := hexp.map_add_smul X 1 1
    rwa [one_add_one_eq_two, one_smul] at h
  have he : exp X * k * (σ (exp X * k))⁻¹ = exp ((2 : ℝ) • X) := by
    rw [map_mul, hk, hσexp, hexp.exp_neg, mul_inv_rev, inv_inv, mul_assoc,
      mul_inv_cancel_left, h2X]
  have h := hσ.dist_one_mul_inv_map_le hν hrev hθ (exp X * k)
  rw [he, hB.dist_exp hexp hν hR, ν.smul_eq zero_le_two, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat] at h
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h

/-- **The distance from `g e^X` to the coset `g G^σ` is `ν(X)`**, attained at `g`: by
[Lar19, Theorem 3.26(2)] this is the distance of the quotient metric between `g G^σ` and
`g e^X G^σ`, and `t ↦ g e^{tX} G^σ` is a minimizing curve. -/
theorem iInf_dist_exp_mul_eq (hexp : IsExp E exp) (hB : IsExpBall E ν exp log R)
    (hν : IsAdInvariant G ν) (hrev : ν.IsReversible) (hθ : ∀ v, ν (hσ.lieMap v) = ν v)
    {X : E} (hX : hσ.lieMap X = -X) (hR : ν ((2 : ℝ) • X) < R) (g : G) :
    ⨅ k : σ.eqLocus (MonoidHom.id G), (leftFinsler ν).dist g (g * exp X * k) =
      ENNReal.ofReal (ν X) := by
  have e : ∀ k : σ.eqLocus (MonoidHom.id G), (leftFinsler ν).dist g (g * exp X * k) =
      (leftFinsler ν).dist 1 (exp X * k) := fun k ↦ by
    have h := dist_mul_left (ν := ν) g 1 (exp X * k)
    rwa [mul_one, ← mul_assoc] at h
  simp only [e]
  refine le_antisymm ?_ (le_iInf fun k ↦ hσ.le_dist_exp_mul hexp hB hν hrev hθ hX hR k.2)
  refine (iInf_le _ (1 : σ.eqLocus (MonoidHom.id G))).trans ?_
  have h := hexp.dist_exp_le_of_isAdInvariant hν 0 X
  rw [hexp.exp_zero, sub_zero] at h
  rwa [Subgroup.coe_one, mul_one]

end LocallyConvex.LieGroups.MBLieGroup.IsHom
