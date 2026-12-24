/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.SymmetricSubgroup
public import LocallyConvexLieGroups.Metric.QuotientLift

/-!
# Minimal vectors of a symmetric decomposition

Let `σ` be an involutive automorphism of the Banach–Lie group `G`, with `θ = L(σ)`,
`𝔨 = ker(θ - 1)` and `𝔪 = ker(θ + 1)`, so that `G / G^σ` is a manifold modeled on `𝔪`
(`MBLieGroup.isSplitLieSubgroup_eqLocus`). If the Finsler seminorm `ν` is reversible and
invariant under `θ`, then **every `v ∈ 𝔪` is a minimal vector** ([Lar19, Definition 3.27]):

`ν(v) = inf {ν(v - z) : z ∈ 𝔨}`,

since `v = ((v - z) - θ(v - z))/2`. Hence the quotient seminorm of `L(G) / 𝔨` restricted to `𝔪`
is `ν`, and the one-parameter groups `t ↦ exp(t v)`, `v ∈ 𝔪`, are isometric lifts of their
projections to `G / G^σ`.

## Main results

* `MBLieGroup.IsHom.isMinimalVector_of_mem_antiFixedSpace`.
* `MBLieGroup.IsHom.length_exp_eq_of_mem_antiFixedSpace`.

## Infinite-dimensional and asymmetric subtleties

* The seminorm has to be reversible: for an asymmetric `ν` the argument gives only
  `2 ν(v) ≤ ν(v - z) + ν(-(v - z))`.
* That `t ↦ exp(t v)` is an isometric lift does not say that its projection is short in
  `G / G^σ`: by [Lar19, Theorem 3.29] that is equivalent to
  `d(1, exp(v)) = inf_k d(1, exp(v) k)`, which is a global statement.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.MBLieGroup.IsHom

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  {σ : G →* G} (hσ : IsHom E E σ) {ν : FinslerSeminorm E}

/-- **The elements of `𝔪` are minimal vectors** ([Lar19, Definition 3.27]), for a reversible
seminorm invariant under `L(σ)`. -/
theorem isMinimalVector_of_mem_antiFixedSpace (hθ : ∀ v, ν (hσ.lieEnd v) = ν v)
    (hrev : ν.IsReversible) {v : E} (hv : v ∈ hσ.antiFixedSpace) :
    IsMinimalVector ν hσ.fixedSpace v := by
  refine le_antisymm (le_ciInf fun z ↦ ?_) (quotSeminorm_le v)
  have hz : hσ.lieEnd (z : E) = z := z.2
  have hv' : hσ.lieEnd v = -v := hv
  have e1 : ν (v + z) = ν (v - z) := by
    have h := hθ (v - z)
    rw [hσ.lieEnd_sub, hz, hv'] at h
    have e : -v - (z : E) = -(v + z) := by abel
    rw [e, hrev] at h
    exact h
  have e2 : (2 : ℝ) • v = (v - z) + (v + z) := by rw [two_smul]; abel
  have h2 := ν.add_le (v - z) (v + z)
  rw [← e2, ν.smul_eq zero_le_two, e1] at h2
  linarith

/-- For `v ∈ 𝔪`, the curve `t ↦ exp(t v)` is an isometric lift of its projection to `G / G^σ`
([Lar19, Theorem 3.29]). -/
theorem length_exp_eq_of_mem_antiFixedSpace {exp : E → G} (hexp : IsExp E exp)
    (hθ : ∀ v, ν (hσ.lieEnd v) = ν v) (hrev : ν.IsReversible) {v : E}
    (hv : v ∈ hσ.antiFixedSpace) (a b : ℝ) :
    (leftFinsler (quotSeminorm ν hσ.fixedSpace)).length (fun t : ℝ ↦ exp (t • v)) a b =
      (leftFinsler ν).length (fun t : ℝ ↦ exp (t • v)) a b :=
  (hσ.isMinimalVector_of_mem_antiFixedSpace hθ hrev hv).length_exp_eq hexp a b

end LocallyConvex.LieGroups.MBLieGroup.IsHom
