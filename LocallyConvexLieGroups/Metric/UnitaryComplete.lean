/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitaryOrbit
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Completeness of the unitary group and of the unitary orbit of a symmetry

Let `A` be a unital C⋆-algebra and `d` the bi-invariant distance of `U(A)` given by the operator
norm. The chordal distance is dominated by `d`: `‖u - v‖ ≤ d(u, v)` if `d(u, v) < π`, since
`‖e^X - 1‖ = 2 sin(‖X‖/2) ≤ ‖X‖`. Hence a `d`-Cauchy sequence converges in norm to a unitary,
and it converges for `d` since `d(1, w) = ‖log w‖` near `1`: **`(U(A), d)` is complete**. By
[Lar19, Theorem 3.26(4)], the unitary orbit `U(A) / Z(s)` of a symmetry `s` is complete for the
quotient distance.

## Main results

* `UnitaryGroup.norm_val_sub_val_le`: `‖u - v‖ ≤ d(u, v)` if `d(u, v) < π`.
* `UnitaryGroup.completeSpace_dist`: `(U(A), d)` is complete.
* `UnitaryGroup.completeSpace_orbit`: the orbit of a symmetry is complete for the quotient
  distance ([Lar19, Theorem 3.26(4)]).

## Subtleties

* Completeness is that of the uniform structure of the distance, which is given explicitly:
  the types `U(A)` and `U(A) ⧸ Z(s)` carry no metric space instance.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.UnitaryGroup

universe u

variable {A : Type u} [CStarAlgebra A]

/-- `‖e^X - 1‖ ≤ ‖X‖` for a skew-adjoint `X` with `‖X‖ ≤ π`. -/
theorem norm_val_exp_sub_one_le {X : skewAdjoint.submodule ℝ A} (hX : ‖X‖ ≤ Real.pi) :
    ‖val (exp X) - 1‖ ≤ ‖X‖ := by
  have h := selfAdjoint.norm_sq_expUnitary_sub_one (x := toSelfAdjoint X)
    (by rwa [norm_toSelfAdjoint])
  rw [norm_toSelfAdjoint, ← val_exp_eq] at h
  have hc := Real.one_sub_sq_div_two_le_cos (x := ‖X‖)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h]; linarith

/-- **The chordal distance is dominated by the bi-invariant distance**: `‖u - v‖ ≤ d(u, v)` if
`d(u, v) < π`. -/
theorem norm_val_sub_val_le {u v : UnitaryGroup A}
    (h : (MBLieGroup.leftFinsler (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))).dist u v <
      ENNReal.ofReal Real.pi) :
    ‖val u - val v‖ ≤ ((MBLieGroup.leftFinsler
      (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))).dist u v).toReal := by
  set ν := MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A)
  have e : (MBLieGroup.leftFinsler ν).dist 1 (u⁻¹ * v) = (MBLieGroup.leftFinsler ν).dist u v := by
    rw [← MBLieGroup.dist_mul_left (ν := ν) u⁻¹ u v, inv_mul_cancel]
  have hw : u⁻¹ * v ∈ ballTwo := by
    rw [ballTwo_eq, mem_ofPred_eq, e]; exact h
  have hd := dist_one_eq_norm_log hw
  rw [e] at hd
  rw [hd, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hval : val u - val v = val u * (1 - val (u⁻¹ * v)) := by
    rw [val_mul, val_inv, mul_sub, mul_one, ← mul_assoc,
      Unitary.mul_star_self_of_mem (val_mem u), one_mul]
  rw [hval, CStarRing.norm_coe_unitary_mul ⟨val u, val_mem u⟩, ← norm_neg, neg_sub]
  conv_lhs => rw [← exp_log hw]
  exact norm_val_exp_sub_one_le (norm_log_lt hw).le

variable {K : Subgroup (UnitaryGroup A)}

/-- **`U(A)` is complete for the bi-invariant distance of the operator norm.** -/
theorem completeSpace_dist
    (hν : MBLieGroup.IsAdInvariantOn K (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A)))
    (hsymm : ∀ g h : UnitaryGroup A,
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))).dist g h =
        (MBLieGroup.leftFinsler (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))).dist h g) :
    @CompleteSpace (UnitaryGroup A)
      (hν.isRightInvariantDist.pseudoEMetricSpace hsymm).toUniformSpace := by
  set ν := MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A)
  have hhalf : ∀ N : ℕ, ((1 / 2 : ℝ)) ^ N ≤ 1 := fun N ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have hpi : ∀ N : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ N) < ENNReal.ofReal Real.pi := fun N ↦
    (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 (lt_of_le_of_lt (hhalf N) (by
      linarith [Real.pi_gt_three]))
  refine @EMetric.complete_of_convergent_controlled_sequences _
    (hν.isRightInvariantDist.pseudoEMetricSpace hsymm)
    (fun N ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ N))
    (fun N ↦ ENNReal.ofReal_pos.2 (by positivity)) fun u hu ↦ ?_
  have hu' : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      (MBLieGroup.leftFinsler ν).dist (u n) (u m) < ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := hu
  -- the sequence is Cauchy in norm
  have hnorm : ∀ N n m : ℕ, N ≤ n → N ≤ m → ‖val (u n) - val (u m)‖ ≤ (1 / 2 : ℝ) ^ N :=
    fun N n m hn hm ↦ (norm_val_sub_val_le ((hu' N n m hn hm).trans (hpi N))).trans
      (ENNReal.toReal_le_of_le_ofReal (by positivity) (hu' N n m hn hm).le)
  have hcauchy : CauchySeq fun n ↦ val (u n) := by
    refine cauchySeq_of_le_geometric_two (C := 2) fun n ↦ ?_
    rw [dist_eq_norm]
    refine (hnorm n n (n + 1) le_rfl (Nat.le_succ n)).trans (le_of_eq ?_)
    rw [div_self two_ne_zero, one_div_pow]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hmem : a ∈ unitary A :=
    isClosed_unitary.mem_of_tendsto ha (Eventually.of_forall fun n ↦ val_mem (u n))
  set x : UnitaryGroup A := (⟨a, hmem⟩ : (unitary A : Set A)) with hx
  have hvalx : val x = a := rfl
  -- convergence for the distance
  have key : ∀ N n : ℕ, N ≤ n →
      (MBLieGroup.leftFinsler ν).dist (u n) x ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
    intro N n hn
    have h1 : ‖a - val (u n)‖ ≤ (1 / 2 : ℝ) ^ N :=
      le_of_tendsto (ha.sub_const (val (u n))).norm
        (eventually_atTop.2 ⟨N, fun m hm ↦ hnorm N m n hm hn⟩)
    have hw : (u n)⁻¹ * x ∈ ballTwo := by
      change ‖val ((u n)⁻¹ * x) - 1‖ < 2
      have e : val ((u n)⁻¹ * x) - 1 = star (val (u n)) * (a - val (u n)) := by
        rw [val_mul, val_inv, hvalx, mul_sub, Unitary.star_mul_self_of_mem (val_mem (u n))]
      rw [e, CStarRing.norm_coe_unitary_mul ⟨star (val (u n)), Unitary.star_mem (val_mem (u n))⟩]
      linarith [hhalf N]
    have e : (MBLieGroup.leftFinsler ν).dist (u n) x =
        (MBLieGroup.leftFinsler ν).dist 1 ((u n)⁻¹ * x) := by
      rw [← MBLieGroup.dist_mul_left (ν := ν) (u n)⁻¹ (u n) x, inv_mul_cancel]
    rw [e, dist_one_eq_norm_log hw]
    refine ENNReal.ofReal_le_ofReal ?_
    have htend : Tendsto (fun m ↦ (u n)⁻¹ * u m) atTop (𝓝 ((u n)⁻¹ * x)) := by
      refine tendsto_subtype_rng.2 ?_
      exact ha.const_mul (star (val (u n)))
    have hlog := ((continuousOn_log.continuousAt (isOpen_ballTwo.mem_nhds hw)).tendsto.comp
      htend).norm
    refine le_of_tendsto hlog (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)
    have hlt := hu' N n m hn hm
    have e' : (MBLieGroup.leftFinsler ν).dist (u n) (u m) =
        (MBLieGroup.leftFinsler ν).dist 1 ((u n)⁻¹ * u m) := by
      rw [← MBLieGroup.dist_mul_left (ν := ν) (u n)⁻¹ (u n) (u m), inv_mul_cancel]
    rw [e'] at hlt
    have hwm : (u n)⁻¹ * u m ∈ ballTwo := by
      rw [ballTwo_eq, mem_ofPred_eq]; exact hlt.trans (hpi N)
    rw [dist_one_eq_norm_log hwm] at hlt
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hlt).le
  refine ⟨x, (@EMetric.tendsto_atTop _ _ (hν.isRightInvariantDist.pseudoEMetricSpace hsymm)
    _ _ u x).2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ N) < ε := by
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · exact ⟨0, ENNReal.ofReal_lt_top⟩
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (ENNReal.toReal_pos hε.ne' hεtop)
        (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨N, (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hεtop).2 hN⟩
  exact ⟨N, fun n hn ↦ (key N n hn).trans_lt hN⟩

/-- **The unitary orbit of a symmetry is complete for the quotient distance**
([Lar19, Theorem 3.26(4)]). -/
theorem completeSpace_orbit {s : UnitaryGroup A} (hs : s * s = 1) :
    @CompleteSpace (UnitaryGroup A ⧸ Subgroup.centralizer {s})
      (MBLieGroup.pathPseudoEMetricSpace
        (𝔨 := (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).fixedSpace) isExp_exp
        (isAdInvariant.isAdInvariantOn (K := Subgroup.centralizer {s}))
        (isSplitLieSubgroup_centralizer hs).exp_mem (fun v ↦ norm_neg v)).toUniformSpace :=
  MBLieGroup.completeSpace_pathDist isExp_exp
    (isAdInvariant.isAdInvariantOn (K := Subgroup.centralizer {s}))
    (isSplitLieSubgroup_centralizer hs).exp_mem (fun v ↦ norm_neg v)
    (completeSpace_dist (isAdInvariant.isAdInvariantOn (K := Subgroup.centralizer {s})) _)

end LocallyConvex.LieGroups.UnitaryGroup
