/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The quotient distance on `G ⧸ K` ([Lar19, §3.2])

Let `G` be a group, `K` a subgroup and `d : G → G → [0, ∞]` a function with `d(g, g) = 0`, the
triangle inequality, and invariant for the right action of `K`: `d(g k, h k) = d(g, h)` for
`k ∈ K`. No symmetry is assumed, and `d(g, h) = 0` need not force `g = h`: this is the setting
of the distance of a Finsler metric on a Lie group which is right invariant for `K`
([Lar19, Definition 3.6]). This file contains only the metric part; no smooth structure enters.

## Main definitions

* `IsRightInvariantDist d K`: the hypotheses above.
* `quotDist d K`: the **quotient distance** `ḋ(gK, hK) = inf {d(g k₁, h k₂) : k₁, k₂ ∈ K}` on
  `G ⧸ K` ([Lar19, Definition 3.9]).

## Main results

* `IsRightInvariantDist.quotDist_mk_eq_iInf_right`, `quotDist_mk_eq_iInf_left`,
  `quotDist_mk_le`: `ḋ(gK, hK) = inf_k d(g, h k) = inf_k d(g k, h) ≤ d(g, h)`
  ([Lar19, (3.1)]).
* `IsRightInvariantDist.quotDist_self`, `quotDist_triangle`, `quotDist_comm`: `ḋ` vanishes on
  the diagonal and satisfies the triangle inequality; it is symmetric if `d` is.
* `IsRightInvariantDist.quotDist_mk_eq_iInf_inv_mul`, `quotDist_smul`: if `d` is left
  invariant, then `ḋ(gK, hK) = inf_k d(k, g⁻¹ h)` and `ḋ` is invariant for the action of `G`
  on `G ⧸ K` ([Lar19, Remark 3.11]).
* `IsRightInvariantDist.eq_of_quotDist_eq_zero`: if the cosets of `K` are closed for `d`, in
  the sense that `inf_k d(g, h k) = 0` only for `g ∈ h K`, then `ḋ(x, y) = 0` implies `x = y`
  (cf. [Lar19, Remark 3.10]).
* `IsRightInvariantDist.completeSpace_quotient`: **[Lar19, Theorem 3.12]** for symmetric `d`: if
  `(G, d)` is complete, then `(G ⧸ K, ḋ)` is complete.
* `IsForwardCauchy`, `IsForwardComplete`, `IsRightInvariantDist.isForwardComplete_quotDist`:
  **[Lar19, Theorem 3.12]** without symmetry: if `(G, d)` is forward complete, then
  `(G ⧸ K, ḋ)` is forward complete.

## Implementation notes

* [Lar19, Theorem 3.12] is stated for a metric space `(G, dist_μ)`. For a symmetric `d`,
  completeness is that of the uniform structure of the extended pseudo-distance `d`.
* For an asymmetric `d` the notion used is **forward completeness**: a sequence is forward
  Cauchy if `d(uₙ, uₘ) < ε` for all large `n ≤ m`, and it converges to `x` if `d(uₙ, x) → 0`.
  Other notions (backward Cauchy sequences, convergence `d(x, uₙ) → 0`) are not treated; the
  backward statements follow by applying the forward ones to `(g, h) ↦ d(h, g)`.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open scoped ENNReal Topology
open Filter

namespace LocallyConvex.LieGroups

variable {G : Type*} [Group G]

/-- A function `d : G → G → [0, ∞]` vanishing on the diagonal, with the triangle inequality,
and invariant for the right action of the subgroup `K` (cf. [Lar19, Definition 3.6]). It need
not be symmetric. -/
structure IsRightInvariantDist (d : G → G → ℝ≥0∞) (K : Subgroup G) : Prop where
  self : ∀ g, d g g = 0
  triangle : ∀ g h l, d g l ≤ d g h + d h l
  mul_right : ∀ k ∈ K, ∀ g h, d (g * k) (h * k) = d g h

/-- Reindexing an infimum over the subgroup `K` by a left translation. -/
theorem iInf_subgroup_mul_left (K : Subgroup G) (F : G → ℝ≥0∞) (a : G) (k₀ : K) :
    ⨅ k : K, F (a * k₀ * k) = ⨅ k : K, F (a * k) :=
  (Equiv.mulLeft k₀).iInf_congr fun k ↦ by simp [mul_assoc]

/-- **The quotient distance** `ḋ(gK, hK) = inf {d(g k₁, h k₂) : k₁, k₂ ∈ K}`
([Lar19, Definition 3.9]). -/
noncomputable def quotDist (d : G → G → ℝ≥0∞) (K : Subgroup G) (x y : G ⧸ K) : ℝ≥0∞ :=
  Quotient.liftOn₂' x y (fun g h ↦ ⨅ (k₁ : K) (k₂ : K), d (g * k₁) (h * k₂)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    rw [QuotientGroup.leftRel_apply] at ha hb
    obtain ⟨ka, rfl⟩ : ∃ k : K, a₂ = a₁ * k := ⟨⟨_, ha⟩, by simp⟩
    obtain ⟨kb, rfl⟩ : ∃ k : K, b₂ = b₁ * k := ⟨⟨_, hb⟩, by simp⟩
    rw [iInf_subgroup_mul_left K (fun g ↦ ⨅ k₂ : K, d g (b₁ * kb * k₂)) a₁]
    exact (iInf_congr fun k₁ : K ↦
      iInf_subgroup_mul_left K (fun h ↦ d (a₁ * k₁) h) b₁ kb).symm)

theorem quotDist_mk (d : G → G → ℝ≥0∞) (K : Subgroup G) (g h : G) :
    quotDist d K (g : G ⧸ K) (h : G ⧸ K) = ⨅ (k₁ : K) (k₂ : K), d (g * k₁) (h * k₂) :=
  rfl

namespace IsRightInvariantDist

variable {d : G → G → ℝ≥0∞} {K : Subgroup G} (H : IsRightInvariantDist d K)

include H

/-- **[Lar19, (3.1)]**: `ḋ(gK, hK) = inf_k d(g, h k)`. -/
theorem quotDist_mk_eq_iInf_right (g h : G) :
    quotDist d K (g : G ⧸ K) (h : G ⧸ K) = ⨅ k : K, d g (h * k) := by
  rw [quotDist_mk]
  refine le_antisymm ?_ (le_iInf₂ fun k₁ k₂ ↦ iInf_le_of_le (k₂ * k₁⁻¹) ?_)
  · exact iInf_le_of_le 1 (by simp)
  · rw [← H.mul_right k₁ k₁.2 g]
    simp [mul_assoc]

/-- **[Lar19, (3.1)]**: `ḋ(gK, hK) = inf_k d(g k, h)`. -/
theorem quotDist_mk_eq_iInf_left (g h : G) :
    quotDist d K (g : G ⧸ K) (h : G ⧸ K) = ⨅ k : K, d (g * k) h := by
  rw [quotDist_mk]
  refine le_antisymm ?_ (le_iInf₂ fun k₁ k₂ ↦ iInf_le_of_le (k₁ * k₂⁻¹) ?_)
  · exact le_iInf fun k ↦ iInf₂_le_of_le k 1 (by simp)
  · rw [← H.mul_right k₂ k₂.2 _ h]
    simp [mul_assoc]

/-- **[Lar19, (3.1)]**: `ḋ(gK, hK) ≤ d(g, h)`. -/
theorem quotDist_mk_le (g h : G) : quotDist d K (g : G ⧸ K) (h : G ⧸ K) ≤ d g h := by
  rw [H.quotDist_mk_eq_iInf_right]
  exact iInf_le_of_le 1 (by simp)

theorem quotDist_self (x : G ⧸ K) : quotDist d K x x = 0 := by
  induction x using QuotientGroup.induction_on with
  | H g => exact le_antisymm ((H.quotDist_mk_le g g).trans (H.self g).le) bot_le

/-- The quotient distance satisfies the triangle inequality. -/
theorem quotDist_triangle (x y z : G ⧸ K) :
    quotDist d K x z ≤ quotDist d K x y + quotDist d K y z := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H h => ?_
  induction z using QuotientGroup.induction_on with | H l => ?_
  rw [H.quotDist_mk_eq_iInf_left g h, H.quotDist_mk_eq_iInf_right h l, ENNReal.iInf_add]
  refine le_iInf fun k ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun k' ↦ ?_
  calc quotDist d K (g : G ⧸ K) (l : G ⧸ K)
      ≤ d (g * k) (l * k') := by
        rw [quotDist_mk]; exact (iInf_le _ k).trans (iInf_le _ k')
    _ ≤ d (g * k) h + d h (l * k') := H.triangle _ _ _

/-- If `d` is symmetric, so is the quotient distance. -/
theorem quotDist_comm (hsymm : ∀ g h, d g h = d h g) (x y : G ⧸ K) :
    quotDist d K x y = quotDist d K y x := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H h => ?_
  rw [H.quotDist_mk_eq_iInf_right, H.quotDist_mk_eq_iInf_left]
  exact iInf_congr fun k ↦ hsymm _ _

/-- **[Lar19, Remark 3.11]**: if `d` is left invariant, `ḋ(gK, hK) = inf_k d(k, g⁻¹ h)`, the
distance from `K` to `g⁻¹ h`. -/
theorem quotDist_mk_eq_iInf_inv_mul (hleft : ∀ a g h, d (a * g) (a * h) = d g h) (g h : G) :
    quotDist d K (g : G ⧸ K) (h : G ⧸ K) = ⨅ k : K, d k (g⁻¹ * h) := by
  rw [H.quotDist_mk_eq_iInf_left]
  refine iInf_congr fun k ↦ ?_
  rw [← hleft g⁻¹ (g * k) h, inv_mul_cancel_left]

/-- **[Lar19, Remark 3.11]**: if `d` is left invariant, the quotient distance is invariant for
the action of `G` on `G ⧸ K`. -/
theorem quotDist_smul (hleft : ∀ a g h, d (a * g) (a * h) = d g h) (a : G) (x y : G ⧸ K) :
    quotDist d K (a • x) (a • y) = quotDist d K x y := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H h => ?_
  change quotDist d K ((a * g : G) : G ⧸ K) ((a * h : G) : G ⧸ K) = _
  rw [H.quotDist_mk_eq_iInf_right, H.quotDist_mk_eq_iInf_right]
  exact iInf_congr fun k ↦ by rw [mul_assoc, hleft]

/-- If the cosets of `K` are closed for `d`, in the sense that `inf_k d(g, h k) = 0` only for
`g ∈ h K`, then the quotient distance separates points (cf. [Lar19, Remark 3.10], where `d` is
a metric and `K` is closed). -/
theorem eq_of_quotDist_eq_zero
    (hclosed : ∀ g h : G, ⨅ k : K, d g (h * k) = 0 → h⁻¹ * g ∈ K) {x y : G ⧸ K}
    (hxy : quotDist d K x y = 0) : x = y := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H h => ?_
  rw [H.quotDist_mk_eq_iInf_right] at hxy
  exact (QuotientGroup.eq.2 (hclosed g h hxy)).symm

/-- The extended pseudo-metric structure on `G` defined by a symmetric `d`. -/
@[reducible] noncomputable def pseudoEMetricSpace (hsymm : ∀ g h, d g h = d h g) :
    PseudoEMetricSpace G where
  edist := d
  edist_self := H.self
  edist_comm := hsymm
  edist_triangle := H.triangle

/-- The extended pseudo-metric structure on `G ⧸ K` defined by the quotient distance of a
symmetric `d`. -/
@[reducible] noncomputable def pseudoEMetricSpaceQuotient (hsymm : ∀ g h, d g h = d h g) :
    PseudoEMetricSpace (G ⧸ K) where
  edist := quotDist d K
  edist_self := H.quotDist_self
  edist_comm := H.quotDist_comm hsymm
  edist_triangle := H.quotDist_triangle

/-- **[Lar19, Theorem 3.12]**, for a symmetric `d`: if `(G, d)` is complete, then `G ⧸ K` is
complete for the quotient distance. A sequence of `G ⧸ K` with `ḋ(xₙ, xₙ₊₁) < 2⁻ⁿ` lifts to a
sequence of `G` with `d(gₙ, gₙ₊₁) < 2⁻ⁿ`. -/
theorem completeSpace_quotient (hsymm : ∀ g h, d g h = d h g)
    (hG : @CompleteSpace G (H.pseudoEMetricSpace hsymm).toUniformSpace) :
    @CompleteSpace (G ⧸ K) (H.pseudoEMetricSpaceQuotient hsymm).toUniformSpace := by
  let _ := H.pseudoEMetricSpace hsymm
  let _ := H.pseudoEMetricSpaceQuotient hsymm
  refine EMetric.complete_of_convergent_controlled_sequences (fun n ↦ 1 / 2 ^ n)
    (fun n ↦ ENNReal.div_pos one_ne_zero (by simp)) fun u hu ↦ ?_
  -- lift the sequence step by step
  have step : ∀ (n : ℕ) (g : {g : G // (g : G ⧸ K) = u n}),
      ∃ g' : {g : G // (g : G ⧸ K) = u (n + 1)}, d g.1 g'.1 < 1 / 2 ^ n := by
    rintro n ⟨g, hg⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (u (n + 1))
    have hlt : quotDist d K (g : G ⧸ K) (h : G ⧸ K) < 1 / 2 ^ n := by
      rw [hg, hh]; exact hu n n (n + 1) le_rfl (Nat.le_succ n)
    rw [H.quotDist_mk_eq_iInf_right, iInf_lt_iff] at hlt
    obtain ⟨k, hk⟩ := hlt
    exact ⟨⟨h * k, by rw [← hh]; exact (QuotientGroup.mk_mul_of_mem h k.2)⟩, hk⟩
  choose next hnext using step
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (u 0)
  let s : (n : ℕ) → {g : G // (g : G ⧸ K) = u n} :=
    fun n ↦ Nat.rec ⟨g₀, hg₀⟩ (fun n g ↦ next n g) n
  have hs : ∀ n, edist (s n).1 (s (n + 1)).1 ≤ 1 / 2 ^ n := fun n ↦ (hnext n (s n)).le
  have hc : CauchySeq fun n ↦ (s n).1 :=
    cauchySeq_of_edist_le_geometric_two 1 ENNReal.one_ne_top hs
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨(g : G ⧸ K), ?_⟩
  rw [tendsto_iff_edist_tendsto_0] at hg ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ ↦ bot_le)
    fun n ↦ ?_
  change quotDist d K (u n) (g : G ⧸ K) ≤ d (s n).1 g
  exact (congrArg (quotDist d K · (g : G ⧸ K)) (s n).2).symm.trans_le (H.quotDist_mk_le _ _)

end IsRightInvariantDist

/-! ### Forward completeness, without symmetry -/

/-- A sequence is **forward Cauchy** for a (possibly asymmetric) distance `d` if
`d(uₙ, uₘ) < ε` for all large `n ≤ m`. For a symmetric `d` these are the Cauchy sequences. -/
def IsForwardCauchy {X : Type*} (d : X → X → ℝ≥0∞) (u : ℕ → X) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → ∀ m, n ≤ m → d (u n) (u m) < ε

/-- `(X, d)` is **forward complete** if each forward Cauchy sequence `u` has a limit `x`, in the
sense that `d(uₙ, x) → 0`. -/
def IsForwardComplete {X : Type*} (d : X → X → ℝ≥0∞) : Prop :=
  ∀ u : ℕ → X, IsForwardCauchy d u → ∃ x, Tendsto (fun n ↦ d (u n) x) atTop (𝓝 0)

namespace IsRightInvariantDist

variable {d : G → G → ℝ≥0∞} {K : Subgroup G} (H : IsRightInvariantDist d K)

include H

/-- **[Lar19, Theorem 3.12], without symmetry**: if `(G, d)` is forward complete, then `G ⧸ K`
is forward complete for the quotient distance. A forward Cauchy sequence of `G ⧸ K` has a
subsequence with `ḋ(xᵢ, xᵢ₊₁) < 2⁻ⁱ`, which lifts to a sequence of `G` with
`d(gᵢ, gᵢ₊₁) < 2⁻ⁱ`; this one is forward Cauchy. -/
theorem isForwardComplete_quotDist (hG : IsForwardComplete d) :
    IsForwardComplete (quotDist d K) := by
  intro u hu
  set r : ℕ → ℝ≥0∞ := fun i ↦ (2⁻¹ : ℝ≥0∞) ^ i with hr
  have hrpos : ∀ i, 0 < r i := fun i ↦ ENNReal.pow_pos (by simp) i
  have hrr : ∀ i, r (i + 1) + r (i + 1) = r i := fun i ↦ by
    simp only [hr, pow_succ]
    rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have hr0 : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  choose N hN using fun i ↦ hu (r i) (hrpos i)
  -- a subsequence `φ` with `φ i ≥ N i`, `φ i ≥ i`, monotone
  let φ : ℕ → ℕ := fun i ↦ Nat.rec (N 0) (fun i a ↦ max (a + 1) (N (i + 1))) i
  have hφs : ∀ i, φ (i + 1) = max (φ i + 1) (N (i + 1)) := fun _ ↦ rfl
  have hφN : ∀ i, N i ≤ φ i := fun i ↦ by
    cases i with
    | zero => exact le_rfl
    | succ i => rw [hφs]; exact le_max_right _ _
  have hφm : ∀ i, φ i ≤ φ (i + 1) := fun i ↦ by
    rw [hφs]; exact (Nat.le_succ _).trans (le_max_left _ _)
  have hφi : ∀ i, i ≤ φ i := fun i ↦ by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => rw [hφs]; exact (Nat.succ_le_succ ih).trans (le_max_left _ _)
  -- lift the subsequence step by step
  have step : ∀ (i : ℕ) (g : {g : G // (g : G ⧸ K) = u (φ i)}),
      ∃ g' : {g : G // (g : G ⧸ K) = u (φ (i + 1))}, d g.1 g'.1 < r i := by
    rintro i ⟨g, hg⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (u (φ (i + 1)))
    have hlt : quotDist d K (g : G ⧸ K) (h : G ⧸ K) < r i := by
      rw [hg, hh]; exact hN i _ (hφN i) _ (hφm i)
    rw [H.quotDist_mk_eq_iInf_right, iInf_lt_iff] at hlt
    obtain ⟨k, hk⟩ := hlt
    exact ⟨⟨h * k, by rw [← hh]; exact (QuotientGroup.mk_mul_of_mem h k.2)⟩, hk⟩
  choose next hnext using step
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (u (φ 0))
  let s : (i : ℕ) → {g : G // (g : G ⧸ K) = u (φ i)} :=
    fun i ↦ Nat.rec ⟨g₀, hg₀⟩ (fun i g ↦ next i g) i
  have hs : ∀ i, d (s i).1 (s (i + 1)).1 ≤ r i := fun i ↦ (hnext i (s i)).le
  have hsum : ∀ n j, d (s n).1 (s (n + j)).1 + (r (n + j) + r (n + j)) ≤ r n + r n := by
    intro n j
    induction j with
    | zero => simp [H.self]
    | succ j ih =>
      refine le_trans ?_ ih
      calc d (s n).1 (s (n + (j + 1))).1 + (r (n + (j + 1)) + r (n + (j + 1)))
          ≤ d (s n).1 (s (n + j)).1 + d (s (n + j)).1 (s (n + j + 1)).1 + r (n + j) := by
            rw [← add_assoc n j 1, hrr]
            exact add_le_add_left (H.triangle _ _ _) _
        _ ≤ d (s n).1 (s (n + j)).1 + r (n + j) + r (n + j) := by
            gcongr; exact hs _
        _ = d (s n).1 (s (n + j)).1 + (r (n + j) + r (n + j)) := add_assoc _ _ _
  have hc : IsForwardCauchy d fun i ↦ (s i).1 := by
    intro ε hε
    obtain ⟨M, hM⟩ := (ENNReal.tendsto_atTop_zero.1 hr0) (ε / 2 / 2)
      (ENNReal.half_pos (ENNReal.half_pos hε.ne').ne')
    refine ⟨M, fun n hn m hnm ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
    refine lt_of_le_of_lt (le_trans le_self_add (hsum n j)) ?_
    by_cases htop : ε = ⊤
    · rw [htop]
      have h1 : r n ≤ 1 := pow_le_one₀ (by simp) (by simp)
      exact (add_le_add h1 h1).trans_lt (by simp)
    · exact (add_le_add (hM n hn) (hM n hn)).trans_lt
        ((ENNReal.add_halves (ε / 2)).symm ▸ ENNReal.half_lt_self hε.ne' htop)
  obtain ⟨g, hg⟩ := hG _ hc
  refine ⟨(g : G ⧸ K), ENNReal.tendsto_atTop_zero.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hu (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨I, hI⟩ := (ENNReal.tendsto_atTop_zero.1 hg) (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hni : n ≤ φ (max I n) := (le_max_right I n).trans (hφi _)
  calc quotDist d K (u n) (g : G ⧸ K)
      ≤ quotDist d K (u n) (u (φ (max I n))) + quotDist d K (u (φ (max I n))) (g : G ⧸ K) :=
        H.quotDist_triangle _ _ _
    _ ≤ ε / 2 + d (s (max I n)).1 g := by
        refine add_le_add (hN₁ n hn _ hni).le ?_
        exact (congrArg (quotDist d K · (g : G ⧸ K)) (s (max I n)).2).symm.trans_le
          (H.quotDist_mk_le _ _)
    _ ≤ ε / 2 + ε / 2 := by gcongr; exact hI _ (le_max_left I n)
    _ = ε := ENNReal.add_halves ε

end IsRightInvariantDist

end LocallyConvex.LieGroups
