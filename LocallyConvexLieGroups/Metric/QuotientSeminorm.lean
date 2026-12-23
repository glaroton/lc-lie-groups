/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.Uniform

/-!
# The quotient seminorm and the two quotient distances on `G ⧸ K` ([Lar19, §3.1–§3.4])

Let `G` be a Lie group with Lie algebra `L(G) = E`, `K` a subgroup, `𝔨 ⊆ E` a subspace (in the
applications, the Lie algebra of `K`) and `ν` a Finsler seminorm on `E`. We consider the left
invariant metric of `ν` on `G`, and we assume that `ν` is invariant under `Ad(k)`, `k ∈ K`
([Lar19, Remark 3.7]).

The homogeneous space is `M = G ⧸ K`, **without a manifold structure**: following
[Lar19, Remark 3.2], a `C¹` curve of `M` is the projection `t ↦ Γ(t) K` of a `C¹` curve `Γ` of
`G`, and its speed is read on the lift. The quotient Finsler metric of [Lar19, Definition 3.17]
is, for a left invariant metric ([Lar19, Proposition 3.18(2)]),
`μ̄(Γ̇ K) = inf {|Γ⁻¹ Γ̇ - z| : z ∈ 𝔨}`. This is the speed of `Γ` for the left invariant metric of
the **quotient seminorm** `q(v) = inf {ν(v - z) : z ∈ 𝔨}` on `E`, which vanishes on `𝔨`. Hence
the length `L_M` of [Lar19, Definition 3.20] is the `q`-length of a lift, and the distance `d_M`
is the quotient distance of the `q`-distance of `G`.

## Main definitions

* `MBLieGroup.quotSeminorm ν 𝔨`: the quotient seminorm `q`, as a Finsler seminorm on `E`
  ([Lar19, Definition 3.17 and Proposition 3.18(2)]).
* `MBLieGroup.IsAdInvariantOn K ν`: `ν(Ad(k) v) = ν(v)` for `k ∈ K`.
* `MBLieGroup.coDist ν K` : the distance `ḋ` of [Lar19, Definition 3.9] on `G ⧸ K`.
* `MBLieGroup.pathDist ν 𝔨 K`: the distance `d_M` of [Lar19, Definition 3.20] on `G ⧸ K`.

## Main results

* `MBLieGroup.quotSeminorm_le_add`: `q(v) ≤ q(w) + ν(v - w)` ([Lar19, (3.2)]).
* `MBLieGroup.IsAdInvariantOn.dist_mul_right`: the distance of `G` is invariant for right
  translations by `K` ([Lar19, Definition 3.6 and Remark 3.7]).
* `MBLieGroup.IsAdInvariantOn.quotSeminorm`: if `Ad(k) 𝔨 ⊆ 𝔨` for `k ∈ K`
  ([Lar19, Remark 3.15]), the quotient seminorm is `Ad(K)`-invariant.
* `MBLieGroup.pathDist_le_coDist`: `d_M ≤ ḋ` (**[Lar19, Lemma 3.22]**).

## Implementation notes

* Only left invariant metrics are treated. [Lar19, §3] allows any Finsler metric on `G` that is
  right invariant for `K`, and L-uniform from Lemma 3.19 on.
* That the `q`-length of a lift does not depend on the lift ([Lar19, Proposition 3.18(1)]), and
  the equality `d_M = ḋ` ([Lar19, Theorem 3.26]), need that `K` integrates the curves of `𝔨`;
  they are not in this file.
* `𝔨` is not assumed closed, and it is not related to `K` here: each statement carries the
  hypothesis it uses.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-! ### The quotient seminorm -/

section Seminorm

variable (ν : FinslerSeminorm E) (𝔨 : Submodule ℝ E)

/-- The function `v ↦ inf {ν(v - z) : z ∈ 𝔨}`. -/
noncomputable def quotSeminormFun (v : E) : ℝ := ⨅ z : 𝔨, ν (v - z)

variable {ν 𝔨}

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
theorem quotSeminormFun_le_sub (v : E) (z : 𝔨) : quotSeminormFun ν 𝔨 v ≤ ν (v - z) :=
  ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact ν.nonneg _⟩ z

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
theorem quotSeminormFun_nonneg (v : E) : 0 ≤ quotSeminormFun ν 𝔨 v := le_ciInf fun _ ↦ ν.nonneg _

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- **[Lar19, (3.2)]**, one-sided: `q(v) ≤ q(w) + ν(v - w)`. -/
theorem quotSeminormFun_le_add (v w : E) :
    quotSeminormFun ν 𝔨 v ≤ quotSeminormFun ν 𝔨 w + ν (v - w) := by
  have h : quotSeminormFun ν 𝔨 v - ν (v - w) ≤ quotSeminormFun ν 𝔨 w := le_ciInf fun z ↦ by
    have h1 := quotSeminormFun_le_sub (ν := ν) v z
    have h2 := ν.add_le (v - w) (w - z)
    rw [sub_add_sub_cancel] at h2
    linarith
  linarith

variable (ν 𝔨) in
/-- **The quotient seminorm** `q(v) = inf {ν(v - z) : z ∈ 𝔨}`, a Finsler seminorm on `E` that
vanishes on `𝔨` ([Lar19, Definition 3.17], in the form of Proposition 3.18(2)). -/
noncomputable def quotSeminorm : FinslerSeminorm E where
  toFun := quotSeminormFun ν 𝔨
  nonneg' := quotSeminormFun_nonneg
  add_le' v w := by
    refine le_ciInf_add_ciInf fun z₁ z₂ ↦ ?_
    have h := quotSeminormFun_le_sub (ν := ν) (v + w) (z₁ + z₂)
    have h2 := ν.add_le (v - z₁) (w - z₂)
    have e : v + w - ((z₁ + z₂ : 𝔨) : E) = v - z₁ + (w - z₂) := by
      push_cast; abel
    rw [e] at h
    exact h.trans h2
  smul_eq' c hc v := by
    rcases hc.eq_or_lt with rfl | hc
    · rw [zero_smul, zero_mul]
      refine le_antisymm ?_ (quotSeminormFun_nonneg _)
      simpa using quotSeminormFun_le_sub (ν := ν) (𝔨 := 𝔨) 0 0
    · refine le_antisymm ?_ ?_
      · have h : ∀ z : 𝔨, quotSeminormFun ν 𝔨 (c • v) / c ≤ ν (v - z) := fun z ↦ by
          have := quotSeminormFun_le_sub (ν := ν) (c • v) (c • z)
          rw [Submodule.coe_smul, ← smul_sub, ν.smul_eq hc.le] at this
          rwa [div_le_iff₀' hc]
        have := le_ciInf h
        rwa [div_le_iff₀' hc] at this
      · have h : ∀ z : 𝔨, c * quotSeminormFun ν 𝔨 v ≤ ν (c • v - z) := fun z ↦ by
          have := quotSeminormFun_le_sub (ν := ν) v (c⁻¹ • z)
          have e : c • (v - ((c⁻¹ • z : 𝔨) : E)) = c • v - z := by
            rw [smul_sub, Submodule.coe_smul, smul_inv_smul₀ hc.ne']
          rw [← e, ν.smul_eq hc.le]
          exact mul_le_mul_of_nonneg_left this hc.le
        exact le_ciInf h
  continuous' := by
    refine continuous_iff_continuousAt.2 fun w ↦ ?_
    have hc : Continuous fun v : E ↦ ν (v - w) :=
      ν.continuous.comp (continuous_id.sub continuous_const)
    have hc' : Continuous fun v : E ↦ ν (w - v) :=
      ν.continuous.comp (continuous_const.sub continuous_id)
    have h1 : Tendsto (fun v : E ↦ quotSeminormFun ν 𝔨 w + ν (v - w)) (𝓝 w)
        (𝓝 (quotSeminormFun ν 𝔨 w)) := by
      simpa using (tendsto_const_nhds (x := quotSeminormFun ν 𝔨 w)).add (hc.tendsto w)
    have h2 : Tendsto (fun v : E ↦ quotSeminormFun ν 𝔨 w - ν (w - v)) (𝓝 w)
        (𝓝 (quotSeminormFun ν 𝔨 w)) := by
      simpa using (tendsto_const_nhds (x := quotSeminormFun ν 𝔨 w)).sub (hc'.tendsto w)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1
      (fun v ↦ by have := quotSeminormFun_le_add (ν := ν) (𝔨 := 𝔨) w v; simp only; linarith)
      (fun v ↦ quotSeminormFun_le_add v w)

omit [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
theorem quotSeminorm_apply (v : E) : quotSeminorm ν 𝔨 v = ⨅ z : 𝔨, ν (v - z) := rfl

omit [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
theorem quotSeminorm_le_sub (v : E) (z : 𝔨) : quotSeminorm ν 𝔨 v ≤ ν (v - z) :=
  quotSeminormFun_le_sub v z

omit [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- The quotient seminorm is at most `ν`. -/
theorem quotSeminorm_le (v : E) : quotSeminorm ν 𝔨 v ≤ ν v := by
  simpa using quotSeminorm_le_sub (ν := ν) (𝔨 := 𝔨) v 0

omit [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- **[Lar19, (3.2)]**, one-sided: `q(v) ≤ q(w) + ν(v - w)`. -/
theorem quotSeminorm_le_add (v w : E) :
    quotSeminorm ν 𝔨 v ≤ quotSeminorm ν 𝔨 w + ν (v - w) :=
  quotSeminormFun_le_add v w

omit [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- The quotient seminorm does not change when a vector of `𝔨` is added. -/
theorem quotSeminorm_add_mem (v : E) {z : E} (hz : z ∈ 𝔨) :
    quotSeminorm ν 𝔨 (v + z) = quotSeminorm ν 𝔨 v := by
  have h : ∀ (v : E) {z : E}, z ∈ 𝔨 → quotSeminorm ν 𝔨 (v + z) ≤ quotSeminorm ν 𝔨 v :=
    fun v z hz ↦ le_ciInf fun y ↦ by
      have := quotSeminorm_le_sub (ν := ν) (v + z) (⟨z, hz⟩ + y)
      have e : v + z - ((⟨z, hz⟩ + y : 𝔨) : E) = v - y := by push_cast; abel
      rwa [e] at this
  refine le_antisymm (h v hz) ?_
  simpa using h (v + z) (𝔨.neg_mem hz)

omit [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
theorem quotSeminorm_of_mem {z : E} (hz : z ∈ 𝔨) : quotSeminorm ν 𝔨 z = 0 := by
  simpa using quotSeminorm_add_mem (ν := ν) 0 hz

end Seminorm

/-! ### Invariance under `Ad(K)` -/

section AdK

variable (K : Subgroup G) (ν : FinslerSeminorm E)

/-- The seminorm `ν` is **invariant under `Ad(K)`**: `ν(Ad(k) v) = ν(v)` for `k ∈ K`
([Lar19, Remark 3.7]). -/
def IsAdInvariantOn : Prop := ∀ k ∈ K, ∀ v : E, ν (Ad E k v : E) = ν v

variable {K ν}

theorem IsAdInvariant.isAdInvariantOn (hν : IsAdInvariant G ν) : IsAdInvariantOn K ν :=
  fun k _ v ↦ hν k v

namespace IsAdInvariantOn

variable (hν : IsAdInvariantOn K ν)

include hν

/-- **[Lar19, Remark 3.7]**: for an `Ad(K)`-invariant seminorm, right translations by elements
of `K` are isometries of the left invariant metric. -/
theorem dist_mul_right {k : G} (hk : k ∈ K) (x y : G) :
    (leftFinsler ν).dist (x * k) (y * k) = (leftFinsler ν).dist x y := by
  have hle : ∀ (k : G), k ∈ K → ∀ x y : G,
      (leftFinsler ν).dist (x * k) (y * k) ≤ (leftFinsler ν).dist x y :=
    fun k hk x y ↦ FinslerLengthStructure.dist_map_le_of_le _ _
      (smoothMBM_mul_right (E := E) k 1)
      (fun p ↦ by
        have e : (leftFinsler ν).toFun (tangentMap E E (fun x ↦ x * k) p) =
            (leftFinsler ν).toFun p := by
          rw [leftFinsler_tangentMap_mul_right, hν _ (K.inv_mem hk), leftFinsler_apply]
        exact e.le) x y
  refine le_antisymm (hle k hk x y) ?_
  simpa using hle k⁻¹ (K.inv_mem hk) (x * k) (y * k)

/-- The distance of an `Ad(K)`-invariant seminorm satisfies the hypotheses of the quotient
distance ([Lar19, Definition 3.6]). -/
theorem isRightInvariantDist : IsRightInvariantDist (leftFinsler (G := G) ν).dist K where
  self := (leftFinsler (G := G) ν).toFinslerLengthStructure.dist_self
  triangle := (leftFinsler (G := G) ν).toFinslerLengthStructure.dist_triangle
  mul_right _ hk g h := hν.dist_mul_right hk g h

/-- **The quotient seminorm is `Ad(K)`-invariant** if `Ad(k) 𝔨 ⊆ 𝔨` for `k ∈ K`
([Lar19, Remark 3.15]). -/
theorem quotSeminorm {𝔨 : Submodule ℝ E} (h𝔨 : ∀ k ∈ K, ∀ z ∈ 𝔨, (Ad E k z : E) ∈ 𝔨) :
    IsAdInvariantOn K (quotSeminorm ν 𝔨) := by
  have hle : ∀ k ∈ K, ∀ v : E,
      MBLieGroup.quotSeminorm ν 𝔨 (Ad E k v : E) ≤ MBLieGroup.quotSeminorm ν 𝔨 v :=
    fun k hk v ↦ le_ciInf fun z ↦ by
      have := quotSeminorm_le_sub (ν := ν) (𝔨 := 𝔨) (Ad E k v : E) ⟨_, h𝔨 k hk z z.2⟩
      have e : (Ad E k v : E) - (Ad E k (z : E) : E) = (Ad E k (v - (z : E)) : E) :=
        ((Ad E k).map_sub v (z : E)).symm
      exact this.trans_eq ((congrArg ν e).trans (hν k hk _))
  intro k hk v
  refine le_antisymm (hle k hk v) ?_
  have := hle k⁻¹ (K.inv_mem hk) (Ad E k v : E)
  have e : (Ad E k⁻¹ (Ad E k v : E) : E) = v := by
    have h := DFunLike.congr_fun (Ad_mul (E := E) k⁻¹ k) v
    rw [inv_mul_cancel, Ad_one] at h
    exact h.symm
  exact (congrArg (MBLieGroup.quotSeminorm ν 𝔨) e).ge.trans this

end IsAdInvariantOn

end AdK

/-! ### The two quotient distances -/

section Distances

variable (ν : FinslerSeminorm E) (𝔨 : Submodule ℝ E) (K : Subgroup G)

/-- **The quotient distance** `ḋ(gK, hK) = inf {d(g k₁, h k₂) : k₁, k₂ ∈ K}` of the left
invariant metric of `ν` ([Lar19, Definition 3.9]). -/
noncomputable def coDist : G ⧸ K → G ⧸ K → ℝ≥0∞ := quotDist (leftFinsler (G := G) ν).dist K

/-- **The distance `d_M` of the quotient Finsler metric** on `M = G ⧸ K`
([Lar19, Definition 3.20]): the infimum of the lengths, for the left invariant metric of the
quotient seminorm, of the `C¹` curves of `G` joining the two cosets. -/
noncomputable def pathDist : G ⧸ K → G ⧸ K → ℝ≥0∞ :=
  quotDist (leftFinsler (G := G) (quotSeminorm ν 𝔨)).dist K

variable {ν 𝔨 K}

/-- The distance of the quotient seminorm is at most the distance of `ν`. -/
theorem dist_quotSeminorm_le (x y : G) :
    (leftFinsler (quotSeminorm ν 𝔨)).dist x y ≤ (leftFinsler ν).dist x y := by
  have := FinslerLengthStructure.dist_map_le_of_le
    (leftFinsler (G := G) ν).toFinslerLengthStructure
    (leftFinsler (G := G) (quotSeminorm ν 𝔨)).toFinslerLengthStructure
    (smoothMBM_mul_right (E := E) (1 : G) 1)
    (fun p ↦ by
      have e : (leftFinsler (quotSeminorm ν 𝔨)).toFun (tangentMap E E (fun x ↦ x * (1 : G)) p) =
          quotSeminorm ν 𝔨 (leftTriv E p) := by
        rw [leftFinsler_tangentMap_mul_right, inv_one, Ad_one]; rfl
      have e' : (leftFinsler ν).toFun p = ν (leftTriv E p) := leftFinsler_apply ν p
      exact (e.trans_le (quotSeminorm_le _)).trans e'.ge) x y
  simpa using this

/-- **[Lar19, Lemma 3.22]**: `d_M ≤ ḋ`. -/
theorem pathDist_le_coDist (x y : G ⧸ K) : pathDist ν 𝔨 K x y ≤ coDist ν K x y := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H h => ?_
  rw [pathDist, coDist, quotDist_mk, quotDist_mk]
  exact iInf₂_mono fun k₁ k₂ ↦ dist_quotSeminorm_le _ _

end Distances

end LocallyConvex.LieGroups.MBLieGroup
