/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.Uniform
public import LocallyConvexLieGroups.LieAlgebra.AdjointAction

/-!
# The quotient Finsler metric and the two quotient distances on `G ⧸ K` ([Lar19, §3.1–§3.4])

Let `G` be a Lie group with Lie algebra `L(G) = E`, `K` a subgroup, `𝔨 ⊆ E` a subspace (in the
applications, the Lie algebra of `K`) and `μ` a Finsler metric on `G` that is right invariant
for `K` ([Lar19, Definition 3.6]) and L-uniform ([Lar19, Definition 2.4]). The main case is the
left invariant metric of a Finsler seminorm `ν` on `E` that is invariant under `Ad(k)`, `k ∈ K`
([Lar19, Remark 3.7]).

The homogeneous space is `M = G ⧸ K`, **without a manifold structure**: following
[Lar19, Remark 3.2], a `C¹` curve of `M` is the projection `t ↦ Γ(t) K` of a `C¹` curve `Γ` of
`G`, and its speed is read on the lift. The quotient Finsler metric of [Lar19, Definition 3.17],
`μ̄(Γ̇ K) = inf {|Γ̇ - Γ z|_Γ : z ∈ 𝔨}`, is then a field of Finsler seminorms on `G`
(`quotField μ 𝔨`) that vanishes on the vectors `g z`, `z ∈ 𝔨`. In the left trivialization,
`μ` is the family of Finsler seminorms `x ↦ |g x|_g` on `E` (`trivSeminorm μ g`), and `μ̄` is the
family of their quotient seminorms by `𝔨`. For an L-uniform `μ` it is continuous along `C¹`
curves ([Lar19, Lemma 3.19(1)]), so that it is a Finsler length structure on `G`
(`quotLengthStructure`): its length is the length `L_M` of [Lar19, Definition 3.20], and the
distance `d_M` is the quotient distance of its distance.

For the left invariant metric of `ν` ([Lar19, Proposition 3.18(2)]), `μ̄` is the left invariant
metric of the **quotient seminorm** `q(v) = inf {ν(v - z) : z ∈ 𝔨}` on `E`.

## Main definitions

* `MBLieGroup.quotSeminorm ν 𝔨`: the quotient seminorm `q`, as a Finsler seminorm on `E`
  ([Lar19, Definition 3.17 and Proposition 3.18(2)]).
* `MBLieGroup.leftVec E g x`: the vector `g x ∈ T_g G`, for `x` in the model space.
* `MBLieGroup.trivSeminorm μ g`: the Finsler seminorm `x ↦ |g x|_g` on `E`.
* `MBLieGroup.IsRightInvariantOn K μ`: `|v k|_{g k} = |v|_g` for `k ∈ K`
  ([Lar19, Definition 3.6]).
* `MBLieGroup.quotField μ 𝔨`: the quotient Finsler metric, on `G` ([Lar19, Definition 3.17]).
* `MBLieGroup.quotLengthStructure 𝔨 hL`: the same, as a Finsler length structure, for an
  L-uniform `μ`.
* `MBLieGroup.IsAdInvariantOn K ν`: `ν(Ad(k) v) = ν(v)` for `k ∈ K`.
* `MBLieGroup.coDist ν K` : the distance `ḋ` of [Lar19, Definition 3.9] on `G ⧸ K`, for the left
  invariant metric of `ν`. For a general `μ` it is `quotDist μ.dist K`.
* `MBLieGroup.pathDist ν 𝔨 K`: the distance `d_M` of [Lar19, Definition 3.20] on `G ⧸ K`, for
  the left invariant metric of `ν`. For a general `μ` it is
  `quotDist (quotLengthStructure 𝔨 hL).dist K`.

## Main results

* `MBLieGroup.quotSeminorm_le_add`: `q(v) ≤ q(w) + ν(v - w)` ([Lar19, (3.2)]).
* `MBLieGroup.IsRightInvariantOn.dist_mul_right`: the distance of `G` is invariant for right
  translations by `K` ([Lar19, Definition 3.6]). Left invariant case:
  `MBLieGroup.IsAdInvariantOn.dist_mul_right` ([Lar19, Remark 3.7]).
* `MBLieGroup.isRightInvariantOn_leftFinsler_iff`: the left invariant metric of `ν` is right
  invariant for `K` iff `ν` is `Ad(K)`-invariant.
* `MBLieGroup.IsRightInvariantOn.quotField_tangentMap_mul_right`: if `Ad(k) 𝔨 ⊆ 𝔨` for `k ∈ K`
  ([Lar19, Remark 3.15]), the quotient Finsler metric is right invariant for `K`
  ([Lar19, Proposition 3.18(1)]). Left invariant case: `MBLieGroup.IsAdInvariantOn.quotSeminorm`.
* `MBLieGroup.IsLUniform.continuous_quotField_velocity`: **[Lar19, Lemma 3.19(1)]**.
* `MBLieGroup.IsLUniform.quotField_le`: **[Lar19, Lemma 3.19(3)]**: `μ̄(h v) ≤ L(h) μ̄(v)`.
* `MBLieGroup.quotLengthStructure_leftFinsler`: for the left invariant metric of `ν`, the
  quotient length structure is the left invariant metric of `q`.
* `MBLieGroup.quotDist_quotLengthStructure_le`: `d_M ≤ ḋ` (**[Lar19, Lemma 3.22]**). Left
  invariant case: `MBLieGroup.pathDist_le_coDist`.

## Infinite-dimensional and asymmetric subtleties

* `x ↦ g x` is continuous from `L(G)` to `T_g G` because it is a partial derivative of the
  multiplication; no open mapping theorem is available in a locally convex space, so the
  continuity of the inverse of the left trivialization on a fiber is proved directly.
* The quotient Finsler metric is only shown to be continuous along `C¹` curves. Continuity on
  `TG` ([Lar19, Lemma 3.19(2)] asks that `π_*` be a quotient map) is not treated for a general
  `μ`; for a left invariant metric it holds, the quotient seminorm being continuous on `E`.
* The seminorms are not assumed symmetric, and `L` in `IsLUniform` has no sign condition: the
  proofs replace it by `max L 1`.

## Implementation notes

* That the length of a lift for the quotient Finsler metric does not depend on the lift
  ([Lar19, Proposition 3.18(1)]), and the equality `d_M = ḋ` ([Lar19, Theorem 3.26]), need that
  `K` integrates the curves of `𝔨`; they are not in this file.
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

/-! ### A Finsler metric in the left trivialization -/

section Triv

variable (E) in
/-- The vector part of `g x ∈ T_g G`, for `x ∈ L(G)` given in the model space. -/
noncomputable def leftVecSnd (g : G) (x : E) : E := (leftField E (LieAlg.toModel.symm x) g).2

variable (E) in
/-- The tangent vector `g x ∈ T_g G`, for `x ∈ L(G)` given in the model space: the value at `g`
of the left invariant vector field of `x`. -/
noncomputable def leftVec (g : G) (x : E) : TangentBundle E G := ⟨g, leftVecSnd E g x⟩

theorem leftVec_eq_leftField (g : G) (x : E) :
    leftVec E g x = leftField E (LieAlg.toModel.symm x) g :=
  rfl

theorem leftTriv_leftVec (g : G) (x : E) : leftTriv E (leftVec E g x) = x :=
  leftTriv_leftField _ g

/-- `g (g⁻¹ v) = v`. -/
theorem leftVec_leftTriv (p : TangentBundle E G) : leftVec E p.proj (leftTriv E p) = p := by
  rw [leftVec_eq_leftField, leftField_eq_tangentMap]
  exact tangentMap_mul_left_leftTriv p

/-- Two tangent vectors at the same point with the same left trivialization are equal. -/
theorem eq_of_leftTriv_eq {p q : TangentBundle E G} (h₁ : p.proj = q.proj)
    (h₂ : leftTriv E p = leftTriv E q) : p = q := by
  rw [← leftVec_leftTriv p, ← leftVec_leftTriv q, h₁, h₂]

theorem leftVec_add (g : G) (x y : E) :
    leftVec E g (x + y) = ⟨g, leftVecSnd E g x + leftVecSnd E g y⟩ := by
  refine eq_of_leftTriv_eq rfl ?_
  rw [leftTriv_leftVec, leftTriv_add]
  exact congrArg₂ (· + ·) (leftTriv_leftVec g x).symm (leftTriv_leftVec g y).symm

theorem leftVec_smul (g : G) (c : ℝ) (x : E) :
    leftVec E g (c • x) = ⟨g, c • leftVecSnd E g x⟩ := by
  refine eq_of_leftTriv_eq rfl ?_
  rw [leftTriv_leftVec, leftTriv_smul]
  exact congrArg (c • ·) (leftTriv_leftVec g x).symm

/-- `x ↦ g x` is continuous from `L(G)` to `T_g G`. -/
theorem continuous_leftVec_fiber (g : G) :
    Continuous (leftVecSnd E g) := by
  have hC : ContDiffMBOn 1 (chartAt E g ∘ (fun h ↦ g * h) ∘ (chartAt E (1 : G)).symm)
      (chartDomain (fun h ↦ g * h) univ (chartAt E (1 : G)) (chartAt E g)) :=
    ContMDiffMBOn.contDiffMBOn_chart isOpen_univ (smoothMBM_mul_left (E := E) g 1)
      (chart_mem_atlas E (1 : G)) (chart_mem_atlas E g)
  have hmem : chartAt E (1 : G) 1 ∈
      chartDomain (fun h ↦ g * h) univ (chartAt E (1 : G)) (chartAt E g) := by
    have h1 := mem_chart_source E (1 : G)
    refine ⟨(chartAt E (1 : G)).map_source h1, mem_univ _, ?_⟩
    simp [(chartAt E (1 : G)).left_inv h1, mem_chart_source]
  have hc : Continuous fun x : E ↦ ((chartAt E (1 : G) 1, x) : E × E) :=
    continuous_const.prodMk continuous_id
  exact hC.2.2.comp_continuous hc fun x ↦ ⟨hmem, mem_univ _⟩

/-- Left translations: `h (g x) = (h g) x`. -/
theorem tangentMap_mul_left_leftVec (h g : G) (x : E) :
    tangentMap E E (fun k ↦ h * k) (leftVec E g x) = leftVec E (h * g) x :=
  tangentMap_leftField _ h g

/-- **Right translations**: `(g x) k = (g k) (Ad(k⁻¹) x)`. -/
theorem tangentMap_mul_right_leftVec (k g : G) (x : E) :
    tangentMap E E (fun h ↦ h * k) (leftVec E g x) =
      leftVec E (g * k) (AdAction ((k⁻¹ : G), x)) := by
  refine eq_of_leftTriv_eq rfl ?_
  rw [leftTriv_tangentMap_mul_right, leftTriv_leftVec (g * k)]
  exact congrArg (fun y : E ↦ AdAction ((k⁻¹ : G), y)) (leftTriv_leftVec g x)

/-- `Ad(k) Ad(k⁻¹) x = x`, on the model space. -/
theorem AdAction_AdAction_inv (k : G) (x : E) :
    AdAction (k, AdAction ((k⁻¹ : G), x)) = x := by
  change LieAlg.toModel (Ad E k (LieAlg.toModel.symm
    (LieAlg.toModel (Ad E k⁻¹ (LieAlg.toModel.symm x))))) = x
  rw [LinearEquiv.symm_apply_apply, ← LieHom.comp_apply, ← Ad_mul, mul_inv_cancel, Ad_one]
  rfl

variable (μ : FinslerMetric E G)

/-- **A Finsler metric in the left trivialization**: the Finsler seminorm `x ↦ |g x|_g` on
`L(G)`. For the left invariant metric of `ν` it is `ν` for every `g`. -/
noncomputable def trivSeminorm (g : G) : FinslerSeminorm E where
  toFun x := μ.toFun (leftVec E g x)
  nonneg' _ := μ.nonneg' _
  add_le' x y := by rw [leftVec_add]; exact μ.add_le' g _ _
  smul_eq' c hc x := by rw [leftVec_smul]; exact μ.smul_eq' g c hc _
  continuous' := (μ.continuous_fiber' g).comp (continuous_leftVec_fiber g)

theorem trivSeminorm_apply (g : G) (x : E) : trivSeminorm μ g x = μ.toFun (leftVec E g x) :=
  rfl

/-- `|v|_g = |g⁻¹ v|` for the seminorm of the left trivialization at `g`. -/
theorem trivSeminorm_leftTriv (p : TangentBundle E G) :
    trivSeminorm μ p.proj (leftTriv E p) = μ.toFun p :=
  congrArg μ.toFun (leftVec_leftTriv p)

theorem trivSeminorm_leftFinsler (ν : FinslerSeminorm E) (g : G) (x : E) :
    trivSeminorm (leftFinsler (G := G) ν) g x = ν x :=
  leftFinsler_leftField ν _ g

variable {μ}

/-- L-uniformity in the left trivialization: `|h g x|_{h g} ≤ L(h) |g x|_g`. -/
theorem IsLUniform.trivSeminorm_le {L : G → ℝ} (hL : IsLUniform μ L) (h g : G) (x : E) :
    trivSeminorm μ (h * g) x ≤ L h * trivSeminorm μ g x := by
  have := hL.le h (leftVec E g x)
  rwa [tangentMap_mul_left_leftVec] at this

/-- **The Finsler metric `μ` is right invariant for `K`** ([Lar19, Definition 3.6]):
`|v k|_{g k} = |v|_g` for `k ∈ K`. -/
def IsRightInvariantOn (K : Subgroup G) (μ : FinslerMetric E G) : Prop :=
  ∀ k ∈ K, ∀ p : TangentBundle E G, μ.toFun (tangentMap E E (fun h ↦ h * k) p) = μ.toFun p

variable {K : Subgroup G}

namespace IsRightInvariantOn

variable (hμ : IsRightInvariantOn K μ)

include hμ

/-- Right invariance in the left trivialization: `|g k Ad(k⁻¹) x|_{g k} = |g x|_g`. -/
theorem trivSeminorm_mul {k : G} (hk : k ∈ K) (g : G) (x : E) :
    trivSeminorm μ (g * k) (AdAction ((k⁻¹ : G), x)) = trivSeminorm μ g x := by
  have := hμ k hk (leftVec E g x)
  rwa [tangentMap_mul_right_leftVec] at this

/-- **[Lar19, Definition 3.6]**: right translations by elements of `K` are isometries of the
distance of `μ`. -/
theorem dist_mul_right {k : G} (hk : k ∈ K) (x y : G) : μ.dist (x * k) (y * k) = μ.dist x y := by
  have hle : ∀ (k : G), k ∈ K → ∀ x y : G, μ.dist (x * k) (y * k) ≤ μ.dist x y :=
    fun k hk x y ↦ FinslerLengthStructure.dist_map_le_of_le _ _
      (smoothMBM_mul_right (E := E) k 1) (fun p ↦ (hμ k hk p).le) x y
  refine le_antisymm (hle k hk x y) ?_
  simpa using hle k⁻¹ (K.inv_mem hk) (x * k) (y * k)

/-- The distance of a metric that is right invariant for `K` satisfies the hypotheses of the
quotient distance ([Lar19, Definition 3.6]). -/
theorem isRightInvariantDist : IsRightInvariantDist μ.dist K where
  self := μ.toFinslerLengthStructure.dist_self
  triangle := μ.toFinslerLengthStructure.dist_triangle
  mul_right _ hk g h := hμ.dist_mul_right hk g h

end IsRightInvariantOn

end Triv

/-! ### The quotient Finsler metric of a metric that is right invariant for `K` -/

section QuotField

variable (μ : FinslerMetric E G) (𝔨 : Submodule ℝ E)

/-- **The quotient Finsler metric** ([Lar19, Definition 3.17]), as a field of Finsler seminorms
on `G`: `μ̄(v)_g = inf {|v - g z|_g : z ∈ 𝔨}`. It is the pull back to `G` of the quotient
Finsler metric of `G ⧸ K`; it vanishes on the vectors `g z`, `z ∈ 𝔨`. -/
noncomputable def quotField : FinslerSeminormField E G where
  toFun p := quotSeminorm (trivSeminorm μ p.proj) 𝔨 (leftTriv E p)
  nonneg' _ := (quotSeminorm _ 𝔨).nonneg _
  add_le' g v w := by
    change quotSeminorm (trivSeminorm μ g) 𝔨 (leftTriv E ⟨g, v + w⟩) ≤ _
    rw [leftTriv_add]
    exact (quotSeminorm _ 𝔨).add_le _ _
  smul_eq' g c hc v := by
    change quotSeminorm (trivSeminorm μ g) 𝔨 (leftTriv E ⟨g, c • v⟩) = _
    rw [leftTriv_smul]
    exact (quotSeminorm _ 𝔨).smul_eq hc _
  continuous_fiber' g :=
    (quotSeminorm (trivSeminorm μ g) 𝔨).continuous.comp (continuous_leftTriv_fiber g)

theorem quotField_apply (p : TangentBundle E G) :
    (quotField μ 𝔨).toFun p = quotSeminorm (trivSeminorm μ p.proj) 𝔨 (leftTriv E p) :=
  rfl

/-- **[Lar19, (3.3)]**: `μ̄(v) ≤ |v|`. -/
theorem quotField_le (p : TangentBundle E G) : (quotField μ 𝔨).toFun p ≤ μ.toFun p :=
  (quotSeminorm_le _).trans_eq (trivSeminorm_leftTriv μ p)

/-- For a left invariant metric, the quotient Finsler metric is the left invariant metric of the
quotient seminorm ([Lar19, Proposition 3.18(2)]). -/
theorem quotField_leftFinsler (ν : FinslerSeminorm E) (p : TangentBundle E G) :
    (quotField (leftFinsler (G := G) ν) 𝔨).toFun p =
      (leftFinsler (quotSeminorm ν 𝔨)).toFun p := by
  rw [quotField_apply, leftFinsler_apply]
  exact iInf_congr fun z ↦ trivSeminorm_leftFinsler ν _ _

variable {μ 𝔨}

/-- If `a ≤ c f(z)` for every `z`, with `f ≥ 0`, then `a ≤ c inf f`, for any real `c`. -/
theorem le_mul_ciInf_of_forall {ι : Type*} [Nonempty ι] {f : ι → ℝ} {a c : ℝ}
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, a ≤ c * f i) : a ≤ c * ⨅ i, f i := by
  have hbdd : BddBelow (range f) := ⟨0, by rintro _ ⟨i, rfl⟩; exact hf i⟩
  rcases le_or_gt c 0 with hc | hc
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact (h i).trans (mul_le_mul_of_nonpos_left (ciInf_le hbdd i) hc)
  · have := le_ciInf fun i ↦ (div_le_iff₀' hc).2 (h i)
    rwa [div_le_iff₀' hc] at this

/-- L-uniformity of the quotient seminorms: `μ̄_{h g} ≤ L(h) μ̄_g` in the left
trivialization. -/
theorem IsLUniform.quotSeminorm_trivSeminorm_le {L : G → ℝ} (hL : IsLUniform μ L) (h g : G)
    (x : E) :
    quotSeminorm (trivSeminorm μ (h * g)) 𝔨 x ≤ L h * quotSeminorm (trivSeminorm μ g) 𝔨 x :=
  le_mul_ciInf_of_forall (fun _ ↦ (trivSeminorm μ g).nonneg _) fun z ↦
    (quotSeminorm_le_sub x z).trans (hL.trivSeminorm_le h g _)

/-- **[Lar19, Lemma 3.19(3)]**: the quotient Finsler metric is L-uniform, with the same
function `L`: `μ̄(h v) ≤ L(h) μ̄(v)`. -/
theorem IsLUniform.quotField_le {L : G → ℝ} (hL : IsLUniform μ L) (h : G)
    (p : TangentBundle E G) :
    (quotField μ 𝔨).toFun (tangentMap E E (fun k ↦ h * k) p) ≤
      L h * (quotField μ 𝔨).toFun p := by
  rw [quotField_apply, quotField_apply, leftTriv_tangentMap_mul_left]
  exact hL.quotSeminorm_trivSeminorm_le h p.proj _

/-- Right invariance of the quotient seminorms, in the left trivialization: if `μ` is right
invariant for `K` and `Ad(K) 𝔨 ⊆ 𝔨`, then `μ̄_{g k}(Ad(k⁻¹) x) = μ̄_g(x)` for `k ∈ K`. -/
theorem IsRightInvariantOn.quotSeminorm_trivSeminorm_mul {K : Subgroup G}
    (hμ : IsRightInvariantOn K μ) (h𝔨 : ∀ k ∈ K, ∀ z ∈ 𝔨, AdAction (k, z) ∈ 𝔨) {k : G}
    (hk : k ∈ K) (g : G) (x : E) :
    quotSeminorm (trivSeminorm μ (g * k)) 𝔨 (AdAction ((k⁻¹ : G), x)) =
      quotSeminorm (trivSeminorm μ g) 𝔨 x := by
  have hle : ∀ k ∈ K, ∀ (g : G) (x : E),
      quotSeminorm (trivSeminorm μ (g * k)) 𝔨 (AdAction ((k⁻¹ : G), x)) ≤
        quotSeminorm (trivSeminorm μ g) 𝔨 x :=
    fun k hk g x ↦ le_ciInf fun z ↦ by
      have h1 := quotSeminorm_le_sub (ν := trivSeminorm μ (g * k)) (𝔨 := 𝔨)
        (AdAction ((k⁻¹ : G), x)) ⟨_, h𝔨 k⁻¹ (K.inv_mem hk) z z.2⟩
      have e : AdAction ((k⁻¹ : G), x) - AdAction ((k⁻¹ : G), (z : E)) =
          AdAction ((k⁻¹ : G), x - (z : E)) := by
        simp only [AdAction, map_sub]
      exact h1.trans_eq ((congrArg _ e).trans (hμ.trivSeminorm_mul hk g _))
  refine le_antisymm (hle k hk g x) ?_
  have h2 := hle k⁻¹ (K.inv_mem hk) (g * k) (AdAction ((k⁻¹ : G), x))
  rw [inv_inv, mul_inv_cancel_right, AdAction_AdAction_inv] at h2
  exact h2

/-- **[Lar19, Proposition 3.18(1)]**, on `G`: if `μ` is right invariant for `K` and
`Ad(K) 𝔨 ⊆ 𝔨`, the quotient Finsler metric is right invariant for `K`. -/
theorem IsRightInvariantOn.quotField_tangentMap_mul_right {K : Subgroup G}
    (hμ : IsRightInvariantOn K μ) (h𝔨 : ∀ k ∈ K, ∀ z ∈ 𝔨, AdAction (k, z) ∈ 𝔨) {k : G}
    (hk : k ∈ K) (p : TangentBundle E G) :
    (quotField μ 𝔨).toFun (tangentMap E E (fun h ↦ h * k) p) = (quotField μ 𝔨).toFun p := by
  have hp : (quotField μ 𝔨).toFun (tangentMap E E (fun h ↦ h * k) p) =
      quotSeminorm (trivSeminorm μ (p.proj * k)) 𝔨 (AdAction ((k⁻¹ : G), leftTriv E p)) :=
    congrArg (quotSeminorm (trivSeminorm μ (p.proj * k)) 𝔨)
      (leftTriv_tangentMap_mul_right k p)
  rw [hp, quotField_apply]
  exact hμ.quotSeminorm_trivSeminorm_mul h𝔨 hk p.proj _

/-- **[Lar19, Lemma 3.19(1)]**: for an L-uniform metric, the quotient Finsler metric is
continuous along `C¹` curves. -/
theorem IsLUniform.continuous_quotField_velocity {L : G → ℝ} (hL : IsLUniform μ L)
    (𝔨 : Submodule ℝ E) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ) :
    Continuous fun t ↦ (quotField μ 𝔨).toFun (velocity E γ t) := by
  set ξ : ℝ → E := fun r ↦ leftTriv E (velocity E γ r) with hξdef
  have hξ : Continuous ξ := continuous_leftTriv.comp (continuous_velocity hγ)
  set Q : ℝ → ℝ := fun r ↦ quotSeminorm (trivSeminorm μ (γ r)) 𝔨 (ξ r) with hQdef
  change Continuous Q
  have hQ0 : ∀ r, 0 ≤ Q r := fun r ↦ (quotSeminorm _ 𝔨).nonneg _
  -- `L` may be replaced by `max L 1`
  set L' : G → ℝ := fun g ↦ max (L g) 1 with hL'def
  have hL'1 : ∀ g, 1 ≤ L' g := fun g ↦ le_max_right _ _
  have htriv : ∀ (h g : G) (x : E), trivSeminorm μ (h * g) x ≤ L' h * trivSeminorm μ g x :=
    fun h g x ↦ (hL.trivSeminorm_le h g x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ((trivSeminorm μ g).nonneg _))
  have hquot : ∀ (h g : G) (x : E), quotSeminorm (trivSeminorm μ (h * g)) 𝔨 x ≤
      L' h * quotSeminorm (trivSeminorm μ g) 𝔨 x :=
    fun h g x ↦ le_mul_ciInf_of_forall (fun _ ↦ (trivSeminorm μ g).nonneg _) fun z ↦
      (quotSeminorm_le_sub x z).trans (htriv h g _)
  -- the basic inequality
  have key : ∀ r s : ℝ, Q s ≤ L' (γ s * (γ r)⁻¹) * (Q r + trivSeminorm μ (γ r) (ξ s - ξ r)) := by
    intro r s
    have h1 := hquot (γ s * (γ r)⁻¹) (γ r) (ξ s)
    rw [inv_mul_cancel_right] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (quotSeminorm_le_add _ _)
      (zero_le_one.trans (hL'1 _)))
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set δ : ℝ := min 1 (ε / (2 * (2 * Q t + 6))) with hδdef
  have hden : 0 < 2 * (2 * Q t + 6) := by nlinarith [hQ0 t]
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hden)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (2 * Q t + 6) ≤ ε / 2 := by
    have : δ ≤ ε / (2 * (2 * Q t + 6)) := min_le_right _ _
    rw [le_div_iff₀ hden] at this
    linarith
  -- three eventual conditions
  have hcont1 : Continuous fun r : ℝ ↦ γ r * (γ t)⁻¹ :=
    (hγ.comp (smoothMBM_mul_right (E := E) (γ t)⁻¹ 1)).1
  have hcont2 : Continuous fun r : ℝ ↦ γ t * (γ r)⁻¹ :=
    ((hγ.comp (smoothMBM_inv (E := E) (G := G) 1)).comp
      (smoothMBM_mul_left (E := E) (γ t) 1)).1
  have hup : ∀ᶠ g in 𝓝 (1 : G), L' g < 1 + δ := by
    have := hL.upperSemicontinuous 1 (1 + δ) (show L 1 < 1 + δ by rw [hL.map_one]; linarith)
    filter_upwards [this] with g hg
    exact max_lt hg (by linarith)
  have e1 : ∀ᶠ r in 𝓝 t, L' (γ r * (γ t)⁻¹) < 1 + δ :=
    (hcont1.tendsto' t 1 (by simp)).eventually hup
  have e2 : ∀ᶠ r in 𝓝 t, L' (γ t * (γ r)⁻¹) < 1 + δ :=
    (hcont2.tendsto' t 1 (by simp)).eventually hup
  have e3 : ∀ᶠ r in 𝓝 t, trivSeminorm μ (γ t) (ξ r - ξ t) < δ := by
    have hc : Continuous fun r ↦ trivSeminorm μ (γ t) (ξ r - ξ t) :=
      (trivSeminorm μ (γ t)).continuous.comp (hξ.sub continuous_const)
    exact (hc.tendsto' t 0 (by simp)).eventually (gt_mem_nhds hδ0)
  have e4 : ∀ᶠ r in 𝓝 t, trivSeminorm μ (γ t) (ξ t - ξ r) < δ := by
    have hc : Continuous fun r ↦ trivSeminorm μ (γ t) (ξ t - ξ r) :=
      (trivSeminorm μ (γ t)).continuous.comp (continuous_const.sub hξ)
    exact (hc.tendsto' t 0 (by simp)).eventually (gt_mem_nhds hδ0)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨η, hη, fun r hr ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hball hr
  have hA := key t r
  have hB := key r t
  -- move the base point of the error term from `γ r` to `γ t`
  have hC : trivSeminorm μ (γ r) (ξ t - ξ r) ≤ (1 + δ) * δ := by
    have := htriv (γ r * (γ t)⁻¹) (γ t) (ξ t - ξ r)
    rw [inv_mul_cancel_right] at this
    exact this.trans (mul_le_mul h1.le h4.le ((trivSeminorm μ (γ t)).nonneg _) (by linarith))
  have hQr : Q r ≤ (1 + δ) * (Q t + δ) :=
    hA.trans (mul_le_mul h1.le (by linarith)
      (add_nonneg (hQ0 t) ((trivSeminorm μ (γ t)).nonneg _)) (by linarith))
  have hQt : Q t ≤ (1 + δ) * (Q r + (1 + δ) * δ) :=
    hB.trans (mul_le_mul h2.le (by linarith)
      (add_nonneg (hQ0 r) ((trivSeminorm μ (γ r)).nonneg _)) (by linarith))
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith [hQ0 t, hQ0 r, mul_nonneg hδ0.le (hQ0 t), mul_nonneg hδ0.le (hQ0 r),
    mul_nonneg hδ0.le hδ0.le, mul_le_mul_of_nonneg_left hδ1 hδ0.le,
    mul_le_mul_of_nonneg_left hδ1 (hQ0 t)]

variable (𝔨) in
/-- **The quotient Finsler metric of an L-uniform metric is a Finsler length structure** on `G`
([Lar19, Lemma 3.19(1)]). Its length is the length `L_M` of [Lar19, Definition 3.20], read on the
curves of `G`. -/
noncomputable def quotLengthStructure {L : G → ℝ} (hL : IsLUniform μ L) :
    FinslerLengthStructure E G where
  toFinslerSeminormField := quotField μ 𝔨
  continuous_velocity' _ hγ := hL.continuous_quotField_velocity 𝔨 hγ

theorem quotLengthStructure_apply {L : G → ℝ} (hL : IsLUniform μ L) (p : TangentBundle E G) :
    (quotLengthStructure 𝔨 hL).toFun p = (quotField μ 𝔨).toFun p :=
  rfl

/-- For a left invariant metric, the quotient length structure is the left invariant metric of
the quotient seminorm. -/
theorem quotLengthStructure_leftFinsler (ν : FinslerSeminorm E) :
    quotLengthStructure 𝔨 (isLUniform_leftFinsler (G := G) ν) =
      (leftFinsler (G := G) (quotSeminorm ν 𝔨)).toFinslerLengthStructure := by
  have hF : ∀ A B : FinslerSeminormField E G, A.toFun = B.toFun → A = B := by
    rintro ⟨f, _, _, _, _⟩ ⟨g, _, _, _, _⟩ (rfl : f = g)
    rfl
  have hS : ∀ A B : FinslerLengthStructure E G,
      A.toFinslerSeminormField = B.toFinslerSeminormField → A = B := by
    rintro ⟨A, _⟩ ⟨B, _⟩ (rfl : A = B)
    rfl
  exact hS _ _ (hF _ _ (funext (quotField_leftFinsler 𝔨 ν)))

/-- The distance of the quotient Finsler metric is at most the distance of `μ`. -/
theorem dist_quotLengthStructure_le {L : G → ℝ} (hL : IsLUniform μ L) (x y : G) :
    (quotLengthStructure 𝔨 hL).dist x y ≤ μ.dist x y := by
  have := FinslerLengthStructure.dist_map_le_of_le μ.toFinslerLengthStructure
    (quotLengthStructure 𝔨 hL) (smoothMBM_mul_right (E := E) (1 : G) 1)
    (fun p ↦ by
      have e : tangentMap E E (fun x : G ↦ x * (1 : G)) p = p := by
        have : (fun x : G ↦ x * (1 : G)) = id := funext mul_one
        rw [this, tangentMap_id]
      rw [e]
      exact quotField_le μ 𝔨 p) x y
  simpa using this

/-- The distance of the quotient Finsler metric is right invariant for `K`. -/
theorem IsRightInvariantOn.isRightInvariantDist_quot {K : Subgroup G}
    (hμ : IsRightInvariantOn K μ) (h𝔨 : ∀ k ∈ K, ∀ z ∈ 𝔨, AdAction (k, z) ∈ 𝔨) {L : G → ℝ}
    (hL : IsLUniform μ L) : IsRightInvariantDist (quotLengthStructure 𝔨 hL).dist K where
  self := (quotLengthStructure 𝔨 hL).dist_self
  triangle := (quotLengthStructure 𝔨 hL).dist_triangle
  mul_right k hk g h := by
    have hle : ∀ (k : G), k ∈ K → ∀ x y : G, (quotLengthStructure 𝔨 hL).dist (x * k) (y * k) ≤
        (quotLengthStructure 𝔨 hL).dist x y :=
      fun k hk x y ↦ FinslerLengthStructure.dist_map_le_of_le _ _
        (smoothMBM_mul_right (E := E) k 1)
        (fun p ↦ (hμ.quotField_tangentMap_mul_right h𝔨 hk p).le) x y
    refine le_antisymm (hle k hk g h) ?_
    simpa using hle k⁻¹ (K.inv_mem hk) (g * k) (h * k)

/-- **[Lar19, Lemma 3.22]**: `d_M ≤ ḋ`, for an L-uniform metric. -/
theorem quotDist_quotLengthStructure_le {L : G → ℝ} (hL : IsLUniform μ L) (K : Subgroup G)
    (x y : G ⧸ K) :
    quotDist (quotLengthStructure 𝔨 hL).dist K x y ≤ quotDist μ.dist K x y := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H h => ?_
  rw [quotDist_mk, quotDist_mk]
  exact iInf₂_mono fun k₁ k₂ ↦ dist_quotLengthStructure_le hL _ _

end QuotField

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

/-- **[Lar19, Remark 3.7]**: the left invariant metric of an `Ad(K)`-invariant seminorm is
right invariant for `K`. -/
theorem isRightInvariantOn : IsRightInvariantOn K (leftFinsler (G := G) ν) := fun k hk p ↦ by
  rw [leftFinsler_tangentMap_mul_right, hν _ (K.inv_mem hk), leftFinsler_apply]

/-- **[Lar19, Remark 3.7]**: for an `Ad(K)`-invariant seminorm, right translations by elements
of `K` are isometries of the left invariant metric. -/
theorem dist_mul_right {k : G} (hk : k ∈ K) (x y : G) :
    (leftFinsler ν).dist (x * k) (y * k) = (leftFinsler ν).dist x y :=
  hν.isRightInvariantOn.dist_mul_right hk x y

/-- The distance of an `Ad(K)`-invariant seminorm satisfies the hypotheses of the quotient
distance ([Lar19, Definition 3.6]). -/
theorem isRightInvariantDist : IsRightInvariantDist (leftFinsler (G := G) ν).dist K :=
  hν.isRightInvariantOn.isRightInvariantDist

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

/-- The left invariant metric of `ν` is right invariant for `K` iff `ν` is `Ad(K)`-invariant
([Lar19, Remark 3.7]). -/
theorem isRightInvariantOn_leftFinsler_iff :
    IsRightInvariantOn K (leftFinsler (G := G) ν) ↔ IsAdInvariantOn K ν := by
  refine ⟨fun h k hk v ↦ ?_, fun h ↦ h.isRightInvariantOn⟩
  have := h k⁻¹ (K.inv_mem hk) (⟨1, v⟩ : TangentBundle E G)
  rwa [leftFinsler_tangentMap_mul_right, leftFinsler_apply, leftTriv_one, inv_inv] at this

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
  have h := dist_quotLengthStructure_le (𝔨 := 𝔨) (isLUniform_leftFinsler (G := G) ν) x y
  rwa [quotLengthStructure_leftFinsler] at h

/-- The distance `d_M` of a left invariant metric is the quotient distance of the quotient
length structure. -/
theorem pathDist_eq_quotDist_quotLengthStructure :
    pathDist ν 𝔨 K =
      quotDist (quotLengthStructure 𝔨 (isLUniform_leftFinsler (G := G) ν)).dist K := by
  rw [quotLengthStructure_leftFinsler]
  rfl

/-- **[Lar19, Lemma 3.22]**: `d_M ≤ ḋ`. -/
theorem pathDist_le_coDist (x y : G ⧸ K) : pathDist ν 𝔨 K x y ≤ coDist ν K x y := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H h => ?_
  rw [pathDist, coDist, quotDist_mk, quotDist_mk]
  exact iInf₂_mono fun k₁ k₂ ↦ dist_quotSeminorm_le _ _

end Distances

end LocallyConvex.LieGroups.MBLieGroup
