/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.Rigidity
public import LocallyConvexManifolds.Submanifold.Basic

/-!
# The null subgroup as a Lie subgroup ([Lar19, Lemma 4.27(2)])

Let `ν` be an `Ad`-invariant reversible Finsler seminorm on `𝔤 = L(G)`, `exp` an exponential
function and `exp` a chart on `B_R = {ν < R}` (`MBLieGroup.IsExpBall`). By [Lar19, Lemma 4.27(1)]
(`IsExpBall.coe_nullSubgroup`), the closed normal subgroup `K_μ = {u : d(1, u) = 0}` is
`exp(N)`, where `N = {z : |z| = 0}` is a closed subspace (`MBLieGroup.nullSpace`).

**[Lar19, Lemma 4.27(2)]**: `K_μ` is an embedded locally exponential Lie subgroup of `G`.

* `K_μ ⊆ V_R = exp(B_R)`, and `V_R` is a union of cosets of `K_μ`
  (`IsExpBall.nullSubgroup_subset`, `IsExpBall.mul_mem_ball`).
* For `g ∈ V_R`, `g ∈ K_μ` iff `log g ∈ N` (`IsExpBall.mem_nullSubgroup_iff`); thus
  `exp(B_R ∩ N) = exp(B_R) ∩ K_μ` (`IsExpBall.image_ball_inter`), and
  `L^e(K_μ) = {x : exp(ℝ x) ⊆ K_μ} = N` (`IsExpBall.forall_exp_smul_mem_iff`). This is the
  characterization of locally exponential Lie subgroups in [Nee06, Theorem IV.3.3(2)].
* If moreover `log` is a chart of `G` on `V_R` (`MBLieGroup.IsLogChart`), the translates
  `g ↦ log(u⁻¹ g)`, `u ∈ K_μ`, are slice charts, so `K_μ` is an embedded submanifold of `G`
  modeled on `N` (`IsExpBall.isEmbeddedSubmanifold_nullSubgroup`), and a Lie group for the induced
  charts (`IsExpBall.mbLieGroup_nullSubgroup`) for which the inclusion is a morphism
  (`IsExpBall.isHom_subtype_nullSubgroup`). Since `K_μ ⊆ V_R`, the chart at `1` covers `K_μ`:
  `K_μ` is diffeomorphic to `N`.

## The chart hypothesis

`IsExpBall` only asks `C¹` curves in `V_R` to have `C¹` lifts `log ∘ γ`, which is what the
minimality theorems of [Lar19, §4.1] use. A submanifold structure needs charts of `G`, so for the
last item we ask that `log` be a chart of the maximal atlas of `G` on `V_R`, i.e. that `exp` be a
diffeomorphism of `B_R` onto `V_R`, as in [Lar19, Def. 4.8]. In [Lar19] `N` is not assumed to be
complemented, and it need not be: the submanifolds here are modeled on closed subspaces, not on
complemented ones.

## The quotient `K/K_μ` ([Lar19, Lemma 4.27(3)–(5)])

The proof of [Lar19, Lemma 4.27(3)] uses that `K/K_μ` is a Lie group. By the quotient theorem
for locally exponential groups [Nee06, Theorem IV.3.5], this holds if and only if
`κ(x)(N) = N` for `x` near `0`, where `κ(x) = ∫₀¹ e^{-s ad x} ds` is the left trivialized
derivative of `exp` at `x`. The inclusion `κ(x)(N) ⊆ N` always holds here (`N` is an
`Ad`-invariant closed subspace, `MBLieGroup.Ad_mem_nullSpace`), but whether the equality holds
for every normal locally exponential Lie subgroup is [Nee06, Problem IV.3]. For BCH groups it
holds, as in [Lar19, Lemma 4.27(4)] ([Nee06, Corollary IV.3.6]).

What we prove without it: `ν(w - v) = 0` implies `exp(v) K_μ = exp(w) K_μ`
(`IsExp.inv_exp_mul_exp_mem`, from the EMD inequality), so `v + N ↦ exp(v) K_μ` is well
defined on `𝔤/N`. Injectivity on the ball `B_R/N` ([Lar19, Lemma 4.27(5)]) is equivalent to
`log(e^v e^z) - v ∈ N` for `|v| < R` and `z ∈ N` (`IsExpBall.sub_mem_nullSpace_iff`), the global
form of `κ(x)(N) = N`. The paper obtains it from the BCH series, whose terms beyond `v + z` are
brackets with `z` and lie in the ideal `N`.

## References

* [G. Larotonda, *The metric geometry of infinite dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [K.-H. Neeb, *Towards a Lie theory of locally convex groups*][Nee06]
-/

@[expose] public section

open Set Filter Function
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u

/-! ### Diffeomorphisms preserve the maximal atlas -/

section Atlas

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MBManifold E M]

/-- If `f` is a diffeomorphism of `M` and `e` a chart of the maximal atlas, then `e ∘ f` is a
chart of the maximal atlas. -/
theorem trans_mem_maximalAtlas (f : M ≃ₜ M) (hf : SmoothMBM E E f)
    (hf' : SmoothMBM E E f.symm) {e : OpenPartialHomeomorph M E}
    (he : e ∈ (mbGroupoid E).maximalAtlas M) :
    f.toOpenPartialHomeomorph.trans e ∈ (mbGroupoid E).maximalAtlas M := by
  rw [mem_maximalAtlas_iff]
  intro c hc
  have hc' := (mbGroupoid E).subset_maximalAtlas hc
  have A : SmoothMBOn (c ∘ f.symm ∘ e.symm) (chartDomain f.symm univ e c) := fun k ↦
    (hf' k).contDiffMBOn_chart_of_mem_maximalAtlas isOpen_univ he hc'
  have B : SmoothMBOn (e ∘ f ∘ c.symm) (chartDomain f univ c e) := fun k ↦
    (hf k).contDiffMBOn_chart_of_mem_maximalAtlas isOpen_univ hc' he
  have hA : ((f.toOpenPartialHomeomorph.trans e).symm.trans c).source =
      chartDomain f.symm univ e c := by
    ext y
    simp [chartDomain]
  have hB : (c.symm.trans (f.toOpenPartialHomeomorph.trans e)).source =
      chartDomain f univ c e := by
    ext y
    simp [chartDomain]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hA]; exact A
  · rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, hB]
    exact B
  · rw [hB]; exact B
  · rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, hA]
    exact A

end Atlas

/-! ### Maps into an embedded submanifold -/

section Submanifold

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MBManifold E M]
  {X : Set M} {S : Submodule ℝ E}

/-- **Maps into an embedded submanifold of a manifold** are `C^k` as soon as they are `C^k` as
maps into the ambient manifold (`IsEmbeddedSubmanifold.contMDiffMBOn_of_val` in lc-manifolds is the
case of a submanifold of a vector space, with a prescribed charted space). -/
theorem _root_.LocallyConvex.Manifolds.IsEmbeddedSubmanifold.contMDiffMBOn_of_coe
    (h : IsEmbeddedSubmanifold X S)
    {F : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace F Y] [MBManifold F Y] {k : ℕ} {g : Y → X} {U : Set Y} (hU : IsOpen U)
    (hg : ContMDiffMBOn (E := F) (F := E) k (Subtype.val ∘ g) U) :
    letI := h.chartedSpace; ContMDiffMBOn (E := F) (F := S) k g U := by
  let := h.chartedSpace
  refine ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hg.1, fun x hx ↦ ?_⟩
  obtain ⟨hφ, -⟩ := (h.exists_sliceChart (g x) (g x).2).choose_spec
  have hh := hg.contDiffMBOn_chart_of_mem_maximalAtlas hU
    ((mbGroupoid F).chart_mem_maximalAtlas x) hφ.1
  exact ContDiffMBOn.codRestrict h.isClosed
    (isOpen_chartDomain hU hg.1 (chartAt F x) _) hh
    fun y hy ↦ sliceChart_apply_coe hφ (g x) hy.2.2

end Submanifold

namespace MBLieGroup

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-! ### The null space `N = {z : |z| = 0}` -/

section NullSpace

variable (ν : FinslerSeminorm E)

/-- The null space `N = {z : ν z = 0}` of a reversible Finsler seminorm, a closed subspace. -/
def nullSpace (hrev : ν.IsReversible) : Submodule ℝ E where
  carrier := {z | ν z = 0}
  add_mem' {a b} ha hb := by
    change ν a = 0 at ha
    change ν b = 0 at hb
    exact le_antisymm (by linarith [ν.add_le a b]) (ν.nonneg _)
  zero_mem' := ν.map_zero
  smul_mem' c z hz := by
    change ν z = 0 at hz
    change ν (c • z) = 0
    rcases le_total 0 c with hc | hc
    · rw [ν.smul_eq hc, hz, mul_zero]
    · rw [show c • z = (-c) • -z by rw [neg_smul_neg], ν.smul_eq (neg_nonneg.2 hc), hrev, hz,
        mul_zero]

variable {ν}

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
theorem mem_nullSpace {hrev : ν.IsReversible} {z : E} : z ∈ nullSpace ν hrev ↔ ν z = 0 :=
  Iff.rfl

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
theorem isClosed_nullSpace (hrev : ν.IsReversible) : IsClosed (nullSpace ν hrev : Set E) :=
  isClosed_eq ν.continuous continuous_const

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- Adding an element of `N` does not change the seminorm. -/
theorem add_null (hrev : ν.IsReversible) (v : E) {z : E} (hz : ν z = 0) : ν (v + z) = ν v := by
  refine le_antisymm (by linarith [ν.add_le v z]) ?_
  have := ν.add_le (v + z) (-z)
  rw [add_neg_cancel_right, hrev, hz] at this
  linarith

/-- `N` is invariant under the adjoint action. -/
theorem Ad_mem_nullSpace (hν : IsAdInvariant G ν) (hrev : ν.IsReversible) (g : G) {z : E}
    (hz : z ∈ nullSpace ν hrev) : (Ad E g z : E) ∈ nullSpace ν hrev :=
  (hν g z).trans hz

end NullSpace

/-! ### Charts given by the logarithm -/

/-- **`log` is a chart of `G` on `V_R = exp(B_R)`**: a chart `ψ` of the maximal atlas with
source `V_R` that agrees with `log` there. Equivalently, `exp` is a diffeomorphism of `B_R` onto
`V_R`. -/
structure IsLogChart (ν : FinslerSeminorm E) (exp : E → G) (log : G → E) (R : ℝ)
    (ψ : OpenPartialHomeomorph G E) : Prop where
  mem_maximalAtlas : ψ ∈ (mbGroupoid E).maximalAtlas G
  source_eq : ψ.source = exp '' {v | ν v < R}
  apply_eq : ∀ g ∈ ψ.source, ψ g = log g

variable (E) in
/-- The left translation `x ↦ u x`, as a homeomorphism. -/
def leftTransl (u : G) : G ≃ₜ G :=
  letI := isTopologicalGroup E G
  Homeomorph.mulLeft u

theorem leftTransl_apply (u x : G) : leftTransl E u x = u * x := rfl

theorem leftTransl_symm_apply (u x : G) : (leftTransl E u).symm x = u⁻¹ * x := rfl

theorem smoothMBM_leftTransl (u : G) : SmoothMBM E E (leftTransl E u) :=
  smoothMBM_mul_left u

theorem smoothMBM_leftTransl_symm (u : G) : SmoothMBM E E (leftTransl E u).symm :=
  smoothMBM_mul_left u⁻¹

/-- The translate `g ↦ ψ(u⁻¹ g)` of a chart of the maximal atlas is a chart of the maximal
atlas. -/
theorem leftTransl_trans_mem_maximalAtlas {ψ : OpenPartialHomeomorph G E}
    (hψ : ψ ∈ (mbGroupoid E).maximalAtlas G) (u : G) :
    (leftTransl E u⁻¹).toOpenPartialHomeomorph.trans ψ ∈ (mbGroupoid E).maximalAtlas G :=
  trans_mem_maximalAtlas _ (smoothMBM_leftTransl u⁻¹) (smoothMBM_leftTransl_symm u⁻¹) hψ

/-! ### The null subgroup in the exponential ball -/

namespace IsExpBall

variable {ν : FinslerSeminorm E} {exp : E → G} {log : G → E} {R : ℝ}
  (hB : IsExpBall E ν exp log R)

include hB in
/-- For `g ∈ V_R`, `d(1, g) = |log g|`. -/
theorem dist_one_eq (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {g : G}
    (hg : g ∈ exp '' {v | ν v < R}) :
    (leftFinsler ν).dist 1 g = ENNReal.ofReal (ν (log g)) := by
  have h := hB.dist_exp hexp hν (hB.log_lt hg)
  rwa [hB.exp_log hg] at h

include hB in
/-- For `g ∈ V_R`, `g ∈ K_μ` iff `log g ∈ N`. -/
theorem mem_nullSubgroup_iff (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hrev : ν.IsReversible) {g : G} (hg : g ∈ exp '' {v | ν v < R}) :
    g ∈ nullSubgroup ν hrev ↔ log g ∈ nullSpace ν hrev := by
  rw [mem_nullSubgroup, mem_nullSpace, hB.dist_one_eq hexp hν hg, ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ le_antisymm h (ν.nonneg _), le_of_eq⟩

include hB in
/-- `K_μ ⊆ V_R`. -/
theorem nullSubgroup_subset (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hrev : ν.IsReversible) : (nullSubgroup (G := G) ν hrev : Set G) ⊆ exp '' {v | ν v < R} :=
  fun _ hu ↦ hB.mem_of_dist_lt hexp hν (by
    rw [(mem_nullSubgroup (hrev := hrev)).1 hu]; exact ENNReal.ofReal_pos.2 hB.pos)

/-- `d(1, g k) = d(1, g)` for `k ∈ K_μ`. -/
theorem dist_one_mul_null (hrev : ν.IsReversible) (g : G) {k : G}
    (hk : k ∈ nullSubgroup ν hrev) :
    (leftFinsler ν).dist 1 (g * k) = (leftFinsler ν).dist 1 g := by
  have hk' : (leftFinsler ν).dist g (g * k) = 0 := by
    rw [dist_eq_zero_iff_inv_mul_mem hrev, inv_mul_cancel_left]; exact hk
  have hk'' : (leftFinsler ν).dist (g * k) g = 0 := by
    rw [dist_eq_zero_iff_inv_mul_mem hrev, mul_inv_rev, inv_mul_cancel_right]
    exact (nullSubgroup ν hrev).inv_mem hk
  have h1 := (leftFinsler ν).toFinslerLengthStructure.dist_triangle 1 g (g * k)
  have h2 := (leftFinsler ν).toFinslerLengthStructure.dist_triangle 1 (g * k) g
  change (leftFinsler ν).dist 1 (g * k) ≤ (leftFinsler ν).dist 1 g +
    (leftFinsler ν).dist g (g * k) at h1
  change (leftFinsler ν).dist 1 g ≤ (leftFinsler ν).dist 1 (g * k) +
    (leftFinsler ν).dist (g * k) g at h2
  rw [hk', add_zero] at h1
  rw [hk'', add_zero] at h2
  exact le_antisymm h1 h2

include hB in
/-- **`V_R` is a union of cosets of `K_μ`.** -/
theorem mul_mem_ball (hexp : IsExp E exp) (hν : IsAdInvariant G ν) (hrev : ν.IsReversible)
    {g k : G} (hg : g ∈ exp '' {v | ν v < R}) (hk : k ∈ nullSubgroup ν hrev) :
    g * k ∈ exp '' {v | ν v < R} := by
  refine hB.mem_of_dist_lt hexp hν ?_
  rw [dist_one_mul_null hrev g hk, hB.dist_one_eq hexp hν hg]
  exact (ENNReal.ofReal_lt_ofReal_iff hB.pos).2 (hB.log_lt hg)

include hB in
/-- `|log(g k)| = |log g|` for `g ∈ V_R` and `k ∈ K_μ`. -/
theorem log_mul_null (hexp : IsExp E exp) (hν : IsAdInvariant G ν) (hrev : ν.IsReversible)
    {g k : G} (hg : g ∈ exp '' {v | ν v < R}) (hk : k ∈ nullSubgroup ν hrev) :
    ν (log (g * k)) = ν (log g) := by
  have h := dist_one_mul_null hrev g hk
  rw [hB.dist_one_eq hexp hν (hB.mul_mem_ball hexp hν hrev hg hk), hB.dist_one_eq hexp hν hg]
    at h
  exact (ENNReal.ofReal_eq_ofReal_iff (ν.nonneg _) (ν.nonneg _)).1 h

include hB in
/-- **[Lar19, Lemma 4.27(2)]**, the exponential chart: `exp(B_R ∩ N) = exp(B_R) ∩ K_μ`
(the condition of [Nee06, Theorem IV.3.3(2)]). -/
theorem image_ball_inter (hexp : IsExp E exp) (hν : IsAdInvariant G ν) (hrev : ν.IsReversible) :
    exp '' ({v | ν v < R} ∩ nullSpace ν hrev) =
      exp '' {v | ν v < R} ∩ nullSubgroup (G := G) ν hrev := by
  ext g
  constructor
  · rintro ⟨v, ⟨hv, hvN⟩, rfl⟩
    refine ⟨⟨v, hv, rfl⟩, (hB.mem_nullSubgroup_iff hexp hν hrev ⟨v, hv, rfl⟩).2 ?_⟩
    rwa [hB.log_exp v hv]
  · rintro ⟨hg, hgK⟩
    exact ⟨log g, ⟨hB.log_lt hg, (hB.mem_nullSubgroup_iff hexp hν hrev hg).1 hgK⟩,
      hB.exp_log hg⟩

include hB in
/-- **[Lar19, Lemma 4.27(2)]**, the Lie algebra: `L^e(K_μ) = {x : exp(ℝ x) ⊆ K_μ} = N`. -/
theorem forall_exp_smul_mem_iff (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hrev : ν.IsReversible) (x : E) :
    (∀ t : ℝ, exp (t • x) ∈ nullSubgroup ν hrev) ↔ x ∈ nullSpace ν hrev := by
  have hR := hB.pos
  constructor
  · intro h
    by_contra hx
    have hpos : 0 < ν x := lt_of_le_of_ne (ν.nonneg _) (Ne.symm hx)
    set t := R / (2 * ν x)
    have ht : 0 ≤ t := by positivity
    have hνt : ν (t • x) = R / 2 := by
      rw [ν.smul_eq ht]
      change R / (2 * ν x) * ν x = R / 2
      field_simp
    have hlt : ν (t • x) < R := by rw [hνt]; linarith
    have := (hB.mem_nullSubgroup_iff hexp hν hrev ⟨t • x, hlt, rfl⟩).1 (h t)
    rw [hB.log_exp _ hlt, mem_nullSpace, hνt] at this
    linarith
  · intro hx t
    have htx : ν (t • x) = 0 := mem_nullSpace.1 ((nullSpace ν hrev).smul_mem t hx)
    rw [mem_nullSubgroup, hB.dist_exp hexp hν (by rw [htx]; exact hR), htx,
      ENNReal.ofReal_zero]

/-! ### Slice charts -/

/-- The slice chart at `u ∈ K_μ`: `g ↦ ψ(u⁻¹ g)`. -/
def nullChart (ψ : OpenPartialHomeomorph G E) (u : G) : OpenPartialHomeomorph G E :=
  (leftTransl E u⁻¹).toOpenPartialHomeomorph.trans ψ

theorem nullChart_apply (ψ : OpenPartialHomeomorph G E) (u g : G) :
    nullChart ψ u g = ψ (u⁻¹ * g) := rfl

theorem mem_nullChart_source {ψ : OpenPartialHomeomorph G E} {u g : G} :
    g ∈ (nullChart ψ u).source ↔ u⁻¹ * g ∈ ψ.source := by
  simp [nullChart, leftTransl_apply]

include hB in
/-- **The translates of `log` are slice charts for `K_μ`.** -/
theorem isSliceChart_nullChart (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hrev : ν.IsReversible) {ψ : OpenPartialHomeomorph G E} (hψ : IsLogChart ν exp log R ψ)
    {u : G} (hu : u ∈ nullSubgroup ν hrev) :
    IsSliceChart (nullSubgroup (G := G) ν hrev : Set G) (nullSpace ν hrev) (nullChart ψ u) := by
  refine ⟨leftTransl_trans_mem_maximalAtlas hψ.mem_maximalAtlas u, fun q hq ↦ ?_⟩
  rw [mem_nullChart_source] at hq
  have hq' : u⁻¹ * q ∈ exp '' {v | ν v < R} := hψ.source_eq ▸ hq
  rw [nullChart_apply, hψ.apply_eq _ hq, SetLike.mem_coe,
    ← hB.mem_nullSubgroup_iff hexp hν hrev hq',
    Subgroup.mul_mem_cancel_left _ ((nullSubgroup ν hrev).inv_mem hu)]

include hB in
theorem mem_nullChart_source_self (hexp : IsExp E exp) {ψ : OpenPartialHomeomorph G E}
    (hψ : IsLogChart ν exp log R ψ) (u : G) : u ∈ (nullChart ψ u).source := by
  rw [mem_nullChart_source, inv_mul_cancel, hψ.source_eq]
  exact ⟨0, by rw [mem_ofPred_eq, FinslerSeminorm.map_zero]; exact hB.pos, hexp.exp_zero⟩

include hB in
/-- **[Lar19, Lemma 4.27(2)]**: `K_μ` is an embedded submanifold of `G` modeled on `N`. -/
theorem isEmbeddedSubmanifold_nullSubgroup (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hrev : ν.IsReversible) {ψ : OpenPartialHomeomorph G E} (hψ : IsLogChart ν exp log R ψ) :
    IsEmbeddedSubmanifold (nullSubgroup (G := G) ν hrev : Set G) (nullSpace ν hrev) :=
  ⟨isClosed_nullSpace hrev, fun u hu ↦ ⟨nullChart ψ u,
    hB.isSliceChart_nullChart hexp hν hrev hψ hu, hB.mem_nullChart_source_self hexp hψ u⟩⟩

/-- The charted space structure of `K_μ` induced by the slice charts. -/
@[instance_reducible]
def nullChartedSpace (hexp : IsExp E exp) (hν : IsAdInvariant G ν) (hrev : ν.IsReversible)
    {ψ : OpenPartialHomeomorph G E} (hψ : IsLogChart ν exp log R ψ) :
    ChartedSpace (nullSpace ν hrev) (nullSubgroup (G := G) ν hrev) :=
  (hB.isEmbeddedSubmanifold_nullSubgroup hexp hν hrev hψ).chartedSpace

include hB in
/-- **[Lar19, Lemma 4.27(2)]**: `K_μ` is a Lie group, modeled on `N`, for the charts induced by
the slice charts. -/
theorem mbLieGroup_nullSubgroup (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hrev : ν.IsReversible) {ψ : OpenPartialHomeomorph G E} (hψ : IsLogChart ν exp log R ψ) :
    letI := hB.nullChartedSpace hexp hν hrev hψ
    MBLieGroup (nullSpace ν hrev) (nullSubgroup (G := G) ν hrev) := by
  set h := hB.isEmbeddedSubmanifold_nullSubgroup hexp hν hrev hψ
  let := hB.nullChartedSpace hexp hν hrev hψ
  have hman : MBManifold (nullSpace ν hrev) (nullSubgroup (G := G) ν hrev) := h.mbManifold
  have hval : SmoothMBM (nullSpace ν hrev) E
      (Subtype.val : nullSubgroup (G := G) ν hrev → G) := h.smoothMBM_val
  refine { toHasGroupoid := hman, smoothMBM_mul := fun k ↦ ?_, smoothMBM_inv := fun k ↦ ?_ }
  · have hpair : SmoothMBM (ModelProd (nullSpace ν hrev) (nullSpace ν hrev)) (ModelProd E E)
        (fun p : nullSubgroup (G := G) ν hrev × nullSubgroup (G := G) ν hrev ↦
          ((p.1 : G), (p.2 : G))) := fun k ↦
      ContMDiffMBOn.prodMk isOpen_univ ((hval.comp smoothMBM_fst) k) ((hval.comp smoothMBM_snd) k)
    exact h.contMDiffMBOn_of_coe (g := fun p : nullSubgroup (G := G) ν hrev ×
      nullSubgroup (G := G) ν hrev ↦ p.1 * p.2) isOpen_univ
      ((smoothMBM_mul (E := E) (G := G)).comp hpair k)
  · exact h.contMDiffMBOn_of_coe (g := fun x : nullSubgroup (G := G) ν hrev ↦ x⁻¹) isOpen_univ
      ((smoothMBM_inv (E := E) (G := G)).comp hval k)

include hB in
/-- The inclusion `K_μ → G` is a morphism of Lie groups. -/
theorem isHom_subtype_nullSubgroup (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hrev : ν.IsReversible) {ψ : OpenPartialHomeomorph G E} (hψ : IsLogChart ν exp log R ψ) :
    letI := hB.nullChartedSpace hexp hν hrev hψ
    IsHom (nullSpace ν hrev) E (nullSubgroup (G := G) ν hrev).subtype :=
  (hB.isEmbeddedSubmanifold_nullSubgroup hexp hν hrev hψ).smoothMBM_val

/-! ### The exponential map of the quotient `𝔤/N → G/K_μ` -/

/-- If `|w - v| = 0`, then `exp(v) K_μ = exp(w) K_μ` (by the EMD inequality
`d(e^v, e^w) ≤ |w - v|`): `v + N ↦ exp(v) K_μ` is well defined. -/
theorem _root_.LocallyConvex.LieGroups.MBLieGroup.IsExp.inv_exp_mul_exp_mem (hexp : IsExp E exp)
    (hν : IsAdInvariant G ν) (hrev : ν.IsReversible) {v w : E} (h : w - v ∈ nullSpace ν hrev) :
    (exp v)⁻¹ * exp w ∈ nullSubgroup ν hrev := by
  rw [← dist_eq_zero_iff_inv_mul_mem hrev]
  refine le_antisymm ?_ bot_le
  have := hexp.dist_exp_le_of_isAdInvariant hν v w
  rwa [mem_nullSpace.1 h, ENNReal.ofReal_zero] at this

include hB in
/-- **Injectivity of the quotient exponential on `B_R/N`** ([Lar19, Lemma 4.27(5)]) is
equivalent to `log(e^v e^z) - v ∈ N` for `|v| < R` and `z ∈ N`. -/
theorem sub_mem_nullSpace_iff (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hrev : ν.IsReversible) :
    (∀ v w : E, ν v < R → ν w < R → (exp v)⁻¹ * exp w ∈ nullSubgroup ν hrev →
        w - v ∈ nullSpace ν hrev) ↔
      ∀ v z : E, ν v < R → z ∈ nullSpace ν hrev → log (exp v * exp z) - v ∈ nullSpace ν hrev := by
  constructor
  · intro H v z hv hz
    have hmem : exp v * exp z ∈ exp '' {u | ν u < R} :=
      hB.mul_mem_ball hexp hν hrev ⟨v, hv, rfl⟩
        (by rw [mem_nullSubgroup, hB.dist_exp hexp hν (by rw [mem_nullSpace.1 hz]; exact hB.pos),
          mem_nullSpace.1 hz, ENNReal.ofReal_zero])
    refine H v _ hv (hB.log_lt hmem) ?_
    rw [hB.exp_log hmem, inv_mul_cancel_left]
    rw [mem_nullSubgroup, hB.dist_exp hexp hν (by rw [mem_nullSpace.1 hz]; exact hB.pos),
      mem_nullSpace.1 hz, ENNReal.ofReal_zero]
  · intro H v w hv hw hk
    obtain ⟨z, hz, hzk⟩ := (hB.coe_nullSubgroup hexp hν hrev).subset hk
    have hw' : exp w = exp v * exp z := by rw [hzk, mul_inv_cancel_left]
    have := H v z hv hz
    rwa [← hw', hB.log_exp w hw] at this

end IsExpBall

end MBLieGroup

end LocallyConvex.LieGroups
