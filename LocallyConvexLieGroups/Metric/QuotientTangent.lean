/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientLift
public import LocallyConvexLieGroups.Metric.ShortPaths
public import LocallyConvexLieGroups.Regular.Fundamental

/-!
# Tangent vectors of a homogeneous space by lifting ([Lar19, Lemmas 3.14, 3.16, 3.19])

Let `G` be a Lie group, `K` a subgroup and `𝔨 ⊆ L(G)` a subspace. As in
`LocallyConvexLieGroups.Metric.QuotientSeminorm`, the homogeneous space `M = G ⧸ K` carries no
manifold structure here: its `C¹` curves are the projections of `C¹` curves of `G`, and its
tangent vectors are classes of tangent vectors of `G`. In the left trivialization `TG ≃ G × L(G)`,
[Lar19, Lemma 3.16] says that `(g, v)` and `(h, w)` project to the same tangent vector of `M` if
and only if `u = g⁻¹ h ∈ K` and `v - Ad(u) w ∈ 𝔨`. In this file that condition is the definition
(`SameTangent`), and the results of [Lar19] that do not involve the manifold `M` are proved for it.

## Main definitions

* `MBLieGroup.IsAdStable K 𝔨`: `Ad(k) 𝔨 ⊆ 𝔨` for `k ∈ K` ([Lar19, Remark 3.15]).
* `MBLieGroup.HasTangentIn K 𝔨`: every `C¹` curve of `G` with values in `K` has its logarithmic
  derivative in `𝔨`.
* `MBLieGroup.SameTangent K 𝔨`: the relation of [Lar19, Lemma 3.16] on `G × L(G)`.

## Main results

* `MBLieGroup.isAdStable_of_hasTangentIn`: **[Lar19, Remark 3.15]**: if `exp(𝔨) ⊆ K` and the
  curves of `K` are tangent to `𝔨`, then `Ad(K) 𝔨 ⊆ 𝔨`.
* `MBLieGroup.sameTangent_equivalence`: `SameTangent` is an equivalence relation.
* `MBLieGroup.SameTangent.quotSeminorm_eq`: **[Lar19, Proposition 3.18(1)]**: the quotient
  seminorm is well defined on the classes.
* `MBLieGroup.sameTangent_of_mk_eq`: **[Lar19, Lemma 3.16]** for curves: two `C¹` lifts of the
  same curve of `G ⧸ K` have velocities in the same class at each time.
* `MBLieGroup.length_quotSeminorm_eq_of_mk_eq`: the length in `M` of a curve does not depend on
  the lift.
* `MBLieGroup.continuous_quotSeminorm_velocity`: **[Lar19, Lemma 3.19(1)]**.
* `MBLieGroup.coDist_smul`, `MBLieGroup.pathDist_smul`: the action of `G` on `M` is isometric
  (**[Lar19, Proposition 3.18(3), Lemma 3.19(3)]** with `L = 1`).

## Infinite-dimensional subtleties

* `HasTangentIn K 𝔨` is a hypothesis, not a consequence of `K` being a Lie subgroup with Lie
  algebra `𝔨`: a `C¹` curve of `G` with values in `K` need not be a `C¹` curve of `K`, unless `K`
  is an initial submanifold. In [Lar19, Definition 3.1] the corresponding fact is
  `ker (π_x)_{*1} = Lie(K_x)`.
* The identities of [Lar19, Lemma 3.14(1)–(5)] between the tangent maps of `π_x` and `ℓ_g`, and
  [Lar19, Lemma 3.19(2)] (continuity of the quotient metric on `TM` when `π_*` is a quotient
  map), need the manifold structure of `M` and are not in this file. In the left trivialization
  they reduce to `SameTangent` being an equivalence relation, invariant under left translations.
* Only left invariant metrics are treated, so the constant `L(h)` of [Lar19, Lemma 3.19(3)] is 1.

## L-uniform metrics

`MBLieGroup.SameTangent.quotSeminorm_trivSeminorm_eq`, `MBLieGroup.quotField_eq_of_sameTangent`
and `MBLieGroup.length_quotLengthStructure_eq_of_mk_eq` are [Lar19, Proposition 3.18(1)] for a
Finsler metric of `G` that is right invariant for `K` ([Lar19, Definition 3.6]).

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

theorem AdAction_neg (g : G) (a : E) : AdAction (g, -a) = -AdAction (g, a) := by
  simp only [AdAction, map_neg]

theorem AdAction_sub (g : G) (a b : E) :
    AdAction (g, a - b) = AdAction (g, a) - AdAction (g, b) := by
  simp only [AdAction, map_sub]

variable (K : Subgroup G) (𝔨 : Submodule ℝ E)

/-- `Ad(k) 𝔨 ⊆ 𝔨` for `k ∈ K` ([Lar19, Remark 3.15]). -/
def IsAdStable : Prop := ∀ k ∈ K, ∀ z ∈ 𝔨, AdAction (k, z) ∈ 𝔨

/-- Every `C¹` curve of `G` with values in `K` has its logarithmic derivative in `𝔨`. -/
def HasTangentIn : Prop :=
  ∀ u : ℝ → G, IsCkCurve E 1 u → (∀ t, u t ∈ K) → ∀ t, leftTriv E (velocity E u t) ∈ 𝔨

/-- **The relation of [Lar19, Lemma 3.16]**: in the left trivialization, `(g, v)` and `(h, w)`
define the same tangent vector of `G ⧸ K` if `u = g⁻¹ h ∈ K` and `v - Ad(u) w ∈ 𝔨`. -/
def SameTangent (p q : G × E) : Prop :=
  p.1⁻¹ * q.1 ∈ K ∧ p.2 - AdAction (p.1⁻¹ * q.1, q.2) ∈ 𝔨

variable {K 𝔨}

/-- **[Lar19, Remark 3.15]**: if `exp(𝔨) ⊆ K` and the curves of `K` are tangent to `𝔨`, then
`Ad(k) 𝔨 ⊆ 𝔨` for `k ∈ K`: `Ad(k) z` is the velocity of `t ↦ k exp(t z) k⁻¹`. -/
theorem isAdStable_of_hasTangentIn {exp : E → G} (hexp : IsExp E exp)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) (htan : HasTangentIn K 𝔨) : IsAdStable K 𝔨 := by
  have := isTopologicalGroup E G
  intro k hk z hz
  have hc₁ : IsCkCurve E 1 (fun r : ℝ ↦ exp (r • z)) :=
    (isCkCurve_self (by simpa using contDiffMBOn_affine (0 : E) z)).comp (hexp.smooth 1)
  have hc : IsCkCurve E 1 (fun r : ℝ ↦ k * exp (r • z) * k⁻¹) :=
    (hc₁.comp (smoothMBM_mul_left (E := E) k 1)).comp (smoothMBM_mul_right (E := E) k⁻¹ 1)
  have hδ : HasLogDerivAt E (fun r : ℝ ↦ k * exp (r • z) * k⁻¹)
      (AdAction ((k⁻¹)⁻¹, z) + 0) 0 :=
    ((hexp.hasLogDerivAt_smul z 0).mul_left k).mul (hasLogDerivAt_const k⁻¹ 0)
  have h := htan _ hc
    (fun r ↦ K.mul_mem (K.mul_mem hk (hK _ (𝔨.smul_mem r hz))) (K.inv_mem hk)) 0
  rw [leftTriv_velocity hc hδ, inv_inv, add_zero] at h
  exact h

theorem SameTangent.refl (p : G × E) : SameTangent K 𝔨 p p := by
  refine ⟨by simp [K.one_mem], ?_⟩
  rw [inv_mul_cancel, AdAction_one, sub_self]
  exact 𝔨.zero_mem

theorem SameTangent.symm (hst : IsAdStable K 𝔨) {p q : G × E} (h : SameTangent K 𝔨 p q) :
    SameTangent K 𝔨 q p := by
  have hu : q.1⁻¹ * p.1 = (p.1⁻¹ * q.1)⁻¹ := by group
  refine ⟨hu ▸ K.inv_mem h.1, ?_⟩
  have e : q.2 - AdAction (q.1⁻¹ * p.1, p.2) =
      -AdAction ((p.1⁻¹ * q.1)⁻¹, p.2 - AdAction (p.1⁻¹ * q.1, q.2)) := by
    rw [hu, AdAction_sub, AdAction_inv_AdAction]; abel
  rw [e]
  exact 𝔨.neg_mem (hst _ (K.inv_mem h.1) _ h.2)

theorem SameTangent.trans (hst : IsAdStable K 𝔨) {p q r : G × E} (h : SameTangent K 𝔨 p q)
    (h' : SameTangent K 𝔨 q r) : SameTangent K 𝔨 p r := by
  have hu : p.1⁻¹ * r.1 = p.1⁻¹ * q.1 * (q.1⁻¹ * r.1) := by group
  refine ⟨hu ▸ K.mul_mem h.1 h'.1, ?_⟩
  have e : p.2 - AdAction (p.1⁻¹ * r.1, r.2) = (p.2 - AdAction (p.1⁻¹ * q.1, q.2)) +
      AdAction (p.1⁻¹ * q.1, q.2 - AdAction (q.1⁻¹ * r.1, r.2)) := by
    rw [hu, AdAction_mul, AdAction_sub]; abel
  rw [e]
  exact 𝔨.add_mem h.2 (hst _ h.1 _ h'.2)

/-- If `Ad(K) 𝔨 ⊆ 𝔨`, the relation of [Lar19, Lemma 3.16] is an equivalence relation. Its
classes are the tangent vectors of `G ⧸ K`. -/
theorem sameTangent_equivalence (hst : IsAdStable K 𝔨) : Equivalence (SameTangent K 𝔨) :=
  ⟨SameTangent.refl, fun h ↦ h.symm hst, fun h h' ↦ h.trans hst h'⟩

/-- The relation is invariant under left translations: the action of `G` on the tangent vectors
of `G ⧸ K` is well defined. -/
theorem SameTangent.mul_left (a : G) {p q : G × E} (h : SameTangent K 𝔨 p q) :
    SameTangent K 𝔨 (a * p.1, p.2) (a * q.1, q.2) := by
  have hu : (a * p.1)⁻¹ * (a * q.1) = p.1⁻¹ * q.1 := by group
  exact ⟨by rw [hu]; exact h.1, by rw [hu]; exact h.2⟩

/-- **[Lar19, Proposition 3.18(1)]**: the quotient seminorm is well defined on the tangent
vectors of `G ⧸ K`. -/
theorem SameTangent.quotSeminorm_eq {ν : FinslerSeminorm E} (hν : IsAdInvariantOn K ν)
    (hst : IsAdStable K 𝔨) {p q : G × E} (h : SameTangent K 𝔨 p q) :
    quotSeminorm ν 𝔨 p.2 = quotSeminorm ν 𝔨 q.2 := by
  have e : p.2 = AdAction (p.1⁻¹ * q.1, q.2) + (p.2 - AdAction (p.1⁻¹ * q.1, q.2)) := by abel
  rw [e, quotSeminorm_add_mem _ h.2]
  exact (hν.quotSeminorm hst) _ h.1 _

/-- **[Lar19, Proposition 3.18(1)]**, for a Finsler metric `μ` that is right invariant for `K`:
the quotient Finsler metric is well defined on the tangent vectors of `G ⧸ K`. -/
theorem SameTangent.quotSeminorm_trivSeminorm_eq {μ : FinslerMetric E G}
    (hμ : IsRightInvariantOn K μ) (hst : IsAdStable K 𝔨) {p q : G × E}
    (h : SameTangent K 𝔨 p q) :
    quotSeminorm (trivSeminorm μ p.1) 𝔨 p.2 = quotSeminorm (trivSeminorm μ q.1) 𝔨 q.2 := by
  have e : p.2 = AdAction (p.1⁻¹ * q.1, q.2) + (p.2 - AdAction (p.1⁻¹ * q.1, q.2)) := by abel
  rw [e, quotSeminorm_add_mem _ h.2]
  have h1 := hμ.quotSeminorm_trivSeminorm_mul hst (K.inv_mem h.1) q.1 q.2
  rw [inv_inv] at h1
  have e2 : q.1 * (p.1⁻¹ * q.1)⁻¹ = p.1 := by group
  rw [e2] at h1
  exact h1

/-- **[Lar19, Proposition 3.18(1)]**, on `TG`: if `g⁻¹ v` and `h⁻¹ w` define the same tangent
vector of `G ⧸ K`, then `μ̄(v) = μ̄(w)`. -/
theorem quotField_eq_of_sameTangent {μ : FinslerMetric E G} (hμ : IsRightInvariantOn K μ)
    (hst : IsAdStable K 𝔨) {p q : TangentBundle E G}
    (h : SameTangent K 𝔨 (p.proj, leftTriv E p) (q.proj, leftTriv E q)) :
    (quotField μ 𝔨).toFun p = (quotField μ 𝔨).toFun q :=
  h.quotSeminorm_trivSeminorm_eq hμ hst

/-- **[Lar19, Lemma 3.16], sufficiency**: if `u` is a curve of `K` tangent to `𝔨`, the curves
`Γ` and `Γ u` have velocities in the same class. -/
theorem sameTangent_mul_curve (hst : IsAdStable K 𝔨) {Γ u : ℝ → G} {ξ w : E} {t : ℝ}
    (hu : u t ∈ K) (hw : w ∈ 𝔨) :
    SameTangent K 𝔨 (Γ t, ξ) (Γ t * u t, AdAction ((u t)⁻¹, ξ) + w) := by
  have hmul : (Γ t)⁻¹ * (Γ t * u t) = u t := inv_mul_cancel_left _ _
  refine ⟨by rw [hmul]; exact hu, ?_⟩
  have e : ξ - AdAction ((Γ t)⁻¹ * (Γ t * u t), AdAction ((u t)⁻¹, ξ) + w) =
      -AdAction (u t, w) := by
    rw [hmul, AdAction_add, AdAction_AdAction_inv]; abel
  rw [e]
  exact 𝔨.neg_mem (hst _ hu _ hw)

/-- **[Lar19, Lemma 3.16] for curves**: two `C¹` lifts of the same curve of `G ⧸ K` have
velocities in the same class at each time. -/
theorem sameTangent_of_mk_eq (hst : IsAdStable K 𝔨) (htan : HasTangentIn K 𝔨) {Γ Λ : ℝ → G}
    (hΓ : IsCkCurve E 1 Γ) (hΛ : IsCkCurve E 1 Λ) (h : ∀ t, (Γ t : G ⧸ K) = Λ t) (t : ℝ) :
    SameTangent K 𝔨 (Γ t, leftTriv E (velocity E Γ t)) (Λ t, leftTriv E (velocity E Λ t)) := by
  have hu : IsCkCurve E 1 (fun s ↦ (Γ s)⁻¹ * Λ s) :=
    ((hΓ.comp (smoothMBM_inv (E := E) (G := G) 1)).prodMk hΛ).comp
      (smoothMBM_mul (E := E) (G := G) 1)
  have huK : ∀ s, (Γ s)⁻¹ * Λ s ∈ K := fun s ↦ QuotientGroup.eq.1 (h s)
  have hmul := (hasLogDerivAt_leftTriv_velocity hΓ t).mul (hasLogDerivAt_leftTriv_velocity hu t)
  have hfun : (fun s ↦ Γ s * ((Γ s)⁻¹ * Λ s)) = Λ := funext fun s ↦ mul_inv_cancel_left _ _
  rw [hfun] at hmul
  have key := sameTangent_mul_curve (Γ := Γ) (u := fun s ↦ (Γ s)⁻¹ * Λ s)
    (ξ := leftTriv E (velocity E Γ t)) hst (huK t) (htan _ hu huK t)
  rw [← leftTriv_velocity hΛ hmul] at key
  simpa using key

variable {ν : FinslerSeminorm E}

/-- **[Lar19, Proposition 3.18(1)] for curves**: the speed in `M` of a curve of `G ⧸ K` does not
depend on the lift. -/
theorem quotSeminorm_velocity_eq_of_mk_eq (hν : IsAdInvariantOn K ν) (hst : IsAdStable K 𝔨)
    (htan : HasTangentIn K 𝔨) {Γ Λ : ℝ → G} (hΓ : IsCkCurve E 1 Γ) (hΛ : IsCkCurve E 1 Λ)
    (h : ∀ t, (Γ t : G ⧸ K) = Λ t) (t : ℝ) :
    quotSeminorm ν 𝔨 (leftTriv E (velocity E Γ t)) =
      quotSeminorm ν 𝔨 (leftTriv E (velocity E Λ t)) :=
  (sameTangent_of_mk_eq hst htan hΓ hΛ h t).quotSeminorm_eq hν hst

/-- **The length in `M` of a curve of `G ⧸ K` does not depend on the lift**
([Lar19, Proposition 3.18(1) and Definition 3.20]). -/
theorem length_quotSeminorm_eq_of_mk_eq (hν : IsAdInvariantOn K ν) (hst : IsAdStable K 𝔨)
    (htan : HasTangentIn K 𝔨) {Γ Λ : ℝ → G} (hΓ : IsCkCurve E 1 Γ) (hΛ : IsCkCurve E 1 Λ)
    (h : ∀ t, (Γ t : G ⧸ K) = Λ t) (a b : ℝ) :
    (leftFinsler (quotSeminorm ν 𝔨)).length Γ a b =
      (leftFinsler (quotSeminorm ν 𝔨)).length Λ a b := by
  rw [length_eq_integral _ hΓ (fun r ↦ hasLogDerivAt_leftTriv_velocity hΓ r),
    length_eq_integral _ hΛ (fun r ↦ hasLogDerivAt_leftTriv_velocity hΛ r)]
  exact intervalIntegral.integral_congr fun r _ ↦
    quotSeminorm_velocity_eq_of_mk_eq hν hst htan hΓ hΛ h r

/-- **[Lar19, Proposition 3.18(1)] for curves**, for a Finsler metric that is right invariant
for `K`: the speed in `M` of a curve of `G ⧸ K` does not depend on the lift. -/
theorem quotField_velocity_eq_of_mk_eq {μ : FinslerMetric E G} (hμ : IsRightInvariantOn K μ)
    (hst : IsAdStable K 𝔨) (htan : HasTangentIn K 𝔨) {Γ Λ : ℝ → G} (hΓ : IsCkCurve E 1 Γ)
    (hΛ : IsCkCurve E 1 Λ) (h : ∀ t, (Γ t : G ⧸ K) = Λ t) (t : ℝ) :
    (quotField μ 𝔨).toFun (velocity E Γ t) = (quotField μ 𝔨).toFun (velocity E Λ t) :=
  quotField_eq_of_sameTangent hμ hst (sameTangent_of_mk_eq hst htan hΓ hΛ h t)

/-- **The length in `M` of a curve of `G ⧸ K` does not depend on the lift**
([Lar19, Proposition 3.18(1) and Definition 3.20]), for an L-uniform Finsler metric that is
right invariant for `K`. -/
theorem length_quotLengthStructure_eq_of_mk_eq {μ : FinslerMetric E G} {L : G → ℝ}
    (hμ : IsRightInvariantOn K μ) (hL : IsLUniform μ L) (hst : IsAdStable K 𝔨)
    (htan : HasTangentIn K 𝔨) {Γ Λ : ℝ → G} (hΓ : IsCkCurve E 1 Γ) (hΛ : IsCkCurve E 1 Λ)
    (h : ∀ t, (Γ t : G ⧸ K) = Λ t) (a b : ℝ) :
    (quotLengthStructure 𝔨 hL).length Γ a b = (quotLengthStructure 𝔨 hL).length Λ a b :=
  intervalIntegral.integral_congr fun r _ ↦
    quotField_velocity_eq_of_mk_eq hμ hst htan hΓ hΛ h r

/-- **[Lar19, Lemma 3.19(1)]**: the quotient metric is continuous along `C¹` paths. -/
theorem continuous_quotSeminorm_velocity {Γ : ℝ → G} (hΓ : IsCkCurve E 1 Γ) :
    Continuous fun t ↦ quotSeminorm ν 𝔨 (leftTriv E (velocity E Γ t)) :=
  (quotSeminorm ν 𝔨).continuous.comp (continuous_leftTriv_velocity hΓ)

/-- The quotient distance `ḋ` is invariant for the action of `G` on `G ⧸ K`
([Lar19, Remark 3.11]). -/
theorem coDist_smul (hν : IsAdInvariantOn K ν) (a : G) (x y : G ⧸ K) :
    coDist ν K (a • x) (a • y) = coDist ν K x y :=
  hν.isRightInvariantDist.quotDist_smul (fun a g h ↦ dist_mul_left ν a g h) a x y

/-- **The action of `G` on `M = G ⧸ K` is isometric for `d_M`**
([Lar19, Proposition 3.18(3) and Lemma 3.19(3)], with `L = 1`). -/
theorem pathDist_smul (hν : IsAdInvariantOn K ν) (hst : IsAdStable K 𝔨) (a : G)
    (x y : G ⧸ K) : pathDist ν 𝔨 K (a • x) (a • y) = pathDist ν 𝔨 K x y :=
  (hν.quotSeminorm hst).isRightInvariantDist.quotDist_smul
    (fun a g h ↦ dist_mul_left (quotSeminorm ν 𝔨) a g h) a x y

end LocallyConvex.LieGroups.MBLieGroup
