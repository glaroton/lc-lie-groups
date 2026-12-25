/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.StarInverse
public import LocallyConvexLieGroups.Metric.SymmetricSpace
public import LocallyConvexLieGroups.Metric.QuotientSplit
public import LocallyConvexLieGroups.Metric.UnitaryBall
public import LocallyConvexLieGroups.Metric.LeftInvariantComplete
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# The quotient `GL(A) / U(A)` of a C⋆-algebra, with the left-invariant metric

Let `A` be a unital C⋆-algebra, `G = A^×` with the left-invariant Finsler metric of the operator
norm, and `K = U(A)`, the fixed points of `σ(g) = (g*)⁻¹`. The norm is `Ad_K`-invariant, so the
quotient metric of `G / K` (the positive invertible elements, by `g K ↦ g g*`) is defined
([Lar19, §5.5.1]). Here `𝔨` are the skew-adjoint elements, `𝔪` the self-adjoint ones, and

  `inf {‖v - z‖ : z* = -z} = ‖Re v‖`, `Re v = (v + v*)/2`,

the case of the uniform norm in [Lar19, Lemma 5.4]: the self-adjoint elements are minimal
vectors.

## Main results

* `UnitGroup.isAdInvariantOn_unitary`: the operator norm is invariant for `Ad_{U(A)}`.
* `UnitGroup.isMinimalVector_of_isSelfAdjoint`: self-adjoint elements are minimal vectors.
* `UnitGroup.quotSeminorm_skewAdjoint`: `inf {‖v - z‖ : z* = -z} = ‖(v + v*)/2‖`
  ([Lar19, Lemma 5.4], uniform norm).
* `UnitGroup.exists_isSlice_unitary`: `A^× / U(A)` is a manifold modeled on the self-adjoint
  elements, with `ker π_{*1}` the skew-adjoint elements, the distance of the quotient metric
  is `inf {d(g, h u) : u ∈ U(A)}` ([Lar19, Theorem 3.26(2)]), and it separates points
  ([Lar19, Theorem 3.26(3)]).
* `UnitGroup.completeSpace_quotient`: `A^× / U(A)` is complete for the quotient distance
  ([Lar19, Theorem 3.26(4)]).
* `UnitGroup.mk_eq_mk_iff`, `UnitGroup.exists_val_mul_star_eq`: `g U(A) ↦ g g*` is a bijection
  onto the positive invertible elements.
* `UnitGroup.coneMap`, `UnitGroup.isEmbedding_coneMap`: this bijection is a homeomorphism, for
  the quotient topology and the norm of `A`.

## Subtleties

* For the uniform norm the proof of the lemma is elementary (the projection `v ↦ Re v` has norm
  one, since `‖v*‖ = ‖v‖`). For a general symmetric norm of an ideal, [Lar19, Lemma 5.4] uses
  an inequality of Thompson; this is not formalized.
* The identification of `A^× / U(A)` with the positive invertible elements is given as a
  homeomorphism (`UnitGroup.isEmbedding_coneMap`); its inverse is locally the restriction of a
  smooth map (`UnitGroup.exists_smoothMBMOn_leftInverse_coneMap`, in
  `Metric/PositiveConeSmooth.lean`). The expression of the quotient metric at `p = g g*`
  ([Lar19, Theorem 5.5, (5.5)]) is in `Metric/PositiveConeMetric.lean`. The minimality of
  `t ↦ g e^{tv}` ([Lar19, Theorem 5.6]) is not formalized.
* The quotient distance separates points since the left invariant metric of a norm of a
  Banach–Lie group is bounded below (`MBLieGroup.distControlsNhds_of_norm_le`); the results of
  [Lar19, §4] do not apply, since the left-invariant distance of `A^×` is not bi-invariant.
  For the same reason `A^×` is complete for this distance
  (`MBLieGroup.completeSpace_dist_of_norm_le`), and so is the quotient.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.UnitGroup

universe u

variable {A : Type u} [CStarAlgebra A]

/-- **The operator norm is invariant for the adjoint action of the unitary elements** of
`A^×`: `‖u v u⁻¹‖ = ‖v‖`. -/
theorem isAdInvariantOn_unitary :
    MBLieGroup.IsAdInvariantOn ((starInv (A := A)).eqLocus (MonoidHom.id _))
      (MBLieGroup.normFinsler A) := fun k hk v ↦ by
  change ‖MBLieGroup.LieAlg.toModel (MBLieGroup.Ad A k v)‖ = ‖(v : A)‖
  have h1 : star (val k) * val k = 1 := mem_eqLocus_starInv.1 hk
  have h2 : val k * val k⁻¹ = 1 := by rw [← val_mul, mul_inv_cancel, val_one]
  have h3 : val k⁻¹ = star (val k) := by
    calc val k⁻¹ = (star (val k) * val k) * val k⁻¹ := by rw [h1, one_mul]
      _ = star (val k) := by rw [mul_assoc, h2, mul_one]
  have hu : val k ∈ unitary A := ⟨h1, by rw [← h3]; exact h2⟩
  have h := Ad_apply k (MBLieGroup.LieAlg.toModel.symm v)
  refine (congrArg norm h).trans ?_
  rw [h3, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
    CStarRing.norm_mem_unitary_mul _ hu]
  rfl

/-- **Self-adjoint elements are minimal vectors** ([Lar19, Definition 3.27]):
`‖v‖ = inf {‖v - z‖ : z* = -z}` for `v* = v`. -/
theorem isMinimalVector_of_isSelfAdjoint {v : A} (hv : star v = v) :
    MBLieGroup.IsMinimalVector (MBLieGroup.normFinsler A)
      (isHom_starInv (A := A)).fixedSpace v :=
  (isHom_starInv (A := A)).isMinimalVector_of_mem_antiFixedSpace
    (fun w ↦ by
      change ‖(isHom_starInv (A := A)).lieEnd w‖ = ‖w‖
      rw [lieEnd_starInv, norm_neg, norm_star])
    (fun w ↦ norm_neg w) (mem_antiFixedSpace_starInv.2 hv)

/-- **[Lar19, Lemma 5.4]** for the uniform norm: `inf {‖v - z‖ : z* = -z} = ‖(v + v*)/2‖`. -/
theorem quotSeminorm_skewAdjoint (v : A) :
    MBLieGroup.quotSeminorm (MBLieGroup.normFinsler A) (isHom_starInv (A := A)).fixedSpace v =
      ‖(1 / 2 : ℝ) • (v + star v)‖ := by
  have hz : (1 / 2 : ℝ) • (v - star v) ∈ (isHom_starInv (A := A)).fixedSpace := by
    rw [mem_fixedSpace_starInv, star_smul, star_sub, star_star, ← smul_neg, neg_sub]
    simp
  have hre : star ((1 / 2 : ℝ) • (v + star v)) = (1 / 2 : ℝ) • (v + star v) := by
    rw [star_smul, star_add, star_star, add_comm]
    simp
  have e : v = (1 / 2 : ℝ) • (v + star v) + (1 / 2 : ℝ) • (v - star v) := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ v, smul_smul]
    norm_num
  conv_lhs => rw [e]
  rw [MBLieGroup.quotSeminorm_add_mem _ hz]
  exact (isMinimalVector_of_isSelfAdjoint hre).symm

/-- **The left invariant distance of the operator norm controls the topology of `A^×`.** -/
theorem distControlsNhds :
    MBLieGroup.DistControlsNhds (UnitGroup A) (MBLieGroup.normFinsler A) :=
  MBLieGroup.distControlsNhds_of_norm_le one_pos fun v ↦ (one_mul ‖v‖).ge

/-- **The quotient `A^× / U(A)` of a C⋆-algebra**: it is a manifold modeled on the self-adjoint
elements, with `ker π_{*1}` the skew-adjoint elements, the distance of the quotient metric of
the left-invariant metric of the operator norm is `inf {d(g, h u) : u ∈ U(A)}`
([Lar19, Theorem 3.26(2)]), and it separates points ([Lar19, Theorem 3.26(3)]). -/
theorem exists_isSlice_unitary :
    ∃ (V : Set (isHom_starInv (A := A)).antiFixedSpace)
      (τ : UnitGroup A → (isHom_starInv (A := A)).antiFixedSpace)
      (hS : MBLieGroup.IsSlice A (isHom_starInv (A := A)).antiFixedSpace
        ((starInv (A := A)).eqLocus (MonoidHom.id _)) V (fun x ↦ expUnit (x : A)) τ),
      hS.lieKer = (isHom_starInv (A := A)).fixedSpace ∧
      (∀ g h : UnitGroup A,
        (hS.quotientMetric isAdInvariantOn_unitary).dist (hS.proj g) (hS.proj h) =
        ⨅ k : (starInv (A := A)).eqLocus (MonoidHom.id _),
          (MBLieGroup.leftFinsler (MBLieGroup.normFinsler A)).dist g (h * k)) ∧
      ∀ x y : hS.Space, (hS.quotientMetric isAdInvariantOn_unitary).dist x y = 0 → x = y := by
  obtain ⟨V, τ, hS, e, hd⟩ :=
    (isSplitLieSubgroup_unitary (A := A)).exists_isSlice_dist isExp_exp
      (isAdInvariantOn_unitary (A := A))
  exact ⟨V, τ, hS, e, hd, fun x y hxy ↦
    hS.eq_of_dist_quotientMetric_eq_zero isExp_exp _ distControlsNhds hxy⟩

/-- **`ker π_{*1}` is the space of skew-adjoint elements**, for every slice of `U(A)` in
`A^×`. -/
theorem lieKer_eq {F : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
    {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ) :
    hS.lieKer = (isHom_starInv (A := A)).fixedSpace := by
  obtain ⟨V', τ', hS', e, -⟩ := exists_isSlice_unitary (A := A)
  exact (hS.lieKer_eq_of_isSlice isExp_exp hS').trans e

/-- **The quotient distance of the operator norm induces the topology of `A^× / U(A)`.** -/
theorem tendsto_iff_dist_tendsto_zero {F : Type u} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    [T2Space F] {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    {ι : Type*} {l : Filter ι} {y : ι → hS.Space} {x : hS.Space} :
    Filter.Tendsto y l (nhds x) ↔ Filter.Tendsto
      (fun i ↦ (hS.quotientMetric isAdInvariantOn_unitary).dist x (y i)) l (nhds 0) :=
  hS.tendsto_iff_dist_quotientMetric_tendsto_zero isExp_exp _ distControlsNhds

/-- **`A^× / U(A)` is complete for the quotient distance** of the left invariant metric of the
operator norm ([Lar19, Theorem 3.26(4)]). -/
theorem completeSpace_quotient :
    @CompleteSpace (UnitGroup A ⧸ (starInv (A := A)).eqLocus (MonoidHom.id _))
      (MBLieGroup.pathPseudoEMetricSpace (𝔨 := (isHom_starInv (A := A)).fixedSpace) isExp_exp
        isAdInvariantOn_unitary (isSplitLieSubgroup_unitary (A := A)).exp_mem
        (fun v ↦ norm_neg v)).toUniformSpace :=
  MBLieGroup.completeSpace_pathDist_of_norm_le isExp_exp isAdInvariantOn_unitary
    (isSplitLieSubgroup_unitary (A := A)).exp_mem (fun v ↦ norm_neg v) one_pos
    fun v ↦ (one_mul ‖v‖).ge

/-! ### The quotient as the cone of positive invertible elements -/

/-- The classes of `A^× / U(A)` are the fibers of `g ↦ g g*`. -/
theorem mk_eq_mk_iff (g h : UnitGroup A) :
    (QuotientGroup.mk g : UnitGroup A ⧸ (starInv (A := A)).eqLocus (MonoidHom.id _)) =
      QuotientGroup.mk h ↔ val g * star (val g) = val h * star (val h) :=
  QuotientGroup.eq.trans (inv_mul_mem_eqLocus_starInv_iff g h)

/-- **The map `A^× / U(A) → A`, `g U(A) ↦ g g*`.** -/
def coneMap (x : UnitGroup A ⧸ (starInv (A := A)).eqLocus (MonoidHom.id _)) : A :=
  Quotient.liftOn' x (fun g ↦ val g * star (val g)) fun g h hgh ↦
    (mk_eq_mk_iff g h).1 (Quotient.sound' hgh)

@[simp] theorem coneMap_mk (g : UnitGroup A) :
    coneMap (QuotientGroup.mk g) = val g * star (val g) := rfl

/-- `g U(A) ↦ g g*` is injective. -/
theorem injective_coneMap : Function.Injective (coneMap (A := A)) := by
  intro x y
  induction x using QuotientGroup.induction_on with | _ g => ?_
  induction y using QuotientGroup.induction_on with | _ h => ?_
  exact fun e ↦ (mk_eq_mk_iff g h).2 e

/-- `g U(A) ↦ g g*` is continuous, for the quotient topology and the norm of `A`. -/
theorem continuous_coneMap : Continuous (coneMap (A := A)) :=
  Continuous.quotient_liftOn' ((isOpenEmbedding_val A).continuous.mul
    (isOpenEmbedding_val A).continuous.star) _

variable [PartialOrder A] [StarOrderedRing A]

/-- `g g*` is positive and invertible. -/
theorem val_mul_star_nonneg (g : UnitGroup A) :
    0 ≤ val g * star (val g) ∧ IsUnit (val g * star (val g)) :=
  ⟨mul_star_self_nonneg _, (isUnit_val g).mul (isUnit_val g).star⟩

/-- **Each positive invertible element is `g g*`** for some invertible `g` (its square root).
Together with `UnitGroup.mk_eq_mk_iff`, the map `g U(A) ↦ g g*` is a bijection from `A^× / U(A)`
onto the positive invertible elements of `A` ([Lar19, §5.5]). -/
theorem exists_val_mul_star_eq {p : A} (hp : 0 ≤ p) (hu : IsUnit p) :
    ∃ g : UnitGroup A, val g * star (val g) = p := by
  obtain ⟨w, hw⟩ := (CFC.isUnit_sqrt_iff p hp).2 hu
  refine ⟨w, ?_⟩
  change (w : A) * star (w : A) = p
  rw [hw, (CFC.sqrt_nonneg p).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self p hp]

/-- Each positive invertible element has an invertible square root. -/
theorem exists_val_eq_sqrt {p : A} (hp : 0 ≤ p) (hu : IsUnit p) :
    ∃ g : UnitGroup A, val g = CFC.sqrt p := by
  obtain ⟨w, hw⟩ := (CFC.isUnit_sqrt_iff p hp).2 hu
  exact ⟨w, hw⟩

omit [PartialOrder A] [StarOrderedRing A] in
/-- **`A^× / U(A)` is homeomorphic to the cone of positive invertible elements**: the map
`g U(A) ↦ g g*` is an embedding of the quotient space into `A` with the norm topology, whose
image is the set of positive invertible elements (`UnitGroup.val_mul_star_nonneg`,
`UnitGroup.exists_val_mul_star_eq`). The continuous section is `p ↦ p^{1/2}`. -/
theorem isEmbedding_coneMap : Topology.IsEmbedding (coneMap (A := A)) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  refine ⟨Topology.isInducing_iff_nhds.2 fun x ↦ le_antisymm
    (continuous_coneMap.tendsto x).le_comap fun O hO ↦ ?_, injective_coneMap⟩
  induction x using QuotientGroup.induction_on with | _ g => ?_
  obtain ⟨hp0, hpu⟩ := val_mul_star_nonneg g
  obtain ⟨g₀, hg₀⟩ := exists_val_eq_sqrt hp0 hpu
  have hmk0 : (QuotientGroup.mk g₀ : UnitGroup A ⧸ (starInv (A := A)).eqLocus
      (MonoidHom.id _)) = QuotientGroup.mk g :=
    (mk_eq_mk_iff g₀ g).2 (by
      rw [hg₀, (CFC.sqrt_nonneg (val g * star (val g))).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self _ hp0])
  have hπ : Continuous (QuotientGroup.mk : UnitGroup A → UnitGroup A ⧸
      (starInv (A := A)).eqLocus (MonoidHom.id _)) := continuous_quot_mk
  have hW : (QuotientGroup.mk : UnitGroup A → UnitGroup A ⧸
      (starInv (A := A)).eqLocus (MonoidHom.id _)) ⁻¹' O ∈ 𝓝 g₀ :=
    hπ.continuousAt (by rw [hmk0]; exact hO)
  rw [(isOpenEmbedding_val A).isInducing.nhds_eq_comap, Filter.mem_comap] at hW
  obtain ⟨V, hV, hVW⟩ := hW
  rw [hg₀] at hV
  have hsq : ContinuousWithinAt CFC.sqrt {a : A | 0 ≤ a} (val g * star (val g)) :=
    CFC.continuousOn_sqrt _ hp0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hsq hV)
  refine Filter.mem_comap.2 ⟨Metric.ball (coneMap (QuotientGroup.mk g)) δ,
    Metric.ball_mem_nhds _ hδ, fun y hy ↦ ?_⟩
  induction y using QuotientGroup.induction_on with | _ h => ?_
  obtain ⟨hq0, hqu⟩ := val_mul_star_nonneg h
  obtain ⟨w, hw⟩ := exists_val_eq_sqrt hq0 hqu
  have hmk : (QuotientGroup.mk w : UnitGroup A ⧸ (starInv (A := A)).eqLocus
      (MonoidHom.id _)) = QuotientGroup.mk h :=
    (mk_eq_mk_iff w h).2 (by
      rw [hw, (CFC.sqrt_nonneg (val h * star (val h))).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self _ hq0])
  rw [← hmk]
  refine hVW ?_
  change val w ∈ V
  rw [hw]
  exact hball ⟨hy, hq0⟩

omit [PartialOrder A] [StarOrderedRing A] in
/-- **On the cone of positive invertible elements, the quotient distance induces the norm
topology**: `g_i g_i* → g g*` in norm if and only if `d(g U(A), g_i U(A)) → 0`. -/
theorem tendsto_coneMap_iff_dist_tendsto_zero {F : Type u} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    [T2Space F] {V : Set F} {s : F → UnitGroup A} {τ : UnitGroup A → F}
    (hS : MBLieGroup.IsSlice A F ((starInv (A := A)).eqLocus (MonoidHom.id _)) V s τ)
    {ι : Type*} {l : Filter ι} {y : ι → hS.Space} {x : hS.Space} :
    Filter.Tendsto (fun i ↦ coneMap (y i)) l (𝓝 (coneMap x)) ↔ Filter.Tendsto
      (fun i ↦ (hS.quotientMetric isAdInvariantOn_unitary).dist x (y i)) l (𝓝 0) := by
  rw [← tendsto_iff_dist_tendsto_zero hS]
  exact isEmbedding_coneMap.isInducing.tendsto_nhds_iff.symm

end LocallyConvex.LieGroups.UnitGroup
