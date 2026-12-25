/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientTangent
public import LocallyConvexManifolds.Metric.FinslerQuotient
public import LocallyConvexManifolds.Metric.FinslerMaps

/-!
# The quotient Finsler metric on a homogeneous manifold ([Lar19, §3.3–3.4])

In `LocallyConvexLieGroups.Metric.QuotientSeminorm` and `LocallyConvexLieGroups.Metric.QuotientLift`
the homogeneous space `G ⧸ K` has no manifold structure: its curves are projections of curves of
`G`, and its distance `d_M` (`pathDist`) is defined on the cosets. This file is the bridge to the
setting of [Lar19, Definition 3.1]: `M` is a manifold, `π : G → M` is a `C¹` surjection whose
fibers are the cosets of `K`, and `C¹` curves of `M` lift locally to `G`
([Lar19, Remark 3.2]). A field `μ` of Finsler seminorms on `M` is the quotient metric of `ν`
([Lar19, Definition 3.17]) if `μ(π_* ġ) = inf {ν(g⁻¹ ġ - z) : z ∈ 𝔨}`.

## Main definitions

* `MBLieGroup.IsHomogeneousProjection E F K pr`: the hypotheses on `π : G → M`.
* `MBLieGroup.IsQuotientField ν 𝔨 pr μ`: `μ` is the quotient metric of `ν`.
* `MBLieGroup.quotientLengthStructure`: the quotient metric is a Finsler length structure
  (**[Lar19, Lemma 3.19(1)]**).
* `MBLieGroup.quotientFinslerMetric`: it is a Finsler metric if `π_* : TG → TM` is a quotient map
  (**[Lar19, Lemma 3.19(2), Theorem 3.26(5)]**, continuity of `μ`).

## Main results

* `MBLieGroup.length_comp_eq_length_quotSeminorm`: the length of `π ∘ Γ` in `M` is the length
  of `Γ` for the quotient seminorm ([Lar19, Definition 3.20]).
* `MBLieGroup.dist_eq_pathDist`: **the Finsler distance of the quotient metric of `M` is `d_M`**,
  the distance of `G ⧸ K` defined by lifting.
* `MBLieGroup.dist_eq_iInf_dist`: **[Lar19, Theorem 3.26(2)]** on the manifold `M`:
  `d_μ(π g, π h) = inf_k d_ν(g, h k)`.

* `MBLieGroup.IsQuotientFieldOf μ₀ 𝔨 pr μ`, `MBLieGroup.quotientLengthStructureOf`,
  `MBLieGroup.dist_eq_quotDist`, `MBLieGroup.IsRightInvariantOn.dist_eq_iInf_dist`: the same
  for an L-uniform Finsler metric `μ₀` of `G` that is right invariant for `K`
  ([Lar19, Definition 3.6]): `d_μ(π g, π h) = inf_k d_{μ₀}(g, h k)`. The left invariant
  statements are derived from these.

## Infinite-dimensional subtleties

* The existence of a field `μ` with `IsQuotientField` is a hypothesis here. It is constructed in
  `LocallyConvexLieGroups.Metric.QuotientField`, if `π_*` is surjective, with kernel in `g 𝔨`
  ([Lar19, Lemma 3.16]), and each `T_g G → T_{π g} M` is open; there is no open mapping theorem
  for locally convex spaces.
* Local lifting of `C¹` curves is a hypothesis. For Banach manifolds it follows from `π` being a
  submersion; in general it does not follow from surjectivity of the differentials.
* The lifts of an arc of `M` given by local lifting need not match; as in
  `LocallyConvexLieGroups.Metric.QuotientLift`, the mismatch lies in `K` and the arcs are glued
  by real induction, in `G ⧸ K`.
* [Lar19, Theorem 3.26(5)], the continuity of the distance for the manifold topology of `M`, is
  in `LocallyConvexLieGroups.Metric.QuotientContinuity`.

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

variable {E F : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [MBManifold F M]

variable (E F) in
/-- **A homogeneous projection** ([Lar19, Definition 3.1 and Remark 3.2]): a `C¹` surjection
`π : G → M` onto a manifold whose fibers are the cosets `g K`, and along which `C¹` curves lift
locally. -/
structure IsHomogeneousProjection (K : Subgroup G) (pr : G → M) : Prop where
  contMDiff : ContMDiffMB E F 1 pr
  surjective : Function.Surjective pr
  eq_iff : ∀ g h : G, pr g = pr h ↔ g⁻¹ * h ∈ K
  exists_lift : ∀ γ : ℝ → M, IsCkCurve F 1 γ → ∀ t₀ : ℝ,
    ∃ Γ : ℝ → G, IsCkCurve E 1 Γ ∧ ∀ᶠ t in 𝓝 t₀, pr (Γ t) = γ t

/-- **The quotient Finsler metric** ([Lar19, Definition 3.17], for a left invariant metric):
`μ(π_* ġ) = inf {ν(g⁻¹ ġ - z) : z ∈ 𝔨}`. -/
def IsQuotientField (ν : FinslerSeminorm E) (𝔨 : Submodule ℝ E) (pr : G → M)
    (μ : FinslerSeminormField F M) : Prop :=
  ∀ p : TangentBundle E G, μ.toFun (tangentMap E F pr p) = quotSeminorm ν 𝔨 (leftTriv E p)

variable {K : Subgroup G} {pr : G → M} {ν : FinslerSeminorm E} {𝔨 : Submodule ℝ E}

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] [MBManifold F M] in
theorem IsHomogeneousProjection.apply_mul_mem (hpr : IsHomogeneousProjection E F K pr) (g : G)
    {k : G} (hk : k ∈ K) : pr (g * k) = pr g :=
  (hpr.eq_iff (g * k) g).2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact K.inv_mem hk)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  [MBLieGroup E G] [MBManifold F M] in
theorem IsHomogeneousProjection.mk_eq (hpr : IsHomogeneousProjection E F K pr) {g h : G}
    (hgh : pr g = pr h) : (g : G ⧸ K) = h :=
  QuotientGroup.eq.2 ((hpr.eq_iff g h).1 hgh)

/-- **[Lar19, Lemma 3.19(1)]**: the quotient metric is continuous along `C¹` curves, hence a
Finsler length structure. -/
noncomputable def quotientLengthStructure (hpr : IsHomogeneousProjection E F K pr)
    {μ : FinslerSeminormField F M} (hμ : IsQuotientField ν 𝔨 pr μ) :
    FinslerLengthStructure F M :=
  μ.toFinslerLengthStructureOfLifts hpr.contMDiff hpr.exists_lift fun _ hΓ ↦
    (continuous_quotSeminorm_velocity (ν := ν) (𝔨 := 𝔨) hΓ).congr fun _ ↦ (hμ _).symm

/-- **[Lar19, Lemma 3.19(2)]**: if `π_* : TG → TM` is a quotient map, the quotient metric is
continuous on `TM`, that is, a Finsler metric. -/
noncomputable def quotientFinslerMetric
    (hq : Topology.IsQuotientMap (tangentMap E F pr)) {μ : FinslerSeminormField F M}
    (hμ : IsQuotientField ν 𝔨 pr μ) : FinslerMetric F M :=
  μ.toFinslerMetricOfIsQuotientMap hq (by
    have e : μ.toFun ∘ tangentMap E F pr = fun p ↦ quotSeminorm ν 𝔨 (leftTriv E p) :=
      funext hμ
    rw [e]
    exact (quotSeminorm ν 𝔨).continuous.comp continuous_leftTriv)

variable {μ : FinslerLengthStructure F M}

/-! ### Quotients of L-uniform metrics

The statements are proved for an L-uniform Finsler metric `μ₀` on `G` that is right invariant for
`K` ([Lar19, Definition 3.6]); the left invariant ones follow. -/

section LUniform

variable {μ₀ : FinslerMetric E G} {L : G → ℝ}

/-- **The quotient Finsler metric** ([Lar19, Definition 3.17]) of a Finsler metric `μ₀` of `G`:
`μ(π_* v) = inf {|v - g z|_g : z ∈ 𝔨}` for `v ∈ T_g G`. -/
def IsQuotientFieldOf (μ₀ : FinslerMetric E G) (𝔨 : Submodule ℝ E) (pr : G → M)
    (μ : FinslerSeminormField F M) : Prop :=
  ∀ p : TangentBundle E G, μ.toFun (tangentMap E F pr p) = (quotField μ₀ 𝔨).toFun p

/-- For the left invariant metric of `ν`, the two notions of quotient metric agree. -/
theorem isQuotientFieldOf_leftFinsler_iff {μ : FinslerSeminormField F M} :
    IsQuotientFieldOf (leftFinsler (G := G) ν) 𝔨 pr μ ↔ IsQuotientField ν 𝔨 pr μ :=
  forall_congr' fun p ↦ by rw [quotField_leftFinsler, leftFinsler_apply]

/-- **[Lar19, Lemma 3.19(1)]**: the quotient metric of an L-uniform metric is continuous along
`C¹` curves of `M`, hence a Finsler length structure. -/
noncomputable def quotientLengthStructureOf (hpr : IsHomogeneousProjection E F K pr)
    (hL : IsLUniform μ₀ L) {μ : FinslerSeminormField F M}
    (hμ : IsQuotientFieldOf μ₀ 𝔨 pr μ) : FinslerLengthStructure F M :=
  μ.toFinslerLengthStructureOfLifts hpr.contMDiff hpr.exists_lift fun _ hΓ ↦
    (hL.continuous_quotField_velocity 𝔨 hΓ).congr fun _ ↦ (hμ _).symm

/-- The length in `M` of the projection of a curve of `G` is its length for the quotient
Finsler metric on `G` ([Lar19, Definition 3.20]). -/
theorem length_comp_eq_length_quotLengthStructure (hpr : IsHomogeneousProjection E F K pr)
    (hL : IsLUniform μ₀ L) (hμ : IsQuotientFieldOf μ₀ 𝔨 pr μ.toFinslerSeminormField)
    {Γ : ℝ → G} (hΓ : IsCkCurve E 1 Γ) (a b : ℝ) :
    μ.length (pr ∘ Γ) a b = (quotLengthStructure 𝔨 hL).length Γ a b :=
  FinslerLengthStructure.length_comp_eq (quotLengthStructure 𝔨 hL) μ hpr.contMDiff
    (fun p ↦ hμ p) hΓ a b

/-- The distance of the quotient metric of `M` is at most `d_M`. -/
theorem dist_le_quotDist (hpr : IsHomogeneousProjection E F K pr) (hL : IsLUniform μ₀ L)
    (hμ : IsQuotientFieldOf μ₀ 𝔨 pr μ.toFinslerSeminormField) (g h : G) :
    μ.dist (pr g) (pr h) ≤
      quotDist (quotLengthStructure 𝔨 hL).dist K (g : G ⧸ K) (h : G ⧸ K) := by
  rw [quotDist_mk]
  refine le_iInf₂ fun k₁ k₂ ↦ ?_
  have := FinslerLengthStructure.dist_map_le_of_le (quotLengthStructure 𝔨 hL) μ hpr.contMDiff
    (fun p ↦ (hμ p).le) (g * k₁) (h * k₂)
  rwa [hpr.apply_mul_mem g k₁.2, hpr.apply_mul_mem h k₂.2] at this

/-- `d_M` is at most the length of an arc of `M`: local lifts are glued in `G ⧸ K`. -/
theorem quotDist_le_length (hpr : IsHomogeneousProjection E F K pr) (hL : IsLUniform μ₀ L)
    (hμ : IsQuotientFieldOf μ₀ 𝔨 pr μ.toFinslerSeminormField) (hμ₀ : IsRightInvariantOn K μ₀)
    (hst : IsAdStable K 𝔨) {γ : ℝ → M} (hγ : IsCkCurve F 1 γ) {a b : ℝ} (hab : a ≤ b)
    {g h : G} (hg : pr g = γ a) (hh : pr h = γ b) :
    quotDist (quotLengthStructure 𝔨 hL).dist K (g : G ⧸ K) (h : G ⧸ K) ≤
      ENNReal.ofReal (μ.length γ a b) := by
  have Hq := hμ₀.isRightInvariantDist_quot hst hL
  set D := quotDist (quotLengthStructure 𝔨 hL).dist K with hD
  let P : ℝ → Prop := fun u ↦ ∀ g h : G, pr g = γ a → pr h = γ u →
    D (g : G ⧸ K) (h : G ⧸ K) ≤ ENNReal.ofReal (μ.length γ a u)
  have ha : P a := fun g h hg hh ↦ by
    rw [hpr.mk_eq (hg.trans hh.symm)]
    exact (Hq.quotDist_self _).trans_le bot_le
  refine forall_mem_Icc_of_local (P := P) ha (fun t _ ↦ ?_) b ⟨hab, le_rfl⟩ g h hg hh
  obtain ⟨Γ, hΓ, hev⟩ := hpr.exists_lift γ hγ t
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hlift : ∀ r, t - δ < r → r < t + δ → pr (Γ r) = γ r := fun r h₁ h₂ ↦
    hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  refine ⟨δ, hδ, fun s hs u _ hts hsu hut hPs g h hg hh ↦ ?_⟩
  have h1 := hPs g (Γ s) hg (hlift s hts (by linarith))
  have hlen : (quotLengthStructure 𝔨 hL).length Γ s u = μ.length γ s u := by
    change (∫ r in s..u, (quotField μ₀ 𝔨).toFun (velocity E Γ r)) =
      ∫ r in s..u, μ.toFun (velocity F γ r)
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hsu] at hr
    have hgerm : γ =ᶠ[𝓝 r] pr ∘ Γ :=
      Filter.eventuallyEq_of_mem
        (Ioo_mem_nhds (show t - δ < r by linarith [hr.1]) (show r < t + δ by linarith [hr.2]))
        fun y hy ↦ (hlift y hy.1 hy.2).symm
    change _ = μ.toFun (velocity F γ r)
    rw [velocity_congr hgerm, ← tangentMap_velocity hpr.contMDiff hΓ r]
    exact (hμ _).symm
  have h2 : D (Γ s : G ⧸ K) (Γ u : G ⧸ K) ≤ ENNReal.ofReal (μ.length γ s u) := by
    rw [← hlen]
    exact (Hq.quotDist_mk_le _ _).trans (FinslerLengthStructure.dist_le _ hΓ hsu)
  rw [← hpr.mk_eq ((hlift u (by linarith) hut).trans hh.symm)]
  calc D (g : G ⧸ K) (Γ u : G ⧸ K)
      ≤ D (g : G ⧸ K) (Γ s : G ⧸ K) + D (Γ s : G ⧸ K) (Γ u : G ⧸ K) :=
        Hq.quotDist_triangle _ _ _
    _ ≤ ENNReal.ofReal (μ.length γ a s) + ENNReal.ofReal (μ.length γ s u) := add_le_add h1 h2
    _ = ENNReal.ofReal (μ.length γ a u) := by
        rw [← ENNReal.ofReal_add (μ.length_nonneg γ hs.1) (μ.length_nonneg γ hsu),
          μ.length_add hγ]

/-- `d_M` is at most the length of a piecewise `C¹` path of `M`. -/
theorem quotDist_le_of_reach (hpr : IsHomogeneousProjection E F K pr) (hL : IsLUniform μ₀ L)
    (hμ : IsQuotientFieldOf μ₀ 𝔨 pr μ.toFinslerSeminormField) (hμ₀ : IsRightInvariantOn K μ₀)
    (hst : IsAdStable K 𝔨) {x y : M} {ℓ : ℝ} (hℓ : μ.Reach x y ℓ) :
    ∀ g h : G, pr g = x → pr h = y →
      quotDist (quotLengthStructure 𝔨 hL).dist K (g : G ⧸ K) (h : G ⧸ K) ≤
        ENNReal.ofReal ℓ := by
  have Hq := hμ₀.isRightInvariantDist_quot hst hL
  induction hℓ with
  | refl x =>
    intro g h hg hh
    rw [hpr.mk_eq (hg.trans hh.symm)]
    exact (Hq.quotDist_self _).trans_le bot_le
  | @cons γ a b y ℓ hγ hab hreach ih =>
    intro g h hg hh
    obtain ⟨g', hg'⟩ := hpr.surjective (γ b)
    calc quotDist (quotLengthStructure 𝔨 hL).dist K (g : G ⧸ K) (h : G ⧸ K)
        ≤ quotDist (quotLengthStructure 𝔨 hL).dist K (g : G ⧸ K) (g' : G ⧸ K) +
            quotDist (quotLengthStructure 𝔨 hL).dist K (g' : G ⧸ K) (h : G ⧸ K) :=
          Hq.quotDist_triangle _ _ _
      _ ≤ ENNReal.ofReal (μ.length γ a b) + ENNReal.ofReal ℓ :=
          add_le_add (quotDist_le_length hpr hL hμ hμ₀ hst hγ hab hg hg') (ih g' h hg' hh)
      _ = ENNReal.ofReal (μ.length γ a b + ℓ) :=
          (ENNReal.ofReal_add (μ.length_nonneg γ hab) hreach.nonneg).symm

/-- **The Finsler distance of the quotient metric of the manifold `M` is `d_M`**, the distance
of `G ⧸ K` defined by lifting ([Lar19, Definition 3.20]), for an L-uniform Finsler metric that
is right invariant for `K`. -/
theorem dist_eq_quotDist (hpr : IsHomogeneousProjection E F K pr) (hL : IsLUniform μ₀ L)
    (hμ : IsQuotientFieldOf μ₀ 𝔨 pr μ.toFinslerSeminormField) (hμ₀ : IsRightInvariantOn K μ₀)
    (hst : IsAdStable K 𝔨) (g h : G) :
    μ.dist (pr g) (pr h) =
      quotDist (quotLengthStructure 𝔨 hL).dist K (g : G ⧸ K) (h : G ⧸ K) :=
  le_antisymm (dist_le_quotDist hpr hL hμ g h)
    (le_iInf fun ℓ ↦ quotDist_le_of_reach hpr hL hμ hμ₀ hst ℓ.2 g h rfl rfl)

/-- **[Lar19, Theorem 3.26(2)] on the manifold `M`**, for an L-uniform Finsler metric `μ₀` that
is right invariant for `K`: the distance of the quotient metric is
`d(π g, π h) = inf_k d_{μ₀}(g, h k)`. -/
theorem IsRightInvariantOn.dist_eq_iInf_dist {exp : E → G} (hμ₀ : IsRightInvariantOn K μ₀)
    (hexp : IsExp E exp) (hpr : IsHomogeneousProjection E F K pr) (hL : IsLUniform μ₀ L)
    (hμ : IsQuotientFieldOf μ₀ 𝔨 pr μ.toFinslerSeminormField) (hst : IsAdStable K 𝔨)
    (hK : ∀ z ∈ 𝔨, exp z ∈ K) (g h : G) :
    μ.dist (pr g) (pr h) = ⨅ k : K, μ₀.dist g (h * k) := by
  rw [dist_eq_quotDist hpr hL hμ hμ₀ hst, hμ₀.quotDist_quotLengthStructure_mk hexp hL hK]

end LUniform

/-! ### Left invariant metrics -/

/-- The length in `M` of the projection of a curve of `G` is its length for the quotient
seminorm ([Lar19, Definition 3.20]). -/
theorem length_comp_eq_length_quotSeminorm (hpr : IsHomogeneousProjection E F K pr)
    (hμ : IsQuotientField ν 𝔨 pr μ.toFinslerSeminormField) {Γ : ℝ → G}
    (hΓ : IsCkCurve E 1 Γ) (a b : ℝ) :
    μ.length (pr ∘ Γ) a b = (leftFinsler (quotSeminorm ν 𝔨)).length Γ a b :=
  FinslerLengthStructure.length_comp_eq
    (leftFinsler (G := G) (quotSeminorm ν 𝔨)).toFinslerLengthStructure μ hpr.contMDiff
    (fun p ↦ hμ p) hΓ a b

/-- The distance of the quotient metric of `M` is at most `d_M`. -/
theorem dist_le_pathDist (hpr : IsHomogeneousProjection E F K pr)
    (hμ : IsQuotientField ν 𝔨 pr μ.toFinslerSeminormField) (g h : G) :
    μ.dist (pr g) (pr h) ≤ pathDist ν 𝔨 K (g : G ⧸ K) (h : G ⧸ K) := by
  rw [pathDist_eq_quotDist_quotLengthStructure]
  exact dist_le_quotDist hpr (isLUniform_leftFinsler ν) (isQuotientFieldOf_leftFinsler_iff.2 hμ)
    g h

/-- `d_M` is at most the length of an arc of `M`: local lifts are glued in `G ⧸ K`. -/
theorem pathDist_le_length (hpr : IsHomogeneousProjection E F K pr)
    (hμ : IsQuotientField ν 𝔨 pr μ.toFinslerSeminormField) (hν : IsAdInvariantOn K ν)
    (hst : IsAdStable K 𝔨) {γ : ℝ → M} (hγ : IsCkCurve F 1 γ) {a b : ℝ} (hab : a ≤ b)
    {g h : G} (hg : pr g = γ a) (hh : pr h = γ b) :
    pathDist ν 𝔨 K (g : G ⧸ K) (h : G ⧸ K) ≤ ENNReal.ofReal (μ.length γ a b) := by
  rw [pathDist_eq_quotDist_quotLengthStructure]
  exact quotDist_le_length hpr (isLUniform_leftFinsler ν)
    (isQuotientFieldOf_leftFinsler_iff.2 hμ) hν.isRightInvariantOn hst hγ hab hg hh

/-- `d_M` is at most the length of a piecewise `C¹` path of `M`. -/
theorem pathDist_le_of_reach (hpr : IsHomogeneousProjection E F K pr)
    (hμ : IsQuotientField ν 𝔨 pr μ.toFinslerSeminormField) (hν : IsAdInvariantOn K ν)
    (hst : IsAdStable K 𝔨) {x y : M} {L : ℝ} (hL : μ.Reach x y L) :
    ∀ g h : G, pr g = x → pr h = y →
      pathDist ν 𝔨 K (g : G ⧸ K) (h : G ⧸ K) ≤ ENNReal.ofReal L := by
  rw [pathDist_eq_quotDist_quotLengthStructure]
  exact quotDist_le_of_reach hpr (isLUniform_leftFinsler ν)
    (isQuotientFieldOf_leftFinsler_iff.2 hμ) hν.isRightInvariantOn hst hL

/-- **The Finsler distance of the quotient metric of the manifold `M` is `d_M`**, the distance
of `G ⧸ K` defined by lifting ([Lar19, Definition 3.20]). -/
theorem dist_eq_pathDist (hpr : IsHomogeneousProjection E F K pr)
    (hμ : IsQuotientField ν 𝔨 pr μ.toFinslerSeminormField) (hν : IsAdInvariantOn K ν)
    (hst : IsAdStable K 𝔨) (g h : G) :
    μ.dist (pr g) (pr h) = pathDist ν 𝔨 K (g : G ⧸ K) (h : G ⧸ K) :=
  le_antisymm (dist_le_pathDist hpr hμ g h)
    (le_iInf fun L ↦ pathDist_le_of_reach hpr hμ hν hst L.2 g h rfl rfl)

/-- **[Lar19, Theorem 3.26(2)] on the manifold `M`**: the distance of the quotient metric is
`d_μ(π g, π h) = inf_k d_ν(g, h k)`. -/
theorem dist_eq_iInf_dist {exp : E → G} (hexp : IsExp E exp)
    (hpr : IsHomogeneousProjection E F K pr)
    (hμ : IsQuotientField ν 𝔨 pr μ.toFinslerSeminormField) (hν : IsAdInvariantOn K ν)
    (hst : IsAdStable K 𝔨) (hK : ∀ z ∈ 𝔨, exp z ∈ K) (g h : G) :
    μ.dist (pr g) (pr h) = ⨅ k : K, (leftFinsler ν).dist g (h * k) := by
  rw [dist_eq_pathDist hpr hμ hν hst, pathDist_mk hexp hν hK]

/-! ### A sanity check: the trivial subgroup -/

/-- The identity of `G` is a homogeneous projection for the trivial subgroup. -/
theorem isHomogeneousProjection_id : IsHomogeneousProjection E E (⊥ : Subgroup G) (id : G → G) where
  contMDiff := by
    have h := smoothMBM_mul_left (E := E) (1 : G) 1
    have e : (fun g : G ↦ 1 * g) = id := funext one_mul
    exact e ▸ h
  surjective := Function.surjective_id
  eq_iff g h := by rw [Subgroup.mem_bot, inv_mul_eq_one]; rfl
  exists_lift γ hγ _ := ⟨γ, hγ, Filter.Eventually.of_forall fun _ ↦ rfl⟩

/-- On `G` itself, the left invariant metric of the quotient seminorm is a quotient metric. -/
theorem isQuotientField_id (ν : FinslerSeminorm E) (𝔨 : Submodule ℝ E) :
    IsQuotientField ν 𝔨 (id : G → G)
      (leftFinsler (G := G) (quotSeminorm ν 𝔨)).toFinslerSeminormField := fun p ↦ by
  rw [tangentMap_id]; rfl

end LocallyConvex.LieGroups.MBLieGroup
