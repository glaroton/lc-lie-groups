/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientManifold

/-!
# Existence of the quotient metric ([Lar19, Lemma 3.16 and Definition 3.17])

Let `π : G → M` be a homogeneous projection with fibers `g K`
(`LocallyConvexLieGroups.Metric.QuotientManifold`), `𝔨 ⊆ 𝔤` a subspace stable under `Ad(K)` and
`ν` an `Ad(K)`-invariant seminorm. In `QuotientManifold` the quotient metric `μ` on `TM`, with
`μ(π_* ġ) = q(g⁻¹ ġ)`, is a hypothesis. Here it is constructed from three properties of the
differential of `π` (`HasQuotientDifferential`):

* `π_* : TG → TM` is surjective;
* two vectors of `T_g G` with the same image differ by an element of `g 𝔨`;
* each `π_{*g} : T_g G → T_{π g} M` is an open map.

## Main definitions

* `MBLieGroup.fiberMap E F pr g`: the differential `π_{*g} : 𝔤 → F` in the preferred charts.
* `MBLieGroup.HasQuotientDifferential E F 𝔨 pr`: the three properties above.
* `MBLieGroup.quotientField`: **the quotient metric** on `TM` ([Lar19, Definition 3.17]).

## Main results

* `MBLieGroup.sameTangent_of_tangentMap_eq`: **[Lar19, Lemma 3.16]**, one implication: if
  `π_* ġ = π_* ḣ`, then `h = g k` with `k ∈ K` and `g⁻¹ ġ - Ad_k (h⁻¹ ḣ) ∈ 𝔨`.
* `MBLieGroup.isQuotientField_quotientField`: `quotientField` is the quotient metric.
* `MBLieGroup.IsQuotientField.eq_of_surjective`: the quotient metric is unique.

## Infinite-dimensional subtleties

* The third property gives the continuity of `μ` on each tangent space, since then `π_{*g}` is a
  topological quotient map. For Fréchet models it follows from the first by the open mapping
  theorem; for general locally convex models it does not.
* The continuity of `μ` on `TM` is not obtained; it holds if `π_*` is a quotient map
  (`MBLieGroup.quotientFinslerMetric`).
* The other implication of [Lar19, Lemma 3.16], that `π_*` vanishes on `g 𝔨`, is not needed for
  the construction and is not assumed.

## L-uniform metrics

`MBLieGroup.quotientFieldOf`, `MBLieGroup.isQuotientFieldOf_quotientFieldOf` and
`MBLieGroup.dist_quotientFieldOf` are the same construction for a Finsler metric `μ₀` of `G`
that is right invariant for `K` ([Lar19, Definition 3.6, Definition 3.17]).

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
  {ν : FinslerSeminorm E} {𝔨 : Submodule ℝ E} {K : Subgroup G} {pr : G → M}

variable (E F) in
/-- The differential of `π : G → M` at `g`, in the preferred charts at `g` and `π g`. -/
noncomputable def fiberMap (pr : G → M) (g : G) (a : E) : F :=
  dMB (chartAt F (pr g) ∘ pr ∘ (chartAt E g).symm) (chartAt E g g, a)

theorem tangentMap_mk (pr : G → M) (g : G) (a : E) :
    tangentMap E F pr (⟨g, a⟩ : TangentBundle E G) = ⟨pr g, fiberMap E F pr g a⟩ :=
  rfl

omit [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [T2Space E] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] [Group G] [MBLieGroup E G]
  [MBManifold F M] in
theorem mem_fiberMapDom (pr : G → M) (g : G) :
    chartAt E g g ∈ chartDomain pr univ (chartAt E g) (chartAt F (pr g)) := by
  refine ⟨(chartAt E g).map_source (mem_chart_source E g), ?_⟩
  rw [mem_preimage, (chartAt E g).left_inv (mem_chart_source E g)]
  exact ⟨mem_univ _, mem_chart_source F _⟩

section Linear

variable (hpr : ContMDiffMB E F 1 pr)

include hpr

omit [LocallyConvexSpace ℝ E] [T2Space E] [Group G] [MBLieGroup E G] [MBManifold F M] in
theorem fiberMap_add (g : G) (a b : E) :
    fiberMap E F pr g (a + b) = fiberMap E F pr g a + fiberMap E F pr g b :=
  (hpr.2 g (mem_univ g)).dMB_add (isOpen_chartDomain isOpen_univ hpr.1 _ _)
    (mem_fiberMapDom pr g) a b

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [LocallyConvexSpace ℝ F] [Group G] [MBLieGroup E G]
  [MBManifold F M] in
theorem fiberMap_smul (g : G) (c : ℝ) (a : E) :
    fiberMap E F pr g (c • a) = c • fiberMap E F pr g a :=
  (hpr.2 g (mem_univ g)).dMB_smul (mem_fiberMapDom pr g) c a

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] [Group G]
  [MBLieGroup E G] [MBManifold F M] in
theorem continuous_fiberMap (g : G) : Continuous (fiberMap E F pr g) :=
  (hpr.2 g (mem_univ g)).continuous_dMB (mem_fiberMapDom pr g)

end Linear

variable (E F) in
/-- **The differential of `π` is a quotient by `g 𝔨`** (cf. [Lar19, Lemma 3.16]): `π_*` is
surjective, two vectors of `T_g G` with the same image differ by an element of `g 𝔨`, and each
`π_{*g}` is open. -/
structure HasQuotientDifferential (𝔨 : Submodule ℝ E) (pr : G → M) : Prop where
  surjective : Function.Surjective (tangentMap E F pr)
  sub_mem : ∀ p q : TangentBundle E G, p.proj = q.proj →
    tangentMap E F pr p = tangentMap E F pr q → leftTriv E p - leftTriv E q ∈ 𝔨
  isOpenMap_fiberMap : ∀ g : G, IsOpenMap (fiberMap E F pr g)

/-- Right translations by elements of `K` do not change `π_*`. -/
theorem IsHomogeneousProjection.tangentMap_mul_right (hpr : IsHomogeneousProjection E F K pr)
    {k : G} (hk : k ∈ K) (p : TangentBundle E G) :
    tangentMap E F pr (tangentMap E E (fun x ↦ x * k) p) = tangentMap E F pr p := by
  rw [tangentMap_comp hpr.contMDiff (smoothMBM_mul_right (E := E) k 1)]
  have e : pr ∘ (fun x ↦ x * k) = pr := funext fun x ↦ hpr.apply_mul_mem x hk
  rw [e]

/-- **[Lar19, Lemma 3.16]**: if `π_* ġ = π_* ḣ` then `h = g k` with `k ∈ K`, and
`g⁻¹ ġ - Ad_k (h⁻¹ ḣ) ∈ 𝔨`. -/
theorem sameTangent_of_tangentMap_eq (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) {p q : TangentBundle E G}
    (h : tangentMap E F pr p = tangentMap E F pr q) :
    SameTangent K 𝔨 (p.proj, leftTriv E p) (q.proj, leftTriv E q) := by
  have hb : pr p.proj = pr q.proj := congrArg TotalSpace.proj h
  have hk : p.proj⁻¹ * q.proj ∈ K := (hpr.eq_iff _ _).1 hb
  refine ⟨hk, ?_⟩
  set k := p.proj⁻¹ * q.proj with hkdef
  set q' := tangentMap E E (fun x ↦ x * k⁻¹) q with hq'
  have h1 : tangentMap E F pr q' = tangentMap E F pr q :=
    hpr.tangentMap_mul_right (K.inv_mem hk) q
  have hproj : p.proj = q'.proj := by
    change p.proj = q.proj * k⁻¹
    rw [hkdef, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have h2 := hd.sub_mem p q' hproj (h.trans h1.symm)
  rw [hq', leftTriv_tangentMap_mul_right, inv_inv] at h2
  exact h2

/-- Vectors with the same image by `π_*` have the same quotient seminorm. -/
theorem quotSeminorm_leftTriv_eq_of_tangentMap_eq (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) (hν : IsAdInvariantOn K ν) (hst : IsAdStable K 𝔨)
    {p q : TangentBundle E G} (h : tangentMap E F pr p = tangentMap E F pr q) :
    quotSeminorm ν 𝔨 (leftTriv E p) = quotSeminorm ν 𝔨 (leftTriv E q) :=
  (sameTangent_of_tangentMap_eq hpr hd h).quotSeminorm_eq hν hst

/-- Every vector of `T_{π g} M` is the image of a vector of `T_g G`. -/
theorem exists_fiberMap_eq (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) (g : G) (v : F) :
    ∃ a : E, fiberMap E F pr g a = v := by
  obtain ⟨p₀, h₀⟩ := hd.surjective (⟨pr g, v⟩ : TangentBundle F M)
  have hb : pr p₀.proj = pr g := congrArg TotalSpace.proj h₀
  have hk : p₀.proj⁻¹ * g ∈ K := (hpr.eq_iff _ _).1 hb
  have h1 := (hpr.tangentMap_mul_right hk p₀).trans h₀
  have key : ∀ (g' : G) (b : E), g' = g →
      tangentMap E F pr (⟨g', b⟩ : TangentBundle E G) = ⟨pr g, v⟩ →
        ∃ a : E, fiberMap E F pr g a = v := by
    rintro g' b rfl hb
    exact ⟨b, TotalSpace.mk_inj.mp hb⟩
  obtain ⟨g₀, a₀⟩ := p₀
  exact key (g₀ * (g₀⁻¹ * g)) _ (mul_inv_cancel_left g₀ g) h1

/-- The function of the quotient metric: the quotient seminorm of any lift. -/
noncomputable def quotientFieldFun (ν : FinslerSeminorm E)
    (hd : HasQuotientDifferential E F 𝔨 pr) (v : TangentBundle F M) : ℝ :=
  quotSeminorm ν 𝔨 (leftTriv E (Function.surjInv hd.surjective v))

theorem quotientFieldFun_tangentMap (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) (hν : IsAdInvariantOn K ν) (hst : IsAdStable K 𝔨)
    (p : TangentBundle E G) :
    quotientFieldFun ν hd (tangentMap E F pr p) = quotSeminorm ν 𝔨 (leftTriv E p) :=
  quotSeminorm_leftTriv_eq_of_tangentMap_eq hpr hd hν hst (Function.surjInv_eq hd.surjective _)

theorem quotientFieldFun_mk (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) (hν : IsAdInvariantOn K ν) (hst : IsAdStable K 𝔨)
    (g : G) (a : E) :
    quotientFieldFun ν hd (⟨pr g, fiberMap E F pr g a⟩ : TangentBundle F M) =
      quotSeminorm ν 𝔨 (leftTriv E (⟨g, a⟩ : TangentBundle E G)) :=
  quotientFieldFun_tangentMap hpr hd hν hst ⟨g, a⟩

/-- **The quotient metric** on `TM` ([Lar19, Definition 3.17]): `μ(π_* ġ) = q(g⁻¹ ġ)`, where `q`
is the quotient seminorm of `ν` by `𝔨`. -/
noncomputable def quotientField (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) (hν : IsAdInvariantOn K ν) (hst : IsAdStable K 𝔨) :
    FinslerSeminormField F M where
  toFun := quotientFieldFun ν hd
  nonneg' _ := (quotSeminorm ν 𝔨).nonneg _
  add_le' x v w := by
    obtain ⟨g, rfl⟩ := hpr.surjective x
    obtain ⟨a, rfl⟩ := exists_fiberMap_eq hpr hd g v
    obtain ⟨b, rfl⟩ := exists_fiberMap_eq hpr hd g w
    rw [← fiberMap_add hpr.contMDiff, quotientFieldFun_mk hpr hd hν hst,
      quotientFieldFun_mk hpr hd hν hst, quotientFieldFun_mk hpr hd hν hst, leftTriv_add]
    exact (quotSeminorm ν 𝔨).add_le _ _
  smul_eq' x c hc v := by
    obtain ⟨g, rfl⟩ := hpr.surjective x
    obtain ⟨a, rfl⟩ := exists_fiberMap_eq hpr hd g v
    rw [← fiberMap_smul hpr.contMDiff, quotientFieldFun_mk hpr hd hν hst,
      quotientFieldFun_mk hpr hd hν hst, leftTriv_smul]
    exact (quotSeminorm ν 𝔨).smul_eq hc _
  continuous_fiber' x := by
    obtain ⟨g, rfl⟩ := hpr.surjective x
    have hq : IsOpenQuotientMap (fiberMap E F pr g) :=
      ⟨exists_fiberMap_eq hpr hd g, continuous_fiberMap hpr.contMDiff g, hd.isOpenMap_fiberMap g⟩
    rw [← hq.continuous_comp_iff]
    have h2 : Continuous fun a : E ↦
        quotSeminorm ν 𝔨 (leftTriv E (⟨g, a⟩ : TangentBundle E G)) :=
      (quotSeminorm ν 𝔨).continuous.comp (continuous_leftTriv_fiber (E := E) g)
    exact h2.congr fun a ↦ (quotientFieldFun_mk hpr hd hν hst g a).symm

/-- **`quotientField` is the quotient metric** of `ν` ([Lar19, Definition 3.17]). -/
theorem isQuotientField_quotientField (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) (hν : IsAdInvariantOn K ν) (hst : IsAdStable K 𝔨) :
    IsQuotientField ν 𝔨 pr (quotientField hpr hd hν hst) :=
  quotientFieldFun_tangentMap hpr hd hν hst

/-- **The quotient metric is unique**, if `π_*` is surjective. -/
theorem IsQuotientField.eq_of_surjective {μ μ' : FinslerSeminormField F M}
    (hμ : IsQuotientField ν 𝔨 pr μ) (hμ' : IsQuotientField ν 𝔨 pr μ')
    (hsurj : Function.Surjective (tangentMap E F pr)) : μ.toFun = μ'.toFun := by
  funext v
  obtain ⟨p, rfl⟩ := hsurj v
  rw [hμ p, hμ' p]

/-- **The Finsler length structure of the quotient metric**, and its distance
([Lar19, Theorem 3.26(2)]): `d(π g, π h) = d_M(gK, hK)`. -/
theorem dist_quotientField (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) (hν : IsAdInvariantOn K ν) (hst : IsAdStable K 𝔨)
    (g h : G) :
    (quotientLengthStructure hpr (isQuotientField_quotientField hpr hd hν hst)).dist
        (pr g) (pr h) = pathDist ν 𝔨 K (g : G ⧸ K) (h : G ⧸ K) :=
  dist_eq_pathDist hpr (isQuotientField_quotientField hpr hd hν hst) hν hst g h

/-! ### The quotient metric of a Finsler metric that is right invariant for `K` -/

section General

variable {μ₀ : FinslerMetric E G} {L : G → ℝ}

/-- Vectors with the same image by `π_*` have the same quotient Finsler metric
([Lar19, Proposition 3.18(1)]). -/
theorem quotField_eq_of_tangentMap_eq (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) (hμ₀ : IsRightInvariantOn K μ₀)
    (hst : IsAdStable K 𝔨) {p q : TangentBundle E G}
    (h : tangentMap E F pr p = tangentMap E F pr q) :
    (quotField μ₀ 𝔨).toFun p = (quotField μ₀ 𝔨).toFun q :=
  quotField_eq_of_sameTangent hμ₀ hst (sameTangent_of_tangentMap_eq hpr hd h)

/-- The function of the quotient metric of `μ₀`: the quotient Finsler metric of any lift. -/
noncomputable def quotientFieldOfFun (μ₀ : FinslerMetric E G)
    (hd : HasQuotientDifferential E F 𝔨 pr) (v : TangentBundle F M) : ℝ :=
  (quotField μ₀ 𝔨).toFun (Function.surjInv hd.surjective v)

theorem quotientFieldOfFun_tangentMap (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) (hμ₀ : IsRightInvariantOn K μ₀)
    (hst : IsAdStable K 𝔨) (p : TangentBundle E G) :
    quotientFieldOfFun μ₀ hd (tangentMap E F pr p) = (quotField μ₀ 𝔨).toFun p :=
  quotField_eq_of_tangentMap_eq hpr hd hμ₀ hst (Function.surjInv_eq hd.surjective _)

theorem quotientFieldOfFun_mk (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) (hμ₀ : IsRightInvariantOn K μ₀)
    (hst : IsAdStable K 𝔨) (g : G) (a : E) :
    quotientFieldOfFun μ₀ hd (⟨pr g, fiberMap E F pr g a⟩ : TangentBundle F M) =
      (quotField μ₀ 𝔨).toFun (⟨g, a⟩ : TangentBundle E G) :=
  quotientFieldOfFun_tangentMap hpr hd hμ₀ hst ⟨g, a⟩

/-- **The quotient metric** on `TM` ([Lar19, Definition 3.17]) of a Finsler metric `μ₀` of `G`
that is right invariant for `K`: `μ(π_* v) = inf {|v - g z|_g : z ∈ 𝔨}` for `v ∈ T_g G`. -/
noncomputable def quotientFieldOf (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) (hμ₀ : IsRightInvariantOn K μ₀)
    (hst : IsAdStable K 𝔨) : FinslerSeminormField F M where
  toFun := quotientFieldOfFun μ₀ hd
  nonneg' _ := (quotField μ₀ 𝔨).nonneg' _
  add_le' x v w := by
    obtain ⟨g, rfl⟩ := hpr.surjective x
    obtain ⟨a, rfl⟩ := exists_fiberMap_eq hpr hd g v
    obtain ⟨b, rfl⟩ := exists_fiberMap_eq hpr hd g w
    rw [← fiberMap_add hpr.contMDiff, quotientFieldOfFun_mk hpr hd hμ₀ hst,
      quotientFieldOfFun_mk hpr hd hμ₀ hst, quotientFieldOfFun_mk hpr hd hμ₀ hst]
    exact (quotField μ₀ 𝔨).add_le' g a b
  smul_eq' x c hc v := by
    obtain ⟨g, rfl⟩ := hpr.surjective x
    obtain ⟨a, rfl⟩ := exists_fiberMap_eq hpr hd g v
    rw [← fiberMap_smul hpr.contMDiff, quotientFieldOfFun_mk hpr hd hμ₀ hst,
      quotientFieldOfFun_mk hpr hd hμ₀ hst]
    exact (quotField μ₀ 𝔨).smul_eq' g c hc a
  continuous_fiber' x := by
    obtain ⟨g, rfl⟩ := hpr.surjective x
    have hq : IsOpenQuotientMap (fiberMap E F pr g) :=
      ⟨exists_fiberMap_eq hpr hd g, continuous_fiberMap hpr.contMDiff g, hd.isOpenMap_fiberMap g⟩
    rw [← hq.continuous_comp_iff]
    exact ((quotField μ₀ 𝔨).continuous_fiber' g).congr fun a ↦
      (quotientFieldOfFun_mk hpr hd hμ₀ hst g a).symm

/-- **`quotientFieldOf` is the quotient metric** of `μ₀` ([Lar19, Definition 3.17]). -/
theorem isQuotientFieldOf_quotientFieldOf (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) (hμ₀ : IsRightInvariantOn K μ₀)
    (hst : IsAdStable K 𝔨) : IsQuotientFieldOf μ₀ 𝔨 pr (quotientFieldOf hpr hd hμ₀ hst) :=
  quotientFieldOfFun_tangentMap hpr hd hμ₀ hst

/-- **The quotient metric is unique**, if `π_*` is surjective. -/
theorem IsQuotientFieldOf.eq_of_surjective {μ μ' : FinslerSeminormField F M}
    (hμ : IsQuotientFieldOf μ₀ 𝔨 pr μ) (hμ' : IsQuotientFieldOf μ₀ 𝔨 pr μ')
    (hsurj : Function.Surjective (tangentMap E F pr)) : μ.toFun = μ'.toFun := by
  funext v
  obtain ⟨p, rfl⟩ := hsurj v
  rw [hμ p, hμ' p]

/-- **The distance of the quotient metric** of an L-uniform Finsler metric that is right
invariant for `K` ([Lar19, Theorem 3.26(2)]): `d(π g, π h) = d_M(gK, hK)`. -/
theorem dist_quotientFieldOf (hpr : IsHomogeneousProjection E F K pr)
    (hd : HasQuotientDifferential E F 𝔨 pr) (hμ₀ : IsRightInvariantOn K μ₀)
    (hst : IsAdStable K 𝔨) (hL : IsLUniform μ₀ L) (g h : G) :
    (quotientLengthStructureOf hpr hL (isQuotientFieldOf_quotientFieldOf hpr hd hμ₀ hst)).dist
        (pr g) (pr h) =
      quotDist (quotLengthStructure 𝔨 hL).dist K (g : G ⧸ K) (h : G ⧸ K) :=
  dist_eq_quotDist hpr hL (isQuotientFieldOf_quotientFieldOf hpr hd hμ₀ hst) hμ₀ hst g h

end General

end LocallyConvex.LieGroups.MBLieGroup
