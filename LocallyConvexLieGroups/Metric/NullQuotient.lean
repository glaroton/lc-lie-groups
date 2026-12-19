/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.NullSubgroup
public import LocallyConvexLieGroups.Regular.Hom
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The quotient by the null subgroup ([Lar19, Lemma 4.27(3)–(5)])

Let `G` be a Lie group with an exponential ball `B_R` for an `Ad`-invariant reversible seminorm
`ν` on `𝔤`, on which `log` is a chart `ψ` of `G` (`IsLogChart`). By `Metric.NullSubgroup`, the
null subgroup `K_μ = {u : d(1, u) = 0}` is an embedded Lie subgroup with Lie algebra
`N = {ν = 0}` ([Lar19, Lemma 4.27(1)–(2)]). Here we show that **`G/K_μ` is a Lie group modeled on
`𝔤/N`**, assuming in addition Neeb's condition `N ⊆ κ(x)(N)` for `|x| < R`, where
`κ(x) = δ(exp)_x` is the left trivialized derivative of `exp`
([Nee06, Theorem IV.3.5(3)]; `IsNeebCondition`).

The proof of [Lar19, Lemma 4.27(3)] takes for granted that `K/K_μ` is a Lie group. By Neeb's
quotient theorem, `G/N` is locally exponential iff `N` is a locally exponential Lie subgroup and
`κ(x)(L^e N) = L^e N` near `0` ([Nee06, Theorem IV.3.5]); for BCH groups this is automatic
([Nee06, Corollary IV.3.6]), and in general it is open ([Nee06, Problem IV.3]). So an extra
hypothesis is needed, and we take Neeb's.

## Main definitions

* `IsNeebCondition ν exp R hrev`: `N ⊆ κ(x)(N)` for `|x| < R`.
* `IsNeebData`: the hypotheses (exponential ball, `log` a chart, `Ad`-invariance, Neeb's
  condition).
* `IsNeebData.quotChart g`: the chart `h K_μ ↦ log(g⁻¹ h) + N` of `G/K_μ` at `g K_μ`, with
  inverse `v + N ↦ g e^v K_μ`; `IsNeebData.quotChartedSpace`.
* `quotNorm ν hrev`: the quotient seminorm `|v + N| = |v|` on `𝔤/N`.
* `quotExp ν hrev exp`: the exponential map `v + N ↦ e^v K_μ` of `G/K_μ`.

## Main results

* `ContDiffMBOn.of_comp_surjective`: `C^k` maps descend along open continuous linear surjections.
* `IsExpBall.dexp_injective`: `κ(x)` is injective on `B_R` when `log` is a chart.
* `IsExpBall.log_exp_mul_exp_sub_mem`: Neeb's condition implies its global form
  `log(e^v e^z) - v ∈ N` for `|v| < R` and `z ∈ N`, i.e. the injectivity of
  `v + N ↦ e^v K_μ` on `B_R/N` (`IsExpBall.sub_mem_nullSpace_iff`).
* `IsNeebData.quotMBLieGroup`: **[Lar19, Lemma 4.27(3)], `G/K_μ` is a Lie group** modeled on
  `𝔤/N`; `IsNeebData.isHom_mk`: `G → G/K_μ` is a morphism of Lie groups.
* `quotNorm_eq_zero_iff`: **[Lar19, Lemma 4.27(3)], the quotient seminorm is non-degenerate.**
* `IsNeebData.isExp_quotExp`, `IsNeebData.quotExp_comp_mkQ`: **[Lar19, Lemma 4.27(4)]**,
  `exp̃` is a one-parameter exponential of `G/K_μ` and `exp̃ ∘ q_* = q ∘ exp`.
* `IsNeebData.isLogChart_quot`: **[Lar19, Lemma 4.27(5)]**, `exp̃` maps the ball `B̃_R` of
  `(𝔤/N, |·|~)` diffeomorphically onto an open subset of `G/K_μ`, with inverse the chart at
  the identity.
* `IsNeebData.Ad_quot_mkQ`, `IsNeebData.isAdInvariant_quot`: **[Lar19, Lemma 4.27(3)]**,
  `Ad(g K_μ)(v + N) = Ad(g) v + N`, so the quotient seminorm is `Ad`-invariant (bi-invariant).
* `IsNeebData.isExpBall_quot`: `G/K_μ` has again an exponential ball of radius `R` for the
  quotient seminorm (the remark after [Lar19, Lemma 4.27]).
* `IsNeebData.dist_quot`: **[Lar19, Lemma 4.27(3)]**, the quotient seminorm induces the quotient
  distance: `d̃(g K_μ, h K_μ) = d(g, h)`.

## Implementation notes

* **The hypothesis is stronger than Neeb's**: we ask `N ⊆ κ(x)(N)` on the whole ball `B_R`, not
  only near `0`, because the charts of `G/K_μ` are modeled on the whole ball `B_R/N`. The inclusion
  `κ(x)(N) ⊆ N` of [Nee06, Theorem IV.3.5(3)] is not used.
* **From the infinitesimal to the global condition.** Along `t ↦ e^v e^{t z}`, `z ∈ N`, which
  stays in `V_R` because `V_R` is a union of cosets of `K_μ`, the lift `Γ(t) = log(e^v e^{t z})`
  satisfies `κ(Γ)(Γ') = z`. Neeb's condition gives `y ∈ N` with `κ(Γ)(y) = z`, and `κ(Γ)` is
  injective, so `Γ' ∈ N`, and `Γ(1) - Γ(0) ∈ N` since `N` is closed and convex.
* **The charts.** `G/K_μ` and `𝔤/N` carry the quotient topologies; the projections are open. The
  chart at `g K_μ` is well defined by the global form of Neeb's condition (on `G/K_μ`) and by the
  EMD inequality `d(e^v, e^w) ≤ |w - v|` (on `𝔤/N`). Smoothness of the transition maps, of the
  group operations and of `exp̃` descends along `𝔤 → 𝔤/N` (`ContDiffMBOn.of_comp_surjective`):
  composed with it, all of them are `log ∘ (translations) ∘ exp` followed by `𝔤 → 𝔤/N`.
* **The quotient distance without lifting curves.** The paper derives the distance from its
  Theorem 3.26, through almost isometric lifts of curves; these need smooth lifts through
  `G → G/K_μ`, which may fail here (`N` need not be complemented). Instead, both inequalities of
  `d̃(g K_μ, h K_μ) = d(g, h)` go through polygonal paths of exponentials
  ([Lar19, Corollary 4.13]): polygons in `G` project to polygons in `G/K_μ` with the same lengths,
  and polygons in `G/K_μ` lift, vertex by vertex, to polygons in `G` ending in `h K_μ`. The
  polygons in `G/K_μ` need the exponential ball of `G/K_μ` (`isExpBall_quot`), whose closure
  hypothesis holds because the sets `{d(1, ·) ≤ r}` are closed and saturated and `G → G/K_μ` is
  open.
* **Not formalized.** The BCH part of [Lar19, Lemma 4.27(4)] (there is no notion of BCH group in
  this repository).
* The model space `𝔤/N` need not be complete; `T2` comes from `N` being closed.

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

/-! ### Quotients of locally convex spaces -/

section QuotientSpace

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **The quotient of a locally convex space by a subspace is locally convex**: the images of
the convex neighborhoods of `0` form a basis of convex neighborhoods of `0`. -/
instance locallyConvexSpace_quotient (S : Submodule ℝ E) : LocallyConvexSpace ℝ (E ⧸ S) := by
  refine LocallyConvexSpace.ofBasisZero ℝ (E ⧸ S) (fun U : Set E ↦ S.mkQ '' U)
    (fun U ↦ U ∈ 𝓝 (0 : E) ∧ Convex ℝ U) ?_ fun U hU ↦ hU.2.linear_image S.mkQ
  have h := (LocallyConvexSpace.convex_basis_zero ℝ E).map S.mkQ
  rwa [S.isOpenQuotientMap_mkQ.map_nhds_eq, map_zero] at h

end QuotientSpace

/-! ### Smoothness descends along open linear surjections -/

/-- If `p` is an open map and `f ∘ p` is continuous on an open set `W`, then `f` is continuous
on `p(W)`. -/
theorem ContinuousOn.of_comp_isOpenMap {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {p : α → β} (hp : IsOpenMap p) {W : Set α} (hW : IsOpen W) {f : β → γ}
    (hf : ContinuousOn (f ∘ p) W) : ContinuousOn f (p '' W) := by
  rw [continuousOn_open_iff (hp W hW)]
  intro O hO
  have : p '' W ∩ f ⁻¹' O = p '' (W ∩ (f ∘ p) ⁻¹' O) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩
  rw [this]
  exact hp _ (hf.isOpen_inter_preimage hW hO)

section Descent

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H] [T2Space H]

/-- **`C^k` maps descend along open continuous linear surjections**: if `p : E → F` is an open
continuous linear surjection and `f ∘ p` is `C^k` on `p⁻¹(U)`, then `f` is `C^k` on `U`. The
directional derivatives of `f` are those of `f ∘ p` at any lift. -/
theorem ContDiffMBOn.of_comp_surjective : ∀ {k : ℕ} {E₁ : Type u} [AddCommGroup E₁]
    [Module ℝ E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁] [ContinuousSMul ℝ E₁]
    [LocallyConvexSpace ℝ E₁] [T2Space E₁] {F₁ : Type u} [AddCommGroup F₁] [Module ℝ F₁]
    [TopologicalSpace F₁] [IsTopologicalAddGroup F₁] [ContinuousSMul ℝ F₁]
    [LocallyConvexSpace ℝ F₁] [T2Space F₁] (p : E₁ →L[ℝ] F₁), IsOpenMap p → Surjective p →
    ∀ {f : F₁ → H} {U : Set F₁}, IsOpen U → ContDiffMBOn k (f ∘ p) (p ⁻¹' U) →
      ContDiffMBOn k f U := by
  intro k
  induction k with
  | zero =>
    intro E₁ _ _ _ _ _ _ _ F₁ _ _ _ _ _ _ _ p hpo hps f U hU hf
    have := ContinuousOn.of_comp_isOpenMap hpo (hU.preimage p.continuous) hf
    rwa [image_preimage_eq U hps] at this
  | succ k ih =>
    intro E₁ _ _ _ _ _ _ _ F₁ _ _ _ _ _ _ _ p hpo hps f U hU hf
    have hcont : ContinuousOn f U := by
      have := ContinuousOn.of_comp_isOpenMap hpo (hU.preimage p.continuous) hf.1
      rwa [image_preimage_eq U hps] at this
    have hd : ∀ x h, dMB f (p x, p h) = dMB (f ∘ p) (x, h) := fun x h ↦
      (dMB_comp_linearMap f p.toLinearMap x h).symm
    refine ⟨hcont, fun y hy h ↦ ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := hps y
      obtain ⟨h, rfl⟩ := hps h
      have := hf.2.1 x hy h
      rw [← hd] at this
      unfold HasDirDerivAt at this ⊢
      simpa [map_add, map_smul] using this
    · have hpre : (p.prodMap p) ⁻¹' (U ×ˢ univ) = (p ⁻¹' U) ×ˢ univ := by ext q; simp
      refine ih (p.prodMap p) (hpo.prodMap hpo) (hps.prodMap hps) (hU.prod isOpen_univ) ?_
      rw [hpre]
      refine ContDiffMBOn.congr_of_isOpen ((hU.preimage p.continuous).prod isOpen_univ)
        (fun q _ ↦ ?_) hf.2.2
      simp only [Function.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map]
      exact (hd q.1 q.2).symm

end Descent

namespace MBLieGroup

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-! ### Neeb's condition -/

/-- A smooth map `f : E → G`, read in a chart `e'` of the maximal atlas, is smooth. -/
theorem contDiffMBOn_chart_comp {f : E → G} (hf : SmoothMBM E E f)
    {e' : OpenPartialHomeomorph G E} (he' : e' ∈ (mbGroupoid E).maximalAtlas G) (k : ℕ) :
    ContDiffMBOn k (e' ∘ f) (f ⁻¹' e'.source) := by
  have h := (hf k).contDiffMBOn_chart_of_mem_maximalAtlas isOpen_univ
    ((mbGroupoid E).chart_mem_maximalAtlas (0 : E)) he'
  have hD : chartDomain f univ (chartAt E (0 : E)) e' = f ⁻¹' e'.source := by
    ext z; simp [chartDomain, chartAt_self_eq]
  rw [hD] at h
  refine ContDiffMBOn.congr_of_isOpen ?_ (fun z _ ↦ ?_) h
  · rw [← hD]
    exact isOpen_chartDomain isOpen_univ (hf 0).1 _ _
  · simp [chartAt_self_eq]

variable (ν : FinslerSeminorm E) (exp : E → G) (R : ℝ)

/-- **Neeb's condition** on the ball `B_R` ([Nee06, Theorem IV.3.5(3)]): `N ⊆ κ(x)(N)` for
`|x| < R`, where `κ(x) = δ(exp)_x` is the left trivialized derivative of `exp`. Neeb asks
`κ(x)(N) = N` for `x` near `0`; the inclusion `κ(x)(N) ⊆ N` is not needed here, but the condition
is asked on the whole ball. -/
def IsNeebCondition (hrev : ν.IsReversible) : Prop :=
  ∀ x, ν x < R → ∀ n ∈ nullSpace ν hrev, ∃ y ∈ nullSpace ν hrev, IsExp.dexp exp x y = n

variable {ν exp R}

namespace IsExpBall

variable {log : G → E} (hB : IsExpBall E ν exp log R)

include hB in
/-- **`κ(x) = δ(exp)_x` is injective on `B_R`** when `log` is a chart: `log ∘ exp = id`. -/
theorem dexp_injective (hexp : IsExp E exp) {ψ : OpenPartialHomeomorph G E}
    (hψ : IsLogChart ν exp log R ψ) {x : E} (hx : ν x < R) : Injective (IsExp.dexp exp x) := by
  set χ := chartAt E (1 : G)
  set g₀ := exp x
  have hχ : χ ∈ (mbGroupoid E).maximalAtlas G := (mbGroupoid E).chart_mem_maximalAtlas 1
  -- `σ z = χ(g₀⁻¹ e^z)`, so that `dexp x w = dσ(x)(w)`
  set h : E → G := fun z ↦ g₀⁻¹ * exp z
  have hh : SmoothMBM E E h := (smoothMBM_mul_left g₀⁻¹).comp hexp.smooth
  have hσ := contDiffMBOn_chart_comp hh hχ 1
  have hO : IsOpen (h ⁻¹' χ.source) := χ.open_source.preimage
    (continuousOn_univ.1 (hh 0).1)
  have hxO : x ∈ h ⁻¹' χ.source := by
    change g₀⁻¹ * exp x ∈ χ.source; rw [inv_mul_cancel]; exact mem_chart_source E 1
  -- `Φ = ψ ∘ λ_{g₀} ∘ χ⁻¹`
  set Φ : E → E := ψ ∘ (fun g ↦ g₀ * g) ∘ χ.symm
  have hΦ := ((smoothMBM_mul_left (E := E) g₀) 1).contDiffMBOn_chart_of_mem_maximalAtlas
    isOpen_univ hχ hψ.mem_maximalAtlas
  have hV := isOpen_chartDomain isOpen_univ ((smoothMBM_mul_left (E := E) g₀) 0).1 χ ψ
  have hσx : (χ ∘ h) x ∈ chartDomain (fun g ↦ g₀ * g) univ χ ψ := by
    have h1 : h x = 1 := inv_mul_cancel _
    refine ⟨?_, mem_univ _, ?_⟩
    · simp only [Function.comp_apply, h1]; exact χ.map_source (mem_chart_source E 1)
    · simp only [Function.comp_apply, h1, mem_preimage, χ.left_inv (mem_chart_source E 1),
        mul_one, hψ.source_eq]
      exact ⟨x, hx, rfl⟩
  -- `Φ ∘ σ = id` near `x`
  have hev : (Φ ∘ (χ ∘ h)) =ᶠ[𝓝 x] fun z ↦ z := by
    have hball : IsOpen {z : E | ν z < R} := isOpen_lt ν.continuous continuous_const
    filter_upwards [hO.mem_nhds hxO, hball.mem_nhds hx] with z hz hzR
    change ψ (g₀ * χ.symm (χ (g₀⁻¹ * exp z))) = z
    rw [χ.left_inv hz, mul_inv_cancel_left, hψ.apply_eq _ (hψ.source_eq ▸ ⟨z, hzR, rfl⟩),
      hB.log_exp z hzR]
  intro w₁ w₂ hw
  have key : ∀ w, dMB Φ ((χ ∘ h) x, IsExp.dexp exp x w) = w := fun w ↦ by
    have hd : HasDirDerivAt (χ ∘ h) x w (IsExp.dexp exp x w) := hσ.hasDirDerivAt hxO w
    have h1 := (hΦ.hasDirDerivAt_comp hV hd hσx).congr_of_eventuallyEq hev
    exact tendsto_nhds_unique h1 ((ContinuousLinearMap.id ℝ E).hasDirDerivAt x w)
  rw [← key w₁, ← key w₂, hw]

include hB in
/-- **The global form of Neeb's condition**: if `log` is a chart and `N ⊆ κ(x)(N)` on `B_R`,
then `log(e^v e^z) - v ∈ N` for `|v| < R` and `z ∈ N`. Along `t ↦ e^v e^{t z}`, which stays in
`V_R`, the lift `Γ = log(e^v e^{t z})` satisfies `κ(Γ)(Γ') = z`, so `Γ' ∈ N`. -/
theorem log_exp_mul_exp_sub_mem (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hrev : ν.IsReversible) {ψ : OpenPartialHomeomorph G E} (hψ : IsLogChart ν exp log R ψ)
    (hN : IsNeebCondition ν exp R hrev) {v z : E} (hv : ν v < R)
    (hz : z ∈ nullSpace ν hrev) : log (exp v * exp z) - v ∈ nullSpace ν hrev := by
  have := isTopologicalGroup E G
  set γ : ℝ → G := fun t ↦ exp v * exp (t • z)
  have hγ : IsCkCurve E 1 γ :=
    ((isCkCurve_self (by simpa using contDiffMBOn_affine (0 : E) z)).comp (hexp.smooth 1)).comp
      (smoothMBM_mul_left (E := E) (exp v) 1)
  have hmem : ∀ t, γ t ∈ exp '' {u | ν u < R} := fun t ↦
    hB.mul_mem_ball hexp hν hrev ⟨v, hv, rfl⟩
      ((hB.forall_exp_smul_mem_iff hexp hν hrev z).2 hz t)
  set Γ : ℝ → E := fun t ↦ log (γ t)
  have hΓ : ContDiffMBOn 1 Γ univ := by
    have := hB.lift γ hγ
    rwa [show γ ⁻¹' (exp '' {u | ν u < R}) = univ from eq_univ_of_forall hmem] at this
  have hΓd : ∀ t, HasDirDerivAt Γ t 1 (dMB Γ (t, 1)) := fun t ↦ hΓ.hasDirDerivAt (mem_univ t) 1
  have hderiv : ∀ t, dMB Γ (t, 1) ∈ nullSpace ν hrev := by
    intro t
    have h1 := hexp.hasLogDerivAt_comp (c := Γ) (hΓ.continuousOn.continuousAt
      (univ_mem' fun _ ↦ trivial)) (hΓd t)
    have hfun : (fun s ↦ exp (Γ s)) = γ := funext fun s ↦ hB.exp_log (hmem s)
    rw [hfun] at h1
    have h2 : HasLogDerivAt E γ z t := (hexp.hasLogDerivAt_smul z t).mul_left (exp v)
    have heq := h1.unique h2
    obtain ⟨y, hy, hyz⟩ := hN (Γ t) (hB.log_lt (hmem t)) z hz
    rw [hB.dexp_injective hexp hψ (hB.log_lt (hmem t)) (heq.trans hyz.symm)]
    exact hy
  have hsub := sub_mem_of_hasDirDerivAt (f := Γ) (z := 0) (w := 1)
    (D := fun s ↦ dMB Γ (s, 1)) (fun s _ ↦ by simpa using hΓd s)
    ((show ContinuousOn (dMB Γ) (univ ×ˢ univ) from hΓ.2.2).comp
      (continuous_id.prodMk continuous_const).continuousOn fun s _ ↦ ⟨mem_univ s, mem_univ _⟩)
    (nullSpace ν hrev).convex (isClosed_nullSpace hrev) fun s _ ↦ hderiv s
  have h0 : Γ 0 = v := by
    change log (exp v * exp ((0 : ℝ) • z)) = v
    rw [zero_smul, hexp.exp_zero, mul_one, hB.log_exp v hv]
  have h1 : Γ 1 = log (exp v * exp z) := by
    change log (exp v * exp ((1 : ℝ) • z)) = _
    rw [one_smul]
  simpa [h0, h1] using hsub

end IsExpBall

/-! ### The quotient Lie group `G/K_μ` -/

omit [Group G] [MBLieGroup E G] in
/-- **A product of charts of the maximal atlases is in the maximal atlas of the product.** -/
theorem prod_mem_maximalAtlas {e e' : OpenPartialHomeomorph G E}
    (he : e ∈ (mbGroupoid E).maximalAtlas G) (he' : e' ∈ (mbGroupoid E).maximalAtlas G) :
    e.prod e' ∈ (mbGroupoid (ModelProd E E)).maximalAtlas (G × G) := by
  rw [mem_maximalAtlas_iff] at he he' ⊢
  rintro _ ⟨c, hc, d, hd, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.prod_symm_trans_prod]
    exact prod_mem_mbGroupoid (he c hc).1 (he' d hd).1
  · rw [OpenPartialHomeomorph.prod_symm_trans_prod]
    exact prod_mem_mbGroupoid (he c hc).2 (he' d hd).2

instance isClosed_nullSpace_inst (ν : FinslerSeminorm E) (hrev : ν.IsReversible) :
    IsClosed (nullSpace ν hrev : Set E) :=
  isClosed_nullSpace hrev

/-- The hypotheses under which `G/K_μ` is a Lie group modeled on `𝔤/N`: an exponential ball
`B_R` on which `log` is a chart `ψ` of `G`, an `Ad`-invariant reversible seminorm, and Neeb's
condition. -/
structure IsNeebData (ν : FinslerSeminorm E) (exp : E → G) (log : G → E) (R : ℝ)
    (hrev : ν.IsReversible) (ψ : OpenPartialHomeomorph G E) : Prop where
  ball : IsExpBall E ν exp log R
  isExp : IsExp E exp
  adInv : IsAdInvariant G ν
  logChart : IsLogChart ν exp log R ψ
  neeb : IsNeebCondition ν exp R hrev

/-- The function of the chart of `G/K_μ` at `g K_μ`: `h K_μ ↦ log(g⁻¹ h) + N`. -/
def quotFun (ν : FinslerSeminorm E) (hrev : ν.IsReversible) (log : G → E) (g : G)
    (q : G ⧸ nullSubgroup (G := G) ν hrev) : E ⧸ nullSpace ν hrev :=
  (nullSpace ν hrev).mkQ (log (g⁻¹ * q.out))

/-- The inverse of the chart of `G/K_μ` at `g K_μ`: `v + N ↦ g e^v K_μ`. -/
def quotInv (ν : FinslerSeminorm E) (hrev : ν.IsReversible) (exp : E → G) (g : G)
    (v : E ⧸ nullSpace ν hrev) : G ⧸ nullSubgroup (G := G) ν hrev :=
  ((g * exp v.out : G) : G ⧸ nullSubgroup (G := G) ν hrev)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
theorem mkQ_out {ν : FinslerSeminorm E} {hrev : ν.IsReversible} (v : E ⧸ nullSpace ν hrev) :
    (nullSpace ν hrev).mkQ v.out = v :=
  Quotient.out_eq v

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- `ν` is constant on the classes mod `N`. -/
theorem mkQ_mem_image_iff {ν : FinslerSeminorm E} {hrev : ν.IsReversible} {R : ℝ} (v : E) :
    (nullSpace ν hrev).mkQ v ∈ (nullSpace ν hrev).mkQ '' {w | ν w < R} ↔ ν v < R := by
  refine ⟨?_, fun h ↦ ⟨v, h, rfl⟩⟩
  rintro ⟨w, hw, he⟩
  have hvw : v - w ∈ nullSpace ν hrev := (Submodule.Quotient.eq _).1 he.symm
  have h2 := add_null hrev w (mem_nullSpace.1 hvw)
  rw [add_sub_cancel] at h2
  rwa [h2]

/-- **The exponential map of `G/K_μ`**: `v + N ↦ e^v K_μ` ([Lar19, Lemma 4.27(4)]). -/
def quotExp (ν : FinslerSeminorm E) (hrev : ν.IsReversible) (exp : E → G)
    (v : E ⧸ nullSpace ν hrev) : G ⧸ nullSubgroup (G := G) ν hrev :=
  quotInv ν hrev exp 1 v

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- `|v.out| = |v|`: `ν` is constant on the classes mod `N`. -/
theorem apply_out_mkQ {ν : FinslerSeminorm E} {hrev : ν.IsReversible} (v : E) :
    ν ((nullSpace ν hrev).mkQ v).out = ν v := by
  have h0 : ((nullSpace ν hrev).mkQ v).out - v ∈ nullSpace ν hrev :=
    (Submodule.Quotient.eq _).1 (mkQ_out _)
  have h1 := add_null hrev v (mem_nullSpace.1 h0)
  rwa [add_sub_cancel] at h1

/-- **The quotient seminorm** `|v + N| = |v|` on `𝔤/N` ([Lar19, Lemma 4.27(3)]). -/
def quotNorm (ν : FinslerSeminorm E) (hrev : ν.IsReversible) :
    FinslerSeminorm (E ⧸ nullSpace ν hrev) where
  toFun v := ν v.out
  nonneg' v := ν.nonneg _
  add_le' v w := by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
    have e : (nullSpace ν hrev).mkQ v + (nullSpace ν hrev).mkQ w =
        (nullSpace ν hrev).mkQ (v + w) := (map_add _ _ _).symm
    rw [e, apply_out_mkQ, apply_out_mkQ, apply_out_mkQ]
    exact ν.add_le v w
  smul_eq' c hc v := by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
    have e : c • (nullSpace ν hrev).mkQ v = (nullSpace ν hrev).mkQ (c • v) := (map_smul _ _ _).symm
    rw [e, apply_out_mkQ, apply_out_mkQ]
    exact ν.smul_eq hc v
  continuous' := by
    refine (nullSpace ν hrev).isQuotientMap_mkQL.continuous_iff.2 ?_
    have h : (fun v : E ⧸ nullSpace ν hrev ↦ ν v.out) ∘ (nullSpace ν hrev).mkQL = ν :=
      funext fun v ↦ apply_out_mkQ v
    rw [h]
    exact ν.continuous

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
theorem quotNorm_mkQ {ν : FinslerSeminorm E} {hrev : ν.IsReversible} (v : E) :
    quotNorm ν hrev ((nullSpace ν hrev).mkQ v) = ν v :=
  apply_out_mkQ v

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- **[Lar19, Lemma 4.27(3)]: the quotient seminorm is non-degenerate.** -/
theorem quotNorm_eq_zero_iff {ν : FinslerSeminorm E} {hrev : ν.IsReversible}
    (v : E ⧸ nullSpace ν hrev) : quotNorm ν hrev v = 0 ↔ v = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
  rw [quotNorm_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_nullSpace]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- The quotient seminorm is reversible. -/
theorem quotNorm_isReversible {ν : FinslerSeminorm E} (hrev : ν.IsReversible) :
    (quotNorm ν hrev).IsReversible := by
  intro v
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
  rw [← map_neg, quotNorm_mkQ, quotNorm_mkQ]
  exact hrev v

/-- `d(1, e^{v₁} ⋯ e^{vₙ}) ≤ |v₁| + ⋯ + |vₙ|` for an `Ad`-invariant seminorm. -/
theorem IsExp.dist_one_prod_le (h : IsExp E exp) (hν : IsAdInvariant G ν) (l : List E) :
    (leftFinsler ν).dist 1 (l.map exp).prod ≤ ENNReal.ofReal (l.map ν).sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have hs : 0 ≤ (l.map ν).sum := List.sum_nonneg fun x hx ↦ by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact ν.nonneg y
    have h1 : (leftFinsler ν).dist 1 (exp v) ≤ ENNReal.ofReal (ν v) := by
      have := h.dist_exp_le_of_isAdInvariant hν 0 v
      rwa [h.exp_zero, sub_zero] at this
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons,
      ENNReal.ofReal_add (ν.nonneg v) hs]
    calc (leftFinsler ν).dist 1 (exp v * (l.map exp).prod)
        ≤ (leftFinsler ν).dist 1 (exp v) + (leftFinsler ν).dist (exp v)
            (exp v * (l.map exp).prod) :=
          (leftFinsler ν).toFinslerLengthStructure.dist_triangle _ _ _
      _ = (leftFinsler ν).dist 1 (exp v) + (leftFinsler ν).dist 1 (l.map exp).prod := by
          rw [← dist_mul_left ν (exp v) 1 (l.map exp).prod, mul_one]
      _ ≤ _ := add_le_add h1 ih

namespace IsNeebData

variable {ν : FinslerSeminorm E} {exp : E → G} {log : G → E} {R : ℝ} {hrev : ν.IsReversible}
  {ψ : OpenPartialHomeomorph G E} (hD : IsNeebData ν exp log R hrev ψ)

include hD in
theorem mem_source_iff {g : G} : g ∈ ψ.source ↔ g ∈ exp '' {v | ν v < R} := by
  rw [hD.logChart.source_eq]

include hD in
theorem symm_apply {w : E} (hw : ν w < R) : ψ.symm w = exp w := by
  have hs : exp w ∈ ψ.source := hD.mem_source_iff.2 ⟨w, hw, rfl⟩
  have h1 : ψ (exp w) = w := by rw [hD.logChart.apply_eq _ hs, hD.ball.log_exp w hw]
  calc ψ.symm w = ψ.symm (ψ (exp w)) := by rw [h1]
    _ = exp w := ψ.left_inv hs

include hD in
theorem mem_target_iff {w : E} : w ∈ ψ.target ↔ ν w < R := by
  constructor
  · intro hw
    obtain ⟨u, hu, hu'⟩ := hD.mem_source_iff.1 (ψ.map_target hw)
    have h1 : w = u := by
      rw [← ψ.right_inv hw, ← hu', hD.logChart.apply_eq _ (hD.mem_source_iff.2 ⟨u, hu, rfl⟩),
        hD.ball.log_exp u hu]
    exact h1 ▸ hu
  · intro hw
    have hs : exp w ∈ ψ.source := hD.mem_source_iff.2 ⟨w, hw, rfl⟩
    have := ψ.map_source hs
    rwa [hD.logChart.apply_eq _ hs, hD.ball.log_exp w hw] at this

include hD in
theorem mul_mem_iff {g k : G} (hk : k ∈ nullSubgroup ν hrev) :
    g * k ∈ exp '' {v | ν v < R} ↔ g ∈ exp '' {v | ν v < R} := by
  refine ⟨fun h ↦ ?_, fun h ↦ hD.ball.mul_mem_ball hD.isExp hD.adInv hrev h hk⟩
  have := hD.ball.mul_mem_ball hD.isExp hD.adInv hrev h ((nullSubgroup ν hrev).inv_mem hk)
  rwa [mul_inv_cancel_right] at this

include hD in
/-- `log(g k) - log g ∈ N` for `g ∈ V_R` and `k ∈ K_μ`: the global form of Neeb's condition. -/
theorem log_mul_sub_mem {g k : G} (hg : g ∈ exp '' {v | ν v < R})
    (hk : k ∈ nullSubgroup ν hrev) : log (g * k) - log g ∈ nullSpace ν hrev := by
  have hkV := hD.ball.nullSubgroup_subset hD.isExp hD.adInv hrev hk
  have hz := (hD.ball.mem_nullSubgroup_iff hD.isExp hD.adInv hrev hkV).1 hk
  have := hD.ball.log_exp_mul_exp_sub_mem hD.isExp hD.adInv hrev hD.logChart hD.neeb
    (hD.ball.log_lt hg) hz
  rwa [hD.ball.exp_log hg, hD.ball.exp_log hkV] at this

include hD in
/-- The sets `g V_R` are unions of cosets of `K_μ`. -/
theorem mk_mem_image_iff (g x : G) :
    (x : G ⧸ nullSubgroup (G := G) ν hrev) ∈
        ((↑) : G → G ⧸ nullSubgroup (G := G) ν hrev) '' {h | g⁻¹ * h ∈ exp '' {v | ν v < R}} ↔
      g⁻¹ * x ∈ exp '' {v | ν v < R} := by
  refine ⟨?_, fun h ↦ ⟨x, h, rfl⟩⟩
  rintro ⟨h, hh, he⟩
  have hk : h⁻¹ * x ∈ nullSubgroup ν hrev := QuotientGroup.eq.1 he
  have := (hD.mul_mem_iff hk).2 hh
  rwa [mul_assoc, mul_inv_cancel_left] at this

include hD in
theorem quotFun_mk {g h : G} (hh : g⁻¹ * h ∈ exp '' {v | ν v < R}) :
    quotFun ν hrev log g (h : G ⧸ nullSubgroup (G := G) ν hrev) =
      (nullSpace ν hrev).mkQ (log (g⁻¹ * h)) := by
  unfold quotFun
  have h0 := QuotientGroup.out_eq' (h : G ⧸ nullSubgroup (G := G) ν hrev)
  generalize (h : G ⧸ nullSubgroup (G := G) ν hrev).out = h' at h0 ⊢
  have hk : h⁻¹ * h' ∈ nullSubgroup ν hrev := QuotientGroup.eq.1 h0.symm
  have he : g⁻¹ * h * (h⁻¹ * h') = g⁻¹ * h' := by rw [mul_assoc, mul_inv_cancel_left]
  rw [← he]
  exact (Submodule.Quotient.eq _).2 (hD.log_mul_sub_mem hh hk)

include hD in
theorem quotInv_mkQ (g : G) (v : E) :
    quotInv ν hrev exp g ((nullSpace ν hrev).mkQ v) =
      ((g * exp v : G) : G ⧸ nullSubgroup (G := G) ν hrev) := by
  unfold quotInv
  have h0 := mkQ_out ((nullSpace ν hrev).mkQ v)
  generalize ((nullSpace ν hrev).mkQ v).out = v' at h0 ⊢
  refine QuotientGroup.eq.2 ?_
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact hD.isExp.inv_exp_mul_exp_mem hD.adInv hrev ((Submodule.Quotient.eq _).1 h0.symm)

include hD in
theorem isOpen_translate (g : G) : IsOpen {h : G | g⁻¹ * h ∈ exp '' {v | ν v < R}} := by
  have := isTopologicalGroup E G
  exact hD.ball.isOpen.preimage (continuous_const.mul continuous_id)

/-- **The chart of `G/K_μ` at `g K_μ`** ([Nee06, Theorem IV.3.5]): `h K_μ ↦ log(g⁻¹ h) + N` on
`g V_R K_μ / K_μ`, with inverse `v + N ↦ g e^v K_μ` on `B_R / N`. -/
def quotChart (g : G) :
    OpenPartialHomeomorph (G ⧸ nullSubgroup (G := G) ν hrev) (E ⧸ nullSpace ν hrev) where
  toFun := quotFun ν hrev log g
  invFun := quotInv ν hrev exp g
  source := ((↑) : G → G ⧸ nullSubgroup (G := G) ν hrev) '' {h | g⁻¹ * h ∈ exp '' {v | ν v < R}}
  target := (nullSpace ν hrev).mkQ '' {w | ν w < R}
  map_source' := by
    rintro _ ⟨h, hh, rfl⟩
    rw [hD.quotFun_mk hh]
    exact ⟨_, hD.ball.log_lt hh, rfl⟩
  map_target' := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hD.quotInv_mkQ]
    refine ⟨g * exp v, ?_, rfl⟩
    change g⁻¹ * (g * exp v) ∈ exp '' {v | ν v < R}
    rw [inv_mul_cancel_left]
    exact ⟨v, hv, rfl⟩
  left_inv' := by
    rintro _ ⟨h, hh, rfl⟩
    rw [hD.quotFun_mk hh, hD.quotInv_mkQ, hD.ball.exp_log hh, mul_inv_cancel_left]
  right_inv' := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : g⁻¹ * (g * exp v) ∈ exp '' {v | ν v < R} := by
      rw [inv_mul_cancel_left]; exact ⟨v, hv, rfl⟩
    rw [hD.quotInv_mkQ, hD.quotFun_mk hv', inv_mul_cancel_left, hD.ball.log_exp v hv]
  open_source := by
    have := isTopologicalGroup E G
    exact QuotientGroup.isOpenMap_coe _ (hD.isOpen_translate g)
  open_target := (nullSpace ν hrev).isOpenMap_mkQ _ (isOpen_lt ν.continuous continuous_const)
  continuousOn_toFun := by
    have := isTopologicalGroup E G
    refine ContinuousOn.of_comp_isOpenMap QuotientGroup.isOpenMap_coe (hD.isOpen_translate g) ?_
    have hc : ContinuousOn (fun h ↦ (nullSpace ν hrev).mkQ (ψ (g⁻¹ * h)))
        {h | g⁻¹ * h ∈ exp '' {v | ν v < R}} :=
      continuous_quot_mk.comp_continuousOn (ψ.continuousOn.comp
        (continuous_const.mul continuous_id).continuousOn fun h hh ↦ hD.mem_source_iff.2 hh)
    refine hc.congr fun h hh ↦ ?_
    simp only [Function.comp_apply]
    rw [hD.quotFun_mk hh, hD.logChart.apply_eq _ (hD.mem_source_iff.2 hh)]
  continuousOn_invFun := by
    have := isTopologicalGroup E G
    refine ContinuousOn.of_comp_isOpenMap (nullSpace ν hrev).isOpenMap_mkQ
      (isOpen_lt ν.continuous continuous_const) ?_
    have hc : Continuous fun v ↦ ((g * exp v : G) : G ⧸ nullSubgroup (G := G) ν hrev) :=
      QuotientGroup.continuous_mk.comp (continuous_const.mul hD.isExp.continuous)
    exact hc.continuousOn.congr fun v _ ↦ hD.quotInv_mkQ g v

theorem coe_quotChart (g : G) : ⇑(hD.quotChart g) = quotFun ν hrev log g := rfl

theorem coe_quotChart_symm (g : G) : ⇑(hD.quotChart g).symm = quotInv ν hrev exp g := rfl

theorem quotChart_source (g : G) : (hD.quotChart g).source =
    ((↑) : G → G ⧸ nullSubgroup (G := G) ν hrev) '' {h | g⁻¹ * h ∈ exp '' {v | ν v < R}} := rfl

theorem quotChart_target (g : G) :
    (hD.quotChart g).target = (nullSpace ν hrev).mkQ '' {w | ν w < R} := rfl

include hD in
theorem zero_mem_ball : (0 : E) ∈ {v | ν v < R} := by
  rw [mem_ofPred_eq, FinslerSeminorm.map_zero]; exact hD.ball.pos

/-- **The charted space structure of `G/K_μ`, modeled on `𝔤/N`.** -/
@[instance_reducible]
def quotChartedSpace :
    ChartedSpace (E ⧸ nullSpace ν hrev) (G ⧸ nullSubgroup (G := G) ν hrev) where
  atlas := range hD.quotChart
  chartAt q := hD.quotChart q.out
  mem_chart_source q := ⟨q.out, by
    change q.out⁻¹ * q.out ∈ exp '' {v | ν v < R}
    rw [inv_mul_cancel]; exact ⟨0, hD.zero_mem_ball, hD.isExp.exp_zero⟩,
    QuotientGroup.out_eq' q⟩
  chart_mem_atlas q := ⟨q.out, rfl⟩

include hD in
theorem preimage_trans_source (g g' : G) :
    (nullSpace ν hrev).mkQ ⁻¹' ((hD.quotChart g).symm.trans (hD.quotChart g')).source =
      {v : E | ν v < R ∧ g'⁻¹ * (g * exp v) ∈ exp '' {v | ν v < R}} := by
  ext v
  change (nullSpace ν hrev).mkQ v ∈ (nullSpace ν hrev).mkQ '' {w | ν w < R} ∧
      quotInv ν hrev exp g ((nullSpace ν hrev).mkQ v) ∈ ((↑) : G → G ⧸ nullSubgroup (G := G) ν hrev)
        '' {h | g'⁻¹ * h ∈ exp '' {v | ν v < R}} ↔ _
  rw [hD.quotInv_mkQ, mkQ_mem_image_iff, hD.mk_mem_image_iff]
  rfl

include hD in
/-- **The transition maps of `G/K_μ` are smooth**: composed with `𝔤 → 𝔤/N`, they are
`v ↦ log(g'⁻¹ g e^v) + N`. -/
theorem smoothMBOn_trans (g g' : G) :
    SmoothMBOn ((hD.quotChart g).symm.trans (hD.quotChart g'))
      ((hD.quotChart g).symm.trans (hD.quotChart g')).source := by
  intro k
  set e := (hD.quotChart g).symm.trans (hD.quotChart g')
  set U := {v : E | ν v < R ∧ g'⁻¹ * (g * exp v) ∈ exp '' {v | ν v < R}}
  have hpre : (nullSpace ν hrev).mkQL ⁻¹' e.source = U := hD.preimage_trans_source g g'
  refine ContDiffMBOn.of_comp_surjective (nullSpace ν hrev).mkQL (nullSpace ν hrev).isOpenMap_mkQ
    (Submodule.mkQ_surjective _) e.open_source ?_
  rw [hpre]
  set f : E → G := fun v ↦ g'⁻¹ * (g * exp v)
  have hf : SmoothMBM E E f :=
    (smoothMBM_mul_left g'⁻¹).comp ((smoothMBM_mul_left g).comp hD.isExp.smooth)
  have h1 := contDiffMBOn_chart_comp hf hD.logChart.mem_maximalAtlas k
  have hU : IsOpen U := by
    rw [← hpre]; exact e.open_source.preimage (nullSpace ν hrev).mkQL.continuous
  have hsub : U ⊆ f ⁻¹' ψ.source := fun v hv ↦ hD.mem_source_iff.2 hv.2
  have h2 := ContDiffMBOn.comp hU isOpen_univ ((nullSpace ν hrev).mkQL.contDiffMBOn k univ)
    (h1.mono hsub) (mapsTo_univ _ _)
  refine ContDiffMBOn.congr_of_isOpen hU (fun v hv ↦ ?_) h2
  change (nullSpace ν hrev).mkQ (ψ (f v)) =
    quotFun ν hrev log g' (quotInv ν hrev exp g ((nullSpace ν hrev).mkQ v))
  rw [hD.quotInv_mkQ, hD.quotFun_mk hv.2, hD.logChart.apply_eq _ (hsub hv)]

include hD in
/-- **`G/K_μ` is a manifold modeled on `𝔤/N`.** -/
theorem quotHasGroupoid :
    letI := hD.quotChartedSpace
    HasGroupoid (G ⧸ nullSubgroup (G := G) ν hrev) (mbGroupoid (E ⧸ nullSpace ν hrev)) := by
  let := hD.quotChartedSpace
  refine ⟨?_⟩
  rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
  refine ⟨hD.smoothMBOn_trans g g', ?_⟩
  rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm]
  exact hD.smoothMBOn_trans g' g

theorem nullChart_symm_apply (u : G) (w : E) :
    (IsExpBall.nullChart ψ u).symm w = u * ψ.symm w := by
  change (leftTransl E u⁻¹).symm (ψ.symm w) = _
  rw [leftTransl_symm_apply, inv_inv]

theorem mem_nullChart_target {u : G} {w : E} :
    w ∈ (IsExpBall.nullChart ψ u).target ↔ w ∈ ψ.target := by
  simp [IsExpBall.nullChart]

include hD in
theorem nullChart_mem_maximalAtlas (u : G) :
    IsExpBall.nullChart ψ u ∈ (mbGroupoid E).maximalAtlas G :=
  leftTransl_trans_mem_maximalAtlas hD.logChart.mem_maximalAtlas u

variable [(nullSubgroup (G := G) ν hrev).Normal]

include hD in
/-- **The multiplication of `G/K_μ` is smooth in charts**: composed with `𝔤 × 𝔤 → 𝔤/N × 𝔤/N`,
its reading is `(v, w) ↦ log(g₃⁻¹ g₁ e^v g₂ e^w) + N`. -/
theorem contDiffMBOn_mul_reading (g₁ g₂ g₃ : G) (k : ℕ) :
    ContDiffMBOn k ((hD.quotChart g₃) ∘
        (fun p : (G ⧸ nullSubgroup (G := G) ν hrev) × (G ⧸ nullSubgroup (G := G) ν hrev) ↦
          p.1 * p.2) ∘
        (((hD.quotChart g₁).prod (hD.quotChart g₂) : OpenPartialHomeomorph _
          (ModelProd (E ⧸ nullSpace ν hrev) (E ⧸ nullSpace ν hrev)))).symm)
      (chartDomain
        (fun p : (G ⧸ nullSubgroup (G := G) ν hrev) × (G ⧸ nullSubgroup (G := G) ν hrev) ↦
          p.1 * p.2) univ
        ((hD.quotChart g₁).prod (hD.quotChart g₂) : OpenPartialHomeomorph _
          (ModelProd (E ⧸ nullSpace ν hrev) (E ⧸ nullSpace ν hrev))) (hD.quotChart g₃)) := by
  have := isTopologicalGroup E G
  set N := nullSpace ν hrev
  let P : ModelProd E E →L[ℝ] ModelProd (E ⧸ N) (E ⧸ N) := N.mkQL.prodMap N.mkQL
  have hPo : IsOpenMap P := N.isOpenMap_mkQ.prodMap N.isOpenMap_mkQ
  have hPs : Surjective P := (Submodule.mkQ_surjective N).prodMap (Submodule.mkQ_surjective N)
  have hDo := isOpen_chartDomain isOpen_univ
    (continuous_mul (M := G ⧸ nullSubgroup (G := G) ν hrev)).continuousOn
    ((hD.quotChart g₁).prod (hD.quotChart g₂) : OpenPartialHomeomorph _
      (ModelProd (E ⧸ N) (E ⧸ N))) (hD.quotChart g₃)
  refine ContDiffMBOn.of_comp_surjective P hPo hPs hDo ?_
  set e : OpenPartialHomeomorph (G × G) (ModelProd E E) :=
    (IsExpBall.nullChart ψ g₁).prod (IsExpBall.nullChart ψ g₂)
  have he : e ∈ (mbGroupoid (ModelProd E E)).maximalAtlas (G × G) :=
    prod_mem_maximalAtlas (hD.nullChart_mem_maximalAtlas g₁) (hD.nullChart_mem_maximalAtlas g₂)
  have hG := (smoothMBM_mul (E := E) (G := G) k).contDiffMBOn_chart_of_mem_maximalAtlas
    isOpen_univ he (hD.nullChart_mem_maximalAtlas g₃)
  have hopen := hDo.preimage P.continuous
  have key : ∀ w ∈ P ⁻¹' chartDomain
      (fun p : (G ⧸ nullSubgroup (G := G) ν hrev) × (G ⧸ nullSubgroup (G := G) ν hrev) ↦
        p.1 * p.2) univ
      ((hD.quotChart g₁).prod (hD.quotChart g₂) : OpenPartialHomeomorph _
        (ModelProd (E ⧸ N) (E ⧸ N))) (hD.quotChart g₃),
      ν w.1 < R ∧ ν w.2 < R ∧ g₃⁻¹ * (g₁ * exp w.1 * (g₂ * exp w.2)) ∈ exp '' {v | ν v < R} := by
    intro w hw
    obtain ⟨⟨h1, h2⟩, -, h3⟩ := hw
    have h3' : quotInv ν hrev exp g₁ (N.mkQ w.1) * quotInv ν hrev exp g₂ (N.mkQ w.2) ∈
        (hD.quotChart g₃).source := h3
    rw [hD.quotInv_mkQ, hD.quotInv_mkQ, ← QuotientGroup.mk_mul, quotChart_source,
      hD.mk_mem_image_iff] at h3'
    exact ⟨(mkQ_mem_image_iff (hrev := hrev) (R := R) w.1).1 h1,
      (mkQ_mem_image_iff (hrev := hrev) (R := R) w.2).1 h2, h3'⟩
  have hsub : P ⁻¹' chartDomain
      (fun p : (G ⧸ nullSubgroup (G := G) ν hrev) × (G ⧸ nullSubgroup (G := G) ν hrev) ↦
        p.1 * p.2) univ
      ((hD.quotChart g₁).prod (hD.quotChart g₂) : OpenPartialHomeomorph _
        (ModelProd (E ⧸ N) (E ⧸ N))) (hD.quotChart g₃) ⊆
      chartDomain (fun p : G × G ↦ p.1 * p.2) univ e (IsExpBall.nullChart ψ g₃) := by
    intro w hw
    obtain ⟨hw1, hw2, h3⟩ := key w hw
    refine ⟨⟨mem_nullChart_target.2 (hD.mem_target_iff.2 hw1),
      mem_nullChart_target.2 (hD.mem_target_iff.2 hw2)⟩, mem_univ _, ?_⟩
    change (IsExpBall.nullChart ψ g₁).symm w.1 * (IsExpBall.nullChart ψ g₂).symm w.2 ∈
      (IsExpBall.nullChart ψ g₃).source
    rw [nullChart_symm_apply, nullChart_symm_apply, hD.symm_apply hw1, hD.symm_apply hw2,
      IsExpBall.mem_nullChart_source, hD.mem_source_iff]
    exact h3
  have h2 := ContDiffMBOn.comp hopen isOpen_univ (N.mkQL.contDiffMBOn k univ) (hG.mono hsub)
    (mapsTo_univ _ _)
  refine ContDiffMBOn.congr_of_isOpen hopen (fun w hw ↦ ?_) h2
  obtain ⟨hw1, hw2, h3⟩ := key w hw
  change N.mkQ (IsExpBall.nullChart ψ g₃ ((IsExpBall.nullChart ψ g₁).symm w.1 *
      (IsExpBall.nullChart ψ g₂).symm w.2)) =
    quotFun ν hrev log g₃ (quotInv ν hrev exp g₁ (N.mkQ w.1) * quotInv ν hrev exp g₂ (N.mkQ w.2))
  rw [nullChart_symm_apply, nullChart_symm_apply, hD.symm_apply hw1, hD.symm_apply hw2,
    hD.quotInv_mkQ, hD.quotInv_mkQ, ← QuotientGroup.mk_mul, hD.quotFun_mk h3,
    IsExpBall.nullChart_apply, hD.logChart.apply_eq _ (hD.mem_source_iff.2 h3)]

include hD in
/-- **The inversion of `G/K_μ` is smooth in charts**: composed with `𝔤 → 𝔤/N`, its reading is
`v ↦ log(g₃⁻¹ (g₁ e^v)⁻¹) + N`. -/
theorem contDiffMBOn_inv_reading (g₁ g₃ : G) (k : ℕ) :
    ContDiffMBOn k ((hD.quotChart g₃) ∘ (fun q : G ⧸ nullSubgroup (G := G) ν hrev ↦ q⁻¹) ∘
        (hD.quotChart g₁).symm)
      (chartDomain (fun q : G ⧸ nullSubgroup (G := G) ν hrev ↦ q⁻¹) univ (hD.quotChart g₁)
        (hD.quotChart g₃)) := by
  have := isTopologicalGroup E G
  set N := nullSpace ν hrev
  have hDo := isOpen_chartDomain isOpen_univ
    (continuous_inv (G := G ⧸ nullSubgroup (G := G) ν hrev)).continuousOn
    (hD.quotChart g₁) (hD.quotChart g₃)
  refine ContDiffMBOn.of_comp_surjective N.mkQL N.isOpenMap_mkQ (Submodule.mkQ_surjective N) hDo ?_
  have hG := (smoothMBM_inv (E := E) (G := G) k).contDiffMBOn_chart_of_mem_maximalAtlas
    isOpen_univ (hD.nullChart_mem_maximalAtlas g₁) (hD.nullChart_mem_maximalAtlas g₃)
  have hopen := hDo.preimage N.mkQL.continuous
  have key : ∀ w ∈ N.mkQL ⁻¹' chartDomain (fun q : G ⧸ nullSubgroup (G := G) ν hrev ↦ q⁻¹) univ
      (hD.quotChart g₁) (hD.quotChart g₃),
      ν w < R ∧ g₃⁻¹ * (g₁ * exp w)⁻¹ ∈ exp '' {v | ν v < R} := by
    intro w hw
    obtain ⟨h1, -, h3⟩ := hw
    have h3' : (quotInv ν hrev exp g₁ (N.mkQ w))⁻¹ ∈ (hD.quotChart g₃).source := h3
    rw [hD.quotInv_mkQ, ← QuotientGroup.mk_inv, quotChart_source, hD.mk_mem_image_iff] at h3'
    exact ⟨(mkQ_mem_image_iff (hrev := hrev) (R := R) w).1 h1, h3'⟩
  have hsub : N.mkQL ⁻¹' chartDomain (fun q : G ⧸ nullSubgroup (G := G) ν hrev ↦ q⁻¹) univ
      (hD.quotChart g₁) (hD.quotChart g₃) ⊆
      chartDomain (fun g : G ↦ g⁻¹) univ (IsExpBall.nullChart ψ g₁)
        (IsExpBall.nullChart ψ g₃) := by
    intro w hw
    obtain ⟨hw1, h3⟩ := key w hw
    refine ⟨mem_nullChart_target.2 (hD.mem_target_iff.2 hw1), mem_univ _, ?_⟩
    change ((IsExpBall.nullChart ψ g₁).symm w)⁻¹ ∈ (IsExpBall.nullChart ψ g₃).source
    rw [nullChart_symm_apply, hD.symm_apply hw1, IsExpBall.mem_nullChart_source,
      hD.mem_source_iff]
    exact h3
  have h2 := ContDiffMBOn.comp hopen isOpen_univ (N.mkQL.contDiffMBOn k univ) (hG.mono hsub)
    (mapsTo_univ _ _)
  refine ContDiffMBOn.congr_of_isOpen hopen (fun w hw ↦ ?_) h2
  obtain ⟨hw1, h3⟩ := key w hw
  change N.mkQ (IsExpBall.nullChart ψ g₃ ((IsExpBall.nullChart ψ g₁).symm w)⁻¹) =
    quotFun ν hrev log g₃ (quotInv ν hrev exp g₁ (N.mkQ w))⁻¹
  rw [nullChart_symm_apply, hD.symm_apply hw1, hD.quotInv_mkQ, ← QuotientGroup.mk_inv,
    hD.quotFun_mk h3, IsExpBall.nullChart_apply, hD.logChart.apply_eq _ (hD.mem_source_iff.2 h3)]

include hD in
/-- **[Lar19, Lemma 4.27(3)], the quotient Lie group**: under Neeb's condition, `G/K_μ` is a
Lie group modeled on `𝔤/N` ([Nee06, Theorem IV.3.5]). -/
theorem quotMBLieGroup :
    letI := hD.quotChartedSpace
    MBLieGroup (E ⧸ nullSpace ν hrev) (G ⧸ nullSubgroup (G := G) ν hrev) := by
  let := hD.quotChartedSpace
  have := isTopologicalGroup E G
  have := hD.quotHasGroupoid
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · unfold ContMDiffMB
    exact ⟨(continuous_mul (M := G ⧸ nullSubgroup (G := G) ν hrev)).continuousOn,
      fun x _ ↦ hD.contDiffMBOn_mul_reading x.1.out x.2.out (x.1 * x.2).out k⟩
  · unfold ContMDiffMB
    exact ⟨(continuous_inv (G := G ⧸ nullSubgroup (G := G) ν hrev)).continuousOn,
      fun x _ ↦ hD.contDiffMBOn_inv_reading x.out x⁻¹.out k⟩

include hD in
/-- **The quotient map `G → G/K_μ` is a morphism of Lie groups**: read in charts, it is
`log ∘ λ_{g⁻¹}` followed by `𝔤 → 𝔤/N`. -/
theorem isHom_mk :
    letI := hD.quotChartedSpace
    IsHom E (E ⧸ nullSpace ν hrev) (QuotientGroup.mk' (nullSubgroup (G := G) ν hrev)) := by
  let := hD.quotChartedSpace
  have := isTopologicalGroup E G
  set N := nullSpace ν hrev
  intro k
  refine ⟨(QuotientGroup.continuous_mk (N := nullSubgroup (G := G) ν hrev)).continuousOn,
    fun x _ ↦ ?_⟩
  set g₃ := (QuotientGroup.mk' (nullSubgroup (G := G) ν hrev) x).out
  set c := chartAt E x
  have hc : c ∈ (mbGroupoid E).maximalAtlas G :=
    (mbGroupoid E).chart_mem_maximalAtlas x
  have hT := ((mbGroupoid E).compatible_of_mem_maximalAtlas hc
    (hD.nullChart_mem_maximalAtlas g₃)).1 k
  have hsub : chartDomain (QuotientGroup.mk' (nullSubgroup (G := G) ν hrev)) univ c
      (hD.quotChart g₃) ⊆ (c.symm.trans (IsExpBall.nullChart ψ g₃)).source := by
    rintro w ⟨h1, -, h3⟩
    refine ⟨h1, ?_⟩
    have h3' : ((c.symm w : G) : G ⧸ nullSubgroup (G := G) ν hrev) ∈ (hD.quotChart g₃).source :=
      h3
    rw [quotChart_source, hD.mk_mem_image_iff] at h3'
    exact IsExpBall.mem_nullChart_source.2 (hD.mem_source_iff.2 h3')
  have h2 := ContDiffMBOn.comp (isOpen_chartDomain isOpen_univ
      (QuotientGroup.continuous_mk (N := nullSubgroup (G := G) ν hrev)).continuousOn c
      (hD.quotChart g₃)) isOpen_univ (N.mkQL.contDiffMBOn k univ) (hT.mono hsub)
    (mapsTo_univ _ _)
  refine ContDiffMBOn.congr_of_isOpen (isOpen_chartDomain isOpen_univ
    (QuotientGroup.continuous_mk (N := nullSubgroup (G := G) ν hrev)).continuousOn c
    (hD.quotChart g₃)) (fun w hw ↦ ?_) h2
  have h3 := (hsub hw).2
  have h3' : g₃⁻¹ * c.symm w ∈ exp '' {v | ν v < R} :=
    hD.mem_source_iff.1 (IsExpBall.mem_nullChart_source.1 h3)
  change N.mkQ (IsExpBall.nullChart ψ g₃ (c.symm w)) =
    quotFun ν hrev log g₃ ((c.symm w : G) : G ⧸ nullSubgroup (G := G) ν hrev)
  rw [hD.quotFun_mk h3', IsExpBall.nullChart_apply,
    hD.logChart.apply_eq _ (hD.mem_source_iff.2 h3')]

omit [(nullSubgroup (G := G) ν hrev).Normal] in
include hD in
/-- **[Lar19, Lemma 4.27(4)]**: `exp̃(v + N) = e^v K_μ`, that is, `exp̃ ∘ q_* = q ∘ exp`. -/
theorem quotExp_mkQ (v : E) :
    quotExp ν hrev exp ((nullSpace ν hrev).mkQ v) =
      ((exp v : G) : G ⧸ nullSubgroup (G := G) ν hrev) := by
  rw [quotExp, hD.quotInv_mkQ, one_mul]

omit [(nullSubgroup (G := G) ν hrev).Normal] in
include hD in
theorem quotExp_comp_mkQ :
    quotExp ν hrev exp ∘ (nullSpace ν hrev).mkQ =
      ((↑) : G → G ⧸ nullSubgroup (G := G) ν hrev) ∘ exp :=
  funext hD.quotExp_mkQ

omit [(nullSubgroup (G := G) ν hrev).Normal] in
include hD in
theorem continuous_quotExp : Continuous (quotExp ν hrev exp) := by
  refine (nullSpace ν hrev).isQuotientMap_mkQL.continuous_iff.2 ?_
  rw [Submodule.coe_mkQL, hD.quotExp_comp_mkQ]
  exact QuotientGroup.continuous_mk.comp hD.isExp.continuous

omit [(nullSubgroup (G := G) ν hrev).Normal] in
include hD in
/-- The exponential map of `G/K_μ` read in the chart at `g K_μ`: composed with `𝔤 → 𝔤/N`, it is
`v ↦ log(g⁻¹ e^v) + N`. -/
theorem contDiffMBOn_quotExp_reading (g : G) (k : ℕ) :
    ContDiffMBOn k (hD.quotChart g ∘ quotExp ν hrev exp)
      (quotExp ν hrev exp ⁻¹' (hD.quotChart g).source) := by
  set N := nullSpace ν hrev
  have hO : IsOpen (quotExp ν hrev exp ⁻¹' (hD.quotChart g).source) :=
    (hD.quotChart g).open_source.preimage hD.continuous_quotExp
  refine ContDiffMBOn.of_comp_surjective N.mkQL N.isOpenMap_mkQ (Submodule.mkQ_surjective N) hO ?_
  set f : E → G := fun v ↦ g⁻¹ * exp v
  have hf : SmoothMBM E E f := (smoothMBM_mul_left g⁻¹).comp hD.isExp.smooth
  have h1 := contDiffMBOn_chart_comp hf hD.logChart.mem_maximalAtlas k
  have hpre : ∀ v ∈ N.mkQL ⁻¹' (quotExp ν hrev exp ⁻¹' (hD.quotChart g).source),
      g⁻¹ * exp v ∈ exp '' {v | ν v < R} := fun v hv ↦ by
    have hv' : quotExp ν hrev exp (N.mkQ v) ∈ (hD.quotChart g).source := hv
    rwa [hD.quotExp_mkQ, quotChart_source, hD.mk_mem_image_iff] at hv'
  have hsub : N.mkQL ⁻¹' (quotExp ν hrev exp ⁻¹' (hD.quotChart g).source) ⊆ f ⁻¹' ψ.source :=
    fun v hv ↦ hD.mem_source_iff.2 (hpre v hv)
  have hopen := hO.preimage N.mkQL.continuous
  have h2 := ContDiffMBOn.comp hopen isOpen_univ (N.mkQL.contDiffMBOn k univ) (h1.mono hsub)
    (mapsTo_univ _ _)
  refine ContDiffMBOn.congr_of_isOpen hopen (fun v hv ↦ ?_) h2
  change N.mkQ (ψ (f v)) = quotFun ν hrev log g (quotExp ν hrev exp (N.mkQ v))
  rw [hD.quotExp_mkQ, hD.quotFun_mk (hpre v hv), hD.logChart.apply_eq _ (hsub hv)]

include hD in
/-- **The exponential map of `G/K_μ` is a one-parameter exponential** ([Lar19, Lemma 4.27(4)]):
`exp̃(v + N) = e^v K_μ` is smooth, `t ↦ exp̃(t v)` is a one-parameter group, and its derivative
at `0` is the identity. -/
theorem isExp_quotExp :
    letI := hD.quotChartedSpace
    haveI := hD.quotMBLieGroup
    IsExp (E ⧸ nullSpace ν hrev) (quotExp ν hrev exp) := by
  let := hD.quotChartedSpace
  have : MBLieGroup (E ⧸ nullSpace ν hrev) (G ⧸ nullSubgroup (G := G) ν hrev) :=
    hD.quotMBLieGroup
  refine ⟨fun k ↦ ⟨hD.continuous_quotExp.continuousOn, fun x _ ↦ ?_⟩, fun x s t ↦ ?_, fun x ↦ ?_⟩
  · refine ((hD.contDiffMBOn_quotExp_reading (quotExp ν hrev exp x).out k).mono ?_).congr_of_isOpen
      (isOpen_chartDomain isOpen_univ hD.continuous_quotExp.continuousOn _ _) fun y _ ↦ ?_
    · rintro y ⟨-, -, hy⟩
      exact hy
    · rfl
  · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (nullSpace ν hrev) x
    rw [← map_smul, ← map_smul, ← map_smul, hD.quotExp_mkQ, hD.quotExp_mkQ, hD.quotExp_mkQ,
      hD.isExp.map_add_smul, QuotientGroup.mk_mul]
  · -- near `0`, the chart at `1` inverts `exp̃`
    set k₀ := (1 : G ⧸ nullSubgroup (G := G) ν hrev).out
    have hk₀ : k₀⁻¹ ∈ nullSubgroup ν hrev := by
      have h := QuotientGroup.eq.1 (show ((k₀ : G) : G ⧸ nullSubgroup (G := G) ν hrev) =
        ((1 : G) : G ⧸ nullSubgroup (G := G) ν hrev) from QuotientGroup.out_eq' _)
      rwa [mul_one] at h
    have hU : IsOpen ((nullSpace ν hrev).mkQ '' {w | ν w < R}) :=
      (nullSpace ν hrev).isOpenMap_mkQ _ (isOpen_lt ν.continuous continuous_const)
    have hev : (fun y ↦ hD.quotChart k₀ (quotExp ν hrev exp y)) =ᶠ[𝓝 0] fun y ↦ y := by
      filter_upwards [hU.mem_nhds ⟨0, hD.zero_mem_ball, map_zero _⟩] with y hy
      obtain ⟨v, hv, rfl⟩ := hy
      have hc : (exp v)⁻¹ * k₀⁻¹ * exp v ∈ nullSubgroup ν hrev := by
        have := (inferInstance : (nullSubgroup (G := G) ν hrev).Normal).conj_mem _ hk₀ (exp v)⁻¹
        rwa [inv_inv] at this
      have he : exp v * ((exp v)⁻¹ * k₀⁻¹ * exp v) = k₀⁻¹ * exp v := by group
      have hmem : k₀⁻¹ * exp v ∈ exp '' {v | ν v < R} := by
        rw [← he]; exact hD.ball.mul_mem_ball hD.isExp hD.adInv hrev ⟨v, hv, rfl⟩ hc
      change quotFun ν hrev log k₀ (quotExp ν hrev exp ((nullSpace ν hrev).mkQ v)) =
        (nullSpace ν hrev).mkQ v
      rw [hD.quotExp_mkQ, hD.quotFun_mk hmem, ← he]
      refine (Submodule.Quotient.eq _).2 ?_
      have := hD.log_mul_sub_mem ⟨v, hv, rfl⟩ hc
      rwa [hD.ball.log_exp v hv] at this
    exact (dMB_congr_of_eventuallyEq hev x).trans
      ((ContinuousLinearMap.id ℝ (E ⧸ nullSpace ν hrev)).hasDirDerivAt 0 x).dMB_eq

omit [(nullSubgroup (G := G) ν hrev).Normal] in
include hD in
/-- **[Lar19, Lemma 4.27(5)]**: `exp̃` maps the ball `B̃_R = {|v + N| < R}` of `𝔤/N`
diffeomorphically onto an open subset of `G/K_μ`: its inverse is the chart of `G/K_μ` at the
identity, `h K_μ ↦ log h + N`. -/
theorem isLogChart_quot :
    letI := hD.quotChartedSpace
    haveI := hD.quotMBLieGroup
    IsLogChart (quotNorm ν hrev) (quotExp ν hrev exp) (hD.quotChart 1) R (hD.quotChart 1) := by
  let := hD.quotChartedSpace
  have : HasGroupoid (G ⧸ nullSubgroup (G := G) ν hrev) (mbGroupoid (E ⧸ nullSpace ν hrev)) :=
    hD.quotHasGroupoid
  refine ⟨(mbGroupoid _).subset_maximalAtlas ⟨1, rfl⟩, ?_, fun _ _ ↦ rfl⟩
  ext q
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hh' : h ∈ exp '' {v | ν v < R} := by simpa using hh
    obtain ⟨v, hv, rfl⟩ := hh'
    refine ⟨(nullSpace ν hrev).mkQ v, ?_, hD.quotExp_mkQ v⟩
    change quotNorm ν hrev _ < R
    rwa [quotNorm_mkQ]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ w
    have hv : ν v < R := by
      have : quotNorm ν hrev ((nullSpace ν hrev).mkQ v) < R := hw
      rwa [quotNorm_mkQ] at this
    rw [hD.quotExp_mkQ]
    refine ⟨exp v, ?_, rfl⟩
    change (1 : G)⁻¹ * exp v ∈ exp '' {v | ν v < R}
    rw [inv_one, one_mul]
    exact ⟨v, hv, rfl⟩

include hD in
/-- **The adjoint representation of `G/K_μ`** ([Lar19, Lemma 4.27(3)]):
`Ad(g K_μ)(v + N) = Ad(g) v + N`. Along `t ↦ t (v + N)`, the conjugation read in the chart at the
identity is `t ↦ log(k₀⁻¹ g k₀ e^{t v} g⁻¹) + N = t Ad(g) v + N`, by `g e^{t v} g⁻¹ = e^{t Ad(g) v}`
and the global form of Neeb's condition. -/
theorem Ad_quot_mkQ (g : G) (w : E) :
    letI := hD.quotChartedSpace
    haveI := hD.quotMBLieGroup
    (Ad (E ⧸ nullSpace ν hrev) ((g : G) : G ⧸ nullSubgroup (G := G) ν hrev)
        ((nullSpace ν hrev).mkQ w) : E ⧸ nullSpace ν hrev) =
      (nullSpace ν hrev).mkQ (Ad E g w : E) := by
  set k₀ := (1 : G ⧸ nullSubgroup (G := G) ν hrev).out with hk₀def
  have hk₀ : k₀ ∈ nullSubgroup ν hrev := by
    have h := QuotientGroup.eq.1 (show ((k₀ : G) : G ⧸ nullSubgroup (G := G) ν hrev) =
      ((1 : G) : G ⧸ nullSubgroup (G := G) ν hrev) from QuotientGroup.out_eq' _)
    rw [mul_one] at h
    simpa using (nullSubgroup ν hrev).inv_mem h
  set a : E := (Ad E g w : E) with ha
  have hexpa : ∀ t : ℝ, g * exp (t • w) * g⁻¹ = exp (t • a) := fun t ↦ by
    have := hD.isExp.map_hom hD.isExp (isHom_conjHom E g) (t • w)
    rw [conjHom_apply] at this
    exact this.trans (congrArg exp (map_smul (isHom_conjHom E g).lieHom t w))
  set q : G ⧸ nullSubgroup (G := G) ν hrev := ((g : G) : G ⧸ nullSubgroup (G := G) ν hrev)
  set f : E ⧸ nullSpace ν hrev → E ⧸ nullSpace ν hrev :=
    fun x ↦ hD.quotChart k₀ (q * quotInv ν hrev exp k₀ x * q⁻¹)
  have hF : ∀ t : ℝ, ν (t • a) < R → f ((nullSpace ν hrev).mkQ (t • w)) =
      (nullSpace ν hrev).mkQ (t • a) := by
    intro t hta
    obtain ⟨x, hx⟩ : ∃ x, x = exp (t • a) := ⟨_, rfl⟩
    have hxV : x ∈ exp '' {v | ν v < R} := hx ▸ ⟨t • a, hta, rfl⟩
    have hlx : log x = t • a := by rw [hx, hD.ball.log_exp _ hta]
    have hk₁ : g * k₀ * g⁻¹ ∈ nullSubgroup ν hrev :=
      (inferInstance : (nullSubgroup (G := G) ν hrev).Normal).conj_mem _ hk₀ g
    have hk₂ : k₀⁻¹ * (g * k₀ * g⁻¹) ∈ nullSubgroup ν hrev :=
      (nullSubgroup ν hrev).mul_mem ((nullSubgroup ν hrev).inv_mem hk₀) hk₁
    have hk₃ : x⁻¹ * (k₀⁻¹ * (g * k₀ * g⁻¹)) * x ∈ nullSubgroup ν hrev := by
      have := (inferInstance : (nullSubgroup (G := G) ν hrev).Normal).conj_mem _ hk₂ x⁻¹
      rwa [inv_inv] at this
    have e1 : g * (k₀ * exp (t • w)) * g⁻¹ = g * k₀ * g⁻¹ * x := by
      rw [hx, ← hexpa t]; group
    have e2 : k₀⁻¹ * (g * k₀ * g⁻¹ * x) = x * (x⁻¹ * (k₀⁻¹ * (g * k₀ * g⁻¹)) * x) := by group
    have hmem : k₀⁻¹ * (g * k₀ * g⁻¹ * x) ∈ exp '' {v | ν v < R} := by
      rw [e2]; exact hD.ball.mul_mem_ball hD.isExp hD.adInv hrev hxV hk₃
    change quotFun ν hrev log k₀ (q * quotInv ν hrev exp k₀ ((nullSpace ν hrev).mkQ (t • w)) *
      q⁻¹) = _
    rw [hD.quotInv_mkQ, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      e1, hD.quotFun_mk hmem, e2]
    refine (Submodule.Quotient.eq _).2 ?_
    have := hD.log_mul_sub_mem hxV hk₃
    rwa [hlx] at this
  have hF0 : f 0 = 0 := by
    have := hF 0 (by rw [zero_smul, FinslerSeminorm.map_zero]; exact hD.ball.pos)
    rwa [zero_smul, zero_smul, map_zero] at this
  have h0 : hD.quotChart k₀ (1 : G ⧸ nullSubgroup (G := G) ν hrev) = 0 := by
    have hkV := hD.ball.nullSubgroup_subset hD.isExp hD.adInv hrev
      ((nullSubgroup ν hrev).inv_mem hk₀)
    have hmem : k₀⁻¹ * 1 ∈ exp '' {v | ν v < R} := by rwa [mul_one]
    change quotFun ν hrev log k₀ ((1 : G) : G ⧸ nullSubgroup (G := G) ν hrev) = 0
    rw [hD.quotFun_mk hmem, mul_one]
    exact (Submodule.Quotient.mk_eq_zero _).2
      ((hD.ball.mem_nullSubgroup_iff hD.isExp hD.adInv hrev hkV).1
        ((nullSubgroup ν hrev).inv_mem hk₀))
  change dMB f (hD.quotChart k₀ 1, (nullSpace ν hrev).mkQ w) = _
  rw [h0]
  refine HasDirDerivAt.dMB_eq (tendsto_nhds_of_eventually_eq ?_)
  have hc : Continuous fun t : ℝ ↦ ν (t • a) :=
    ν.continuous.comp (continuous_id.smul continuous_const)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ν (t • a) < R :=
    hc.continuousAt.eventually_lt continuousAt_const
      (show ν ((0 : ℝ) • a) < R by rw [zero_smul, FinslerSeminorm.map_zero]; exact hD.ball.pos)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsmall] with t (ht : t ≠ 0) hta
  rw [zero_add, ← map_smul, hF t hta, hF0, sub_zero, map_smul, smul_smul, inv_mul_cancel₀ ht,
    one_smul]

include hD in
/-- **[Lar19, Lemma 4.27(3)]: the quotient seminorm is `Ad`-invariant** for `G/K_μ`, so it
defines a bi-invariant Finsler metric on `G/K_μ`. -/
theorem isAdInvariant_quot :
    letI := hD.quotChartedSpace
    haveI := hD.quotMBLieGroup
    IsAdInvariant (G ⧸ nullSubgroup (G := G) ν hrev) (quotNorm ν hrev) := by
  intro q v
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
  rw [hD.Ad_quot_mkQ g w]
  exact (quotNorm_mkQ _).trans ((hD.adInv g w).trans (quotNorm_mkQ w).symm)

omit [(nullSubgroup (G := G) ν hrev).Normal] in
include hD in
/-- The sets `{d(1, ·) ≤ r}`, `r < R`, project to closed subsets of `Ṽ_R`. -/
theorem closure_quotExp_subset {r : ℝ} (hr : r < R) :
    closure (quotExp ν hrev exp '' {v | quotNorm ν hrev v ≤ r}) ⊆
      quotExp ν hrev exp '' {v | quotNorm ν hrev v < R} := by
  have := isTopologicalGroup E G
  set A : Set G := {u | (leftFinsler ν).dist 1 u ≤ ENNReal.ofReal r}
  have hA : IsClosed A := isClosed_le
    ((leftFinsler ν).continuous_dist.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hsat : ∀ u, ((u : G) : G ⧸ nullSubgroup (G := G) ν hrev) ∈
      ((↑) : G → G ⧸ nullSubgroup (G := G) ν hrev) '' A ↔ u ∈ A := fun u ↦ by
    refine ⟨?_, fun h ↦ ⟨u, h, rfl⟩⟩
    rintro ⟨h, hh, he⟩
    have hk : h⁻¹ * u ∈ nullSubgroup ν hrev := QuotientGroup.eq.1 he
    change (leftFinsler ν).dist 1 u ≤ _
    rw [← mul_inv_cancel_left h u, IsExpBall.dist_one_mul_null hrev h hk]
    exact hh
  have hcl : IsClosed (((↑) : G → G ⧸ nullSubgroup (G := G) ν hrev) '' A) := by
    have hc : (((↑) : G → G ⧸ nullSubgroup (G := G) ν hrev) '' A)ᶜ =
        ((↑) : G → G ⧸ nullSubgroup (G := G) ν hrev) '' Aᶜ := by
      ext x
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
      rw [mem_compl_iff, hsat]
      constructor
      · intro h; exact ⟨u, h, rfl⟩
      · rintro ⟨h, hh, he⟩ hu
        exact hh ((hsat h).1 (by rw [he]; exact (hsat u).2 hu))
    rw [← isOpen_compl_iff, hc]
    exact QuotientGroup.isOpenMap_coe _ hA.isOpen_compl
  have hsub : quotExp ν hrev exp '' {v | quotNorm ν hrev v ≤ r} ⊆
      ((↑) : G → G ⧸ nullSubgroup (G := G) ν hrev) '' A := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
    have hv' : ν v ≤ r := by
      have : quotNorm ν hrev ((nullSpace ν hrev).mkQ v) ≤ r := hv
      rwa [quotNorm_mkQ] at this
    refine ⟨exp v, ?_, (hD.quotExp_mkQ v).symm⟩
    change (leftFinsler ν).dist 1 (exp v) ≤ _
    rw [hD.ball.dist_exp hD.isExp hD.adInv (lt_of_le_of_lt hv' hr)]
    exact ENNReal.ofReal_le_ofReal hv'
  refine (closure_minimal hsub hcl).trans ?_
  rintro _ ⟨u, hu, rfl⟩
  have huV : u ∈ exp '' {v | ν v < R} := hD.ball.mem_of_dist_lt hD.isExp hD.adInv
    (lt_of_le_of_lt hu ((ENNReal.ofReal_lt_ofReal_iff hD.ball.pos).2 hr))
  refine ⟨(nullSpace ν hrev).mkQ (log u), ?_, ?_⟩
  · change quotNorm ν hrev _ < R
    rw [quotNorm_mkQ]; exact hD.ball.log_lt huV
  · rw [hD.quotExp_mkQ, hD.ball.exp_log huV]

omit [(nullSubgroup (G := G) ν hrev).Normal] in
set_option linter.style.haveILetI false in
include hD in
/-- **The quotient is again an exponential ball** ([Lar19, Lemma 4.27] and the remark after it):
`(G/K_μ, |·|~, exp̃, log̃)` satisfies the hypotheses of [Lar19, Definition 4.8], with the same
radius `R`. -/
theorem isExpBall_quot :
    letI := hD.quotChartedSpace
    IsExpBall (E ⧸ nullSpace ν hrev) (quotNorm ν hrev) (quotExp ν hrev exp) (hD.quotChart 1) R := by
  letI := hD.quotChartedSpace
  have hsrc := (hD.isLogChart_quot).source_eq
  refine IsExpBall.of_closure_subset hD.ball.pos ?_ (fun v hv ↦ ?_) (fun γ hγ ↦ ?_)
    (fun r hr ↦ hD.closure_quotExp_subset hr)
  · rw [← hsrc]; exact (hD.quotChart 1).open_source
  · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
    have hv' : ν v < R := by
      have : quotNorm ν hrev ((nullSpace ν hrev).mkQ v) < R := hv
      rwa [quotNorm_mkQ] at this
    have hmem : (1 : G)⁻¹ * exp v ∈ exp '' {v | ν v < R} := by
      rw [inv_one, one_mul]; exact ⟨v, hv', rfl⟩
    rw [hD.quotExp_mkQ, coe_quotChart, hD.quotFun_mk hmem, inv_one, one_mul,
      hD.ball.log_exp v hv']
  · rw [← hsrc]
    exact hγ.2 ⟨hD.quotChart 1, ⟨1, rfl⟩⟩

set_option linter.style.haveILetI false in
include hD in
/-- **[Lar19, Lemma 4.27(3)]: the quotient seminorm induces the quotient distance**,
`d̃(g K_μ, h K_μ) = d(g, h) = d(g, h K_μ)`. Both inequalities go through polygonal paths of
exponentials ([Lar19, Corollary 4.13]): a polygon in `G` projects to one in `G/K_μ` with the same
lengths, and a polygon in `G/K_μ` lifts to one in `G` whose endpoint is in `h K_μ`. No lifting of
curves is needed (`G → G/K_μ` need not have smooth local sections, `N` need not be
complemented). -/
theorem dist_quot (g h : G) :
    letI := hD.quotChartedSpace
    haveI := hD.quotMBLieGroup
    (leftFinsler (G := G ⧸ nullSubgroup (G := G) ν hrev) (quotNorm ν hrev)).dist
        ((g : G) : G ⧸ nullSubgroup (G := G) ν hrev) ((h : G) : G ⧸ nullSubgroup (G := G) ν hrev) =
      (leftFinsler ν).dist g h := by
  letI := hD.quotChartedSpace
  haveI := hD.quotMBLieGroup
  have hQexp := hD.isExp_quotExp
  have hQν := hD.isAdInvariant_quot
  have hQB := hD.isExpBall_quot
  -- reduce to `g = 1`
  rw [← dist_mul_left ν g⁻¹ g h, inv_mul_cancel,
    ← dist_mul_left (quotNorm ν hrev) ((g⁻¹ : G) : G ⧸ nullSubgroup (G := G) ν hrev),
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, inv_mul_cancel, QuotientGroup.mk_one]
  generalize g⁻¹ * h = u
  refine le_antisymm ?_ ?_
  · -- a polygon in `G` projects to `G/K_μ`
    change _ ≤ ⨅ L : {L : ℝ // (leftFinsler ν).toFinslerLengthStructure.Reach 1 u L},
      ENNReal.ofReal L.1
    refine le_iInf fun L ↦ ?_
    obtain ⟨l, -, hl, hsum⟩ := hD.ball.exists_polygonal_of_reach hD.isExp hD.adInv L.2
    rw [one_mul] at hl
    have hmk : ((u : G) : G ⧸ nullSubgroup (G := G) ν hrev) =
        ((l.map (nullSpace ν hrev).mkQ).map (quotExp ν hrev exp)).prod := by
      rw [← hl, List.map_map, ← QuotientGroup.mk'_apply, map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun v _ ↦ ?_
      simp only [Function.comp_apply, QuotientGroup.mk'_apply]
      exact (hD.quotExp_mkQ v).symm
    have hs : ((l.map (nullSpace ν hrev).mkQ).map (quotNorm ν hrev)).sum = (l.map ν).sum := by
      rw [List.map_map]
      congr 1
      exact List.map_congr_left fun v _ ↦ quotNorm_mkQ v
    rw [hmk]
    refine (hQexp.dist_one_prod_le hQν _).trans ?_
    rw [hs]
    exact ENNReal.ofReal_le_ofReal hsum
  · -- a polygon in `G/K_μ` lifts to `G`
    change ⨅ L : {L : ℝ // (leftFinsler (G := G ⧸ nullSubgroup (G := G) ν hrev)
      (quotNorm ν hrev)).toFinslerLengthStructure.Reach 1 (u : G ⧸ nullSubgroup (G := G) ν hrev)
        L}, ENNReal.ofReal L.1 ≥ _
    refine le_iInf fun L ↦ ?_
    obtain ⟨l, -, hl, hsum⟩ := hQB.exists_polygonal_of_reach hQexp hQν L.2
    rw [one_mul] at hl
    set P := ((l.map Quotient.out).map exp).prod
    have hP : ((P : G) : G ⧸ nullSubgroup (G := G) ν hrev) =
        (u : G ⧸ nullSubgroup (G := G) ν hrev) := by
      rw [← hl, ← QuotientGroup.mk'_apply, map_list_prod, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun v _ ↦ ?_
      simp only [Function.comp_apply, QuotientGroup.mk'_apply]
      change _ = ((1 * exp v.out : G) : G ⧸ nullSubgroup (G := G) ν hrev)
      rw [one_mul]
    have hPu : (leftFinsler ν).dist P u = 0 :=
      (dist_eq_zero_iff_inv_mul_mem hrev P u).2 (QuotientGroup.eq.1 hP)
    have hs : ((l.map Quotient.out).map ν).sum = (l.map (quotNorm ν hrev)).sum := by
      rw [List.map_map]; rfl
    calc (leftFinsler ν).dist 1 u ≤ (leftFinsler ν).dist 1 P + (leftFinsler ν).dist P u :=
          (leftFinsler ν).toFinslerLengthStructure.dist_triangle _ _ _
      _ = (leftFinsler ν).dist 1 P := by rw [hPu, add_zero]
      _ ≤ ENNReal.ofReal ((l.map Quotient.out).map ν).sum := hD.isExp.dist_one_prod_le hD.adInv _
      _ ≤ ENNReal.ofReal L.1 := by rw [hs]; exact ENNReal.ofReal_le_ofReal hsum

end IsNeebData

end MBLieGroup

end LocallyConvex.LieGroups
