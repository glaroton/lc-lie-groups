/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.Exponential
public import LocallyConvexLieGroups.Regular.Local

/-!
# Bi-invariant metrics: norming functionals, the Gauss lemma and Lemma 4.7

Let `ν` be an `Ad`-invariant Finsler seminorm on `𝔤 = L(G)`, so that the left invariant metric
`|v|_g = |g⁻¹ v|` is bi-invariant ([Lar19, §4]). We formalize the first results of
[Lar19, §4]:

* norming functionals ([Lar19, Def. 4.2]);
* `φ([w, v]) = 0` for a norming functional `φ` of `v` ([Lar19, Prop. 4.3(3)]);
* `|v| ≤ |v - [w, v]|` ([Lar19, Remark 4.4]) and the additivity of the seminorm on vectors with
  a common norming functional ([Lar19, Remark 4.20]);
* the Gauss lemma ([Lar19, Lemma 4.5]): if `φ` norms `w`, then `φ(e^{λ ad w} v) = φ(v)` and
  `φ(e^{-w} exp_{*w} v) = φ(v)`;
* [Lar19, Lemma 4.7]: for a `C¹` curve `w` in `𝔤`, `|w(b)| - |w(a)| ≤ L(e^w|[a, b])`.

## Norming functionals for asymmetric seminorms

[Lar19, Def. 4.2] calls `φ` a norming functional of `v` if `φ(v) = |v|`, with
`‖φ‖ = sup{|φ(v)| : |v| = 1} = 1`. For a non-reversible seminorm this normalization is not
attainable: on `ℝ` with `ν(x) = 2 x⁺ + x⁻`, the only linear `φ` with `φ(1) = ν(1)` is `φ(x) = 2 x`,
and `|φ(-1)| = 2 > ν(-1)`. The right notion, used in all the proofs of [Lar19], is
`φ ≤ ν` together with `φ(v) = ν(v)` (`MBLieGroup.IsNorming`). Such functionals exist by the
Hahn–Banach theorem for sublinear functionals (lc-manifolds `FinslerSeminorm.exists_clm_le_eq`),
and they are continuous for the topology of `𝔤`.

## Implementation notes

* `MBLieGroup.IsNorming.apply_lie_eq_zero` needs no exponential function: `g ↦ φ(Ad(g) v)` has a
  maximum at `g = 1`, so its derivative there, `φ([w, v])` ([GN26, Proposition 5.2.5]), vanishes.
* The proof of [Lar19, Lemma 4.7] in the paper uses Taylor expansions with `o(Δ²)` remainders
  along partitions, and a polygonal approximation for `C¹` curves. Here we use instead the
  monotonicity theorem for Dini derivatives (Mathlib's
  `image_le_of_liminf_slope_right_le_deriv_boundary`): with `φ_z` a norming functional of `w(z)`,
  `|w(z)| - |w(t)| ≤ φ_z(w(z) - w(t))`, and the Gauss lemma bounds the right Dini derivative of
  `t ↦ |w(t)|` by `|δ(e^w)(t)|`. This works directly for `C¹` curves.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [H. Glöckner, K.-H. Neeb, *Infinite-Dimensional Lie Groups*][GN26]
-/

@[expose] public section

open Set Filter Function MeasureTheory
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

variable (G) in
/-- The Lie bracket of `𝔤 = L(G)`, on the model space. -/
def lieE (x y : E) : E :=
  (LieAlg.toModel : LieAlg E G ≃ₗ[ℝ] E)
    ⁅(LieAlg.toModel : LieAlg E G ≃ₗ[ℝ] E).symm x, (LieAlg.toModel : LieAlg E G ≃ₗ[ℝ] E).symm y⁆

theorem lieE_swap (x y : E) : lieE G x y = -lieE G y x := by
  simp only [lieE]
  rw [← map_neg, lie_skew]

theorem AdAction_one (y : E) : AdAction ((1 : G), y) = y := by
  simp [AdAction, Ad_one]

theorem AdAction_mul (g h : G) (y : E) : AdAction (g * h, y) = AdAction (g, AdAction (h, y)) := by
  simp only [AdAction, Ad_mul, LieHom.comp_apply, LinearEquiv.symm_apply_apply]

/-- **The derivative of `Ad` along a curve through `1`**: if `φ(A(s))` has derivative `a` at
`0`, then `Ad(A(s)) y` has derivative `[a, y]` ([GN26, Proposition 5.2.5]). -/
theorem hasDirDerivAt_AdAction_one {A : ℝ → G} {a : E} (y : E) (hAc : ContinuousAt A 0)
    (hA0 : A 0 = 1) (hA : HasDirDerivAt (fun s ↦ chartAt E (1 : G) (A s)) 0 1 a) :
    HasDirDerivAt (fun s ↦ AdAction (A s, y)) 0 1 (lieE G a y) := by
  set φ := chartAt E (1 : G)
  have hF : ∀ z, AdAction (φ.symm z, y) = AdRep (G := G) (z, y) := fun z ↦
    Ad_eq_dMB_conjRep z y
  have h1 : (1 : G) ∈ φ.source := mem_chart_source E (1 : G)
  have hev : (fun s ↦ AdAction (A s, y)) =ᶠ[𝓝 0] fun s ↦ AdRep (G := G) (φ (A s), y) := by
    filter_upwards [hAc.preimage_mem_nhds (by rw [hA0]; exact φ.open_source.mem_nhds h1)]
      with s hs
    rw [← hF, φ.left_inv hs]
  set V := {z : E | (z, y) ∈ AdRepDom E G}
  have hV : IsOpen V := isOpen_AdRepDom.preimage (by fun_prop)
  have hg : ContDiffMBOn 1 (fun z ↦ AdRep (G := G) (z, y)) V :=
    ContDiffMBOn.comp (g := AdRep (G := G)) (f := fun z : E ↦ (z, y)) hV isOpen_AdRepDom
      (contDiffMBOn_AdRep 1) ((smoothMBOn_id V 1).prodMk hV (contDiffMBOn_const 1 y V))
      fun _ hz ↦ hz
  have hmem : φ (A 0) ∈ V := by
    rw [hA0]; exact one_mem_conjRepDom
  have hd := hg.hasDirDerivAt_comp hV hA hmem
  have hval : dMB (fun z ↦ AdRep (G := G) (z, y)) (φ (A 0), a) = lieE G a y := by
    rw [hA0, show (fun z ↦ AdRep (G := G) (z, y)) =
      fun z ↦ LieAlg.toModel (Ad E (φ.symm z) (LieAlg.toModel.symm y)) from funext fun z ↦
        (hF z).symm]
    exact dMB_Ad (LieAlg.toModel.symm a) (LieAlg.toModel.symm y)
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq hev.symm

/-! ### Norming functionals ([Lar19, Def. 4.2]) -/

/-- **`φ` is a norming functional of `v`** for the Finsler seminorm `ν`: `φ ≤ ν` and
`φ(v) = ν(v)`. See the module docstring for the comparison with [Lar19, Def. 4.2]. -/
def IsNorming (ν : FinslerSeminorm E) (φ : E →L[ℝ] ℝ) (v : E) : Prop :=
  (∀ z, φ z ≤ ν z) ∧ φ v = ν v

omit [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- Every vector has a norming functional (Hahn–Banach). -/
theorem exists_isNorming (ν : FinslerSeminorm E) (v : E) : ∃ φ, IsNorming ν φ v :=
  ν.exists_clm_le_eq v

/-- **[Lar19, Prop. 4.3(3)]**: if `ν` is `Ad`-invariant and `φ` is a norming functional of `v`,
then `φ([w, v]) = 0` for every `w`. No exponential function is needed: `g ↦ φ(Ad(g) v)` has a
maximum at `g = 1`. -/
theorem IsNorming.apply_lie_eq_zero {ν : FinslerSeminorm E} (hν : IsAdInvariant G ν)
    {φ : E →L[ℝ] ℝ} {v : E} (hφ : IsNorming ν φ v) (w : E) : φ (lieE G w v) = 0 := by
  set χ := chartAt E (1 : G)
  have h1 : χ 1 ∈ χ.target := χ.map_source (mem_chart_source E (1 : G))
  set A : ℝ → G := fun s ↦ χ.symm (χ 1 + s • w)
  have hcurve : Continuous fun s : ℝ ↦ χ 1 + s • w := by fun_prop
  have hAc : ContinuousAt A 0 := by
    refine (χ.continuousAt_symm ?_).comp hcurve.continuousAt
    simpa using h1
  have hA0 : A 0 = 1 := by simp [A, χ.left_inv (mem_chart_source E (1 : G))]
  have hA : HasDirDerivAt (fun s ↦ χ (A s)) 0 1 w := by
    have hev : (fun s : ℝ ↦ χ 1 + s • w) =ᶠ[𝓝 0] fun s ↦ χ (A s) := by
      have : ∀ᶠ s in 𝓝 (0 : ℝ), χ 1 + s • w ∈ χ.target :=
        hcurve.continuousAt.preimage_mem_nhds (by simpa using χ.open_target.mem_nhds h1)
      filter_upwards [this] with s hs
      exact (χ.right_inv hs).symm
    have := (hasDirDerivAt_affine (χ 1) w 0 1).congr_of_eventuallyEq hev
    simpa using this
  have hd := hasDirDerivAt_AdAction_one (G := G) v hAc hA0 hA
  have hD : HasDerivAt (fun s : ℝ ↦ φ (AdAction (A s, v))) (φ (lieE G w v)) 0 := by
    have := (show HasDirDerivAt (fun s ↦ AdAction (A s, v)) (0 + (0 : ℝ) • (1 : ℝ)) 1
      (lieE G w v) by simpa using hd).hasDerivAt_clm φ
    simpa using this
  have hmax : IsLocalMax (fun s : ℝ ↦ φ (AdAction (A s, v))) 0 := by
    refine Eventually.of_forall fun s ↦ ?_
    simp only
    rw [hA0]
    calc φ (AdAction (A s, v)) ≤ ν (AdAction (A s, v)) := hφ.1 _
      _ = ν v := hν _ v
      _ = φ v := hφ.2.symm
      _ = φ (AdAction ((1 : G), v)) := by rw [AdAction_one]
  exact hmax.hasDerivAt_eq_zero hD

/-- **[Lar19, Remark 4.4]**: if `ν` is `Ad`-invariant, then `ν(v) ≤ ν(v - [w, v])` for all
`v`, `w`. -/
theorem le_sub_lie {ν : FinslerSeminorm E} (hν : IsAdInvariant G ν) (w v : E) :
    ν v ≤ ν (v - lieE G w v) := by
  obtain ⟨φ, hφ⟩ := exists_isNorming ν v
  calc ν v = φ v := hφ.2.symm
    _ = φ (v - lieE G w v) := by rw [map_sub, hφ.apply_lie_eq_zero hν w, sub_zero]
    _ ≤ ν (v - lieE G w v) := hφ.1 _

/-- **[Lar19, Remark 4.4]**: if `ν` is an `Ad`-invariant norm, `[w, v] = v` only for `v = 0`;
that is, `1 - ad w` has trivial kernel. -/
theorem eq_zero_of_lie_eq_self {ν : FinslerSeminorm E} (hν : IsAdInvariant G ν)
    (hnorm : ∀ v, ν v = 0 → v = 0) {w v : E} (h : lieE G w v = v) : v = 0 := by
  have h1 := le_sub_lie hν w v
  rw [h, sub_self, ν.map_zero] at h1
  exact hnorm v (le_antisymm h1 (ν.nonneg v))

/-! ### Vectors with a common norming functional ([Lar19, Remark 4.20]) -/

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- **[Lar19, Remark 4.20]**: a functional norming `v` and `w` norms `v + w`. -/
theorem IsNorming.add {ν : FinslerSeminorm E} {φ : E →L[ℝ] ℝ} {v w : E}
    (hv : IsNorming ν φ v) (hw : IsNorming ν φ w) : IsNorming ν φ (v + w) := by
  refine ⟨hv.1, le_antisymm (hv.1 _) ?_⟩
  calc ν (v + w) ≤ ν v + ν w := ν.add_le v w
    _ = φ (v + w) := by rw [map_add, hv.2, hw.2]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- **[Lar19, Remark 4.20]**: the seminorm is additive on vectors with a common norming
functional. -/
theorem IsNorming.apply_add {ν : FinslerSeminorm E} {φ : E →L[ℝ] ℝ} {v w : E}
    (hv : IsNorming ν φ v) (hw : IsNorming ν φ w) : ν (v + w) = ν v + ν w := by
  rw [← (hv.add hw).2, map_add, hv.2, hw.2]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- A functional norming `v` norms `c v` for `c ≥ 0`: the vectors normed by `φ` form a convex
cone ([Lar19, Remark 4.20]). -/
theorem IsNorming.smul {ν : FinslerSeminorm E} {φ : E →L[ℝ] ℝ} {v : E}
    (hv : IsNorming ν φ v) {c : ℝ} (hc : 0 ≤ c) : IsNorming ν φ (c • v) :=
  ⟨hv.1, by rw [map_smul, ν.smul_eq hc, hv.2, smul_eq_mul]⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- **[Lar19, Remark 4.20]**: the seminorm is additive on a finite family with a common
norming functional `φ ≤ ν`, which norms the sum. -/
theorem IsNorming.sum {ν : FinslerSeminorm E} {φ : E →L[ℝ] ℝ} (hφ : ∀ z, φ z ≤ ν z)
    {ι : Type*} (s : Finset ι) {v : ι → E} (hv : ∀ i ∈ s, IsNorming ν φ (v i)) :
    IsNorming ν φ (∑ i ∈ s, v i) ∧ ν (∑ i ∈ s, v i) = ∑ i ∈ s, ν (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨hφ, by simp [ν.map_zero]⟩, by simp [ν.map_zero]⟩
  | insert a s ha ih =>
    have ha' := hv a (Finset.mem_insert_self a s)
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨ha'.add h1, by rw [ha'.apply_add h1, h2]⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- **[Lar19, Remark 4.20], converse**: if the seminorm is additive on `v`, `w`, a norming
functional of `v + w` norms `v` and `w`. -/
theorem IsNorming.of_add {ν : FinslerSeminorm E} {φ : E →L[ℝ] ℝ} {v w : E}
    (h : IsNorming ν φ (v + w)) (hadd : ν (v + w) = ν v + ν w) :
    IsNorming ν φ v ∧ IsNorming ν φ w := by
  have h2 := h.2
  rw [map_add, hadd] at h2
  have hv := h.1 v
  have hw := h.1 w
  exact ⟨⟨h.1, by linarith⟩, ⟨h.1, by linarith⟩⟩

/-- **[Lar19, Remark 4.20]**: if an `Ad`-invariant seminorm is additive on `v`, `w`, a norming
functional of `v + w` vanishes on `[v, w]`. -/
theorem IsNorming.apply_lie_eq_zero_of_add {ν : FinslerSeminorm E} (hν : IsAdInvariant G ν)
    {φ : E →L[ℝ] ℝ} {v w : E} (h : IsNorming ν φ (v + w)) (hadd : ν (v + w) = ν v + ν w) :
    φ (lieE G v w) = 0 :=
  (h.of_add hadd).2.apply_lie_eq_zero hν v

/-! ### The Gauss lemma ([Lar19, Lemma 4.5]) -/

namespace IsExp

variable {exp : E → G} (h : IsExp E exp)

include h in
/-- The derivative of `r ↦ Ad(exp(r w)) y` is `[w, Ad(exp(r w)) y]`. -/
theorem hasDirDerivAt_AdAction_exp (w y : E) (r : ℝ) :
    HasDirDerivAt (fun s : ℝ ↦ AdAction (exp (s • w), y)) r 1
      (lieE G w (AdAction (exp (r • w), y))) := by
  have hexp := h.continuous
  have hAc : ContinuousAt (fun s : ℝ ↦ exp (s • w)) 0 :=
    (hexp.comp (continuous_id.smul continuous_const)).continuousAt
  have hA : HasDirDerivAt (fun s : ℝ ↦ chartAt E (1 : G) (exp (s • w))) 0 1 w := by
    have := (h.hasLogDerivAt_smul w 0).2
    simpa [h.exp_zero] using this
  have hd := hasDirDerivAt_AdAction_one (G := G) (AdAction (exp (r • w), y)) hAc
    (by simp [h.exp_zero]) hA
  unfold HasDirDerivAt at hd ⊢
  refine hd.congr fun s ↦ ?_
  have e1 : exp ((r + s • (1 : ℝ)) • w) = exp ((0 + s • (1 : ℝ)) • w) * exp (r • w) := by
    rw [zero_add, add_comm, h.map_add_smul]
  have e0 : AdAction (exp ((0 : ℝ) • w), AdAction (exp (r • w), y)) =
      AdAction (exp (r • w), y) := by
    rw [zero_smul, h.exp_zero, AdAction_one]
  dsimp only
  rw [e1, AdAction_mul, e0]

include h in
/-- **The Gauss lemma, first part** ([Lar19, Lemma 4.5(1)]): if `ν` is `Ad`-invariant and `φ` is a
norming functional of `w`, then `φ(e^{r ad w} v) = φ(Ad(exp(r w)) v) = φ(v)` for all `r`. -/
theorem apply_AdAction_exp {ν : FinslerSeminorm E} (hν : IsAdInvariant G ν) {φ : E →L[ℝ] ℝ}
    {w : E} (hφ : IsNorming ν φ w) (v : E) (r : ℝ) : φ (AdAction (exp (r • w), v)) = φ v := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ φ (AdAction (exp (s • w), v))) 0 t := by
    intro t
    have h1 := (show HasDirDerivAt (fun s : ℝ ↦ AdAction (exp (s • w), v)) (0 + t • (1 : ℝ)) 1
      (lieE G w (AdAction (exp (t • w), v))) by
        simpa using h.hasDirDerivAt_AdAction_exp w v t).hasDerivAt_clm φ
    have h0 : φ (lieE G w (AdAction (exp (t • w), v))) = 0 := by
      rw [lieE_swap, map_neg, hφ.apply_lie_eq_zero hν, neg_zero]
    rw [h0] at h1
    simpa using h1
  have := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) r 0
  rw [this, zero_smul, h.exp_zero, AdAction_one]

include h in
/-- **The Gauss lemma** ([Lar19, Lemma 4.5(2)]): if `ν` is `Ad`-invariant and `φ` is a norming
functional of `w`, then `φ(e^{-w} exp_{*w} v) = φ(v)`. The weak integral
`δ(exp)_w v = ∫₀¹ Ad(exp(-s w)) v ds` is evaluated against `φ`. -/
theorem apply_dexp {ν : FinslerSeminorm E} (hν : IsAdInvariant G ν) {φ : E →L[ℝ] ℝ} {w : E}
    (hφ : IsNorming ν φ w) (v : E) : φ (dexp exp w v) = φ v := by
  rw [h.hasWeakIntegral_dexp w v φ]
  simp only [← neg_smul, h.apply_AdAction_exp hν hφ v, intervalIntegral.integral_const, sub_zero,
    one_smul]

include h in
/-- **The chain rule** `δ(exp ∘ c)(t) = δ(exp)_{c(t)}(ċ(t))`. -/
theorem hasLogDerivAt_comp {c : ℝ → E} {c' : E} {t : ℝ} (hcont : ContinuousAt c t)
    (hc : HasDirDerivAt c t 1 c') :
    HasLogDerivAt E (fun s ↦ exp (c s)) (dexp exp (c t) c') t := by
  refine ⟨h.continuous.continuousAt.comp hcont, ?_⟩
  set V := {z : E | (c t, z) ∈ ΓDom E exp}
  have hV : IsOpen V := h.isOpen_ΓDom.preimage (by fun_prop)
  have hg : ContDiffMBOn 1 (fun z ↦ Γ E exp (c t, z)) V :=
    ContDiffMBOn.comp (g := Γ E exp) (f := fun z : E ↦ (c t, z)) hV h.isOpen_ΓDom
      (h.contDiffMBOn_Γ 1) ((contDiffMBOn_const 1 (c t) V).prodMk hV (smoothMBOn_id V 1))
      fun _ hz ↦ hz
  exact hg.hasDirDerivAt_comp hV hc (diag_mem_ΓDom (c t))

include h in
/-- Along a `C¹` lift `c` of a `C¹` curve `γ` on an open set `U`, the left logarithmic derivative of
`γ` is `δ(exp)_{c(t)}(ċ(t))`, and its seminorm is continuous on `U`. -/
theorem hasLogDerivAt_of_lift {γ : ℝ → G} {c : ℝ → E} {U : Set ℝ} (hU : IsOpen U)
    (hc : ContDiffMBOn 1 c U) (hcγ : ∀ t ∈ U, exp (c t) = γ t) {t : ℝ} (ht : t ∈ U) :
    HasLogDerivAt E γ (dexp exp (c t) (dMB c (t, 1))) t := by
  refine HasLogDerivAt.congr_of_eventuallyEq
    (h.hasLogDerivAt_comp (hc.continuousOn.continuousAt (hU.mem_nhds ht)) (hc.2.1 t ht 1)) ?_
  filter_upwards [hU.mem_nhds ht] with s hs
  exact (hcγ s hs).symm

include h in
theorem continuousOn_dexp_lift (ν : FinslerSeminorm E) {c : ℝ → E} {U : Set ℝ}
    (hc : ContDiffMBOn 1 c U) :
    ContinuousOn (fun t ↦ ν (dexp exp (c t) (dMB c (t, 1)))) U := by
  have hcc : ContinuousOn c U := hc.continuousOn
  have hc'c : ContinuousOn (fun t ↦ dMB c (t, 1)) U :=
    (show ContinuousOn (dMB c) (U ×ˢ univ) from hc.2.2).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hd : ContinuousOn (dMB (Γ E exp)) (ΓDom E exp ×ˢ univ) := (h.contDiffMBOn_Γ 1).2.2
  have hmap : ContinuousOn
      (fun t : ℝ ↦ (((c t, c t), ((0 : E), dMB c (t, 1))) : (E × E) × E × E)) U :=
    ((hcc.prodMk hcc).prodMk (continuousOn_const.prodMk hc'c))
  have := hd.comp hmap fun t _ ↦ ⟨diag_mem_ΓDom _, mem_univ _⟩
  exact ν.continuous.comp_continuousOn (by simpa only [Function.comp_def, ← dexp_eq] using this)

include h in
/-- The length of a `C¹` curve with a `C¹` lift `c` on `U ⊇ [a, b]`:
`L(γ|[a, b]) = ∫ₐᵇ |δ(exp)_{c(t)}(ċ(t))| dt`. -/
theorem length_eq_integral_of_lift (ν : FinslerSeminorm E) {γ : ℝ → G} (hγ : IsCkCurve E 1 γ)
    {c : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hc : ContDiffMBOn 1 c U)
    (hcγ : ∀ t ∈ U, exp (c t) = γ t) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ U) :
    (leftFinsler ν).length γ a b = ∫ t in a..b, ν (dexp exp (c t) (dMB c (t, 1))) := by
  simp only [FinslerMetric.length, FinslerLengthStructure.length]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  change ν (leftTriv E (velocity E γ t)) = _
  rw [leftTriv_velocity hγ (h.hasLogDerivAt_of_lift hU hc hcγ (hsub ht))]

/-! ### [Lar19, Lemma 4.7] -/

include h in
/-- **[Lar19, Lemma 4.7], local form**: for an `Ad`-invariant seminorm, a `C¹` curve `γ` in `G` and
a `C¹` lift `c` of `γ` on an open set `U ⊇ [a, b]` (`exp(c(t)) = γ(t)` on `U`),
`|c(b)| - |c(a)| ≤ L(γ|[a, b])`. The proof bounds the right Dini derivative of `t ↦ |c(t)|` by
`|δ(γ)(t)|`, through norming functionals of `c(z)` and the Gauss lemma. -/
theorem sub_le_length_of_lift {ν : FinslerSeminorm E} (hν : IsAdInvariant G ν) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {c : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hc : ContDiffMBOn 1 c U)
    (hcγ : ∀ t ∈ U, exp (c t) = γ t) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ U) :
    ν (c b) - ν (c a) ≤ (leftFinsler ν).length γ a b := by
  set c' : ℝ → E := fun t ↦ dMB c (t, 1)
  have hcd : ∀ t ∈ U, HasDirDerivAt c t 1 (c' t) := fun t ht ↦ hc.2.1 t ht 1
  have hcc : ContinuousOn c U := hc.continuousOn
  have hc'c : ContinuousOn c' U :=
    (show ContinuousOn (dMB c) (U ×ˢ univ) from hc.2.2).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, mem_univ _⟩
  set m : ℝ → ℝ := fun t ↦ ν (dexp exp (c t) (c' t))
  have hm : ContinuousOn m U := h.continuousOn_dexp_lift ν hc
  have hlen : (leftFinsler ν).length γ a b = ∫ t in a..b, m t :=
    h.length_eq_integral_of_lift ν hγ hU hc hcγ hab hsub
  rw [hlen]
  -- the Dini argument
  set f : ℝ → ℝ := fun t ↦ ν (c t)
  set B : ℝ → ℝ := fun t ↦ ν (c a) + ∫ s in a..t, m s
  have hB : ∀ x ∈ Icc a b, HasDerivAt B (m x) x := by
    intro x hx
    refine HasDerivAt.const_add _ (intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_)
    · exact (hm.mono fun t ht ↦ hsub (by
        rw [uIcc_of_le hx.1] at ht; exact ⟨ht.1, ht.2.trans hx.2⟩)).intervalIntegrable
    · exact hm.stronglyMeasurableAtFilter hU x (hsub hx)
    · exact hm.continuousAt (hU.mem_nhds (hsub hx))
  have hf : ContinuousOn f (Icc a b) := ν.continuous.comp_continuousOn (hcc.mono hsub)
  have key := image_le_of_liminf_slope_right_le_deriv_boundary hf (B := B) (B' := m)
    (by simp [f, B]) (fun x hx ↦ (hB x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hB x (Ico_subset_Icc_self hx)).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hab)
  · simp only [f, B] at key
    linarith
  intro x hx r hr
  have hxU : x ∈ U := hsub (Ico_subset_Icc_self hx)
  have hUx : U ∈ 𝓝 x := hU.mem_nhds hxU
  refine Eventually.frequently ?_
  -- the difference quotients converge from the right
  have hτ : Tendsto (fun z : ℝ ↦ z - x) (𝓝[>] x) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.sub continuous_const).tendsto' x 0 (sub_self x)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (sub_pos.mpr hz).ne'
  have hq : Tendsto (fun z ↦ (z - x)⁻¹ • (c z - c x)) (𝓝[>] x) (𝓝 (c' x)) := by
    refine ((hcd x hxU).comp hτ).congr fun z ↦ ?_
    simp [smul_eq_mul, mul_one]
  have hlim : Tendsto (fun z ↦ m z + ν ((z - x)⁻¹ • (c z - c x) - c' z)) (𝓝[>] x)
      (𝓝 (m x + ν 0)) := by
    refine ((hm.continuousAt hUx).tendsto.mono_left nhdsWithin_le_nhds).add ?_
    refine (ν.continuous.tendsto 0).comp ?_
    simpa using hq.sub ((hc'c.continuousAt hUx).tendsto.mono_left nhdsWithin_le_nhds)
  rw [FinslerSeminorm.map_zero, add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hr), self_mem_nhdsWithin,
    nhdsWithin_le_nhds hUx] with z hz hxz hzU
  have hpos : 0 < z - x := sub_pos.mpr hxz
  obtain ⟨φ, hφ⟩ := exists_isNorming ν (c z)
  set q := (z - x)⁻¹ • (c z - c x)
  have hsplit : c z - c x = (z - x) • q := by
    simp only [q, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have h1 : f z - f x ≤ (z - x) * φ q := by
    simp only [f]
    rw [← hφ.2, ← smul_eq_mul, ← map_smul, ← hsplit, map_sub]
    linarith [hφ.1 (c x)]
  have h2 : φ q ≤ m z + ν (q - c' z) := by
    have e : φ q = φ (dexp exp (c z) (c' z)) + φ (q - c' z) := by
      rw [h.apply_dexp hν hφ, ← map_add, add_sub_cancel]
    rw [e]
    exact add_le_add (hφ.1 _) (hφ.1 _)
  rw [slope_def_field, div_lt_iff₀ hpos]
  calc f z - f x ≤ (z - x) * φ q := h1
    _ ≤ (z - x) * (m z + ν (q - c' z)) := mul_le_mul_of_nonneg_left h2 hpos.le
    _ < r * (z - x) := by rw [mul_comm]; exact mul_lt_mul_of_pos_right hz hpos

include h in
/-- **[Lar19, Lemma 4.7]**: for an `Ad`-invariant seminorm and a `C¹` curve `c` in `𝔤`,
`|c(b)| - |c(a)| ≤ L(e^c|[a, b])`. -/
theorem sub_le_length {ν : FinslerSeminorm E} (hν : IsAdInvariant G ν) {c : ℝ → E}
    (hc : ContDiffMBOn 1 c univ) {a b : ℝ} (hab : a ≤ b) :
    ν (c b) - ν (c a) ≤ (leftFinsler ν).length (fun t ↦ exp (c t)) a b :=
  h.sub_le_length_of_lift hν ((isCkCurve_self hc).comp (h.smooth 1)) isOpen_univ hc
    (fun _ _ ↦ rfl) hab (subset_univ _)

end IsExp

end LocallyConvex.LieGroups.MBLieGroup
