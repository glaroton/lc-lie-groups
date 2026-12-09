/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Exponential.Unique
public import LocallyConvexLieGroups.Regular.ProductRule
public import LocallyConvexLieGroups.Metric.LeftInvariant

/-!
# The derivative of the exponential function

Let `exp : 𝔤 → G` be an exponential function. Its **logarithmic derivative** at `x` is the linear
map `δ(exp)_x : y ↦ exp(x)⁻¹ T_x(exp) y`, read in the chart `φ` at the identity:
`δ(exp)_x y = d(z ↦ φ(exp(x)⁻¹ exp(z)))(x) y` (`MBLieGroup.IsExp.dexp`). We prove
([GN26, Theorem 5.6.22])

  `δ(exp)_x y = ∫₀¹ Ad(exp(-s x)) y ds = ∫₀¹ e^{-s ad x} y ds`,

the integral being a **weak integral**: for every continuous linear functional `λ` on `𝔤`,
`λ(δ(exp)_x y) = ∫₀¹ λ(Ad(exp(-s x)) y) ds`. No completeness of `𝔤` is assumed; the integral
exists because it is the logarithmic derivative. In [Lar19, Remark 2.12] the same formula is
written `exp_{*w}(v) = e^w ∫₀¹ Ad_{e^{-s w}} v ds`.

## Main definitions

* `MBLieGroup.IsExp.dexp`: the logarithmic derivative `δ(exp)_x y`.

## Main results

* `MBLieGroup.IsExp.dexp_eq_leftTriv`: `δ(exp)_x y = exp(x)⁻¹ T_x(exp) y`, the left
  trivialization of the tangent vector `T_x(exp) y`.
* `MBLieGroup.IsExp.dexp_add`: **the functional equation**
  `ψ(t + s) = Ad(exp(-s x)) ψ(t) + ψ(s)` for `ψ(t) = δ(exp)_{t x}(t y)`.
* `MBLieGroup.IsExp.hasDirDerivAt_dexp_smul`: `ψ'(s) = Ad(exp(-s x)) y`.
* `MBLieGroup.IsExp.hasWeakIntegral_dexp`: **`δ(exp)_x y = ∫₀¹ Ad(exp(-s x)) y ds`**
  ([GN26, Theorem 5.6.22], [Lar19, Remark 2.12]).

## Implementation notes

We follow the second proof of [GN26, Theorem 5.6.22]. Writing
`a_t(r) = exp(t x)⁻¹ exp(t (x + r y))`, the group law `exp((t + s) v) = exp(t v) exp(s v)` gives
`a_{t+s}(r) = c_g(a_t(r)) a_s(r)` with `g = exp(-s x)`; differentiating in `r` at `0`, where
`a_t(0) = 1`, in the chart at the identity gives the functional equation. Then
`ψ(h) / h = δ(exp)_{h x} y → δ(exp)_0 y = y` gives `ψ'(0) = y`, the functional equation gives
`ψ'(s) = Ad(exp(-s x)) y`, and the fundamental theorem of calculus for weak integrals gives the
formula. The derivative in `r` is the computation behind the product rule for logarithmic
derivatives ([GN26, Lemma 5.5.3]), `MBLieGroup.hasDirDerivAt_chart_conj_mul` in
`Regular/ProductRule.lean`; the product rule itself is not used.

## References

* [H. Glöckner, K.-H. Neeb, *Infinite-Dimensional Lie Groups*][GN26]
* [G. Larotonda, *The metric geometry of infinite dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter Function Bundle
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

namespace IsExp

variable {exp : E → G} (h : IsExp E exp)

/-- `(a, z) ↦ exp(a)⁻¹ exp(z)`. -/
def quotExp (exp : E → G) (q : E × E) : G := (exp q.1)⁻¹ * exp q.2

include h in
theorem smoothMBM_quotExp : SmoothMBM (ModelProd E E) E (quotExp exp) := by
  have h1 : SmoothMBM (ModelProd E E) E (fun q : E × E ↦ (exp q.1)⁻¹) :=
    (smoothMBM_inv (E := E) (G := G)).comp (h.smooth.comp smoothMBM_fst)
  have h2 : SmoothMBM (ModelProd E E) E (fun q : E × E ↦ exp q.2) := h.smooth.comp smoothMBM_snd
  exact (smoothMBM_mul (E := E) (G := G)).comp fun k ↦
    ContMDiffMBOn.prodMk isOpen_univ (h1 k) (h2 k)

variable (E) in
/-- `Γ(a, z) = φ(exp(a)⁻¹ exp(z))`, in the chart `φ` at the identity. -/
def Γ (exp : E → G) (q : E × E) : E := chartAt E (1 : G) (quotExp exp q)

variable (E) in
/-- The open set where `Γ` is a local representative of `quotExp`. -/
def ΓDom (exp : E → G) : Set (E × E) := quotExp exp ⁻¹' (chartAt E (1 : G)).source

include h in
theorem isOpen_ΓDom : IsOpen (ΓDom E exp) :=
  (chartAt E (1 : G)).open_source.preimage
    (continuousOn_univ.mp (h.smoothMBM_quotExp 0).continuousOn)

omit [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [T2Space E] [MBLieGroup E G] in
theorem diag_mem_ΓDom (x : E) : (x, x) ∈ ΓDom E exp := by
  change (exp x)⁻¹ * exp x ∈ (chartAt E (1 : G)).source
  rw [inv_mul_cancel]
  exact mem_chart_source E (1 : G)

include h in
theorem contDiffMBOn_Γ (k : ℕ) : ContDiffMBOn k (Γ E exp) (ΓDom E exp) := by
  have h2 := ContMDiffMBOn.contDiffMBOn_chart isOpen_univ (h.smoothMBM_quotExp k)
    (chart_mem_atlas (ModelProd E E) ((0 : E), (0 : E))) (chart_mem_atlas E (1 : G))
  refine (ContDiffMBOn.congr_of_isOpen ?_ (fun q _ ↦ rfl) h2).mono fun q hq ↦ ?_
  · exact isOpen_chartDomain isOpen_univ (h.smoothMBM_quotExp 0).continuousOn _ _
  · exact ⟨⟨mem_univ _, mem_univ _⟩, mem_univ _, hq⟩

variable (exp) in
/-- **The logarithmic derivative of `exp`**: `δ(exp)_x y = exp(x)⁻¹ T_x(exp) y`, read in the
chart `φ` at the identity: `d(z ↦ φ(exp(x)⁻¹ exp(z)))(x) y`. -/
def dexp (x y : E) : E := dMB (fun z ↦ chartAt E (1 : G) ((exp x)⁻¹ * exp z)) (x, y)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [MBLieGroup E G] in
theorem dexp_eq (x y : E) : dexp exp x y = dMB (Γ E exp) ((x, x), (0, y)) :=
  (dMB_slice₂ (Γ E exp) x x y).symm

include h in
theorem dexp_smul (x : E) (c : ℝ) (y : E) : dexp exp x (c • y) = c • dexp exp x y := by
  rw [dexp_eq, dexp_eq, show ((0 : E), c • y) = c • ((0 : E), y) by simp]
  exact (h.contDiffMBOn_Γ 1).dMB_smul (diag_mem_ΓDom x) c _

include h in
theorem dexp_add_right (x y y' : E) : dexp exp x (y + y') = dexp exp x y + dexp exp x y' := by
  rw [dexp_eq, dexp_eq, dexp_eq, show ((0 : E), y + y') = ((0 : E), y) + ((0 : E), y') by simp]
  exact (h.contDiffMBOn_Γ 1).dMB_add h.isOpen_ΓDom (diag_mem_ΓDom x) _ _

include h in
theorem dexp_zero_right (x : E) : dexp exp x 0 = 0 := by
  simpa using h.dexp_smul x 0 0

include h in
/-- **`δ(exp)_x y = exp(x)⁻¹ T_x(exp) y`**: the logarithmic derivative is the left
trivialization of the tangent vector `T_x(exp) y`. -/
theorem dexp_eq_leftTriv (x y : E) :
    dexp exp x y = leftTriv E (tangentMap E E exp (⟨x, y⟩ : TangentBundle E E)) := by
  set p : TangentBundle E E := ⟨x, y⟩
  have h1 := tangentMap_inv_mul (E := E) (tangentMap E E exp p)
  change tangentMap E E (fun k ↦ (exp x)⁻¹ * k) (tangentMap E E exp p) = _ at h1
  rw [tangentMap_comp (smoothMBM_mul_left (E := E) (exp x)⁻¹ 1) (h.smooth 1)] at h1
  have key : ∀ a : G, a = 1 → (⟨a, (dMB (chartAt E a ∘ ((fun k ↦ (exp x)⁻¹ * k) ∘ exp) ∘
      (chartAt E x).symm) (chartAt E x x, y) : E)⟩ : TangentBundle E G) =
      (⟨1, (dexp exp x y : E)⟩ : TangentBundle E G) := by
    rintro a rfl
    rfl
  rw [show tangentMap E E ((fun k ↦ (exp x)⁻¹ * k) ∘ exp) p =
      (⟨1, (dexp exp x y : E)⟩ : TangentBundle E G) from
    key _ (inv_mul_cancel _)] at h1
  exact TotalSpace.mk_inj.mp h1

/-! ### The functional equation -/

include h in
/-- `ψ(t) = δ(exp)_{t x}(t y)` is the derivative at `r = 0` of `r ↦ φ(a_t(r))`, where
`a_t(r) = exp(t x)⁻¹ exp(t (x + r y))`. -/
theorem hasDirDerivAt_chart_quot (x y : E) (t : ℝ) :
    HasDirDerivAt (fun r : ℝ ↦ chartAt E (1 : G) ((exp (t • x))⁻¹ * exp (t • (x + r • y)))) 0 1
      (dexp exp (t • x) (t • y)) := by
  set V := {z : E | (t • x, z) ∈ ΓDom E exp}
  have hV : IsOpen V := h.isOpen_ΓDom.preimage (by fun_prop)
  have hg : ContDiffMBOn 1 (fun z ↦ Γ E exp (t • x, z)) V :=
    ContDiffMBOn.comp (g := Γ E exp) (f := fun z : E ↦ (t • x, z)) hV h.isOpen_ΓDom
      (h.contDiffMBOn_Γ 1) ((contDiffMBOn_const 1 (t • x) V).prodMk hV (smoothMBOn_id V 1))
      fun _ hz ↦ hz
  have hc := hasDirDerivAt_affine (t • x) (t • y) 0 1
  have hmem : t • x + (0 : ℝ) • (t • y) ∈ V := by simpa [V] using diag_mem_ΓDom (t • x)
  have hd := hg.hasDirDerivAt_comp hV hc hmem
  have hfun : ((fun z ↦ Γ E exp (t • x, z)) ∘ fun r : ℝ ↦ t • x + r • (t • y)) =
      fun r : ℝ ↦ chartAt E (1 : G) ((exp (t • x))⁻¹ * exp (t • (x + r • y))) := by
    funext r
    simp only [Function.comp_apply, Γ, quotExp, smul_add, smul_comm t r y]
  rw [hfun] at hd
  simp only [zero_smul, add_zero, one_smul] at hd
  exact hd

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [T2Space E] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G] in
/-- `a_t(0) = 1`. -/
theorem quot_zero (x y : E) (t : ℝ) :
    (exp (t • x))⁻¹ * exp (t • (x + (0 : ℝ) • y)) = 1 := by
  simp

include h in
/-- **The functional equation** ([GN26, proof of Theorem 5.6.22]): for
`ψ(t) = δ(exp)_{t x}(t y)`, `ψ(t + s) = Ad(exp(-s x)) ψ(t) + ψ(s)`. -/
theorem dexp_add (x y : E) (t s : ℝ) :
    dexp exp ((t + s) • x) ((t + s) • y) =
      AdAction (exp (-(s • x)), dexp exp (t • x) (t • y)) + dexp exp (s • x) (s • y) := by
  have := isTopologicalGroup E G
  set g := exp (-(s • x))
  set A : ℝ → G := fun r ↦ (exp (t • x))⁻¹ * exp (t • (x + r • y))
  set B : ℝ → G := fun r ↦ (exp (s • x))⁻¹ * exp (s • (x + r • y))
  -- the group identity `a_{t+s}(r) = c_g(a_t(r)) a_s(r)`
  have hid : ∀ r : ℝ, (exp ((t + s) • x))⁻¹ * exp ((t + s) • (x + r • y)) =
      g * A r * g⁻¹ * B r := by
    intro r
    simp only [A, B, g]
    rw [h.map_add_smul x t s, h.map_add_smul (x + r • y) t s, h.exp_neg]
    group
  have hexp := h.continuous
  have hAc : Continuous A := by fun_prop
  have hBc : Continuous B := by fun_prop
  have hRHS := hasDirDerivAt_chart_conj_mul g hAc.continuousAt hBc.continuousAt
    (quot_zero x y t) (quot_zero x y s) (h.hasDirDerivAt_chart_quot x y t)
    (h.hasDirDerivAt_chart_quot x y s)
  have hLHS := h.hasDirDerivAt_chart_quot x y (t + s)
  simp only [hid] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-! ### The derivative of `ψ` and the integral formula -/

include h in
omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [MBLieGroup E G] in
/-- `δ(exp)_0 y = y`. -/
theorem dexp_zero (y : E) : dexp exp 0 y = y := by
  have hfun : (fun z ↦ chartAt E (1 : G) ((exp 0)⁻¹ * exp z)) =
      fun z ↦ chartAt E (1 : G) (exp z) := by
    funext z; rw [h.exp_zero, inv_one, one_mul]
  rw [dexp, hfun]
  exact h.dMB_chart y

include h in
/-- **`ψ'(0) = y`**: `ψ(r) / r = δ(exp)_{r x} y → δ(exp)_0 y = y`. -/
theorem hasDirDerivAt_dexp_smul_zero (x y : E) :
    HasDirDerivAt (fun t : ℝ ↦ dexp exp (t • x) (t • y)) 0 1 y := by
  have hcont : ContinuousAt (fun r : ℝ ↦ dexp exp (r • x) y) 0 := by
    have hd : ContinuousOn (dMB (Γ E exp)) (ΓDom E exp ×ˢ univ) := (h.contDiffMBOn_Γ 1).2.2
    have hmap : Continuous fun r : ℝ ↦ (((r • x, r • x), ((0 : E), y)) : (E × E) × E × E) := by
      fun_prop
    have hmem : ∀ r : ℝ, ((r • x, r • x), ((0 : E), y)) ∈ ΓDom E exp ×ˢ univ := fun r ↦
      ⟨diag_mem_ΓDom _, mem_univ _⟩
    have := (hd.comp_continuous hmap hmem).continuousAt (x := 0)
    simpa only [Function.comp_def, ← dexp_eq] using this
  have hlim : Tendsto (fun r : ℝ ↦ dexp exp (r • x) y) (𝓝[≠] 0) (𝓝 y) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa [h.dexp_zero] using this
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
  have hr' : r ≠ 0 := hr
  simp only [zero_smul, zero_add, smul_eq_mul, mul_one]
  rw [h.dexp_smul, h.dexp_zero_right, sub_zero, smul_smul, inv_mul_cancel₀ hr', one_smul]

include h in
/-- **`ψ'(s) = Ad(exp(-s x)) y`** for `ψ(t) = δ(exp)_{t x}(t y)`. -/
theorem hasDirDerivAt_dexp_smul (x y : E) (s : ℝ) :
    HasDirDerivAt (fun t : ℝ ↦ dexp exp (t • x) (t • y)) s 1 (AdAction (exp (-(s • x)), y)) := by
  set g := exp (-(s • x))
  have hAd : Continuous fun w : E ↦ AdAction (g, w) := (isHom_conjHom E g).continuous_lieHom
  have h0 := h.hasDirDerivAt_dexp_smul_zero x y
  have h1 := (hAd.tendsto y).comp h0
  refine h1.congr fun r ↦ ?_
  simp only [Function.comp_apply, zero_add, smul_eq_mul, mul_one]
  rw [show s + r = r + s by ring, h.dexp_add x y r s, add_sub_cancel_right,
    show dexp exp ((0 : ℝ) • x) ((0 : ℝ) • y) = 0 by
      rw [zero_smul, zero_smul, h.dexp_zero_right],
    sub_zero]
  exact (Ad E g).map_smul r⁻¹ _

include h in
/-- **The derivative of the exponential function** ([GN26, Theorem 5.6.22],
[Lar19, Remark 2.12]): `δ(exp)_x y = ∫₀¹ Ad(exp(-s x)) y ds`, as a weak integral. No
completeness of `𝔤` is needed. -/
theorem hasWeakIntegral_dexp (x y : E) :
    HasWeakIntegral (fun s : ℝ ↦ AdAction (exp (-(s • x)), y)) 0 1 (dexp exp x y) := by
  have hcont : Continuous fun s : ℝ ↦ AdAction (exp (-(s • x)), y) := by
    have hp : Continuous fun s : ℝ ↦ (exp (-(s • x)), y) :=
      (h.continuous.comp (by fun_prop)).prodMk continuous_const
    exact continuous_AdAction.comp hp
  have := hasWeakIntegral_sub_of_hasDirDerivAt (a := 0) (b := 1)
    (fun s _ ↦ h.hasDirDerivAt_dexp_smul x y s) hcont.continuousOn
  simpa [h.dexp_zero_right] using this

end IsExp

end LocallyConvex.LieGroups.MBLieGroup
