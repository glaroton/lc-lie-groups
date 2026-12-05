/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Regular.Basic
public import LocallyConvexLieGroups.LieAlgebra.AdjointAction

/-!
# The product rule for logarithmic derivatives

For curves `γ₁, γ₂` in a Lie group, `δ(γ₁ γ₂) = Ad(γ₂⁻¹) δ(γ₁) + δ(γ₂)` ([GN26, Lemma 5.5.3]).
The proof is a computation in the chart `φ` at the identity: near `t`,
`(γ₁ γ₂)(t)⁻¹ (γ₁ γ₂)(s) = c_g(a(s)) b(s)` with `g = γ₂(t)⁻¹`, `a(s) = γ₁(t)⁻¹ γ₁(s)` and
`b(s) = γ₂(t)⁻¹ γ₂(s)`, two curves through `1`. Since the multiplication of the local group law
has derivative `(u, v) ↦ u + v` at `(1, 1)` and `L(c_g) = Ad(g)`, the derivative is
`Ad(g) a' + b'` (`MBLieGroup.hasDirDerivAt_chart_conj_mul`).

## Main results

* `LocalGroupLaw.dMB_mul_one_one`: `dm((1, 1), (u, v)) = u + v`.
* `MBLieGroup.hasDirDerivAt_chart_conj_mul`: the derivative of `φ(g a(r) g⁻¹ b(r))` for curves
  `a, b` through `1`.
* `MBLieGroup.HasLogDerivAt.mul`: **the product rule** `δ(γ₁ γ₂) = Ad(γ₂⁻¹) δ(γ₁) + δ(γ₂)`.

## References

* [H. Glöckner, K.-H. Neeb, *Infinite-Dimensional Lie Groups*][GN26]
-/

@[expose] public section

open Set Filter Function
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u

namespace LocalGroupLaw

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] (L : LocalGroupLaw E)

/-- **`dm((1, 1), (u, v)) = u + v`**: at the identity, the derivative of the multiplication of a
local group law is the addition. -/
theorem dMB_mul_one_one (u v : E) : dMB L.mul ((L.one, L.one), (u, v)) = u + v := by
  rw [show (u, v) = (u, (0 : E)) + ((0 : E), v) by simp,
    (L.smooth 1).dMB_add L.isOpen_dom L.one_one_mem]
  rw [show dMB L.mul ((L.one, L.one), ((0 : E), v)) = L.xl v L.one from rfl, L.xl_one]
  have hr : dMB L.mul ((L.one, L.one), (u, (0 : E))) = u := by
    rw [show dMB L.mul ((L.one, L.one), (u, (0 : E))) =
        dMB (fun a ↦ L.mul (a, L.one)) (L.one, u) from dMB_slice L.mul L.one u L.one]
    have hO : IsOpen {a | (a, L.one) ∈ L.dom} := L.isOpen_dom.preimage (by fun_prop)
    have hev : (fun a ↦ L.mul (a, L.one)) =ᶠ[𝓝 L.one] fun a ↦ (ContinuousLinearMap.id ℝ E) a :=
      eventuallyEq_of_mem (hO.mem_nhds L.one_one_mem) fun a ha ↦ L.mul_one a ha
    exact (dMB_congr_of_eventuallyEq hev u).trans
      ((ContinuousLinearMap.id ℝ E).hasDirDerivAt _ _).dMB_eq
  rw [hr]

end LocalGroupLaw

namespace MBLieGroup

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

/-- **The derivative of `φ(g a(r) g⁻¹ b(r))`** for curves `a, b` through `1` at `r₀` with
derivatives `a'`, `b'` in the chart `φ` at the identity: `Ad(g) a' + b'`. -/
theorem hasDirDerivAt_chart_conj_mul (g : G) {A B : ℝ → G} {r₀ : ℝ} {a b : E}
    (hAc : ContinuousAt A r₀) (hBc : ContinuousAt B r₀) (hA0 : A r₀ = 1) (hB0 : B r₀ = 1)
    (hA : HasDirDerivAt (fun r ↦ chartAt E (1 : G) (A r)) r₀ 1 a)
    (hB : HasDirDerivAt (fun r ↦ chartAt E (1 : G) (B r)) r₀ 1 b) :
    HasDirDerivAt (fun r ↦ chartAt E (1 : G) (g * A r * g⁻¹ * B r)) r₀ 1
      (AdAction (g, a) + b) := by
  have := isTopologicalGroup E G
  set φ := chartAt E (1 : G)
  set L := localGroupLaw E G
  have hc : IsHom E E (conjHom g) := isHom_conjHom E g
  have h1 : (1 : G) ∈ φ.source := mem_chart_source E (1 : G)
  have hev1 : ∀ᶠ r in 𝓝 r₀, A r ∈ φ.source :=
    hAc.preimage_mem_nhds (by rw [hA0]; exact φ.open_source.mem_nhds h1)
  have hev2 : ∀ᶠ r in 𝓝 r₀, B r ∈ φ.source :=
    hBc.preimage_mem_nhds (by rw [hB0]; exact φ.open_source.mem_nhds h1)
  have hev3 : ∀ᶠ r in 𝓝 r₀, g * A r * g⁻¹ ∈ φ.source := by
    have hcont : ContinuousAt (fun r ↦ g * A r * g⁻¹) r₀ :=
      (continuousAt_const.mul hAc).mul continuousAt_const
    exact hcont.preimage_mem_nhds (by simp [hA0, φ.open_source.mem_nhds h1])
  have hev4 : ∀ᶠ r in 𝓝 r₀, g * A r * g⁻¹ * B r ∈ φ.source := by
    have hcont : ContinuousAt (fun r ↦ g * A r * g⁻¹ * B r) r₀ :=
      ((continuousAt_const.mul hAc).mul continuousAt_const).mul hBc
    exact hcont.preimage_mem_nhds (by simp [hA0, hB0, φ.open_source.mem_nhds h1])
  have hφA0 : φ (A r₀) = φ 1 := by rw [hA0]
  have hcA := (hc.smoothMBOn_localRep 1).hasDirDerivAt_comp hc.isOpen_localRepDom hA
    (by rw [hφA0]; exact IsHom.one_mem_localRepDom)
  rw [show φ (A r₀) = φ 1 from hφA0] at hcA
  have hAd : dMB (IsHom.localRep (E := E) (F := E) (conjHom g)) (φ 1, a) = AdAction (g, a) := rfl
  rw [hAd] at hcA
  have hloc1 : IsHom.localRep (E := E) (F := E) (conjHom g) (φ 1) = L.one := IsHom.localRep_one
  have hφB0 : φ (B r₀) = L.one := by rw [hB0]; rfl
  have hmul := L.hasDirDerivAt_mul_curve (a := IsHom.localRep (E := E) (F := E) (conjHom g) ∘
      fun r ↦ φ (A r)) (b := fun r ↦ φ (B r)) hcA hB (by
        change (IsHom.localRep (E := E) (F := E) (conjHom g) (φ (A r₀)), φ (B r₀)) ∈ L.dom
        rw [hφA0, hloc1, hφB0]; exact L.one_one_mem)
  simp only [Function.comp_apply, hφA0, hloc1, hφB0] at hmul
  rw [L.dMB_mul_one_one] at hmul
  have hev : (fun r ↦ L.mul ((IsHom.localRep (E := E) (F := E) (conjHom g) ∘
      fun r ↦ φ (A r)) r, φ (B r))) =ᶠ[𝓝 r₀] fun r ↦ φ (g * A r * g⁻¹ * B r) := by
    filter_upwards [hev1, hev2, hev3, hev4] with r hr1 hr2 hr3 _
    change φ (φ.symm (φ (conjHom g (φ.symm (φ (A r))))) * φ.symm (φ (B r))) = _
    rw [φ.left_inv hr1, conjHom_apply, φ.left_inv hr3, φ.left_inv hr2]
  exact hmul.congr_of_eventuallyEq hev

/-- **The product rule for logarithmic derivatives** ([GN26, Lemma 5.5.3]):
`δ(γ₁ γ₂)(t) = Ad(γ₂(t)⁻¹) δ(γ₁)(t) + δ(γ₂)(t)`. -/
theorem HasLogDerivAt.mul {γ₁ γ₂ : ℝ → G} {x₁ x₂ : E} {t : ℝ} (h₁ : HasLogDerivAt E γ₁ x₁ t)
    (h₂ : HasLogDerivAt E γ₂ x₂ t) :
    HasLogDerivAt E (fun s ↦ γ₁ s * γ₂ s) (AdAction ((γ₂ t)⁻¹, x₁) + x₂) t := by
  have := isTopologicalGroup E G
  refine ⟨h₁.1.mul h₂.1, ?_⟩
  have hA : ContinuousAt (fun s ↦ (γ₁ t)⁻¹ * γ₁ s) t := continuousAt_const.mul h₁.1
  have hB : ContinuousAt (fun s ↦ (γ₂ t)⁻¹ * γ₂ s) t := continuousAt_const.mul h₂.1
  have h := hasDirDerivAt_chart_conj_mul (γ₂ t)⁻¹ hA hB (inv_mul_cancel _) (inv_mul_cancel _)
    h₁.2 h₂.2
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  change chartAt E (1 : G) ((γ₂ t)⁻¹ * ((γ₁ t)⁻¹ * γ₁ s) * (γ₂ t)⁻¹⁻¹ * ((γ₂ t)⁻¹ * γ₂ s)) =
    chartAt E (1 : G) ((γ₁ t * γ₂ t)⁻¹ * (γ₁ s * γ₂ s))
  congr 1
  group

end MBLieGroup

end LocallyConvex.LieGroups
