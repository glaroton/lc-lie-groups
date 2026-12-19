/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.NullQuotient

/-!
# Normal subgroups ([Lar19, §4.3])

Let `K` be a Lie group with an exponential ball `B_R` for an `Ad`-invariant reversible seminorm
`ν` on `𝔨 = L(K)`, on which `log` is a chart. Let `H ⊆ K` be a subgroup and `𝔥 ⊆ 𝔨` a closed
subspace such that `exp(B_R ∩ 𝔥) = exp(B_R) ∩ H` ([Lar19, (4.3)]) and Neeb's condition
`𝔥 ⊆ κ(x)(𝔥)` holds for `|x| < R`, where `κ(x) = δ(exp)_x`.

## Main results

* `IsExpBall.log_exp_mul_exp_sub_mem_of_path`: **[Lar19, Lemma 4.34]**, if `e^v e^{t w}` stays in
  `V_R` for `t ∈ [0, 1]` and `w ∈ 𝔥`, then `log(e^v e^w) - v ∈ 𝔥`.
* `IsExpBall.iInf_dist_exp_mul_eq`: the first half of **[Lar19, Theorem 4.35]**, for `|v| < R/2`,
  `d(e^v H, 1) = inf_{h ∈ H} d(1, e^v h) = inf{|v - z| : z ∈ 𝔥}`.
* `dist_map_eq_iInf`: **[Lar19, Theorem 3.26] for normal subgroups**: if `π : K → K₀` is a
  surjective morphism of Lie groups, `L(π)` is surjective, `K₀` carries the quotient seminorm
  `|L(π) v|₀ = inf{|v - z| : L(π) z = 0}` and an exponential ball of some radius, then
  `d₀(π g, π h) = inf_{k ∈ ker π} d(g, h k)`.
* `dist_exp_map_eq`: **[Lar19, Theorem 4.35]**, for `|v| < R/2`,
  `d₀(1, exp₀(L(π) v)) = inf_{k ∈ ker π} d(1, e^v k) = |L(π) v|₀`, and the segment
  `t ↦ exp₀(t L(π) v)` on `[0, 1]` is short.

## Implementation notes

* **`K₀ = K/H` is given, not constructed.** As in [Lar19, Theorem 4.35], the quotient is assumed to
  be a Lie group: here a Lie group `K₀` with a surjective morphism `π : K → K₀`, `H = ker π`,
  `𝔥 = ker L(π)`. The construction of the Lie group structure on `K/H` from the hypotheses on `H`
  ([Lar19, Lemma 4.33], [Nee06, Theorem IV.3.5]) is formalized only for `H = K_μ`
  (`Metric.NullQuotient`). With `H = ker π`, one half of [Lar19, (4.3)] is automatic:
  `π(e^z) = exp₀(L(π) z) = 1` for `z ∈ 𝔥`.
* **The exponential ball of `K₀`.** The paper observes that the minimality results of [Lar19,
  §4.1] apply to `K₀` for some radius; we assume an exponential ball of `K₀` of some radius `R₀`.
  It is only used to approximate the distance of `K₀` by polygonal paths
  ([Lar19, Corollary 4.13]); the radius `R/2` of the theorem does not depend on `R₀`.
* **The quotient distance without lifting curves.** [Lar19, Theorem 4.35] uses
  [Lar19, Theorem 3.26], whose proof lifts curves of `K₀` to `K`, through local sections of `π`,
  which need not exist when `𝔥` is not complemented. As in `Metric.NullQuotient`, we lift
  polygonal paths vertex by vertex instead.
* **The path of [Lar19, Lemma 4.34].** The proof needs `e^v e^{t w} ∈ V_R` for `t ∈ [0, 1]`; in
  [Lar19, Theorem 4.35] this holds because `e^v e^{t w}` is at distance `< R` from `1`, using
  both `e^v e^{t w}` and `e^{z} e^{-(1 - t) w}` with `e^z = e^v e^w`.
* **Neeb's condition** is only used as the inclusion `𝔥 ⊆ κ(x)(𝔥)` on `B_R`.
-/

@[expose] public section

open Set Filter Function
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

universe u

namespace LocallyConvex.LieGroups

namespace MBLieGroup

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  {ν : FinslerSeminorm E} {exp : E → G} {log : G → E} {R : ℝ}

namespace IsExpBall

variable (hB : IsExpBall E ν exp log R)

include hB in
/-- **[Lar19, Lemma 4.34]**: if `log` is a chart, `𝔥 ⊆ κ(x)(𝔥)` on `B_R`, `w ∈ 𝔥` and
`e^v e^{t w}` stays in `V_R` for `t ∈ [0, 1]`, then `log(e^v e^w) - v ∈ 𝔥`. The lift
`Γ_t = log(e^v e^{t w})` satisfies `κ(Γ_t)(Γ̇_t) = w`, so `Γ̇_t ∈ 𝔥`. -/
theorem log_exp_mul_exp_sub_mem_of_path (hexp : IsExp E exp) {ψ : OpenPartialHomeomorph G E}
    (hψ : IsLogChart ν exp log R ψ) {𝔥 : Submodule ℝ E} (h𝔥 : IsClosed (𝔥 : Set E))
    (hN : ∀ x, ν x < R → ∀ n ∈ 𝔥, ∃ y ∈ 𝔥, IsExp.dexp exp x y = n) {v w : E} (hv : ν v < R)
    (hw : w ∈ 𝔥) (hpath : ∀ t ∈ Icc (0 : ℝ) 1, exp v * exp (t • w) ∈ exp '' {u | ν u < R}) :
    log (exp v * exp w) - v ∈ 𝔥 := by
  have := isTopologicalGroup E G
  set γ : ℝ → G := fun t ↦ exp v * exp (t • w)
  have hγ : IsCkCurve E 1 γ :=
    ((isCkCurve_self (by simpa using contDiffMBOn_affine (0 : E) w)).comp (hexp.smooth 1)).comp
      (smoothMBM_mul_left (E := E) (exp v) 1)
  set O := γ ⁻¹' (exp '' {u | ν u < R})
  have hO : IsOpen O := hB.isOpen.preimage hγ.1
  set Γ : ℝ → E := fun t ↦ log (γ t)
  have hΓ : ContDiffMBOn 1 Γ O := hB.lift γ hγ
  have hΓd : ∀ t ∈ O, HasDirDerivAt Γ t 1 (dMB Γ (t, 1)) := fun t ht ↦ hΓ.hasDirDerivAt ht 1
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, dMB Γ (t, 1) ∈ 𝔥 := by
    intro t ht
    have htO : t ∈ O := hpath t ht
    have h1 := hexp.hasLogDerivAt_comp (c := Γ)
      (hΓ.continuousOn.continuousAt (hO.mem_nhds htO)) (hΓd t htO)
    have hev : γ =ᶠ[𝓝 t] fun s ↦ exp (Γ s) :=
      eventually_of_mem (hO.mem_nhds htO) fun s hs ↦ (hB.exp_log hs).symm
    have h1' := h1.congr_of_eventuallyEq hev
    have h2 : HasLogDerivAt E γ w t := (hexp.hasLogDerivAt_smul w t).mul_left (exp v)
    have heq := h1'.unique h2
    obtain ⟨y, hy, hyw⟩ := hN (Γ t) (hB.log_lt htO) w hw
    rw [hB.dexp_injective hexp hψ (hB.log_lt htO) (heq.trans hyw.symm)]
    exact hy
  have hsub := sub_mem_of_hasDirDerivAt (f := Γ) (z := 0) (w := 1)
    (D := fun s ↦ dMB Γ (s, 1)) (fun s hs ↦ by simpa using hΓd s (hpath s hs))
    ((show ContinuousOn (dMB Γ) (O ×ˢ univ) from hΓ.2.2).comp
      (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hpath s hs, mem_univ _⟩)
    𝔥.convex h𝔥 hderiv
  have hv0 : ν v < R := hv
  have h0 : Γ 0 = v := by
    change log (exp v * exp ((0 : ℝ) • w)) = v
    rw [zero_smul, hexp.exp_zero, mul_one, hB.log_exp v hv0]
  have h1 : Γ 1 = log (exp v * exp w) := by
    change log (exp v * exp ((1 : ℝ) • w)) = _
    rw [one_smul]
  simpa [h0, h1] using hsub

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- The infimum `inf{|v - z| : z ∈ 𝔥}` is at most `|v - z|`. -/
theorem ciInf_le_sub (𝔥 : Submodule ℝ E) (v : E) (z : 𝔥) : ⨅ y : 𝔥, ν (v - y) ≤ ν (v - z) :=
  ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact ν.nonneg _⟩ z

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] in
theorem iInf_sub_nonneg (𝔥 : Submodule ℝ E) (v : E) : 0 ≤ ⨅ y : 𝔥, ν (v - y) :=
  le_ciInf fun _ ↦ ν.nonneg _

include hB in
/-- **[Lar19, Theorem 4.35], distance to a coset**: if `log` is a chart on `B_R`,
`exp(B_R ∩ 𝔥) = exp(B_R) ∩ H` and `𝔥 ⊆ κ(x)(𝔥)` on `B_R`, then for `|v| < R/2`,
`inf_{h ∈ H} d(1, e^v h) = inf{|v - z| : z ∈ 𝔥}`. -/
theorem iInf_dist_exp_mul_eq (hexp : IsExp E exp) (hν : IsAdInvariant G ν)
    (hrev : ν.IsReversible) {ψ : OpenPartialHomeomorph G E} (hψ : IsLogChart ν exp log R ψ)
    (H : Subgroup G) {𝔥 : Submodule ℝ E} (h𝔥 : IsClosed (𝔥 : Set E))
    (hN : ∀ x, ν x < R → ∀ n ∈ 𝔥, ∃ y ∈ 𝔥, IsExp.dexp exp x y = n)
    (hexpH : ∀ z ∈ 𝔥, ν z < R → exp z ∈ H) (hHexp : ∀ w, ν w < R → exp w ∈ H → w ∈ 𝔥)
    {v : E} (hv : ν v < R / 2) :
    ⨅ k : H, (leftFinsler ν).dist 1 (exp v * k) = ENNReal.ofReal (⨅ z : 𝔥, ν (v - z)) := by
  have hrevv : ∀ x, ν (-x) = ν x := fun x ↦ hrev x
  have hm0 := iInf_sub_nonneg (ν := ν) 𝔥 v
  have hmv : ⨅ z : 𝔥, ν (v - z) ≤ ν v := by
    simpa using ciInf_le_sub (ν := ν) 𝔥 v 0
  have hd2 : ∀ a b : E, (leftFinsler ν).dist 1 (exp a * exp b) ≤ ENNReal.ofReal (ν a + ν b) :=
    fun a b ↦ by simpa using hexp.dist_one_prod_le hν [a, b]
  refine le_antisymm ?_ ?_
  · -- `k = e^{-z}`
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set m := ⨅ z : 𝔥, ν (v - z)
    have hδ : 0 < min (ε : ℝ) (R / 2 - ν v) := lt_min hε (by linarith)
    obtain ⟨⟨z, hz⟩, hzlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right m hδ)
    have hzR : ν z < R := by
      have h1 : ν z ≤ ν (z - v) + ν v := by simpa using ν.add_le (z - v) v
      have h2 : ν (z - v) = ν (v - z) := by rw [← neg_sub, hrevv]
      have := min_le_right (ε : ℝ) (R / 2 - ν v)
      linarith
    have hk : exp (-z) ∈ H := hexpH (-z) (𝔥.neg_mem hz) (by rwa [hrevv])
    refine (iInf_le _ ⟨exp (-z), hk⟩).trans ?_
    change (leftFinsler ν).dist 1 (exp v * exp (-z)) ≤ _
    rw [← dist_mul_left ν (exp (-v)) 1 (exp v * exp (-z)), mul_one, ← mul_assoc, hexp.exp_neg,
      inv_mul_cancel, one_mul, ← hexp.exp_neg]
    refine (hexp.dist_exp_le_of_isAdInvariant hν (-v) (-z)).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hm0 ε.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show -z - -v = v - z by abel]
    exact hzlt.le.trans (add_le_add le_rfl (min_le_left _ _))
  · refine le_iInf fun ⟨k, hk⟩ ↦ ?_
    change ENNReal.ofReal _ ≤ (leftFinsler ν).dist 1 (exp v * k)
    by_cases hfar : ENNReal.ofReal (R / 2) ≤ (leftFinsler ν).dist 1 (exp v * k)
    · exact (ENNReal.ofReal_le_ofReal (hmv.trans hv.le)).trans hfar
    push Not at hfar
    have hR2 : R / 2 < R := by linarith [hB.pos]
    -- `e^v k = e^w`
    have hgV : exp v * k ∈ exp '' {u | ν u < R} := hB.mem_of_dist_lt hexp hν
      (hfar.trans_le (ENNReal.ofReal_le_ofReal hR2.le))
    set w := log (exp v * k)
    have hw : exp w = exp v * k := hB.exp_log hgV
    have hwR : ν w < R := hB.log_lt hgV
    have hdw : (leftFinsler ν).dist 1 (exp v * k) = ENNReal.ofReal (ν w) := by
      rw [← hw]; exact hB.dist_exp hexp hν hwR
    have hw2 : ν w < R / 2 := by
      rw [hdw] at hfar
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hB.pos])).1 hfar
    -- `k = e^u` with `u ∈ 𝔥`
    have hkv : k = exp (-v) * exp w := by rw [hw, hexp.exp_neg, inv_mul_cancel_left]
    have hdk : (leftFinsler ν).dist 1 k ≤ ENNReal.ofReal (ν v + ν w) := by
      rw [hkv]; simpa [hrevv] using hd2 (-v) w
    have hkV : k ∈ exp '' {u | ν u < R} := hB.mem_of_dist_lt hexp hν
      (hdk.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hB.pos).2 (by linarith)))
    set u := log k
    have hu : exp u = k := hB.exp_log hkV
    have huR : ν u < R := hB.log_lt hkV
    have hu𝔥 : u ∈ 𝔥 := hHexp u huR (by rw [hu]; exact hk)
    have huvw : ν u ≤ ν v + ν w := by
      have := hdk
      rw [← hu, hB.dist_exp hexp hν huR] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith [ν.nonneg v, ν.nonneg w])).1 this
    -- the path `e^v e^{t u}` stays in `V_R`
    have hpath : ∀ t ∈ Icc (0 : ℝ) 1, exp v * exp (t • u) ∈ exp '' {x | ν x < R} := by
      rintro t ⟨ht0, ht1⟩
      refine hB.mem_of_dist_lt hexp hν ?_
      have hu0 := ν.nonneg u
      rcases le_total t (1 / 2) with ht | ht
      · refine (hd2 v (t • u)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hB.pos).2 ?_)
        rw [ν.smul_eq ht0 u]
        nlinarith
      · have he : exp v * exp (t • u) = exp w * exp (-((1 - t) • u)) := by
          rw [hw, ← hu, ← neg_smul, mul_assoc]
          congr 1
          rw [show exp u * exp (-(1 - t) • u) = exp ((1 : ℝ) • u) * exp (-(1 - t) • u) by
            rw [one_smul], ← hexp.map_add_smul]
          congr 1; ring_nf
        rw [he]
        refine (hd2 w _).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hB.pos).2 ?_)
        rw [hrevv, ν.smul_eq (by linarith : (0:ℝ) ≤ 1 - t) u]
        nlinarith
    have hsub := hB.log_exp_mul_exp_sub_mem_of_path hexp hψ h𝔥 hN (by linarith) hu𝔥 hpath
    rw [hu, ← hw, hB.log_exp w hwR] at hsub
    have hz : v - w ∈ 𝔥 := by simpa using 𝔥.neg_mem hsub
    rw [hdw]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using ciInf_le_sub (ν := ν) 𝔥 v ⟨v - w, hz⟩

end IsExpBall

/-! ### The quotient group -/

variable {F : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {K₀ : Type*} [Group K₀] [TopologicalSpace K₀] [ChartedSpace F K₀] [MBLieGroup F K₀]
  {π : G →* K₀} (hπ : IsHom E F π)

/-- `L(π)` as a linear map `E → F`. -/
def lieMap : E →ₗ[ℝ] F := (hπ.lieHom : LieAlg E G →ₗ[ℝ] LieAlg F K₀)

theorem lieMap_apply (v : E) : lieMap hπ v = hπ.lieHom v := rfl

theorem continuous_lieMap : Continuous (lieMap hπ) := hπ.continuous_lieHom

/-- The kernel `ker L(π)` of the Lie algebra morphism of `π`, as a subspace of `E`. -/
def kerLie : Submodule ℝ E := LinearMap.ker (lieMap hπ)

theorem mem_kerLie {z : E} : z ∈ kerLie hπ ↔ lieMap hπ z = 0 := Iff.rfl

theorem isClosed_kerLie : IsClosed (kerLie hπ : Set E) :=
  isClosed_eq (continuous_lieMap hπ) continuous_const

/-- **Naturality of `Ad`**: `Ad(π g) L(π) v = L(π) Ad(g) v`. -/
theorem Ad_map (g : G) (v : E) :
    (Ad F (π g) (lieMap hπ v) : F) = lieMap hπ (Ad E g v : E) := by
  have hc : (conjHom (π g)).comp π = π.comp (conjHom g) := by
    ext x; simp
  have h1 := IsHom.lieHom_comp (isHom_conjHom E g) hπ
  have h2 := IsHom.lieHom_comp hπ (isHom_conjHom F (π g))
  have h3 : ((isHom_conjHom F (π g)).comp hπ).lieHom = (hπ.comp (isHom_conjHom E g)).lieHom := by
    have : ∀ (φ ψ : G →* K₀) (hφ : IsHom E F φ) (hψ : IsHom E F ψ), φ = ψ →
        hφ.lieHom = hψ.lieHom := by
      rintro φ _ hφ hψ rfl; rfl
    exact this _ _ _ _ hc
  exact congrArg (fun f ↦ f v) (h2.symm.trans (h3.trans h1))

variable {exp₀ : F → K₀} {ν₀ : FinslerSeminorm F}

/-- `ν₀` is the **quotient seminorm** of `ν` through `L(π)`: `|L(π) v|₀ = inf{|v - z| : z ∈ 𝔥}`
with `𝔥 = ker L(π)` ([Lar19, Definition 3.17]). -/
def IsQuotSeminorm (ν : FinslerSeminorm E) (ν₀ : FinslerSeminorm F) : Prop :=
  ∀ v : E, ν₀ (lieMap hπ v) = ⨅ z : kerLie hπ, ν (v - z)

variable {hπ}

theorem IsQuotSeminorm.le (hq : IsQuotSeminorm hπ ν ν₀) (v : E) : ν₀ (lieMap hπ v) ≤ ν v := by
  rw [hq]; simpa using IsExpBall.ciInf_le_sub (ν := ν) (kerLie hπ) v 0

/-- Lifts with almost the same seminorm. -/
theorem IsQuotSeminorm.exists_lift (hq : IsQuotSeminorm hπ ν ν₀)
    (hL : Surjective (lieMap hπ)) (ξ : F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : E, lieMap hπ v = ξ ∧ ν v < ν₀ ξ + δ := by
  obtain ⟨v, rfl⟩ := hL ξ
  rw [hq]
  obtain ⟨⟨z, hz⟩, hlt⟩ :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ z : kerLie hπ, ν (v - z)) hδ)
  refine ⟨v - z, ?_, hlt⟩
  rw [map_sub, (mem_kerLie hπ).1 hz, sub_zero]

theorem IsQuotSeminorm.exists_lift_list (hq : IsQuotSeminorm hπ ν ν₀)
    (hL : Surjective (lieMap hπ)) : ∀ (l₀ : List F) {δ : ℝ}, 0 < δ →
    ∃ l : List E, l.map (lieMap hπ) = l₀ ∧ (l.map ν).sum ≤ (l₀.map ν₀).sum + δ
  | [], δ, hδ => ⟨[], rfl, by simpa using hδ.le⟩
  | ξ :: l₀, δ, hδ => by
    obtain ⟨l, hl, hs⟩ := hq.exists_lift_list hL l₀ (half_pos hδ)
    obtain ⟨v, hv, hvs⟩ := hq.exists_lift hL ξ (half_pos hδ)
    refine ⟨v :: l, by simp [hv, hl], ?_⟩
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- **The quotient seminorm is `Ad`-invariant** when `ν` is. -/
theorem IsQuotSeminorm.isAdInvariant (hq : IsQuotSeminorm hπ ν ν₀)
    (hL : Surjective (lieMap hπ)) (hν : IsAdInvariant G ν) (hπs : Surjective π) :
    IsAdInvariant K₀ ν₀ := by
  have hle : ∀ (g : G) (ξ : F), ν₀ (Ad F (π g) ξ : F) ≤ ν₀ ξ := by
    intro g ξ
    obtain ⟨v, rfl⟩ := hL ξ
    rw [Ad_map hπ g v, hq (Ad E g v : E), hq v]
    refine le_ciInf fun ⟨z, hz⟩ ↦ ?_
    have hz' : lieMap hπ (Ad E g z : E) = 0 := by
      rw [← Ad_map hπ g z, (mem_kerLie hπ).1 hz]
      exact map_zero _
    refine (IsExpBall.ciInf_le_sub (ν := ν) (kerLie hπ) _ ⟨(Ad E g z : E), hz'⟩).trans_eq ?_
    have hs : (Ad E g v : E) - (Ad E g z : E) = (Ad E g (v - z) : E) :=
      ((Ad E g).map_sub v z).symm
    change ν ((Ad E g v : E) - (Ad E g z : E)) = ν (v - z)
    rw [hs]
    exact hν g (v - z)
  intro q ξ
  obtain ⟨g, rfl⟩ := hπs q
  refine le_antisymm (hle g ξ) ?_
  have h : ((Ad F (π g⁻¹)).comp (Ad F (π g)) ξ : F) = ξ := by
    rw [← Ad_mul, ← map_mul, inv_mul_cancel, map_one, Ad_one]; rfl
  have := hle g⁻¹ (Ad F (π g) ξ)
  rwa [show (Ad F (π g⁻¹) (Ad F (π g) ξ) : F) = ξ from h] at this

variable {log₀ : K₀ → F} {R₀ : ℝ}

/-- **`π` does not increase distances**: `d₀(1, π g) ≤ d(1, g)`. A polygonal path of exponentials
in `K` is mapped to one in `K₀` with shorter sides. -/
theorem IsQuotSeminorm.dist_map_le (hq : IsQuotSeminorm hπ ν ν₀) (hL : Surjective (lieMap hπ))
    (hν : IsAdInvariant G ν) (hπs : Surjective π) (hB : IsExpBall E ν exp log R)
    (hexp : IsExp E exp) (hexp₀ : IsExp F exp₀) (g : G) :
    (leftFinsler ν₀).dist 1 (π g) ≤ (leftFinsler ν).dist 1 g := by
  have hν₀ := hq.isAdInvariant hL hν hπs
  change _ ≤ ⨅ L : {L : ℝ // (leftFinsler ν).toFinslerLengthStructure.Reach 1 g L},
    ENNReal.ofReal L.1
  refine le_iInf fun L ↦ ?_
  obtain ⟨l, -, hl, hsum⟩ := hB.exists_polygonal_of_reach hexp hν L.2
  rw [one_mul] at hl
  have hmap : π g = ((l.map (lieMap hπ)).map exp₀).prod := by
    rw [← hl, map_list_prod, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun v _ ↦ hexp.map_hom hexp₀ hπ v
  rw [hmap]
  refine (hexp₀.dist_one_prod_le hν₀ _).trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ hsum
  rw [List.map_map]
  exact List.sum_le_sum fun v _ ↦ hq.le v

/-- **Lifting polygonal paths**: `inf_{k ∈ ker π} d(1, g k) ≤ d₀(1, π g)`. A polygonal path of
exponentials `e^{ξ₁} ⋯ e^{ξₙ}` in `K₀` lifts to `e^{v₁} ⋯ e^{vₙ}` in `K`, with `L(π) vᵢ = ξᵢ`
and `|vᵢ|` close to `|ξᵢ|₀`, ending in `g ker π`. -/
theorem IsQuotSeminorm.iInf_dist_le (hq : IsQuotSeminorm hπ ν ν₀)
    (hL : Surjective (lieMap hπ)) (hν : IsAdInvariant G ν) (hπs : Surjective π)
    (hexp : IsExp E exp) (hexp₀ : IsExp F exp₀) (hB₀ : IsExpBall F ν₀ exp₀ log₀ R₀) (g : G) :
    ⨅ k : π.ker, (leftFinsler ν).dist 1 (g * k) ≤ (leftFinsler ν₀).dist 1 (π g) := by
  have hν₀ := hq.isAdInvariant hL hν hπs
  change _ ≤ ⨅ L : {L : ℝ // (leftFinsler ν₀).toFinslerLengthStructure.Reach 1 (π g) L},
    ENNReal.ofReal L.1
  refine le_iInf fun L ↦ ?_
  obtain ⟨l₀, -, hl₀, hsum⟩ := hB₀.exists_polygonal_of_reach hexp₀ hν₀ L.2
  rw [one_mul] at hl₀
  have hL0 : 0 ≤ L.1 := (List.sum_nonneg fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact ν₀.nonneg y).trans hsum
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨l, hl, hls⟩ := hq.exists_lift_list hL l₀ (δ := (ε : ℝ)) (by exact_mod_cast hε)
  have hg' : π (l.map exp).prod = π g := by
    rw [← hl₀, ← hl, map_list_prod, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun v _ ↦ hexp.map_hom hexp₀ hπ v
  have hk : g⁻¹ * (l.map exp).prod ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg', inv_mul_cancel]
  refine (iInf_le _ ⟨_, hk⟩).trans ?_
  change (leftFinsler ν).dist 1 (g * (g⁻¹ * (l.map exp).prod)) ≤ _
  rw [mul_inv_cancel_left]
  refine (hexp.dist_one_prod_le hν l).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hL0 ε.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (hls.trans (add_le_add_left hsum _))

/-- **[Lar19, Theorem 3.26] for normal subgroups**: the quotient seminorm induces the quotient
distance, `d₀(π g, π h) = inf_{k ∈ ker π} d(g, h k)`. -/
theorem IsQuotSeminorm.dist_map_eq_iInf (hq : IsQuotSeminorm hπ ν ν₀)
    (hL : Surjective (lieMap hπ)) (hν : IsAdInvariant G ν) (hπs : Surjective π)
    (hB : IsExpBall E ν exp log R) (hexp : IsExp E exp) (hexp₀ : IsExp F exp₀)
    (hB₀ : IsExpBall F ν₀ exp₀ log₀ R₀) (g h : G) :
    (leftFinsler ν₀).dist (π g) (π h) = ⨅ k : π.ker, (leftFinsler ν).dist g (h * k) := by
  have e1 : (leftFinsler ν₀).dist (π g) (π h) = (leftFinsler ν₀).dist 1 (π (g⁻¹ * h)) := by
    rw [← dist_mul_left ν₀ (π g)⁻¹ (π g) (π h), inv_mul_cancel, map_mul, map_inv]
  have e2 : ∀ k : π.ker, (leftFinsler ν).dist g (h * k) =
      (leftFinsler ν).dist 1 (g⁻¹ * h * k) := fun k ↦ by
    rw [← dist_mul_left ν g⁻¹ g (h * k), inv_mul_cancel, mul_assoc]
  rw [e1, iInf_congr e2]
  refine le_antisymm (le_iInf fun k ↦ ?_) (hq.iInf_dist_le hL hν hπs hexp hexp₀ hB₀ (g⁻¹ * h))
  have : π (g⁻¹ * h * k) = π (g⁻¹ * h) := by
    rw [map_mul, MonoidHom.mem_ker.1 k.2, mul_one]
  rw [← this]
  exact hq.dist_map_le hL hν hπs hB hexp hexp₀ _

/-- **[Lar19, Theorem 4.35]**: let `π : K → K₀` be a surjective morphism of Lie groups, with
`L(π)` surjective, `K₀` carrying the quotient seminorm `|·|₀` and an exponential ball of some
radius. Assume that `log` is a chart on `B_R`, `exp(B_R) ∩ ker π ⊆ exp(B_R ∩ ker L(π))`
(the nontrivial half of [Lar19, (4.3)]), and Neeb's condition `ker L(π) ⊆ κ(x)(ker L(π))` on
`B_R`. Then for `|v| < R/2`,
`d₀(1, exp₀(L(π) v)) = inf_{k ∈ ker π} d(1, e^v k) = |L(π) v|₀`,
and the segment `t ↦ exp₀(t L(π) v) = π(e^{t v})` on `[0, 1]` has length `|L(π) v|₀`, so it is
short. -/
theorem IsQuotSeminorm.dist_exp_map_eq (hq : IsQuotSeminorm hπ ν ν₀)
    (hL : Surjective (lieMap hπ)) (hν : IsAdInvariant G ν) (hπs : Surjective π)
    (hB : IsExpBall E ν exp log R) (hexp : IsExp E exp) (hrev : ν.IsReversible)
    {ψ : OpenPartialHomeomorph G E} (hψ : IsLogChart ν exp log R ψ) (hexp₀ : IsExp F exp₀)
    (hB₀ : IsExpBall F ν₀ exp₀ log₀ R₀)
    (h43 : ∀ w, ν w < R → π (exp w) = 1 → w ∈ kerLie hπ)
    (hN : ∀ x, ν x < R → ∀ n ∈ kerLie hπ, ∃ y ∈ kerLie hπ, IsExp.dexp exp x y = n)
    {v : E} (hv : ν v < R / 2) :
    (leftFinsler ν₀).dist 1 (exp₀ (lieMap hπ v)) =
        ⨅ k : π.ker, (leftFinsler ν).dist 1 (exp v * k) ∧
      ⨅ k : π.ker, (leftFinsler ν).dist 1 (exp v * k) =
        ENNReal.ofReal (ν₀ (lieMap hπ v)) ∧
      (leftFinsler ν₀).length (fun t : ℝ ↦ exp₀ (t • lieMap hπ v)) 0 1 = ν₀ (lieMap hπ v) := by
  refine ⟨?_, ?_, ?_⟩
  · have := hq.dist_map_eq_iInf hL hν hπs hB hexp hexp₀ hB₀ 1 (exp v)
    rwa [map_one, hexp.map_hom hexp₀ hπ v] at this
  · rw [hq v]
    refine hB.iInf_dist_exp_mul_eq hexp hν hrev hψ π.ker (isClosed_kerLie hπ) hN
      (fun z hz _ ↦ ?_) (fun w hw hk ↦ h43 w hw hk) hv
    rw [MonoidHom.mem_ker, hexp.map_hom hexp₀ hπ z]
    change exp₀ (lieMap hπ z) = 1
    rw [(mem_kerLie hπ).1 hz, hexp₀.exp_zero]
  · have hseg : IsCkCurve F 1 (fun t : ℝ ↦ exp₀ (t • lieMap hπ v)) :=
      (isCkCurve_self (by simpa using contDiffMBOn_affine (0 : F) (lieMap hπ v))).comp
        (hexp₀.smooth 1)
    have hlen := length_eq_integral ν₀ hseg (fun t ↦ hexp₀.hasLogDerivAt_smul (lieMap hπ v) t) 0 1
    simpa using hlen

end MBLieGroup

end LocallyConvex.LieGroups

end
