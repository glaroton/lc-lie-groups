/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.BiInvariant

/-!
# Local minimality of one-parameter groups ([Lar19, §4.1])

Let `ν` be an `Ad`-invariant Finsler seminorm on `𝔤 = L(G)` and `exp` an exponential function of
`G`. Suppose that `exp` is a chart on the ball `B_R = {ν < R}` in the sense of [Lar19, Def. 4.8]
and Remark 4.9: `exp` is injective on `B_R` with inverse `log`, `V_R = exp(B_R)` is open, and `C¹`
curves in `V_R` have `C¹` lifts `log ∘ γ`. Then the segments `t ↦ u e^{t z}` with `|z| < R` are
shortest paths: `d(u, u e^z) = |z|` ([Lar19, Theorem 4.11]).

## The closure hypothesis

The proof of [Lar19, Theorem 4.11(1)] lifts a path `γ` that leaves `V_R` to `Γ = log ∘ γ` on the
first interval `[0, t₀)` where `γ` stays in `V_R`, and argues that if `|Γ_t| ≤ R - 1/n` on
`[0, t₀)`, then "`Γ_{t₀} ∈ B_R`, and then `γ(t₀) ∈ V_R`". This presumes that `Γ_t` has a limit as
`t → t₀`. In infinite dimensions this is not automatic: a bound on `|Γ_t|` does not give
convergence without completeness, and it does not give a bound on `|Γ̇_t|` without a uniform bound
on the inverses of `e^{-w} exp_{*w}` on the smaller balls. We therefore add the hypothesis
`IsExpBall.closure_subset`: for `r < R`, the closure of `exp({ν ≤ r})` lies in `V_R`. It is
**necessary** for the conclusion: the conclusion gives `exp({ν ≤ r}) ⊆ {d(1, ·) ≤ r}`, a closed set
(the distance is continuous) contained in `V_R` for `r < R` ([Lar19, Corollary 4.14]). For
Banach–Lie groups with a bi-invariant norm equivalent to the norm of `𝔤` ([Lar19, Remark 4.10])
it should follow from a uniform bound on `(e^{-w} exp_{*w})⁻¹` for `|w| ≤ r < R`; this is not
formalized.

## Main definitions

* `MBLieGroup.IsExpBall`: the hypotheses of [Lar19, Def. 4.8] in the form of Remark 4.9, plus the
  closure hypothesis.

## Main results

* `MBLieGroup.IsExpBall.reach_mem`: a piecewise `C¹` path of length `L` starting at `x ∈ V_R`
  with `|log x| + L < R` stays in `V_R`, and `|log y| ≤ |log x| + L` at its end `y`
  ([Lar19, Lemma 4.7] along each arc).
* `MBLieGroup.IsExpBall.length_ge_of_not_mem`: a `C¹` arc from `1` that leaves `V_R` has length
  at least `R` ([Lar19, Theorem 4.11(1)]).
* `MBLieGroup.IsExpBall.dist_exp`, `MBLieGroup.IsExpBall.dist_mul_exp`: **`d(u, u e^z) = |z|`** for
  `|z| < R`, attained by the segment `t ↦ u e^{t z}` ([Lar19, Theorem 4.11(2)]).

## References

* [G. Larotonda, *The metric geometry of infinite dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter Function MeasureTheory
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

variable (E) in
/-- **`exp` is a chart on the ball `B_R = {ν < R}`** ([Lar19, Def. 4.8, Remark 4.9]), with inverse
`log` on `V_R = exp(B_R)`, together with the closure hypothesis discussed in the module
docstring. -/
structure IsExpBall (ν : FinslerSeminorm E) (exp : E → G) (log : G → E) (R : ℝ) : Prop where
  pos : 0 < R
  isOpen : IsOpen (exp '' {v | ν v < R})
  log_exp : ∀ v, ν v < R → log (exp v) = v
  lift : ∀ γ : ℝ → G, IsCkCurve E 1 γ →
    ContDiffMBOn 1 (fun t ↦ log (γ t)) (γ ⁻¹' (exp '' {v | ν v < R}))
  closure_subset : ∀ r < R, closure (exp '' {v | ν v ≤ r}) ⊆ exp '' {v | ν v < R}

namespace IsExpBall

variable {ν : FinslerSeminorm E} {exp : E → G} {log : G → E} {R : ℝ}
  (hB : IsExpBall E ν exp log R)

include hB in
omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [Group G] [MBLieGroup E G] in
theorem exp_log {g : G} (hg : g ∈ exp '' {v | ν v < R}) : exp (log g) = g := by
  obtain ⟨v, hv, rfl⟩ := hg
  rw [hB.log_exp v hv]

include hB in
omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [Group G] [MBLieGroup E G] in
theorem log_lt {g : G} (hg : g ∈ exp '' {v | ν v < R}) : ν (log g) < R := by
  obtain ⟨v, hv, rfl⟩ := hg
  rwa [hB.log_exp v hv]

include hB in
/-- **A `C¹` arc stays in `V_R` while it is short** ([Lar19, Lemma 4.7]): if `γ(a) ∈ V_R` and
`|log γ(a)| + L(γ|[a, b]) < R`, then `γ(b) ∈ V_R` and `|log γ(b)| ≤ |log γ(a)| + L(γ|[a, b])`. -/
theorem arc_mem (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {a b : ℝ} (hab : a ≤ b) (ha : γ a ∈ exp '' {v | ν v < R})
    (hL : ν (log (γ a)) + (leftFinsler ν).length γ a b < R) :
    γ b ∈ exp '' {v | ν v < R} ∧
      ν (log (γ b)) ≤ ν (log (γ a)) + (leftFinsler ν).length γ a b := by
  set V := exp '' {v | ν v < R}
  set r := ν (log (γ a)) + (leftFinsler ν).length γ a b
  set s : Set ℝ := {t | ∀ u ∈ Icc a t, γ u ∈ V}
  have hO : IsOpen (γ ⁻¹' V) := hB.isOpen.preimage hγ.1
  -- the bound on `s`
  have hbound : ∀ t ∈ s ∩ Icc a b, ν (log (γ t)) ≤ r := by
    rintro t ⟨hts, hta, htb⟩
    have h1 := hexp.sub_le_length_of_lift hν hγ hO (hB.lift γ hγ) (fun u hu ↦ hB.exp_log hu) hta
      (fun u hu ↦ hts u hu)
    have h2 := (leftFinsler ν).toFinslerLengthStructure.length_add hγ a t b
    have h3 := (leftFinsler ν).toFinslerLengthStructure.length_nonneg γ htb
    simp only [FinslerMetric.length] at h1 ⊢
    simp only [r, FinslerMetric.length]
    linarith
  have hIcc : Icc a b ⊆ s := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · -- closedness, from the closure hypothesis
      refine isClosed_of_closure_subset fun t ht ↦ ?_
      have htI : t ∈ Icc a b := closure_minimal inter_subset_right isClosed_Icc ht
      refine ⟨fun u hu ↦ ?_, htI⟩
      rcases hu.2.lt_or_eq with hut | rfl
      · obtain ⟨t', hut', ht's, -⟩ :=
          mem_closure_iff_nhds.mp ht (Ioi u) (Ioi_mem_nhds hut)
        exact ht's u ⟨hu.1, hut'.le⟩
      · have hcl : γ u ∈ closure (γ '' (s ∩ Icc a b)) := map_mem_closure hγ.1 ht (mapsTo_image γ _)
        refine hB.closure_subset r hL (closure_mono ?_ hcl)
        rintro _ ⟨t', ht', rfl⟩
        exact ⟨log (γ t'), hbound t' ht', hB.exp_log (ht'.1 t' ⟨ht'.2.1, le_rfl⟩)⟩
    · intro u hu
      obtain rfl : u = a := le_antisymm hu.2 hu.1
      exact ha
    · rintro t ⟨hts, hta, htb⟩
      have hγt : γ t ∈ V := hts t ⟨hta, le_rfl⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hγt)
      filter_upwards [Ioo_mem_nhdsGT (show t < t + ε by linarith)] with u hu v hv
      rcases le_or_gt v t with hvt | hvt
      · exact hts v ⟨hv.1, hvt⟩
      · apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hu.2, hv.2]
  have hb : b ∈ s ∩ Icc a b := ⟨hIcc (right_mem_Icc.mpr hab), right_mem_Icc.mpr hab⟩
  exact ⟨hb.1 b (right_mem_Icc.mpr hab), hbound b hb⟩

include hB in
/-- **Piecewise `C¹` paths stay in `V_R` while they are short**: a chain of `C¹` arcs of total
length `L` from `x ∈ V_R` with `|log x| + L < R` ends at `y ∈ V_R` with
`|log y| ≤ |log x| + L`. -/
theorem reach_mem (hexp : IsExp E exp) (hν : IsAdInvariant G ν) :
    ∀ {x y : G} {L : ℝ}, (leftFinsler ν).toFinslerLengthStructure.Reach x y L →
      x ∈ exp '' {v | ν v < R} → ν (log x) + L < R →
        y ∈ exp '' {v | ν v < R} ∧ ν (log y) ≤ ν (log x) + L := by
  intro x y L hxy
  induction hxy with
  | refl x => exact fun hx _ ↦ ⟨hx, by simp⟩
  | @cons γ a b y L hγ hab hrest ih =>
    intro hx hL
    have hlen0 := (leftFinsler ν).toFinslerLengthStructure.length_nonneg γ hab
    have hL0 := hrest.nonneg
    have harc := hB.arc_mem hexp hν hγ hab hx (by
      simp only [FinslerMetric.length]; linarith)
    simp only [FinslerMetric.length] at harc
    have hrec := ih harc.1 (by linarith [harc.2])
    exact ⟨hrec.1, by linarith [hrec.2, harc.2]⟩

include hB in
omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [MBLieGroup E G] in
theorem one_mem (hexp : IsExp E exp) : (1 : G) ∈ exp '' {v | ν v < R} :=
  ⟨0, by simpa using hB.pos, hexp.exp_zero⟩

include hB in
omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [MBLieGroup E G] in
theorem log_one (hexp : IsExp E exp) : log (1 : G) = 0 := by
  rw [← hexp.exp_zero, hB.log_exp 0 (by simpa using hB.pos)]

include hB in
/-- **[Lar19, Theorem 4.11(1)]**: a `C¹` arc from `1` that leaves `V_R` has length at least `R`. -/
theorem length_ge_of_not_mem (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {γ : ℝ → G}
    (hγ : IsCkCurve E 1 γ) {a b t : ℝ} (ha : γ a = 1) (ht : t ∈ Icc a b)
    (hout : γ t ∉ exp '' {v | ν v < R}) : R ≤ (leftFinsler ν).length γ a b := by
  by_contra hlt
  rw [not_le] at hlt
  have h2 := (leftFinsler ν).toFinslerLengthStructure.length_add hγ a t b
  have h3 := (leftFinsler ν).toFinslerLengthStructure.length_nonneg γ ht.2
  simp only [FinslerMetric.length] at hlt
  refine hout (hB.arc_mem hexp hν hγ ht.1 (by rw [ha]; exact hB.one_mem hexp) ?_).1
  rw [ha, hB.log_one hexp, FinslerSeminorm.map_zero, zero_add]
  simp only [FinslerMetric.length]
  linarith

include hB in
/-- **[Lar19, Theorem 4.11(2)]**: for `|z| < R`, `d(1, e^z) = |z|`, and the segment
`t ↦ e^{t z}` on `[0, 1]` has length `|z|`. -/
theorem dist_exp (hexp : IsExp E exp) (hν : IsAdInvariant G ν) {z : E} (hz : ν z < R) :
    (leftFinsler ν).dist 1 (exp z) = ENNReal.ofReal (ν z) := by
  refine le_antisymm ?_ ?_
  · -- the segment
    have hseg : IsCkCurve E 1 (fun t : ℝ ↦ exp (t • z)) :=
      (isCkCurve_self (by simpa using contDiffMBOn_affine (0 : E) z)).comp (hexp.smooth 1)
    have hd := (leftFinsler ν).toFinslerLengthStructure.dist_le hseg zero_le_one
    have hlen := length_eq_integral ν hseg (fun t ↦ hexp.hasLogDerivAt_smul z t) 0 1
    simp only [FinslerMetric.length, intervalIntegral.integral_const, sub_zero, one_smul] at hlen
    rw [hlen] at hd
    simpa [hexp.exp_zero] using hd
  · -- any chain from `1` to `e^z` has length at least `|z|`
    change ENNReal.ofReal (ν z) ≤ ⨅ L : {L : ℝ // (leftFinsler ν).toFinslerLengthStructure.Reach
      1 (exp z) L}, ENNReal.ofReal L.1
    refine le_iInf fun L ↦ ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    rw [not_le] at hlt
    have h := hB.reach_mem hexp hν L.2 (hB.one_mem hexp) (by
      rw [hB.log_one hexp, FinslerSeminorm.map_zero, zero_add]; linarith)
    rw [hB.log_exp z hz, hB.log_one hexp, FinslerSeminorm.map_zero, zero_add] at h
    linarith [h.2]

include hB in
/-- **[Lar19, Theorem 4.11(2)]**: `d(u, u e^z) = |z|` for `|z| < R`. -/
theorem dist_mul_exp (hexp : IsExp E exp) (hν : IsAdInvariant G ν) (u : G) {z : E}
    (hz : ν z < R) : (leftFinsler ν).dist u (u * exp z) = ENNReal.ofReal (ν z) := by
  rw [← hB.dist_exp hexp hν hz, ← dist_mul_left ν u 1 (exp z), mul_one]

end IsExpBall

end LocallyConvex.LieGroups.MBLieGroup
