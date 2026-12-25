/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitaryBall

/-!
# Invariant norms on the unitary group which dominate the operator norm

Let `ν₀` be a Finsler seminorm on the Lie algebra of a Lie group `G` such that `exp` is a chart
on the ball `{ν₀ < R₀}` in the sense of [Lar19, Definition 4.8] (`IsExpBall`), with a
continuous logarithm. If `ν` is another Finsler seminorm with `c ν₀ ≤ ν` for some `c > 0`,
then `exp` is a chart on `{ν < R}` for every `R ≤ c R₀`
(`MBLieGroup.IsExpBall.of_le`). Therefore [Lar19, Theorem 4.11] applies to `ν` when it is
`Ad`-invariant.

For the unitary group of a C⋆-algebra `A` and an `Ad`-invariant Finsler norm `ν` on the
skew-adjoint elements with `c ‖X‖ ≤ ν(X)`, this gives

  `d_ν(1, e^X) = ν(X)` for `ν(X) < c π`,

so one-parameter groups are short paths for `ν`. In the algebra of `n × n` matrices every norm
is continuous and dominates a multiple of the operator norm, so this covers the weakly
unitarily invariant norms of [Lar19, §5.1.2] (for instance the `p`-norms, with `c = 1`, and the
`c`-numerical radius).

## Main results

* `MBLieGroup.IsExpBall.of_le`: the exponential ball for a larger seminorm.
* `UnitaryGroup.isExpBall_of_le`, `UnitaryGroup.dist_one_exp_of_le`: the unitary group with an
  invariant norm which dominates the operator norm.

## Subtleties

* In infinite dimension the hypotheses exclude the norms of the ideals of compact operators
  (the `p`-Schatten norms are not defined on all of `𝔲(A)`; the corresponding groups are other
  Lie groups, [Lar19, §5.3]).
* A Finsler seminorm is continuous by definition, so `ν ≤ C ‖·‖` for some `C`: the norms covered
  are the ones equivalent to the operator norm.
* The radius `c π` is not claimed to be optimal for `ν`.

## References

* [Lar19] G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their
  homogeneous spaces*, Forum Math. 31 (2019), Theorem 4.11 and §5.1.2.
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups

universe u

namespace MBLieGroup

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [Group G] [MBLieGroup E G] in
/-- **The exponential ball for a larger seminorm**: if `exp` is a chart on `{ν₀ < R₀}` with a
continuous logarithm, and `c ν₀ ≤ ν` with `c > 0`, then `exp` is a chart on `{ν < R}` for
`0 < R ≤ c R₀`. -/
theorem IsExpBall.of_le {ν₀ ν : FinslerSeminorm E} {exp : E → G} {log : G → E} {R₀ R c : ℝ}
    (h : IsExpBall E ν₀ exp log R₀) (hlog : ContinuousOn log (exp '' {v | ν₀ v < R₀}))
    (hc : 0 < c) (hν : ∀ v, c * ν₀ v ≤ ν v) (hR : 0 < R) (hRR : R ≤ c * R₀) :
    IsExpBall E ν exp log R := by
  have hsub : ∀ {v : E} {r : ℝ}, ν v ≤ r → r < R → ν₀ v ≤ r / c ∧ r / c < R₀ := fun {v r} hv hr ↦
    ⟨(le_div_iff₀ hc).2 (by linarith [hν v, mul_comm c (ν₀ v)]),
      (div_lt_iff₀ hc).2 (by linarith [mul_comm c R₀])⟩
  have hsub' : {v | ν v < R} ⊆ {v | ν₀ v < R₀} := fun v hv ↦ by
    obtain ⟨r, hr1, hr2⟩ := exists_between (show ν v < R from hv)
    exact (hsub hr1.le hr2).1.trans_lt (hsub hr1.le hr2).2
  have himg : exp '' {v | ν v < R} = exp '' {v | ν₀ v < R₀} ∩ log ⁻¹' {v | ν v < R} := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hsub' hv, rfl⟩, by rwa [mem_preimage, h.log_exp v (hsub' hv)]⟩
    · rintro ⟨⟨v, hv, rfl⟩, hu⟩
      rw [mem_preimage, h.log_exp v hv] at hu
      exact ⟨v, hu, rfl⟩
  refine ⟨hR, ?_, fun v hv ↦ h.log_exp v (hsub' hv), fun γ hγ ↦
    (h.lift γ hγ).mono (preimage_mono (image_mono hsub')), fun γ hγ a t r hat hr hin ↦ ?_⟩
  · rw [himg]
    exact hlog.isOpen_inter_preimage h.isOpen (isOpen_lt ν.continuous continuous_const)
  · have h0 : γ t ∈ exp '' {v | ν₀ v < R₀} :=
      h.curve_limit γ hγ hat ((div_lt_iff₀ hc).2 (by linarith [mul_comm c R₀])) fun u hu ↦
        ⟨image_mono hsub' (hin u hu).1, (hsub (hin u hu).2 hr).1⟩
    have hcont : ContinuousAt (fun u ↦ ν (log (γ u))) t :=
      ν.continuous.continuousAt.comp
        ((hlog.continuousAt (h.isOpen.mem_nhds h0)).comp hγ.1.continuousAt)
    have hle : ν (log (γ t)) ≤ r := by
      refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
      filter_upwards [Ioo_mem_nhdsLT hat] with u hu using (hin u ⟨hu.1.le, hu.2⟩).2
    obtain ⟨v, hv, e⟩ := h0
    rw [← e, h.log_exp v hv] at hle
    exact ⟨v, hle.trans_lt hr, e⟩

end MBLieGroup

namespace UnitaryGroup

variable {A : Type u} [CStarAlgebra A]

/-- `exp` is a chart of `U(A)` on `{ν < c π}`, for a Finsler norm with `c ‖X‖ ≤ ν(X)`. -/
theorem isExpBall_of_le {ν : FinslerSeminorm (skewAdjoint.submodule ℝ A)} {c : ℝ} (hc : 0 < c)
    (hν : ∀ X, c * ‖X‖ ≤ ν X) :
    MBLieGroup.IsExpBall (skewAdjoint.submodule ℝ A) ν exp log (c * Real.pi) :=
  isExpBall.of_le (by
    change ContinuousOn log (exp '' {X : skewAdjoint.submodule ℝ A | ‖X‖ < Real.pi})
    rw [image_exp_ball]
    exact continuousOn_log) hc hν (mul_pos hc Real.pi_pos) le_rfl

/-- **One-parameter groups of unitaries are short for invariant norms**
([Lar19, Theorem 4.11 and §5.1.2]): if `ν` is `Ad`-invariant and `c ‖X‖ ≤ ν(X)`, then
`d_ν(1, e^X) = ν(X)` for `ν(X) < c π`. -/
theorem dist_one_exp_of_le {ν : FinslerSeminorm (skewAdjoint.submodule ℝ A)} {c : ℝ}
    (hc : 0 < c) (hν : ∀ X, c * ‖X‖ ≤ ν X) (hAd : MBLieGroup.IsAdInvariant (UnitaryGroup A) ν)
    {X : skewAdjoint.submodule ℝ A} (hX : ν X < c * Real.pi) :
    (MBLieGroup.leftFinsler ν).dist 1 (exp X) = ENNReal.ofReal (ν X) :=
  (isExpBall_of_le hc hν).dist_exp isExp_exp hAd hX

end UnitaryGroup

end LocallyConvex.LieGroups
