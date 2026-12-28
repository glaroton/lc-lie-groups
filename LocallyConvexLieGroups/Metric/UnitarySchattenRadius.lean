/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.GrassmannianRestrictedMetric
public import LocallyConvexLieGroups.Metric.QuotientLift
public import LocallyConvexLieGroups.ForMathlib.UnitaryLog
public import LocallyConvexLieGroups.ForMathlib.UnitaryAngles

/-!
# The `p`-Schatten unitary groups: the optimal radius

Let `H` be an infinite-dimensional complex Hilbert space, `1 ≤ p < ∞`, and `d_p` the distance of
the bi-invariant Finsler metric of the `p`-Schatten norm in the unitary group of
`ℝ 1 + B_p(H)`. In `Metric/UnitarySchatten.lean`, `d_p(1, e^x) = ‖x‖_p` is obtained for
`‖x‖_p < π` from the general theory of [Lar19, §5.3.1]. Here the condition is on the operator
norm ([AL08] for `p ≥ 2`, [ALV14] for all symmetric norms):

  `d_p(1, e^x) = ‖x‖_p` for `x ∈ B_p(H)` skew-adjoint with `‖x‖ ≤ π`,

so there are minimizing one-parameter groups of arbitrary length, and every unitary `v` with
`v - 1 ∈ B_p(H)` is joined to `1` by one of them. With the Cartan embedding of
`Metric/GrassmannianRestrictedMetric.lean` this gives the minimality of the geodesics
`t ↦ g e^{tX} P e^{-tX} g*` of the restricted Grassmannian, for the metric of the `p`-norm, as
long as `‖X‖ ≤ π/2` in the operator norm.

## Proof

Let `N_c(u) = (∑ⱼ H_c(|μⱼ - 1|)ᵖ)^{1/p}`, `0 < c < 1`, where `μⱼ` are the eigenvalues of the
operator `u` and `H_c(ρ) = (2/c) arcsin(c ρ / 2)` (`ForMathlib/UnitaryAngles.lean`). Along a `C¹`
curve `γ` the estimate `N_c(u') ≤ N_c(u) + ‖u - u'‖_p + C ‖u - u'‖_p²`, summed over the
partitions of the interval, gives `N_c(γ(b)) ≤ N_c(γ(a)) + L_p(γ)`
(`Schatten.angleNorm_le_length`), hence `N_c(g) ≤ d_p(1, g)` (`Schatten.angleNorm_le_dist`). If
`x` has eigenvalues `i θⱼ` with `|θⱼ| ≤ π`, then `N_c(e^x)` tends to `(∑ⱼ |θⱼ|ᵖ)^{1/p} = ‖x‖_p` as
`c → 1`. The opposite inequality is the length of `t ↦ e^{tx}`.

The proofs of [AL08] (trace inequalities of Hansen and Pedersen) and [ALV14] (Thompson's formula
`e^x e^y = e^{u x u* + v y v*}`) are different.

## Main results

* `Schatten.angleNorm_le_dist`: `N_c(g) ≤ d_p(1, g)`.
* `Schatten.dist_one_exp_of_opNorm_le`: `d_p(1, e^x) = ‖x‖_p` if `‖x‖ ≤ π`.
* `Schatten.exists_exp_eq_dist`: every unitary of scalar part `1` is `e^x` with `‖x‖ ≤ π` and
  `d_p(1, e^x) = ‖x‖_p`.
* `Restricted.iInf_dist_exp_mul_centralizer_of_opNorm_le`,
  `Restricted.exists_isSlice_centralizer_comm_of_opNorm_le`: in the restricted Grassmannian with
  the quotient metric of `‖[P, X]‖_p`, `d(π(g), π(g e^X)) = ‖X‖_p` for `X` codiagonal with
  `‖X‖ ≤ π/2`.

## Subtleties

* That the bounds `π` and `π/2` cannot be improved is not formalized. The value `π` is allowed.
* Nothing is claimed on the uniqueness of the minimizing curve. In [ALV14, Theorem A.2] it is
  proved for strictly convex norms and `‖x‖ < π`; for `p = 1` the norm is not strictly convex.
* A unitary of `ℝ 1 + B_p(H)` is `± 1 + x`; the unitaries of scalar parts `1` and `-1` are at
  infinite distance.
* Only the `p`-norms: the symmetrically normed ideals of [ALV14] are not covered.
* `H` is infinite-dimensional, as in `Metric/UnitarySchatten.lean`.

## References

* [AL08] E. Andruchow, G. Larotonda, *Hopf–Rinow theorem in the Sato Grassmannian*, J. Funct.
  Anal. 255 (2008), 1692–1712.
* [ALV14] J. Antezana, G. Larotonda, A. Varela, *Optimal paths for symmetric actions in the
  unitary group*, Comm. Math. Phys. 328 (2014), 481–497.
* [Lar19] G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their
  homogeneous spaces*, Forum Math. 31 (2019), §5.3.
-/

@[expose] public section

open Set Filter WithLp MeasureTheory
open scoped Topology ENNReal InnerProductSpace
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {p : ℝ} [Fact (1 ≤ p)]

namespace Schatten

local notation "Aₚ" => WithLp 1 (Unitization ℝ (Schatten H p))

local notation "𝔲ₚ" => skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ (Schatten H p)))

/-! ### The operator of a unitary of `ℝ 1 + B_p(H)` -/

/-- The operator `λ + x` of a unitary `(λ, x)` of `ℝ 1 + B_p(H)`. -/
def opU (g : UnitaryGroup Aₚ) : H →L[ℂ] H :=
  unitizationHom (Schatten.incl H p) (UnitaryGroup.val g)

theorem opU_mem (g : UnitaryGroup Aₚ) : opU g ∈ unitary (H →L[ℂ] H) :=
  unitizationHom_mem_unitary (Schatten.incl H p) (UnitaryGroup.val_mem g)

/-- The operator of an element `(0, x)` is `x`. -/
theorem unitizationHom_of_fst_eq_zero {a : Aₚ} (ha : (ofLp a).fst = 0) :
    unitizationHom (Schatten.incl H p) a = (ofLp a).snd.toCLM := by
  rw [unitizationHom_apply, ha, map_zero, zero_add]
  rfl

/-- On the elements `(0, x)` the norm of `ℝ 1 + B_p(H)` is the `p`-Schatten norm. -/
theorem schattenENorm_unitizationHom {a : Aₚ} (ha : (ofLp a).fst = 0) :
    schattenENorm p (unitizationHom (Schatten.incl H p) a) = ENNReal.ofReal ‖a‖ := by
  rw [unitizationHom_of_fst_eq_zero ha, norm_eq_norm_snd ha, Schatten.ofReal_norm]

/-- The scalar part of a unitary of `ℝ 1 + B_p(H)` is `1` or `-1`. -/
theorem fst_unitary (g : UnitaryGroup Aₚ) :
    (ofLp (UnitaryGroup.val g)).fst = 1 ∨ (ofLp (UnitaryGroup.val g)).fst = -1 := by
  have h := (Unitary.mem_iff.1 (UnitaryGroup.val_mem g)).1
  have h' := congrArg (fun a : Aₚ ↦ (ofLp a).fst) h
  change (ofLp (UnitaryGroup.val g)).fst * (ofLp (UnitaryGroup.val g)).fst = 1 at h'
  exact mul_self_eq_one_iff.1 h'

/-- For `‖g - h‖ ≤ 1` the unitaries `g`, `h` have the same scalar part, so the `p`-norm of the
difference of their operators is `‖g - h‖`. -/
theorem schattenENorm_opU_sub {g h : UnitaryGroup Aₚ}
    (hgh : ‖UnitaryGroup.val g - UnitaryGroup.val h‖ ≤ 1) :
    schattenENorm p (opU g - opU h) =
      ENNReal.ofReal ‖UnitaryGroup.val g - UnitaryGroup.val h‖ := by
  have hf : (ofLp (UnitaryGroup.val g - UnitaryGroup.val h)).fst = 0 := by
    have h1 : |(ofLp (UnitaryGroup.val g - UnitaryGroup.val h)).fst| ≤ 1 := by
      refine le_trans ?_ hgh
      rw [unitization_norm_def, Real.norm_eq_abs]
      exact le_add_of_nonneg_right (norm_nonneg _)
    change |(ofLp (UnitaryGroup.val g)).fst - (ofLp (UnitaryGroup.val h)).fst| ≤ 1 at h1
    change (ofLp (UnitaryGroup.val g)).fst - (ofLp (UnitaryGroup.val h)).fst = 0
    rcases fst_unitary g with e | e <;> rcases fst_unitary h with e' | e' <;>
      rw [e, e'] at h1 ⊢ <;> norm_num at h1 <;> norm_num
  rw [← schattenENorm_unitizationHom hf, map_sub]
  rfl

/-- `‖g X‖ = ‖X‖` for `g` unitary and `X` skew-adjoint in `ℝ 1 + B_p(H)`. -/
theorem norm_unitary_mul_skew (g : UnitaryGroup Aₚ) (X : 𝔲ₚ) :
    ‖UnitaryGroup.val g * (X : Aₚ)‖ = ‖X‖ := by
  have hX := fst_eq_zero_of_mem_skewAdjoint X.2
  have hgX : (ofLp (UnitaryGroup.val g * (X : Aₚ))).fst = 0 := by
    change (ofLp (UnitaryGroup.val g)).fst * (ofLp (X : Aₚ)).fst = 0
    rw [hX, mul_zero]
  have h : ENNReal.ofReal ‖UnitaryGroup.val g * (X : Aₚ)‖ = ENNReal.ofReal ‖(X : Aₚ)‖ := by
    rw [← schattenENorm_unitizationHom hgX, ← schattenENorm_unitizationHom hX, map_mul]
    exact schattenENorm_unitary_mul (opU_mem g) _
  exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).1 h

/-- The operator of a unitary of `ℝ 1 + B_p(H)` is diagonalizable. -/
theorem exists_eigen_opU (g : UnitaryGroup Aₚ) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (μ : ι → ℂ),
      (∀ j, ‖μ j‖ = 1) ∧ ∀ j, opU g (b j) = μ j • b j := by
  set x : Schatten H p := (ofLp (UnitaryGroup.val g)).snd with hx
  have hop : opU g = algebraMap ℝ (H →L[ℂ] H) (ofLp (UnitaryGroup.val g)).fst + x.toCLM := rfl
  rcases fst_unitary g with e | e
  · refine exists_hilbertBasis_eigen_of_unitary (opU_mem g) ?_
    rw [hop, e, map_one, add_sub_cancel_left]
    exact x.isCompactOperator
  · have hneg : -opU g ∈ unitary (H →L[ℂ] H) := by
      have h := Unitary.mem_iff.1 (opU_mem g)
      exact Unitary.mem_iff.2 ⟨by rw [star_neg, neg_mul_neg, h.1],
        by rw [star_neg, neg_mul_neg, h.2]⟩
    have hc : IsCompactOperator (-opU g - 1 : H →L[ℂ] H) := by
      rw [hop, e, map_neg, map_one, show -(-1 + x.toCLM) - 1 = -x.toCLM by abel]
      exact x.isCompactOperator.neg
    obtain ⟨ι, b, μ, hμ, hb⟩ := exists_hilbertBasis_eigen_of_unitary hneg hc
    refine ⟨ι, b, fun j ↦ -μ j, fun j ↦ by rw [norm_neg, hμ], fun j ↦ ?_⟩
    have h : -(opU g (b j)) = μ j • b j := hb j
    rw [neg_smul, ← h, neg_neg]

/-! ### `N_c` is bounded by the distance -/

/-- **`N_c` grows at most like the length**: `N_c(γ(c)) ≤ N_c(γ(a)) + L_p(γ)`. -/
theorem angleNorm_le_length {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {γ : ℝ → UnitaryGroup Aₚ}
    (hγ : IsCkCurve 𝔲ₚ 1 γ) {a c : ℝ} (hac : a ≤ c) :
    angleNorm p κ (opU (γ c)) ≤ angleNorm p κ (opU (γ a)) + ENNReal.ofReal
      ((MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).toFinslerLengthStructure.length
        γ a c) := by
  have hp : 1 ≤ p := Fact.out
  set ξ : ℝ → 𝔲ₚ := fun t ↦ MBLieGroup.leftTriv 𝔲ₚ (velocity 𝔲ₚ γ t) with hξ
  have hξc : Continuous ξ := MBLieGroup.continuous_leftTriv_velocity hγ
  have hd := UnitaryGroup.hasDerivAt_val_velocity hγ
  have hvc : Continuous fun t ↦ UnitaryGroup.val (γ t) :=
    continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt
  change _ ≤ _ + ENNReal.ofReal (∫ t in a..c, ‖ξ t‖)
  refine le_add_integral_of_local_le (f := fun t ↦ angleNorm p κ (opU (γ t))) hξc.norm
    (fun _ ↦ norm_nonneg _) (K := 2 / √(1 - κ ^ 2)) (by positivity) hac fun s t hst hℓ ↦ ?_
  set ℓ : ℝ := ∫ r in s..t, ‖ξ r‖ with hℓdef
  have hℓ0 : 0 ≤ ℓ := intervalIntegral.integral_nonneg hst fun _ _ ↦ norm_nonneg _
  have hdist : ‖UnitaryGroup.val (γ s) - UnitaryGroup.val (γ t)‖ ≤ ℓ := by
    have hcont : Continuous fun r ↦ UnitaryGroup.val (γ r) * (ξ r : Aₚ) :=
      hvc.mul (continuous_subtype_val.comp hξc)
    rw [norm_sub_rev, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
      (hcont.intervalIntegrable s t)]
    refine (intervalIntegral.norm_integral_le_integral_norm hst).trans (le_of_eq ?_)
    exact intervalIntegral.integral_congr fun r _ ↦ norm_unitary_mul_skew (γ r) (ξ r)
  have hop := schattenENorm_opU_sub (hdist.trans hℓ)
  have hle : schattenENorm p (opU (γ s) - opU (γ t)) ≤ ENNReal.ofReal ℓ := by
    rw [hop]
    exact ENNReal.ofReal_le_ofReal hdist
  obtain ⟨ι, b, μ, hμ, hb⟩ := exists_eigen_opU (γ t)
  refine (angleNorm_le_add hκ hκ1 hp (opU_mem (γ s)) (opU_mem (γ t)) b hμ hb
    (hle.trans (by simpa using hℓ))).trans ?_
  rw [add_assoc, ENNReal.ofReal_add hℓ0 (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hℓ0]
  gcongr

/-- `N_c` grows at most like the length of a chain of arcs. -/
theorem angleNorm_le_of_reach {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {g h : UnitaryGroup Aₚ}
    {L : ℝ} (hr : (MBLieGroup.leftFinsler
      (MBLieGroup.normFinsler 𝔲ₚ)).toFinslerLengthStructure.Reach g h L) :
    angleNorm p κ (opU h) ≤ angleNorm p κ (opU g) + ENNReal.ofReal L := by
  induction hr with
  | refl x => simp
  | @cons γ a c y L hγ hac hr ih =>
    have h0 : 0 ≤ (MBLieGroup.leftFinsler
        (MBLieGroup.normFinsler 𝔲ₚ)).toFinslerLengthStructure.length γ a c :=
      intervalIntegral.integral_nonneg hac fun _ _ ↦ norm_nonneg _
    refine ih.trans ((add_le_add_left (angleNorm_le_length hκ hκ1 hγ hac) _).trans ?_)
    rw [add_assoc]
    exact add_le_add_right (by rw [ENNReal.ofReal_add h0 hr.nonneg]) _

/-- **`N_c(g) ≤ d_p(1, g)`** for the bi-invariant Finsler distance of the `p`-norm. -/
theorem angleNorm_le_dist {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (g : UnitaryGroup Aₚ) :
    angleNorm p κ (opU g) ≤
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).dist 1 g := by
  refine le_iInf fun L ↦ ?_
  have h := angleNorm_le_of_reach hκ hκ1 L.2
  have h1 : opU (1 : UnitaryGroup Aₚ) = 1 := by
    rw [opU, UnitaryGroup.val_one, map_one]
  rwa [h1, angleNorm_one (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), zero_add] at h

/-! ### The optimal radius -/

variable (hH : ¬ FiniteDimensional ℂ H)

include hH in
/-- **One-parameter groups are short in the `p`-Schatten unitary group, up to the operator norm
`π`**, for `1 ≤ p < ∞` ([AL08] for `p ≥ 2`, [ALV14, Theorem A.2]): for `x ∈ B_p(H)` skew-adjoint
with `‖x‖ ≤ π` (the operator norm), `d_p(1, e^x) = ‖x‖_p`. -/
theorem dist_one_exp_of_opNorm_le {x : Schatten H p} (hx : star x = -x)
    (hπ : ‖x.toCLM‖ ≤ Real.pi) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).dist 1
      (UnitaryGroup.exp (A := Aₚ) (skewOfIdeal x hx)) = ENNReal.ofReal ‖x‖ := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine le_antisymm ?_ ?_
  · have h := (UnitaryGroup.isExp_exp (A := Aₚ)).dist_one_exp_le
      (MBLieGroup.normFinsler 𝔲ₚ) (skewOfIdeal x hx)
    exact h.trans (le_of_eq (congrArg ENNReal.ofReal (norm_skewOfIdeal x hx)))
  have hs : star x.toCLM = -x.toCLM := congrArg Schatten.toCLM hx
  obtain ⟨ι, b, θ, hθ⟩ := exists_hilbertBasis_eigen_of_isCompactOperator x.isCompactOperator hs
  have hnorm : ∀ j, ‖x.toCLM (b j)‖ = |θ j| := fun j ↦ by
    rw [hθ j, norm_smul, b.orthonormal.1 j, mul_one, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  have hθπ : ∀ j, |θ j| ≤ Real.pi := fun j ↦ by
    have h := x.toCLM.le_opNorm (b j)
    rw [hnorm, b.orthonormal.1 j, mul_one] at h
    exact h.trans hπ
  set g := UnitaryGroup.exp (A := Aₚ) (skewOfIdeal x hx) with hg
  have hgb : ∀ j, ⟪b j, opU g (b j)⟫_ℂ = Complex.exp (θ j * Complex.I) := fun j ↦ by
    have e : opU g = NormedSpace.exp x.toCLM :=
      (isSymmetricNormIdeal_schatten hH).unitizationHom_exp_skewOfIdeal x hx
    rw [e, exp_apply_of_apply_eq_smul _ (hθ j), inner_smul_right, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 j]
    simp
  have hF : ∀ F : Finset ι, (∑ k : F, ENNReal.ofReal |θ k| ^ p) ^ (1 / p) ≤
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).dist 1 g := fun F ↦ by
    have hbF : Orthonormal ℂ fun k : F ↦ b k := b.orthonormal.comp _ Subtype.val_injective
    have hlim : Tendsto (fun κ ↦ (∑ k : F, ENNReal.ofReal
        (chordAngle κ ‖⟪b k, opU g (b k)⟫_ℂ - 1‖) ^ p) ^ (1 / p)) (𝓝[<] 1)
        (𝓝 ((∑ k : F, ENNReal.ofReal |θ k| ^ p) ^ (1 / p))) := by
      refine ((ENNReal.continuous_rpow_const).tendsto _).comp
        (tendsto_finsetSum _ fun k _ ↦ ((ENNReal.continuous_rpow_const).tendsto _).comp
          ((ENNReal.continuous_ofReal.tendsto _).comp ?_))
      simp only [hgb]
      exact tendsto_chordAngle (hθπ k)
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with κ hκ
    exact (le_angleNorm (opU g) hbF).trans (angleNorm_le_dist hκ.1 hκ.2 g)
  rw [Schatten.ofReal_norm, ← ENNReal.rpow_le_rpow_iff hp0,
    schattenENorm_rpow_eq_tsum_basis b (fun j k hjk ↦ by
      rw [hθ j, hθ k, inner_smul_left, inner_smul_right, b.orthonormal.2 hjk, mul_zero,
        mul_zero]) hp, tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have h := ENNReal.rpow_le_rpow (hF F) hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    Finset.sum_coe_sort F fun k ↦ ENNReal.ofReal |θ k| ^ p] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ ↦ ?_) h
  rw [← ofReal_norm_eq_coe_nnnorm', hnorm]

include hH in
/-- **Every unitary of `1 + B_p(H)` is reached by a minimizing one-parameter group**
([ALV14, §A.1]): if the scalar part of `g` is `1`, then `g = e^x` with `x ∈ B_p(H)` skew-adjoint,
`‖x‖ ≤ π` (the operator norm) and `d_p(1, g) = ‖x‖_p`. -/
theorem exists_exp_eq_dist (g : UnitaryGroup Aₚ) (hg : (ofLp (UnitaryGroup.val g)).fst = 1) :
    ∃ (x : Schatten H p) (hx : star x = -x), ‖x.toCLM‖ ≤ Real.pi ∧
      UnitaryGroup.exp (A := Aₚ) (skewOfIdeal x hx) = g ∧
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).dist 1 g = ENNReal.ofReal ‖x‖ := by
  set k : Schatten H p := (ofLp (UnitaryGroup.val g)).snd with hk
  have hop : opU g - 1 = k.toCLM := by
    have e : opU g = algebraMap ℝ (H →L[ℂ] H) (ofLp (UnitaryGroup.val g)).fst + k.toCLM := rfl
    rw [e, hg, map_one, add_sub_cancel_left]
  obtain ⟨y, b, hys, hyn, hyexp, hyb⟩ := exists_skew_log (opU_mem g)
    (by rw [hop]; exact k.isCompactOperator)
  have hy : schattenENorm p y < ⊤ := by
    rw [hyb, hop]
    exact (schattenENorm_mul_le' (Fact.out : 1 ≤ p) k.toCLM b).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top k.schattenENorm_lt_top)
  have hx : star (Schatten.mk y hy) = -Schatten.mk y hy := Subtype.ext hys
  have hexp : UnitaryGroup.exp (A := Aₚ) (skewOfIdeal (Schatten.mk y hy) hx) = g := by
    refine Subtype.ext ((isSymmetricNormIdeal_schatten hH).injective_unitizationHom ?_)
    exact ((isSymmetricNormIdeal_schatten hH).unitizationHom_exp_skewOfIdeal _ hx).trans hyexp
  refine ⟨Schatten.mk y hy, hx, hyn, hexp, ?_⟩
  rw [← hexp]
  exact dist_one_exp_of_opNorm_le hH hx hyn

end Schatten

/-! ### The restricted Grassmannian with the `p`-norm -/

namespace Restricted

variable {P : selfAdjoint (H →L[ℂ] H)} (hH : ¬ FiniteDimensional ℂ H)

local notation "𝔲res" => skewAdjoint.submodule ℝ (Restricted p P)

include hH in
/-- **`‖[P, X]‖_p ≤ d(1, e^X k)`** for `X` codiagonal with `‖X‖ ≤ π/2` (the operator norm) and
`k` in the isotropy of `P`, where `d` is the distance of the seminorm `‖[P, X]‖_p` in `U_res`. -/
theorem le_dist_exp_mul_centralizer_of_opNorm_le (hP : IsIdempotentElem (P : H →L[ℂ] H)) {X : 𝔲res}
    (hX : X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace)
    (hπ : ‖(X : Restricted p P).toCLM‖ ≤ Real.pi / 2)
    {k : RestrictedUnitary p P} (hk : k ∈ Subgroup.centralizer {symmetry (p := p) hP}) :
    ENNReal.ofReal ‖comm (X : Restricted p P)‖ ≤
      (MBLieGroup.leftFinsler (commFinsler p P)).dist 1 (UnitaryGroup.exp X * k) := by
  have h := dist_cartan_le hH hP 1 (UnitaryGroup.exp X * k)
  have hx2 : ‖(2 : ℝ) • codiag hP X hX‖ = 2 * ‖comm (X : Restricted p P)‖ := by
    rw [norm_smul, Real.norm_ofNat, norm_codiag]
  have hop : ‖((2 : ℝ) • codiag hP X hX).toCLM‖ ≤ Real.pi := by
    change ‖(2 : ℝ) • (X : Restricted p P).toCLM‖ ≤ Real.pi
    rw [norm_smul, Real.norm_ofNat]
    linarith
  rw [cartan_one, cartan_exp_mul hH hP hX hk,
    Schatten.dist_one_exp_of_opNorm_le hH _ hop, hx2,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h

include hH in
/-- **The distance from `g e^X` to the coset of `g` is `‖[P, X]‖_p`**, for `X` codiagonal with
`‖X‖ ≤ π/2` (the operator norm). -/
theorem iInf_dist_exp_mul_centralizer_of_opNorm_le
    (hP : IsIdempotentElem (P : H →L[ℂ] H)) {X : 𝔲res}
    (hX : X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace)
    (hπ : ‖(X : Restricted p P).toCLM‖ ≤ Real.pi / 2) (g : RestrictedUnitary p P) :
    ⨅ k : Subgroup.centralizer {symmetry (p := p) hP},
      (MBLieGroup.leftFinsler (commFinsler p P)).dist g (g * UnitaryGroup.exp X * k) =
      ENNReal.ofReal ‖comm (X : Restricted p P)‖ := by
  have e : ∀ k : Subgroup.centralizer {symmetry (p := p) hP},
      (MBLieGroup.leftFinsler (commFinsler p P)).dist g (g * UnitaryGroup.exp X * k) =
      (MBLieGroup.leftFinsler (commFinsler p P)).dist 1 (UnitaryGroup.exp X * k) := fun k ↦ by
    have h := MBLieGroup.dist_mul_left (ν := commFinsler p P) g 1 (UnitaryGroup.exp X * k)
    rwa [mul_one, ← mul_assoc] at h
  simp only [e]
  refine le_antisymm ?_ (le_iInf fun k ↦ le_dist_exp_mul_centralizer_of_opNorm_le hH hP hX hπ k.2)
  refine (iInf_le _ (1 : Subgroup.centralizer {symmetry (p := p) hP})).trans ?_
  rw [Subgroup.coe_one, mul_one]
  exact (UnitaryGroup.isExp_exp (A := Restricted p P)).dist_one_exp_le (commFinsler p P) X

include hH in
/-- **Geodesics of the restricted Grassmannian are minimizing up to the operator norm `π/2`,
for the metric of the `p`-norm** ([AL08], [ALV14]). On the manifold `U_res / Z(2P - 1)` with the
quotient metric of the seminorm `‖[P, X]‖_p`, for `X` codiagonal with `‖X‖ ≤ π/2` (the operator
norm) the distance between `π(g)` and `π(g e^X)` is `‖X‖_p = ‖[P, X]‖_p`: the curve
`t ↦ g e^{tX} P e^{-tX} g*` is minimizing. -/
theorem exists_isSlice_centralizer_comm_of_opNorm_le (hP : IsIdempotentElem (P : H →L[ℂ] H)) :
    ∃ (V : Set (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace)
      (τ : RestrictedUnitary p P →
        (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace)
      (hS : MBLieGroup.IsSlice 𝔲res
        (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace
        (Subgroup.centralizer {symmetry (p := p) hP}) V
        (fun x ↦ UnitaryGroup.exp (x : 𝔲res)) τ),
      (∀ g h : RestrictedUnitary p P,
        (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist (hS.proj g) (hS.proj h) =
        ⨅ k : Subgroup.centralizer {symmetry (p := p) hP},
          (MBLieGroup.leftFinsler (commFinsler p P)).dist g (h * k)) ∧
      ∀ (g : RestrictedUnitary p P) (X : 𝔲res),
        X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace →
        ‖(X : Restricted p P).toCLM‖ ≤ Real.pi / 2 →
        (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist
          (hS.proj g) (hS.proj (g * UnitaryGroup.exp X)) =
          ENNReal.ofReal ‖comm (X : Restricted p P)‖ := by
  have hcl : IsClosed ((skewAdjoint.submodule ℝ (Restricted p P) :
      Submodule ℝ (Restricted p P)) : Set (Restricted p P)) :=
    isClosed_eq continuous_star continuous_neg
  have : CompleteSpace 𝔲res := hcl.completeSpace_coe
  have : T2Space (RestrictedUnitary p P) :=
    inferInstanceAs (T2Space (unitary (Restricted p P) : Set (Restricted p P)))
  have hK := UnitaryGroup.isSplitLieSubgroup_centralizer (symmetry_mul_self (p := p) hP)
  obtain ⟨V, τ, hS, -, hd⟩ :=
    hK.exists_isSlice_dist UnitaryGroup.isExp_exp (isAdInvariantOn_commFinsler hP)
  refine ⟨V, τ, hS, hd, fun g X hX hπ ↦ ?_⟩
  rw [hd g (g * UnitaryGroup.exp X)]
  exact iInf_dist_exp_mul_centralizer_of_opNorm_le hH hP hX hπ g

end Restricted

end LocallyConvex.LieGroups
