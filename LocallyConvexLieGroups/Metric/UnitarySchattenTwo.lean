/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.GrassmannianRestrictedMetric
public import LocallyConvexLieGroups.Metric.QuotientLift
public import LocallyConvexLieGroups.ForMathlib.SchattenTwoCompact
public import LocallyConvexLieGroups.ForMathlib.SphereAngle

/-!
# The Hilbert–Schmidt unitary group: the optimal radius

Let `H` be an infinite-dimensional complex Hilbert space and `U₂` the unitary group of
`ℝ 1 + B₂(H)`, with the bi-invariant Riemannian metric of the Hilbert–Schmidt norm. In
`Metric/UnitarySchatten.lean`, `d₂(1, e^x) = ‖x‖₂` is obtained for `‖x‖₂ < π` from the general
theory of [Lar19, §5.3.1]. Here the condition is on the operator norm ([AL08]):

  `d₂(1, e^x) = ‖x‖₂` for `x ∈ B₂(H)` skew-adjoint with `‖x‖ ≤ π`,

so there are minimizing one-parameter groups of arbitrary length. With the Cartan embedding
of `Metric/GrassmannianRestrictedMetric.lean` this gives the minimality of the geodesics
`t ↦ g e^{tX} P e^{-tX} g*` of the restricted Grassmannian, for the Hilbert–Schmidt metric, as
long as `‖X‖ ≤ π/2` in the operator norm.

## Proof

It is the argument of [AL08] with spheres, along a Hilbert basis `(bⱼ)` of eigenvectors of
`x`, `x bⱼ = i θⱼ bⱼ` (`exists_hilbertBasis_eigen_of_isCompactOperator`). For a `C¹` curve `u`
in `U₂` with `ξ = u⁻¹ u'`, each `t ↦ u(t) bⱼ` is a curve in the unit sphere of `H` with speed
`‖ξ bⱼ‖`, so the angle between its endpoints is at most `∫ ‖ξ bⱼ‖`
(`InnerProductGeometry.angle_le_integral_norm_deriv`). By Minkowski's inequality for integrals,
for every finite set `F` of indices,

  `(∑_{j ∈ F} ∠(u(a) bⱼ, u(b) bⱼ)²)^{1/2} ≤ ∫ (∑_{j ∈ F} ‖ξ bⱼ‖²)^{1/2} ≤ ∫ ‖ξ‖₂ = L₂(u)`

(`SchattenTwo.norm_angleVec_le_length`). The left hand side satisfies the triangle inequality,
so it is bounded by the distance (`SchattenTwo.norm_angleVec_le_dist`). For `g = 1` and
`h = e^x` the angles are `|θⱼ|` when `|θⱼ| ≤ π`, and `∑ⱼ θⱼ² = ‖x‖₂²`.

In [AL08] the operator `x` is first assumed to have finite spectrum, with one sphere of
`B₂(H)` for each spectral projection, and the general case follows by approximation. With one
sphere of `H` for each vector of the eigenbasis no approximation is needed.

## Main results

* `SchattenTwo.norm_angleVec_le_dist`: `(∑_{j ∈ F} ∠(g bⱼ, h bⱼ)²)^{1/2} ≤ d₂(g, h)` for every
  Hilbert basis `(bⱼ)` and every finite set `F`.
* `SchattenTwo.dist_one_exp_of_eigen`, `SchattenTwo.dist_one_exp_of_opNorm_le`:
  `d₂(1, e^x) = ‖x‖₂` if `‖x‖ ≤ π`.
* `Restricted.iInf_dist_exp_mul_centralizer_two`,
  `Restricted.exists_isSlice_centralizer_comm_two`: in the restricted Grassmannian with the
  quotient metric of `‖[P, X]‖₂`, `d(π(g), π(g e^X)) = ‖X‖₂` for `X` codiagonal with
  `‖X‖ ≤ π/2`.

## Subtleties

* Only `p = 2`. For the `p`-Schatten norms with `p > 2` the proof of [AL08] uses the trace
  inequalities of Jensen type of Hansen and Pedersen, and for all symmetric norms the proof of
  [ALV14] uses Thompson's formula `e^x e^y = e^{u x u* + v y v*}`; neither is formalized.
* The bounds `π` and `π/2` on the operator norm are optimal, and the value `π` is allowed.
* Nothing is claimed on the uniqueness of the minimizing curve (it holds for `‖x‖ < π`).
* The angles are those of the real inner product `Re ⟨·, ·⟩` of `H`.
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

/-- The norm of `ℝ^κ` is monotone on the positive cone. -/
theorem EuclideanSpace.norm_le_norm_of_le {κ : Type*} [Fintype κ] {x y : EuclideanSpace ℝ κ}
    (h0 : ∀ j, 0 ≤ x j) (h : ∀ j, x j ≤ y j) : ‖x‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  exact pow_le_pow_left₀ (h0 j) (h j) 2

/-- `e^T v = e^μ v` for an eigenvector `v` of `T` of eigenvalue `μ`. -/
theorem exp_apply_of_apply_eq_smul (T : H →L[ℂ] H) {v : H} {μ : ℂ} (h : T v = μ • v) :
    NormedSpace.exp T v = Complex.exp μ • v := by
  have hpow : ∀ n : ℕ, (T ^ n) v = μ ^ n • v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      change (T ^ n) (T v) = _
      rw [h, map_smul, ih, smul_smul, pow_succ, mul_comm]
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℂ) T
  have h1 := (ContinuousLinearMap.apply ℂ H v).map_tsum hs
  have h2 : NormedSpace.exp T = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • T ^ n :=
    congrFun (NormedSpace.exp_eq_tsum ℂ) T
  have h3 : Complex.exp μ = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • μ ^ n := by
    rw [Complex.exp_eq_exp_ℂ]
    exact congrFun (NormedSpace.exp_eq_tsum ℂ) μ
  have hsμ := NormedSpace.expSeries_summable' (𝕂 := ℂ) μ
  rw [h2, h3, ← hsμ.tsum_smul_const]
  refine h1.trans (tsum_congr fun n ↦ ?_)
  change (n.factorial : ℂ)⁻¹ • (T ^ n) v = _
  rw [hpow, smul_assoc]

/-- `∑_{j ∈ F} ‖T bⱼ‖² ≤ ‖T‖₂²` for a Hilbert basis `(bⱼ)`. -/
theorem Schatten.sum_norm_sq_le {ι : Type v} (b : HilbertBasis ι ℂ H) (T : Schatten H 2)
    (F : Finset ι) : ∑ j ∈ F, ‖T.toCLM (b j)‖ ^ 2 ≤ ‖T‖ ^ 2 := by
  have h1 : ∑ j ∈ F, (‖T.toCLM (b j)‖₊ : ℝ≥0∞) ^ 2 ≤ hsSq b T.toCLM := _root_.sum_le_tsum F
  rw [← schattenENorm_two_rpow b, ← Schatten.ofReal_norm, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (norm_nonneg _)] at h1
  simp only [enn_sq_eq_ofReal] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

namespace SchattenTwo

local notation "A₂" => WithLp 1 (Unitization ℝ (Schatten H 2))

local notation "𝔲₂" => skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ (Schatten H 2)))

variable (hH : ¬ FiniteDimensional ℂ H)

/-- The operator `λ + x` of an element `(λ, x)` of `ℝ 1 + B₂(H)`, as a continuous linear map. -/
def opL : A₂ →L[ℝ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous (unitizationHom (Schatten.incl H 2)).toAlgHom.toLinearMap 1 fun b ↦ by
    rw [one_mul]
    exact (isSymmetricNormIdeal_schatten hH).norm_unitizationHom_le b

/-- `opL` is the homomorphism `(λ, x) ↦ λ + x`. -/
theorem opL_apply (a : A₂) : opL hH a = unitizationHom (Schatten.incl H 2) a := rfl

/-- The evaluation at a vector, as a real continuous linear map. -/
def evalL (v : H) : (H →L[ℂ] H) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ

omit [CompleteSpace H] in
/-- `evalL v T = T v`. -/
theorem evalL_apply (v : H) (T : H →L[ℂ] H) : evalL v T = T v := rfl

variable {ι : Type v} (b : HilbertBasis ι ℂ H)

/-- The real inner product of `H`, for the angles. -/
local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- The angles between the images of the vectors of the basis by two unitaries. -/
def angleVec (F : Finset ι) (g h : UnitaryGroup A₂) : EuclideanSpace ℝ F :=
  toLp 2 fun j ↦ InnerProductGeometry.angle
    (unitizationHom (Schatten.incl H 2) (UnitaryGroup.val g) (b j))
    (unitizationHom (Schatten.incl H 2) (UnitaryGroup.val h) (b j))

/-- The operator of a unitary of `ℝ 1 + B₂(H)` is an isometry. -/
theorem norm_op_apply (g : UnitaryGroup A₂) (v : H) :
    ‖unitizationHom (Schatten.incl H 2) (UnitaryGroup.val g) v‖ = ‖v‖ :=
  Unitary.norm_map ⟨_, unitizationHom_mem_unitary (Schatten.incl H 2) (UnitaryGroup.val_mem g)⟩ v

/-- The angles from a unitary to itself vanish. -/
theorem angleVec_self (F : Finset ι) (g : UnitaryGroup A₂) : angleVec b F g g = 0 := by
  ext j
  have hne : unitizationHom (Schatten.incl H 2) (UnitaryGroup.val g) (b j) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_op_apply, b.orthonormal.1 j]
    exact one_ne_zero
  exact InnerProductGeometry.angle_self hne

/-- Triangle inequality for the angles. -/
theorem norm_angleVec_le (F : Finset ι) (g h k : UnitaryGroup A₂) :
    ‖angleVec b F g k‖ ≤ ‖angleVec b F g h‖ + ‖angleVec b F h k‖ := by
  refine (EuclideanSpace.norm_le_norm_of_le (y := angleVec b F g h + angleVec b F h k)
    (fun j ↦ InnerProductGeometry.angle_nonneg _ _) fun j ↦ ?_).trans (norm_add_le _ _)
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

include hH in
/-- **The angles are bounded by the length**: for a `C¹` curve `γ` of the Hilbert–Schmidt
unitary group, `(∑_{j ∈ F} ∠(γ(a) bⱼ, γ(b) bⱼ)²)^{1/2} ≤ L₂(γ)`. -/
theorem norm_angleVec_le_length (F : Finset ι) {γ : ℝ → UnitaryGroup A₂}
    (hγ : IsCkCurve 𝔲₂ 1 γ) {a c : ℝ} (hac : a ≤ c) :
    ‖angleVec b F (γ a) (γ c)‖ ≤
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲₂)).toFinslerLengthStructure.length
        γ a c := by
  set ξ : ℝ → 𝔲₂ := fun t ↦ MBLieGroup.leftTriv 𝔲₂ (velocity 𝔲₂ γ t) with hξ
  have hξc : Continuous ξ := MBLieGroup.continuous_leftTriv_velocity hγ
  have hd := UnitaryGroup.hasDerivAt_val_velocity hγ
  have hvc : Continuous fun t ↦ UnitaryGroup.val (γ t) :=
    continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt
  set w : ι → ℝ → H := fun j t ↦
    evalL (b j) (opL hH (UnitaryGroup.val (γ t) * (ξ t : A₂))) with hw
  have hwc : ∀ j, Continuous (w j) := fun j ↦
    (evalL (b j)).continuous.comp ((opL hH).continuous.comp
      (hvc.mul (continuous_subtype_val.comp hξc)))
  have hwd : ∀ j t, HasDerivAt
      (fun r ↦ unitizationHom (Schatten.incl H 2) (UnitaryGroup.val (γ r)) (b j)) (w j t) t :=
    fun j t ↦ ((evalL (b j)).comp (opL hH)).hasFDerivAt.comp_hasDerivAt t (hd t)
  -- the norm of the velocities
  have hwn : ∀ j t, ‖w j t‖ = ‖(ofLp (ξ t : A₂)).snd.toCLM (b j)‖ := fun j t ↦ by
    have hfst := fst_eq_zero_of_mem_skewAdjoint (ξ t).2
    have e : unitizationHom (Schatten.incl H 2) (ξ t : A₂) = (ofLp (ξ t : A₂)).snd.toCLM := by
      rw [unitizationHom_apply, hfst, map_zero, zero_add]
      rfl
    simp only [hw, evalL_apply, opL_apply, map_mul,
      e]
    exact norm_op_apply (γ t) _
  set V : ℝ → EuclideanSpace ℝ F := fun t ↦ toLp 2 fun j ↦ ‖w j t‖ with hV
  have hVc : Continuous V :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (hwc j).norm)
  have hVn : ∀ t, ‖V t‖ ≤ ‖ξ t‖ := fun t ↦ by
    have hfst := fst_eq_zero_of_mem_skewAdjoint (ξ t).2
    have h := Schatten.sum_norm_sq_le b (ofLp (ξ t : A₂)).snd F
    rw [EuclideanSpace.norm_eq]
    have e : ‖ξ t‖ = ‖(ofLp (ξ t : A₂)).snd‖ := norm_eq_norm_snd hfst
    rw [e, ← Real.sqrt_sq (norm_nonneg (ofLp (ξ t : A₂)).snd)]
    refine Real.sqrt_le_sqrt ?_
    rw [← Finset.sum_coe_sort F fun j ↦ ‖(ofLp (ξ t : A₂)).snd.toCLM (b j)‖ ^ 2] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) h
    simp only [hV, Real.norm_eq_abs, abs_norm, hwn]
  have hcomp : ∀ j : F, (∫ t in a..c, V t) j = ∫ t in a..c, ‖w j t‖ :=
    fun j ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm
      (hVc.intervalIntegrable a c)).symm
  have hang : ∀ j : F, angleVec b F (γ a) (γ c) j ≤ (∫ t in a..c, V t) j := fun j ↦ by
    rw [hcomp j]
    change InnerProductGeometry.angle
      (unitizationHom (Schatten.incl H 2) (UnitaryGroup.val (γ a)) (b j))
      (unitizationHom (Schatten.incl H 2) (UnitaryGroup.val (γ c)) (b j)) ≤ _
    exact InnerProductGeometry.angle_le_integral_norm_deriv (E := H)
      (c := fun r ↦ unitizationHom (Schatten.incl H 2) (UnitaryGroup.val (γ r)) (b j))
      (c' := w j) hac (hwd j) (hwc j) fun t ↦ by rw [norm_op_apply, b.orthonormal.1 j]
  refine (EuclideanSpace.norm_le_norm_of_le
    (fun j ↦ InnerProductGeometry.angle_nonneg _ _) hang).trans ?_
  refine (intervalIntegral.norm_integral_le_integral_norm hac).trans ?_
  change _ ≤ ∫ t in a..c, ‖ξ t‖
  exact intervalIntegral.integral_mono_on hac (hVc.norm.intervalIntegrable a c)
    (hξc.norm.intervalIntegrable a c) fun t _ ↦ hVn t

include hH in
/-- The angles are bounded by the length of a chain of arcs. -/
theorem norm_angleVec_le_of_reach (F : Finset ι) {g h : UnitaryGroup A₂} {L : ℝ}
    (hr : (MBLieGroup.leftFinsler
      (MBLieGroup.normFinsler 𝔲₂)).toFinslerLengthStructure.Reach g h L) :
    ‖angleVec b F g h‖ ≤ L := by
  induction hr with
  | refl x => rw [angleVec_self, norm_zero]
  | @cons γ a c y L hγ hac _ ih =>
    exact (norm_angleVec_le b F _ (γ c) _).trans
      (add_le_add (norm_angleVec_le_length hH b F hγ hac) ih)

include hH in
/-- **The angles are bounded by the distance** of the Hilbert–Schmidt norm:
`(∑_{j ∈ F} ∠(g bⱼ, h bⱼ)²)^{1/2} ≤ d₂(g, h)`. -/
theorem norm_angleVec_le_dist (F : Finset ι) (g h : UnitaryGroup A₂) :
    ENNReal.ofReal ‖angleVec b F g h‖ ≤
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲₂)).dist g h :=
  le_iInf fun L ↦ ENNReal.ofReal_le_ofReal (norm_angleVec_le_of_reach hH b F L.2)

omit [CompleteSpace H] in
/-- The angle between a unit vector `v` and `e^{iθ} v` is `|θ|`, for `|θ| ≤ π`. -/
theorem angle_exp_smul {v : H} (hv : ‖v‖ = 1) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    InnerProductGeometry.angle v (Complex.exp (θ * Complex.I) • v) = |θ| := by
  have hin : inner ℝ v (Complex.exp (θ * Complex.I) • v) = Real.cos θ := by
    rw [real_inner_eq_re_inner ℂ, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    simp [Complex.exp_ofReal_mul_I_re]
  rw [InnerProductGeometry.angle, hin, norm_smul, Complex.norm_exp_ofReal_mul_I, hv, mul_one,
    mul_one, div_one, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hθ]

include hH in
/-- **One-parameter groups are short in the Hilbert–Schmidt unitary group, up to the operator
norm `π`** ([AL08]): if the skew-adjoint Hilbert–Schmidt operator `x` is diagonal in the Hilbert
basis `(bⱼ)`, `x bⱼ = i θⱼ bⱼ`, with `|θⱼ| ≤ π` for all `j`, then `d₂(1, e^x) = ‖x‖₂`. -/
theorem dist_one_exp_of_eigen {x : Schatten H 2} (hx : star x = -x) {θ : ι → ℝ}
    (hθ : ∀ j, x.toCLM (b j) = ((θ j : ℂ) * Complex.I) • b j) (hπ : ∀ j, |θ j| ≤ Real.pi) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲₂)).dist 1
      (UnitaryGroup.exp (A := A₂) (skewOfIdeal x hx)) = ENNReal.ofReal ‖x‖ := by
  refine le_antisymm ?_ ?_
  · have h := (UnitaryGroup.isExp_exp (A := A₂)).dist_one_exp_le
      (MBLieGroup.normFinsler 𝔲₂) (skewOfIdeal x hx)
    exact h.trans (le_of_eq (congrArg ENNReal.ofReal (norm_skewOfIdeal x hx)))
  · have hF : ∀ F : Finset ι, ENNReal.ofReal (√(∑ j ∈ F, ‖x.toCLM (b j)‖ ^ 2)) ≤
        (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲₂)).dist 1
          (UnitaryGroup.exp (A := A₂) (skewOfIdeal x hx)) := fun F ↦ by
      refine le_of_eq_of_le ?_ (norm_angleVec_le_dist hH b F 1
        (UnitaryGroup.exp (A := A₂) (skewOfIdeal x hx)))
      congr 1
      rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort F fun j ↦ ‖x.toCLM (b j)‖ ^ 2]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : angleVec b F 1 (UnitaryGroup.exp (A := A₂) (skewOfIdeal x hx)) j = |θ j| := by
        change InnerProductGeometry.angle
          (unitizationHom (Schatten.incl H 2) (UnitaryGroup.val (1 : UnitaryGroup A₂)) (b j))
          (unitizationHom (Schatten.incl H 2)
            (UnitaryGroup.val (UnitaryGroup.exp (A := A₂) (skewOfIdeal x hx))) (b j)) = _
        rw [UnitaryGroup.val_one, map_one,
          (isSymmetricNormIdeal_schatten hH).unitizationHom_exp_skewOfIdeal x hx,
          Schatten.incl_apply, exp_apply_of_apply_eq_smul _ (hθ j)]
        exact angle_exp_smul (b.orthonormal.1 j) (hπ j)
      rw [h1, hθ j, norm_smul, b.orthonormal.1 j, mul_one, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    have hsq : ENNReal.ofReal ‖x‖ ^ 2 = ∑' j, (‖x.toCLM (b j)‖₊ : ℝ≥0∞) ^ 2 := by
      rw [Schatten.ofReal_norm, ← ENNReal.rpow_two, schattenENorm_two_rpow b]
      rfl
    have h2 : ENNReal.ofReal ‖x‖ ^ 2 ≤ (MBLieGroup.leftFinsler
        (MBLieGroup.normFinsler 𝔲₂)).dist 1
          (UnitaryGroup.exp (A := A₂) (skewOfIdeal x hx)) ^ 2 := by
      rw [hsq, tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ le_of_eq_of_le ?_ (pow_le_pow_left' (hF F) 2)
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      simp only [enn_sq_eq_ofReal]
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2

include hH in
/-- **One-parameter groups are short in the Hilbert–Schmidt unitary group, up to the operator
norm `π`** ([AL08]): for `x` Hilbert–Schmidt and skew-adjoint with `‖x‖ ≤ π` (the operator
norm), `d₂(1, e^x) = ‖x‖₂`. -/
theorem dist_one_exp_of_opNorm_le {x : Schatten H 2} (hx : star x = -x)
    (hπ : ‖x.toCLM‖ ≤ Real.pi) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲₂)).dist 1
      (UnitaryGroup.exp (A := A₂) (skewOfIdeal x hx)) = ENNReal.ofReal ‖x‖ := by
  have hs : star x.toCLM = -x.toCLM := congrArg Schatten.toCLM hx
  obtain ⟨ι, b, θ, hθ⟩ :=
    exists_hilbertBasis_eigen_of_isCompactOperator (Schatten.isCompactOperator_toCLM x) hs
  refine dist_one_exp_of_eigen hH b hx hθ fun j ↦ ?_
  have h := x.toCLM.le_opNorm (b j)
  rw [hθ j, norm_smul, b.orthonormal.1 j, mul_one, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, mul_one] at h
  exact h.trans hπ

end SchattenTwo

/-! ### The restricted Grassmannian with the Hilbert–Schmidt metric -/

namespace Restricted

variable {P : selfAdjoint (H →L[ℂ] H)} (hH : ¬ FiniteDimensional ℂ H)

local notation "𝔲res" => skewAdjoint.submodule ℝ (Restricted 2 P)

include hH in
/-- **`‖[P, X]‖₂ ≤ d(1, e^X k)`** for `X` codiagonal with `‖X‖ ≤ π/2` (the operator norm) and
`k` in the isotropy of `P`, where `d` is the distance of the seminorm `‖[P, X]‖₂` in `U_res`. -/
theorem le_dist_exp_mul_centralizer_two (hP : IsIdempotentElem (P : H →L[ℂ] H)) {X : 𝔲res}
    (hX : X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := 2) hP)).antiFixedSpace)
    (hπ : ‖(X : Restricted 2 P).toCLM‖ ≤ Real.pi / 2)
    {k : RestrictedUnitary 2 P} (hk : k ∈ Subgroup.centralizer {symmetry (p := 2) hP}) :
    ENNReal.ofReal ‖comm (X : Restricted 2 P)‖ ≤
      (MBLieGroup.leftFinsler (commFinsler 2 P)).dist 1 (UnitaryGroup.exp X * k) := by
  have h := dist_cartan_le hH hP 1 (UnitaryGroup.exp X * k)
  have hx2 : ‖(2 : ℝ) • codiag hP X hX‖ = 2 * ‖comm (X : Restricted 2 P)‖ := by
    rw [norm_smul, Real.norm_ofNat, norm_codiag]
  have hop : ‖((2 : ℝ) • codiag hP X hX).toCLM‖ ≤ Real.pi := by
    change ‖(2 : ℝ) • (X : Restricted 2 P).toCLM‖ ≤ Real.pi
    rw [norm_smul, Real.norm_ofNat]
    linarith
  rw [cartan_one, cartan_exp_mul hH hP hX hk,
    SchattenTwo.dist_one_exp_of_opNorm_le hH _ hop, hx2,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h

include hH in
/-- **The distance from `g e^X` to the coset of `g` is `‖[P, X]‖₂`**, for `X` codiagonal with
`‖X‖ ≤ π/2` (the operator norm). -/
theorem iInf_dist_exp_mul_centralizer_two (hP : IsIdempotentElem (P : H →L[ℂ] H)) {X : 𝔲res}
    (hX : X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := 2) hP)).antiFixedSpace)
    (hπ : ‖(X : Restricted 2 P).toCLM‖ ≤ Real.pi / 2) (g : RestrictedUnitary 2 P) :
    ⨅ k : Subgroup.centralizer {symmetry (p := 2) hP},
      (MBLieGroup.leftFinsler (commFinsler 2 P)).dist g (g * UnitaryGroup.exp X * k) =
      ENNReal.ofReal ‖comm (X : Restricted 2 P)‖ := by
  have e : ∀ k : Subgroup.centralizer {symmetry (p := 2) hP},
      (MBLieGroup.leftFinsler (commFinsler 2 P)).dist g (g * UnitaryGroup.exp X * k) =
      (MBLieGroup.leftFinsler (commFinsler 2 P)).dist 1 (UnitaryGroup.exp X * k) := fun k ↦ by
    have h := MBLieGroup.dist_mul_left (ν := commFinsler 2 P) g 1 (UnitaryGroup.exp X * k)
    rwa [mul_one, ← mul_assoc] at h
  simp only [e]
  refine le_antisymm ?_ (le_iInf fun k ↦ le_dist_exp_mul_centralizer_two hH hP hX hπ k.2)
  refine (iInf_le _ (1 : Subgroup.centralizer {symmetry (p := 2) hP})).trans ?_
  rw [Subgroup.coe_one, mul_one]
  exact (UnitaryGroup.isExp_exp (A := Restricted 2 P)).dist_one_exp_le (commFinsler 2 P) X

include hH in
/-- **Geodesics of the restricted Grassmannian are minimizing up to the operator norm `π/2`,
for the Hilbert–Schmidt metric** ([AL08]). On the manifold `U_res / Z(2P - 1)` with the
quotient metric of the seminorm `‖[P, X]‖₂`, for `X` codiagonal with `‖X‖ ≤ π/2` (the operator
norm) the distance between `π(g)` and `π(g e^X)` is `‖X‖₂ = ‖[P, X]‖₂`: the curve
`t ↦ g e^{tX} P e^{-tX} g*` is minimizing. -/
theorem exists_isSlice_centralizer_comm_two (hP : IsIdempotentElem (P : H →L[ℂ] H)) :
    ∃ (V : Set (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := 2) hP)).antiFixedSpace)
      (τ : RestrictedUnitary 2 P →
        (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := 2) hP)).antiFixedSpace)
      (hS : MBLieGroup.IsSlice 𝔲res
        (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := 2) hP)).antiFixedSpace
        (Subgroup.centralizer {symmetry (p := 2) hP}) V
        (fun x ↦ UnitaryGroup.exp (x : 𝔲res)) τ),
      (∀ g h : RestrictedUnitary 2 P,
        (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist (hS.proj g) (hS.proj h) =
        ⨅ k : Subgroup.centralizer {symmetry (p := 2) hP},
          (MBLieGroup.leftFinsler (commFinsler 2 P)).dist g (h * k)) ∧
      ∀ (g : RestrictedUnitary 2 P) (X : 𝔲res),
        X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := 2) hP)).antiFixedSpace →
        ‖(X : Restricted 2 P).toCLM‖ ≤ Real.pi / 2 →
        (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist
          (hS.proj g) (hS.proj (g * UnitaryGroup.exp X)) =
          ENNReal.ofReal ‖comm (X : Restricted 2 P)‖ := by
  have hcl : IsClosed ((skewAdjoint.submodule ℝ (Restricted 2 P) :
      Submodule ℝ (Restricted 2 P)) : Set (Restricted 2 P)) :=
    isClosed_eq continuous_star continuous_neg
  have : CompleteSpace 𝔲res := hcl.completeSpace_coe
  have : T2Space (RestrictedUnitary 2 P) :=
    inferInstanceAs (T2Space (unitary (Restricted 2 P) : Set (Restricted 2 P)))
  have hK := UnitaryGroup.isSplitLieSubgroup_centralizer (symmetry_mul_self (p := 2) hP)
  obtain ⟨V, τ, hS, -, hd⟩ :=
    hK.exists_isSlice_dist UnitaryGroup.isExp_exp (isAdInvariantOn_commFinsler hP)
  refine ⟨V, τ, hS, hd, fun g X hX hπ ↦ ?_⟩
  rw [hd g (g * UnitaryGroup.exp X)]
  exact iInf_dist_exp_mul_centralizer_two hH hP hX hπ g

end Restricted

end LocallyConvex.LieGroups
