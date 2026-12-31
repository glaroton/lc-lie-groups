/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.GrassmannianRestricted
public import LocallyConvexLieGroups.Metric.UnitarySchatten
public import LocallyConvexLieGroups.Metric.UnitaryIdealGroup
public import LocallyConvexLieGroups.Metric.UnitaryOrbitMetric

/-!
# The restricted Grassmannian with the metric of the `p`-norm

Let `P` be an orthogonal projection of the infinite-dimensional Hilbert space `H`, `1 ≤ p < ∞`,
`U_res` the restricted unitary group and `Z = Z(2P - 1)` the isotropy of `P`, so that
`U_res / Z ≃ {u P u* : u ∈ U_res}` is the restricted Grassmannian
(`Metric/GrassmannianRestricted.lean`). The tangent vector at `P` of `t ↦ e^{tX} P e^{-tX}` is
`[X, P]`, and its `p`-norm defines the seminorm

  `ν(X) = ‖[P, X]‖_p`

on the Lie algebra of `U_res`. It vanishes exactly on the Lie algebra of `Z` and it is
`Ad(Z)`-invariant, so it has a quotient metric on `U_res / Z` ([Lar19, §3]): the speed of
`π ∘ u` is `‖[P, u⁻¹ u']‖_p`. For `p = 2` this is the Hilbert–Schmidt Riemannian metric of the
restricted Grassmannian ([AL08]).

The minimality of the geodesics is obtained from the unitary group `U_p` of `ℝ 1 + B_p(H)`
with the bi-invariant metric of the `p`-norm (`Metric/UnitarySchatten.lean`), by the **Cartan
embedding**

  `U_res / Z → U_p`, `u Z ↦ u s u* s`, `s = 2P - 1`:

`u s u* s - 1 = -2 [P, u] u* s` is `p`-Schatten, the map is smooth, it doubles the speed of the
curves, and it sends `e^X Z`, `X` codiagonal, to `e^{2X}`. Since `d_p(1, e^{2X}) = 2 ‖X‖_p` for
`2 ‖X‖_p < π` ([Lar19, §5.3.1]), the curve `t ↦ e^{tX} Z` is minimizing.

## Main definitions

* `Restricted.commFinsler p P`: the seminorm `X ↦ ‖[P, X]‖_p`.
* `Restricted.codiag`: a codiagonal element of the Lie algebra, as a `p`-Schatten operator.
* `Restricted.cartan`: the Cartan embedding `U_res → U(ℝ 1 + B_p(H))`.

## Main results

* `MBLieGroup.IsExp.dist_one_exp_le`: `d(1, e^w) ≤ ν(w)` for every left invariant metric.
* `Restricted.isAdInvariantOn_commFinsler`, `Restricted.quotSeminorm_commFinsler`: the seminorm
  is invariant under the isotropy and equal to its quotient seminorm.
* `Restricted.norm_codiag`: `‖X‖_p = ‖[P, X]‖_p` for `X` codiagonal.
* `Restricted.contMDiffMB_cartan`, `Restricted.norm_leftTriv_velocity_cartan`,
  `Restricted.dist_cartan_le`: the Cartan embedding is smooth, doubles the speed, and
  `d_p(g s g* s, h s h* s) ≤ 2 d(g, h)`.
* `Restricted.cartan_exp_mul`: the Cartan embedding of `e^X k` is `e^{2X}`.
* `Restricted.iInf_dist_exp_mul_centralizer`: `inf {d(g, g e^X k) : k ∈ Z} = ‖[P, X]‖_p` for
  `X` codiagonal with `‖[P, X]‖_p < π/2`.
* `Restricted.exists_isSlice_centralizer_comm`: **the quotient metric of the `p`-norm on the
  restricted Grassmannian**: its distance is `inf {d(g, h k) : k ∈ Z}`
  ([Lar19, Theorem 3.26(2)]), it separates points, and
  `d(π(g), π(g e^X)) = ‖X‖_p` for `X` codiagonal with `‖X‖_p < π/2`.

## Subtleties

* `ν` is a seminorm on the Lie algebra of `U_res`, not a norm: the left invariant structure of
  `ν` on `U_res` is degenerate, and the general result on the separation of points
  ([Lar19, Theorem 3.26(3)], which asks that the distance of the group controls its topology)
  does not apply. Here the quotient distance separates points because the Cartan embedding
  does not increase it, up to the factor `2`, and it is injective on `U_res / Z`.
* The condition is `‖X‖_p < π/2`, on the `p`-norm: it comes from the radius `π` of the
  exponential ball of `U_p` [Lar19, §5.3.1]. It is replaced by `‖X‖ ≤ π/2` in the operator norm
  in `Metric/UnitarySchattenRadius.lean`.
* The minimizing curve is unique for `1 < p < ∞` and `‖X‖ < π/2` in the operator norm
  (`Metric/UnitarySchattenUnique.lean`); for `p = 1` the norm is not strictly convex.
* The quotient distance induces the topology of the manifold `U_res / Z`
  (`Metric/GrassmannianRestrictedTopology.lean`).
* `H` is infinite-dimensional (the hypothesis `hH`), as in `Metric/UnitarySchatten.lean`: in
  finite dimension `B_p(H) = B(H)` is not a proper ideal.
* That the speed `‖[P, u⁻¹ u']‖_p` is the `p`-norm of the derivative of `u P u*` in `B_p(H)` is
  not stated: the orbit is not given a manifold structure inside `P + B_p(H)`.

## References

* [Lar19] G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their
  homogeneous spaces*, Forum Math. 31 (2019), §3, §5.3.
* [AL08] E. Andruchow, G. Larotonda, *Hopf–Rinow theorem in the Sato Grassmannian*, J. Funct.
  Anal. 255 (2008), 1692–1712.
* [ALV14] J. Antezana, G. Larotonda, A. Varela, *Optimal paths for symmetric actions in the
  unitary group*, Comm. Math. Phys. 328 (2014), 481–497.
* [SW85] G. Segal, G. Wilson, *Loop groups and equations of KdV type*, Publ. Math. Inst.
  Hautes Études Sci. 61 (1985), 5–65, §2.
-/

@[expose] public section

open Set Filter WithLp
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u

/-! ### One-parameter groups, for a left invariant metric -/

namespace MBLieGroup.IsExp

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  {exp : E → G} (h : IsExp E exp)

include h in
/-- **`d(1, e^w) ≤ ν(w)` for every left invariant metric**: the one-parameter group
`t ↦ e^{tw}` has constant speed `ν(w)`. No invariance of `ν` under `Ad` is needed. -/
theorem dist_one_exp_le (ν : FinslerSeminorm E) (w : E) :
    (leftFinsler ν).dist 1 (exp w) ≤ ENNReal.ofReal (ν w) := by
  have hα := h.isCkCurve_expPath 0 w
  have hd := (leftFinsler ν).toFinslerLengthStructure.dist_le hα zero_le_one
  have hlen := length_eq_integral ν hα (fun t ↦ h.hasLogDerivAt_expPath 0 w t) 0 1
  have hw : ∀ t : ℝ, AdAction ((exp (t • w))⁻¹, w) = w := fun t ↦ by
    rw [show (exp (t • w))⁻¹ = exp ((-t) • w) by rw [neg_smul, h.exp_neg]]
    exact h.AdAction_exp_self w (-t)
  simp only [sub_zero, FinslerMetric.length] at hlen
  simp only [hw, intervalIntegral.integral_const, sub_zero, one_smul] at hlen
  obtain ⟨e0, e1⟩ := h.expPath_ends 0 w
  rw [e0, e1, hlen, h.exp_zero] at hd
  exact hd

end MBLieGroup.IsExp

/-! ### The inclusion of an ideal in its unitization -/

section Inr

variable {I : Type u} [NonUnitalNormedRing I] [NormedSpace ℝ I] [IsScalarTower ℝ I I]
  [SMulCommClass ℝ I I]

variable (I) in
/-- The inclusion `x ↦ 0 + x` of `I` in `ℝ 1 + I`, as a continuous linear map. -/
def unitizationInrL : I →L[ℝ] WithLp 1 (Unitization ℝ I) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ toLp 1 (Unitization.inr x)
      map_add' := fun x y ↦ by rw [Unitization.inr_add]; rfl
      map_smul' := fun c x ↦ by rw [Unitization.inr_smul]; rfl } 1
    fun x ↦ by rw [one_mul]; exact (unitization_norm_inr x).le

@[simp] theorem ofLp_unitizationInrL (x : I) :
    ofLp (unitizationInrL I x) = Unitization.inr x := rfl

end Inr

namespace Restricted

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {p : ℝ} [Fact (1 ≤ p)] {P : selfAdjoint (H →L[ℂ] H)}

/-! ### The seminorm `‖[P, X]‖_p` -/

variable (p P) in
/-- **The seminorm `X ↦ ‖[P, X]‖_p`** on the Lie algebra of `U_res`. It vanishes exactly on the
Lie algebra of the isotropy of `P`. -/
def commFinsler : FinslerSeminorm (skewAdjoint.submodule ℝ (Restricted p P)) where
  toFun X := ‖comm (X : Restricted p P)‖
  nonneg' _ := norm_nonneg _
  add_le' X Y := by
    change ‖comm ((X : Restricted p P) + (Y : Restricted p P))‖ ≤ _
    rw [comm_add]
    exact norm_add_le _ _
  smul_eq' c hc X := by
    change ‖comm (c • (X : Restricted p P))‖ = _
    rw [comm_smul, norm_smul, Real.norm_of_nonneg hc]
  continuous' := continuous_norm.comp (continuous_comm.comp continuous_subtype_val)

theorem commFinsler_apply (X : skewAdjoint.submodule ℝ (Restricted p P)) :
    commFinsler p P X = ‖comm (X : Restricted p P)‖ := rfl

/-- `‖[P, u a u*]‖_p = ‖[P, a]‖_p` for `u` unitary commuting with `P`. -/
theorem norm_comm_conj_of_commute {u : Restricted p P} (hu : u ∈ unitary (Restricted p P))
    (hc : u.toCLM * (P : H →L[ℂ] H) = P * u.toCLM) (a : Restricted p P) :
    ‖comm (u * a * star u)‖ = ‖comm a‖ := by
  have hu' := mem_unitary_iff.1 hu
  refine Schatten.norm_eq_of_eq ?_
  rw [toCLM_comm, toCLM_comm, toCLM_mul, toCLM_mul, toCLM_star, opComm_conj_of_commute hc,
    schattenENorm_mul_unitary (Unitary.star_mem hu'), schattenENorm_unitary_mul hu']

/-- **The seminorm `‖[P, X]‖_p` is `Ad`-invariant under the isotropy of `P`.** -/
theorem isAdInvariantOn_commFinsler (hP : IsIdempotentElem (P : H →L[ℂ] H)) :
    MBLieGroup.IsAdInvariantOn (Subgroup.centralizer {symmetry (p := p) hP})
      (commFinsler p P) :=
  fun k hk X ↦ by
    change ‖comm ((MBLieGroup.LieAlg.toModel (MBLieGroup.Ad
      (skewAdjoint.submodule ℝ (Restricted p P)) k X) :
        skewAdjoint.submodule ℝ (Restricted p P)) : Restricted p P)‖ =
      ‖comm (X : Restricted p P)‖
    rw [UnitaryGroup.coe_Ad]
    exact norm_comm_conj_of_commute (UnitaryGroup.val_mem k)
      ((mem_centralizer_symmetry_iff hP k).1 hk) _

/-- `[P, X] = 0` on the Lie algebra of the isotropy. -/
theorem comm_eq_zero_of_mem_fixedSpace (hP : IsIdempotentElem (P : H →L[ℂ] H))
    {X : skewAdjoint.submodule ℝ (Restricted p P)}
    (hX : X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
      (symmetry (p := p) hP)).fixedSpace) : comm (X : Restricted p P) = 0 :=
  Subtype.ext (sub_eq_zero.2 ((mem_fixedSpace_symmetry_iff hP X).1 hX))

/-- **The quotient seminorm of `‖[P, X]‖_p` by the Lie algebra of the isotropy is
`‖[P, X]‖_p`**: the seminorm is constant on the classes. -/
theorem quotSeminorm_commFinsler (hP : IsIdempotentElem (P : H →L[ℂ] H))
    (X : skewAdjoint.submodule ℝ (Restricted p P)) :
    MBLieGroup.quotSeminorm (commFinsler p P)
      (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
        (symmetry (p := p) hP)).fixedSpace X = ‖comm (X : Restricted p P)‖ := by
  rw [MBLieGroup.quotSeminorm_apply]
  have e : ∀ z : (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
      (symmetry (p := p) hP)).fixedSpace,
      commFinsler p P (X - (z : skewAdjoint.submodule ℝ (Restricted p P))) =
        ‖comm (X : Restricted p P)‖ := fun z ↦ by
    change ‖comm ((X : Restricted p P) -
      ((z : skewAdjoint.submodule ℝ (Restricted p P)) : Restricted p P))‖ = _
    rw [comm_sub, comm_eq_zero_of_mem_fixedSpace hP z.2, sub_zero]
  simp only [e, ciInf_const]

/-! ### Codiagonal elements are `p`-Schatten -/

/-- For `X` codiagonal (`P X + X P = X`), `X = (2P - 1) [P, X]`. -/
theorem eq_symmetry_mul_opComm (hP : IsIdempotentElem (P : H →L[ℂ] H)) {x : H →L[ℂ] H}
    (hx : (P : H →L[ℂ] H) * x + x * P = x) :
    x = ((2 : ℝ) • (P : H →L[ℂ] H) - 1) * opComm (P : H →L[ℂ] H) x := by
  have hPP : (P : H →L[ℂ] H) * P = P := hP
  have h0 : (P : H →L[ℂ] H) * x * P = 0 := by
    have h1 := congrArg (fun y ↦ (P : H →L[ℂ] H) * y) hx
    simp only [mul_add, ← mul_assoc, hPP] at h1
    simpa using h1
  have h2 : (P : H →L[ℂ] H) * (P * x) = P * x := by rw [← mul_assoc, hPP]
  have e : ((2 : ℝ) • (P : H →L[ℂ] H) - 1) * opComm (P : H →L[ℂ] H) x =
      (2 : ℝ) • ((P : H →L[ℂ] H) * (P * x)) - (2 : ℝ) • ((P : H →L[ℂ] H) * x * P) - P * x +
        x * P := by
    simp only [opComm, two_smul]
    noncomm_ring
  rw [e, h2, h0, smul_zero, sub_zero, two_smul, add_sub_cancel_right, hx]

omit [Fact (1 ≤ p)] in
/-- For `x` codiagonal, the `p`-Schatten norms of `x` and of `[P, x]` coincide. -/
theorem schattenENorm_of_codiagonal (hP : IsIdempotentElem (P : H →L[ℂ] H)) {x : H →L[ℂ] H}
    (hx : (P : H →L[ℂ] H) * x + x * P = x) :
    schattenENorm p x = schattenENorm p (opComm (P : H →L[ℂ] H) x) := by
  conv_lhs => rw [eq_symmetry_mul_opComm hP hx]
  exact schattenENorm_unitary_mul (UnitaryGroup.two_smul_sub_one_mem_unitary ⟨hP, P.2⟩) _

/-- A codiagonal element of the Lie algebra of `U_res`, as a `p`-Schatten operator. -/
def codiag (hP : IsIdempotentElem (P : H →L[ℂ] H))
    (X : skewAdjoint.submodule ℝ (Restricted p P))
    (hX : X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
      (symmetry (p := p) hP)).antiFixedSpace) : Schatten H p :=
  Schatten.mk (X : Restricted p P).toCLM (by
    rw [schattenENorm_of_codiagonal hP ((mem_antiFixedSpace_symmetry_iff hP X).1 hX)]
    exact (comm (X : Restricted p P)).schattenENorm_lt_top)

/-- **For `X` codiagonal, `‖X‖_p = ‖[P, X]‖_p`.** -/
theorem norm_codiag (hP : IsIdempotentElem (P : H →L[ℂ] H))
    (X : skewAdjoint.submodule ℝ (Restricted p P))
    (hX : X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
      (symmetry (p := p) hP)).antiFixedSpace) :
    ‖codiag hP X hX‖ = ‖comm (X : Restricted p P)‖ :=
  Schatten.norm_eq_of_eq
    (schattenENorm_of_codiagonal hP ((mem_antiFixedSpace_symmetry_iff hP X).1 hX))

/-- A codiagonal element of the Lie algebra is skew-adjoint as a `p`-Schatten operator. -/
theorem star_codiag (hP : IsIdempotentElem (P : H →L[ℂ] H))
    (X : skewAdjoint.submodule ℝ (Restricted p P))
    (hX : X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
      (symmetry (p := p) hP)).antiFixedSpace) :
    star (codiag hP X hX) = -codiag hP X hX := by
  have h : star (X : Restricted p P) = -(X : Restricted p P) := skewAdjoint.mem_iff.mp X.2
  refine Subtype.ext ?_
  change star (X : Restricted p P).toCLM = -(X : Restricted p P).toCLM
  rw [← toCLM_star, h, toCLM_neg]

/-! ### The Cartan embedding in the `p`-Schatten unitary group -/

/-- The map `a ↦ 1 - 2 [P, a] a* (2P - 1)` from the restricted algebra to `ℝ 1 + B_p(H)`. On a
unitary `u` it is `u (2P - 1) u* (2P - 1)`. -/
def cartanFun (hP : IsIdempotentElem (P : H →L[ℂ] H)) (a : Restricted p P) :
    WithLp 1 (Unitization ℝ (Schatten H p)) :=
  1 + unitizationInrL (Schatten H p)
    ((-2 : ℝ) • commMulL a (star a * UnitaryGroup.val (symmetry (p := p) hP)))

/-- The operator of `cartanFun a`. -/
theorem unitizationHom_cartanFun (hP : IsIdempotentElem (P : H →L[ℂ] H)) (a : Restricted p P) :
    unitizationHom (Schatten.incl H p) (cartanFun hP a) =
      1 - (2 : ℝ) • (opComm (P : H →L[ℂ] H) a.toCLM *
        (star a.toCLM * ((2 : ℝ) • (P : H →L[ℂ] H) - 1))) := by
  rw [cartanFun, map_add, map_one, unitizationHom_apply, ofLp_unitizationInrL,
    Unitization.fst_inr, Unitization.snd_inr, map_zero, zero_add, map_smul, neg_smul,
    ← sub_eq_add_neg]
  rfl

/-- **For `u` unitary, the operator of `cartanFun u` is `u (2P - 1) u* (2P - 1)`.** -/
theorem unitizationHom_cartanFun_of_mem_unitary (hP : IsIdempotentElem (P : H →L[ℂ] H))
    {a : Restricted p P} (ha : a ∈ unitary (Restricted p P)) :
    unitizationHom (Schatten.incl H p) (cartanFun hP a) =
      a.toCLM * ((2 : ℝ) • (P : H →L[ℂ] H) - 1) * star a.toCLM *
        ((2 : ℝ) • (P : H →L[ℂ] H) - 1) := by
  rw [unitizationHom_cartanFun]
  have hA : a.toCLM * star a.toCLM = 1 := (mem_unitary_iff.1 ha).2
  have hS : ((2 : ℝ) • (P : H →L[ℂ] H) - 1) * ((2 : ℝ) • (P : H →L[ℂ] H) - 1) = 1 :=
    congrArg (fun v : RestrictedUnitary p P ↦ (UnitaryGroup.val v).toCLM) (symmetry_mul_self hP)
  generalize a.toCLM = A at hA ⊢
  generalize hSdef : (2 : ℝ) • (P : H →L[ℂ] H) - 1 = S at hS ⊢
  have hPS : (2 : ℝ) • ((P : H →L[ℂ] H) * S) = 1 + S := by
    calc (2 : ℝ) • ((P : H →L[ℂ] H) * S) = (S + 1) * S := by
          rw [← hSdef, sub_add_cancel, smul_mul_assoc]
      _ = 1 + S := by rw [add_mul, hS, one_mul]
  have e1 : opComm (P : H →L[ℂ] H) A * (star A * S) = P * S - A * (P * (star A * S)) := by
    simp only [opComm, sub_mul, mul_assoc]
    rw [← mul_assoc A (star A) S, hA, one_mul]
  have e2 : A * S * star A * S = (2 : ℝ) • (A * (P * (star A * S))) - S := by
    have hAS : A * S = (2 : ℝ) • (A * P) - A := by
      rw [← hSdef, mul_sub, mul_smul_comm, mul_one]
    rw [hAS, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, hA, one_mul]
    simp only [mul_assoc]
  rw [e1, e2, smul_sub, hPS]
  abel

variable (hH : ¬ FiniteDimensional ℂ H)

/-- **The Cartan embedding** `u ↦ u (2P - 1) u* (2P - 1)` of the restricted Grassmannian, as a
map from `U_res` to the unitary group of `ℝ 1 + B_p(H)`: for `u ∈ U_res`,
`u (2P - 1) u* (2P - 1) - 1 = -2 [P, u] u* (2P - 1)` is `p`-Schatten. -/
def cartan (hP : IsIdempotentElem (P : H →L[ℂ] H)) (u : RestrictedUnitary p P) :
    UnitaryGroup (WithLp 1 (Unitization ℝ (Schatten H p))) :=
  (⟨cartanFun hP (UnitaryGroup.val u), (isSymmetricNormIdeal_schatten hH).mem_unitary_iff.2 (by
    have hu := mem_unitary_iff.1 (UnitaryGroup.val_mem u)
    have hS := UnitaryGroup.two_smul_sub_one_mem_unitary (p := (P : H →L[ℂ] H)) ⟨hP, P.2⟩
    rw [unitizationHom_cartanFun_of_mem_unitary hP (UnitaryGroup.val_mem u)]
    exact mul_mem (mul_mem (mul_mem hu hS) (Unitary.star_mem hu)) hS)⟩ :
      unitary (WithLp 1 (Unitization ℝ (Schatten H p))))

theorem val_cartan (hP : IsIdempotentElem (P : H →L[ℂ] H)) (u : RestrictedUnitary p P) :
    UnitaryGroup.val (cartan hH hP u) = cartanFun hP (UnitaryGroup.val u) := rfl

/-- The operator of the Cartan embedding of `u` is the operator of `u s u⁻¹ s`, `s = 2P - 1`. -/
theorem unitizationHom_val_cartan (hP : IsIdempotentElem (P : H →L[ℂ] H))
    (u : RestrictedUnitary p P) :
    unitizationHom (Schatten.incl H p) (UnitaryGroup.val (cartan hH hP u)) =
      (UnitaryGroup.val (u * symmetry hP * u⁻¹ * symmetry hP)).toCLM := by
  rw [val_cartan, unitizationHom_cartanFun_of_mem_unitary hP (UnitaryGroup.val_mem u)]
  rfl

/-- Two elements of `U_res` have the same Cartan embedding if and only if `u s u⁻¹ s` is the
same for both. -/
theorem cartan_eq_iff (hP : IsIdempotentElem (P : H →L[ℂ] H)) (g h : RestrictedUnitary p P) :
    cartan hH hP g = cartan hH hP h ↔
      g * symmetry hP * g⁻¹ * symmetry hP = h * symmetry hP * h⁻¹ * symmetry hP := by
  constructor
  · intro e
    have e1 := congrArg (fun w ↦ unitizationHom (Schatten.incl H p) (UnitaryGroup.val w)) e
    simp only [unitizationHom_val_cartan] at e1
    exact Subtype.ext (ext e1)
  · intro e
    refine Subtype.ext ((isSymmetricNormIdeal_schatten hH).injective_unitizationHom ?_)
    change unitizationHom (Schatten.incl H p) (UnitaryGroup.val (cartan hH hP g)) =
      unitizationHom (Schatten.incl H p) (UnitaryGroup.val (cartan hH hP h))
    rw [unitizationHom_val_cartan, unitizationHom_val_cartan, e]

/-- The Cartan embedding is constant on the cosets of the isotropy. -/
theorem cartan_mul_of_mem (hP : IsIdempotentElem (P : H →L[ℂ] H)) (u : RestrictedUnitary p P)
    {k : RestrictedUnitary p P} (hk : k ∈ Subgroup.centralizer {symmetry (p := p) hP}) :
    cartan hH hP (u * k) = cartan hH hP u := by
  rw [cartan_eq_iff]
  have hks : symmetry hP * k = k * symmetry hP :=
    Subgroup.mem_centralizer_iff.1 hk _ (mem_singleton _)
  have e : k * symmetry hP * k⁻¹ = symmetry hP := by
    rw [← hks, mul_inv_cancel_right]
  calc u * k * symmetry hP * (u * k)⁻¹ * symmetry hP
      = u * (k * symmetry hP * k⁻¹) * u⁻¹ * symmetry hP := by group
    _ = u * symmetry hP * u⁻¹ * symmetry hP := by rw [e]

/-- **The Cartan embedding separates the cosets of the isotropy.** -/
theorem inv_mul_mem_centralizer_of_cartan_eq (hP : IsIdempotentElem (P : H →L[ℂ] H))
    {g h : RestrictedUnitary p P} (e : cartan hH hP g = cartan hH hP h) :
    g⁻¹ * h ∈ Subgroup.centralizer {symmetry (p := p) hP} := by
  rw [cartan_eq_iff] at e
  have e1 : g * symmetry hP * g⁻¹ = h * symmetry hP * h⁻¹ := mul_right_cancel e
  rw [Subgroup.mem_centralizer_singleton_iff]
  have e2 : symmetry hP * g⁻¹ * h = g⁻¹ * h * symmetry hP := by
    calc symmetry hP * g⁻¹ * h = g⁻¹ * (g * symmetry hP * g⁻¹) * h := by group
      _ = g⁻¹ * (h * symmetry hP * h⁻¹) * h := by rw [e1]
      _ = g⁻¹ * h * symmetry hP := by group
  rw [mul_assoc] at e2
  exact e2.symm

/-- The Cartan embedding of `1` is `1`. -/
theorem cartan_one (hP : IsIdempotentElem (P : H →L[ℂ] H)) :
    cartan hH hP (1 : RestrictedUnitary p P) = 1 := by
  refine Subtype.ext ((isSymmetricNormIdeal_schatten hH).injective_unitizationHom ?_)
  change unitizationHom (Schatten.incl H p) (UnitaryGroup.val (cartan hH hP 1)) =
    unitizationHom (Schatten.incl H p) 1
  rw [unitizationHom_val_cartan, map_one, one_mul, inv_one, mul_one, symmetry_mul_self]
  rfl

/-- `cartanFun` is smooth. -/
theorem contDiff_cartanFun (hP : IsIdempotentElem (P : H →L[ℂ] H)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cartanFun (p := p) hP) := by
  have h0 : ContDiff ℝ n (star : Restricted p P → Restricted p P) :=
    (starL' ℝ : Restricted p P ≃L[ℝ] Restricted p P).toContinuousLinearMap.contDiff
  have h1 : ContDiff ℝ n fun a : Restricted p P ↦
      star a * UnitaryGroup.val (symmetry (p := p) hP) := h0.mul contDiff_const
  have hc : ContDiff ℝ n fun a : Restricted p P ↦ commMulL (p := p) (P := P) a :=
    (commMulL (p := p) (P := P)).contDiff
  have h2 : ContDiff ℝ n fun a : Restricted p P ↦
      commMulL a (star a * UnitaryGroup.val (symmetry (p := p) hP)) := hc.clm_apply h1
  have h3 : ContDiff ℝ n fun a : Restricted p P ↦
      (-2 : ℝ) • commMulL a (star a * UnitaryGroup.val (symmetry (p := p) hP)) :=
    h2.const_smul (-2 : ℝ)
  have h4 : ContDiff ℝ n fun a : Restricted p P ↦ unitizationInrL (Schatten H p)
      ((-2 : ℝ) • commMulL a (star a * UnitaryGroup.val (symmetry (p := p) hP))) :=
    (unitizationInrL (Schatten H p)).contDiff.comp h3
  exact contDiff_const.add h4

/-- **The Cartan embedding is a smooth map** from `U_res` to the unitary group of
`ℝ 1 + B_p(H)`. -/
theorem contMDiffMB_cartan (hP : IsIdempotentElem (P : H →L[ℂ] H)) :
    ContMDiffMB (skewAdjoint.submodule ℝ (Restricted p P))
      (skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ (Schatten H p)))) 1
      (cartan (p := p) hH hP) := by
  have hval : ContMDiffMBOn (E := skewAdjoint.submodule ℝ (Restricted p P))
      (F := Restricted p P) 1 (UnitaryGroup.val : RestrictedUnitary p P → Restricted p P) univ :=
    UnitaryGroup.smoothMBM_val 1
  have hF : ContMDiffMBOn (E := Restricted p P)
      (F := WithLp 1 (Unitization ℝ (Schatten H p))) 1 (cartanFun (p := p) hP) univ :=
    (contMDiffMBOn_iff_contDiffMBOn isOpen_univ).mpr
      ((contDiff_cartanFun hP).contDiffOn.contDiffMBOn isOpen_univ)
  have h := hF.comp isOpen_univ isOpen_univ hval (mapsTo_univ _ _)
  exact contMDiffMBOn_of_val_slice
    (X := (unitary (WithLp 1 (Unitization ℝ (Schatten H p))) :
      Set (WithLp 1 (Unitization ℝ (Schatten H p)))))
    UnitaryGroup.chart UnitaryGroup.isSliceChart_chart UnitaryGroup.mem_chart_source
    isClosed_skewAdjoint (g := cartan (p := p) hH hP) isOpen_univ h

/-! ### The Cartan embedding doubles the speed -/

local notation "𝔲res" => skewAdjoint.submodule ℝ (Restricted p P)

local notation "𝔲p" => skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ (Schatten H p)))

/-- The exponential of the restricted algebra is the exponential of `B(H)`. -/
theorem toCLM_exp (a : Restricted p P) :
    (NormedSpace.exp a).toCLM = NormedSpace.exp a.toCLM := by
  let _ : NormedAlgebra ℚ (Restricted p P) := NormedAlgebra.restrictScalars ℚ ℝ _
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hc : Continuous (incl p P) :=
    AddMonoidHomClass.continuous_of_bound (incl p P) 1 fun b ↦ by simpa using opNorm_le b
  exact NormedSpace.map_exp (incl p P) hc a

/-- **The speed of the Cartan embedding of a curve `u` of `U_res`**, for the `p`-norm, is
`2 ‖[P, X]‖_p`, with `X = u⁻¹ u'`. -/
theorem norm_leftTriv_velocity_cartan (hP : IsIdempotentElem (P : H →L[ℂ] H))
    {γ : ℝ → RestrictedUnitary p P} (hγ : IsCkCurve 𝔲res 1 γ) (t : ℝ) :
    ‖MBLieGroup.leftTriv 𝔲p (velocity 𝔲p (cartan hH hP ∘ γ) t)‖ =
      2 * ‖comm ((MBLieGroup.leftTriv 𝔲res (velocity 𝔲res γ t) : 𝔲res) : Restricted p P)‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hΦγ : IsCkCurve 𝔲p 1 (cartan hH hP ∘ γ) := hγ.comp (contMDiffMB_cartan hH hP)
  have h1 := UnitaryGroup.hasDerivAt_val_velocity hγ t
  have h2 := UnitaryGroup.hasDerivAt_val_velocity hΦγ t
  generalize MBLieGroup.leftTriv 𝔲res (velocity 𝔲res γ t) = X at h1 ⊢
  generalize MBLieGroup.leftTriv 𝔲p (velocity 𝔲p (cartan hH hP ∘ γ) t) = ξ at h2 ⊢
  have hXstar : star (X : Restricted p P).toCLM = -(X : Restricted p P).toCLM :=
    congrArg toCLM (skewAdjoint.mem_iff.mp X.2)
  have hU := mem_unitary_iff.1 (UnitaryGroup.val_mem (γ t))
  have hS := UnitaryGroup.two_smul_sub_one_mem_unitary (p := (P : H →L[ℂ] H)) ⟨hP, P.2⟩
  -- the derivative of `cartanFun` along the curve
  have hL : HasDerivAt (fun r ↦ star (UnitaryGroup.val (γ r)) *
      UnitaryGroup.val (symmetry (p := p) hP))
      (star (UnitaryGroup.val (γ t) * (X : Restricted p P)) *
        UnitaryGroup.val (symmetry (p := p) hP)) t := h1.star.mul_const _
  have hc : HasDerivAt (fun r ↦ commMulL (p := p) (P := P) (UnitaryGroup.val (γ r)))
      (commMulL (UnitaryGroup.val (γ t) * (X : Restricted p P))) t :=
    (commMulL (p := p) (P := P)).hasFDerivAt.comp_hasDerivAt t h1
  have hB := hc.clm_apply hL
  have h3 : HasDerivAt (fun r ↦ UnitaryGroup.val ((cartan hH hP ∘ γ) r))
      (unitizationInrL (Schatten H p) ((-2 : ℝ) •
        (commMulL (UnitaryGroup.val (γ t) * (X : Restricted p P))
            (star (UnitaryGroup.val (γ t)) * UnitaryGroup.val (symmetry (p := p) hP)) +
          commMulL (UnitaryGroup.val (γ t))
            (star (UnitaryGroup.val (γ t) * (X : Restricted p P)) *
              UnitaryGroup.val (symmetry (p := p) hP))))) t :=
    ((unitizationInrL (Schatten H p)).hasFDerivAt.comp_hasDerivAt t
      (hB.const_smul (-2 : ℝ))).const_add 1
  have huniq := h2.unique h3
  -- its operator
  have hfst := fst_eq_zero_of_mem_skewAdjoint ξ.2
  have hξhom : unitizationHom (Schatten.incl H p) (ξ : WithLp 1 (Unitization ℝ (Schatten H p))) =
      (ofLp (ξ : WithLp 1 (Unitization ℝ (Schatten H p)))).snd.toCLM := by
    rw [unitizationHom_apply, hfst, map_zero, zero_add]
    rfl
  have hW := unitizationHom_mem_unitary (Schatten.incl H p)
    (UnitaryGroup.val_mem ((cartan hH hP ∘ γ) t))
  have hD : unitizationHom (Schatten.incl H p) (unitizationInrL (Schatten H p) ((-2 : ℝ) •
        (commMulL (UnitaryGroup.val (γ t) * (X : Restricted p P))
            (star (UnitaryGroup.val (γ t)) * UnitaryGroup.val (symmetry (p := p) hP)) +
          commMulL (UnitaryGroup.val (γ t))
            (star (UnitaryGroup.val (γ t) * (X : Restricted p P)) *
              UnitaryGroup.val (symmetry (p := p) hP))))) =
      (-2 : ℝ) • ((UnitaryGroup.val (γ t)).toCLM *
        opComm (P : H →L[ℂ] H) (X : Restricted p P).toCLM *
        star (UnitaryGroup.val (γ t)).toCLM * ((2 : ℝ) • (P : H →L[ℂ] H) - 1)) := by
    rw [unitizationHom_apply, ofLp_unitizationInrL, Unitization.fst_inr, Unitization.snd_inr,
      map_zero, zero_add, map_smul]
    congr 1
    change opComm (P : H →L[ℂ] H) ((UnitaryGroup.val (γ t)).toCLM * (X : Restricted p P).toCLM) *
        (star (UnitaryGroup.val (γ t)).toCLM * ((2 : ℝ) • (P : H →L[ℂ] H) - 1)) +
      opComm (P : H →L[ℂ] H) (UnitaryGroup.val (γ t)).toCLM *
        (star ((UnitaryGroup.val (γ t)).toCLM * (X : Restricted p P).toCLM) *
          ((2 : ℝ) • (P : H →L[ℂ] H) - 1)) = _
    rw [opComm_mul, star_mul, hXstar]
    generalize (2 : ℝ) • (P : H →L[ℂ] H) - 1 = S
    noncomm_ring
  have hmul := congrArg (unitizationHom (Schatten.incl H p)) huniq
  rw [map_mul, hξhom, hD] at hmul
  generalize unitizationHom (Schatten.incl H p) (UnitaryGroup.val ((cartan hH hP ∘ γ) t)) = W
    at hW hmul
  generalize hy : (ofLp (ξ : WithLp 1 (Unitization ℝ (Schatten H p)))).snd = y at hmul
  have hyT : y.toCLM = star W * ((-2 : ℝ) • ((UnitaryGroup.val (γ t)).toCLM *
        opComm (P : H →L[ℂ] H) (X : Restricted p P).toCLM *
        star (UnitaryGroup.val (γ t)).toCLM * ((2 : ℝ) • (P : H →L[ℂ] H) - 1))) := by
    rw [← hmul, ← mul_assoc, Unitary.star_mul_self_of_mem hW, one_mul]
  have hnorm : ‖y‖ = ‖(2 : ℝ) • comm (X : Restricted p P)‖ := by
    refine Schatten.norm_eq_of_eq ?_
    change schattenENorm p y.toCLM =
      schattenENorm p ((2 : ℝ) • opComm (P : H →L[ℂ] H) (X : Restricted p P).toCLM)
    have e : (2 : ℝ) • ((UnitaryGroup.val (γ t)).toCLM *
        opComm (P : H →L[ℂ] H) (X : Restricted p P).toCLM *
        star (UnitaryGroup.val (γ t)).toCLM * ((2 : ℝ) • (P : H →L[ℂ] H) - 1)) =
        (UnitaryGroup.val (γ t)).toCLM *
          (((2 : ℝ) • opComm (P : H →L[ℂ] H) (X : Restricted p P).toCLM) *
            (star (UnitaryGroup.val (γ t)).toCLM * ((2 : ℝ) • (P : H →L[ℂ] H) - 1))) := by
      simp only [mul_assoc, mul_smul_comm, smul_mul_assoc]
    rw [hyT, schattenENorm_unitary_mul (Unitary.star_mem hW), neg_smul, schattenENorm_neg hp0, e,
      schattenENorm_unitary_mul hU,
      schattenENorm_mul_unitary (mul_mem (Unitary.star_mem hU) hS)]
  rw [norm_smul, Real.norm_ofNat] at hnorm
  rw [← hnorm, ← hy]
  exact norm_eq_norm_snd hfst

/-- **The Cartan embedding doubles the lengths**: the length of `t ↦ u_t s u_t⁻¹ s` for the
`p`-norm is twice the length of `u` for the seminorm `‖[P, X]‖_p`. -/
theorem length_cartan_comp (hP : IsIdempotentElem (P : H →L[ℂ] H))
    {γ : ℝ → RestrictedUnitary p P} (hγ : IsCkCurve 𝔲res 1 γ) (a b : ℝ) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲p)).toFinslerLengthStructure.length
        (cartan hH hP ∘ γ) a b =
      2 * (MBLieGroup.leftFinsler (commFinsler p P)).toFinslerLengthStructure.length γ a b := by
  simp only [FinslerLengthStructure.length]
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ norm_leftTriv_velocity_cartan hH hP hγ t

/-- Chains of arcs of `U_res` are mapped by the Cartan embedding to chains of arcs, of twice
the length. -/
theorem reach_cartan (hP : IsIdempotentElem (P : H →L[ℂ] H)) {x y : RestrictedUnitary p P}
    {L : ℝ}
    (h : (MBLieGroup.leftFinsler (commFinsler p P)).toFinslerLengthStructure.Reach x y L) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲p)).toFinslerLengthStructure.Reach
      (cartan hH hP x) (cartan hH hP y) (2 * L) := by
  induction h with
  | refl x => simpa using FinslerLengthStructure.Reach.refl (cartan hH hP x)
  | @cons γ a b y L hγ hab _ ih =>
    have h := FinslerLengthStructure.Reach.cons (hγ.comp (contMDiffMB_cartan hH hP)) hab ih
    rw [mul_add, ← length_cartan_comp hH hP hγ]
    exact h

/-- **The Cartan embedding at most doubles the distance**: for `g, h ∈ U_res`,
`d_p(g s g⁻¹ s, h s h⁻¹ s) ≤ 2 d(g, h)`, where `d_p` is the distance of the `p`-norm in the
unitary group of `ℝ 1 + B_p(H)` and `d` the one of the seminorm `‖[P, X]‖_p` in `U_res`. -/
theorem dist_cartan_le (hP : IsIdempotentElem (P : H →L[ℂ] H)) (x y : RestrictedUnitary p P) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲p)).dist (cartan hH hP x) (cartan hH hP y) ≤
      2 * (MBLieGroup.leftFinsler (commFinsler p P)).dist x y := by
  change _ ≤ 2 * ⨅ L : {L : ℝ // (MBLieGroup.leftFinsler
    (commFinsler p P)).toFinslerLengthStructure.Reach x y L}, ENNReal.ofReal L.1
  rw [ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  refine le_iInf fun L ↦ ?_
  have h := (MBLieGroup.leftFinsler
    (MBLieGroup.normFinsler 𝔲p)).toFinslerLengthStructure.dist_le_of_reach
      (reach_cartan hH hP L.2)
  rwa [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h

/-! ### Minimality of the geodesics of the restricted Grassmannian -/

/-- **The Cartan embedding of `e^X k`**, for `X` codiagonal and `k` in the isotropy, is
`e^{2X}`, in the unitary group of `ℝ 1 + B_p(H)`. -/
theorem cartan_exp_mul (hP : IsIdempotentElem (P : H →L[ℂ] H)) {X : 𝔲res}
    (hX : X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace)
    {k : RestrictedUnitary p P} (hk : k ∈ Subgroup.centralizer {symmetry (p := p) hP}) :
    cartan hH hP (UnitaryGroup.exp X * k) =
      UnitaryGroup.exp (A := WithLp 1 (Unitization ℝ (Schatten H p)))
        (skewOfIdeal ((2 : ℝ) • codiag hP X hX)
          (by rw [star_smul, star_trivial, star_codiag, smul_neg])) := by
  rw [cartan_mul_of_mem hH hP _ hk]
  set s := symmetry (p := p) hP with hs
  have hexp := UnitaryGroup.isExp_exp (A := Restricted p P)
  have hσ : MBLieGroup.IsHom 𝔲res 𝔲res (MBLieGroup.conjHom s) :=
    MBLieGroup.isHom_conjHom 𝔲res s
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_left (symmetry_mul_self hP)
  have hσexp : s * UnitaryGroup.exp X * s⁻¹ = UnitaryGroup.exp (-X) := by
    have h : MBLieGroup.conjHom s (UnitaryGroup.exp X) =
        UnitaryGroup.exp (MBLieGroup.IsHom.lieEnd hσ X) := hexp.map_hom hexp hσ X
    have hX' : MBLieGroup.IsHom.lieEnd hσ X = -X := hX
    rw [hX'] at h
    exact h
  have h2X : UnitaryGroup.exp ((2 : ℝ) • X) = UnitaryGroup.exp X * UnitaryGroup.exp X := by
    have h := hexp.map_add_smul X 1 1
    rwa [one_add_one_eq_two, one_smul] at h
  have hgrp : UnitaryGroup.exp X * s * (UnitaryGroup.exp X)⁻¹ * s =
      UnitaryGroup.exp ((2 : ℝ) • X) := by
    have e1 : s * (UnitaryGroup.exp X)⁻¹ * s = UnitaryGroup.exp X := by
      have h := congrArg (fun w ↦ w⁻¹) hσexp
      simp only [mul_inv_rev, inv_inv, hexp.exp_neg] at h
      rw [hsinv, ← mul_assoc] at h
      exact h
    rw [h2X, mul_assoc, mul_assoc, ← mul_assoc s, e1]
  refine Subtype.ext ((isSymmetricNormIdeal_schatten hH).injective_unitizationHom ?_)
  change unitizationHom (Schatten.incl H p)
      (UnitaryGroup.val (cartan hH hP (UnitaryGroup.exp X))) =
    unitizationHom (Schatten.incl H p) (UnitaryGroup.val (UnitaryGroup.exp
      (A := WithLp 1 (Unitization ℝ (Schatten H p))) (skewOfIdeal ((2 : ℝ) • codiag hP X hX) _)))
  rw [unitizationHom_val_cartan, hgrp,
    (isSymmetricNormIdeal_schatten hH).unitizationHom_exp_skewOfIdeal, UnitaryGroup.val_exp,
    toCLM_exp]
  rfl

include hH in
/-- **`‖[P, X]‖_p ≤ d(1, e^X k)`** for `X` codiagonal with `‖[P, X]‖_p < π/2` and `k` in the
isotropy of `P`, where `d` is the distance of the seminorm `‖[P, X]‖_p` in `U_res`. -/
theorem le_dist_exp_mul_centralizer (hP : IsIdempotentElem (P : H →L[ℂ] H)) {X : 𝔲res}
    (hX : X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace)
    (hπ : ‖comm (X : Restricted p P)‖ < Real.pi / 2)
    {k : RestrictedUnitary p P} (hk : k ∈ Subgroup.centralizer {symmetry (p := p) hP}) :
    ENNReal.ofReal ‖comm (X : Restricted p P)‖ ≤
      (MBLieGroup.leftFinsler (commFinsler p P)).dist 1 (UnitaryGroup.exp X * k) := by
  have h := dist_cartan_le hH hP 1 (UnitaryGroup.exp X * k)
  have hx2 : ‖(2 : ℝ) • codiag hP X hX‖ = 2 * ‖comm (X : Restricted p P)‖ := by
    rw [norm_smul, Real.norm_ofNat, norm_codiag]
  rw [cartan_one, cartan_exp_mul hH hP hX hk,
    (isSymmetricNormIdeal_schatten hH).dist_one_exp_skewOfIdeal _ (by rw [hx2]; linarith), hx2,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h

include hH in
/-- **The distance from `g e^X` to the coset of `g` is `‖[P, X]‖_p`**, for `X` codiagonal with
`‖[P, X]‖_p < π/2`. -/
theorem iInf_dist_exp_mul_centralizer (hP : IsIdempotentElem (P : H →L[ℂ] H)) {X : 𝔲res}
    (hX : X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace)
    (hπ : ‖comm (X : Restricted p P)‖ < Real.pi / 2) (g : RestrictedUnitary p P) :
    ⨅ k : Subgroup.centralizer {symmetry (p := p) hP},
      (MBLieGroup.leftFinsler (commFinsler p P)).dist g (g * UnitaryGroup.exp X * k) =
      ENNReal.ofReal ‖comm (X : Restricted p P)‖ := by
  have e : ∀ k : Subgroup.centralizer {symmetry (p := p) hP},
      (MBLieGroup.leftFinsler (commFinsler p P)).dist g (g * UnitaryGroup.exp X * k) =
      (MBLieGroup.leftFinsler (commFinsler p P)).dist 1 (UnitaryGroup.exp X * k) := fun k ↦ by
    have h := MBLieGroup.dist_mul_left (ν := commFinsler p P) g 1 (UnitaryGroup.exp X * k)
    rwa [mul_one, ← mul_assoc] at h
  simp only [e]
  refine le_antisymm ?_ (le_iInf fun k ↦ le_dist_exp_mul_centralizer hH hP hX hπ k.2)
  refine (iInf_le _ (1 : Subgroup.centralizer {symmetry (p := p) hP})).trans ?_
  rw [Subgroup.coe_one, mul_one]
  exact (UnitaryGroup.isExp_exp (A := Restricted p P)).dist_one_exp_le (commFinsler p P) X

include hH in
/-- The distance of the `p`-norm in the unitary group of `ℝ 1 + B_p(H)` separates points. -/
theorem eq_of_dist_schatten_eq_zero
    {a b : UnitaryGroup (WithLp 1 (Unitization ℝ (Schatten H p)))}
    (h0 : (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲p)).dist a b = 0) : a = b := by
  have hI := isSymmetricNormIdeal_schatten (p := p) hH
  have h1 := MBLieGroup.dist_mul_left (ν := MBLieGroup.normFinsler 𝔲p) a⁻¹ a b
  rw [inv_mul_cancel, h0] at h1
  obtain ⟨z, hz, hzab⟩ := (hI.isExpBall.dist_eq_zero_iff UnitaryGroup.isExp_exp
    (UnitaryGroup.isAdInvariant_of_norm_conj hI.norm_conj_unitization)).1 h1
  have hz0 : z = 0 := norm_eq_zero.1 hz
  rw [hz0, UnitaryGroup.isExp_exp.exp_zero] at hzab
  exact inv_mul_eq_one.1 hzab.symm

include hH in
/-- **The restricted Grassmannian with the metric of the `p`-norm.** On the manifold
`U_res / Z(2P - 1)`, the seminorm `‖[P, X]‖_p` (the `p`-norm of the tangent vector `[X, P]` at
`P`) defines a quotient metric, since it is invariant under the isotropy. Its distance is
`inf {d(g, h k) : k ∈ Z(2P - 1)}` ([Lar19, Theorem 3.26(2)]), it separates points, and for `X`
codiagonal with `‖X‖_p = ‖[P, X]‖_p < π/2` the distance between `π(g)` and `π(g e^X)` is
`‖X‖_p`: **the curves `t ↦ g e^{tX} P e^{-tX} g*` are minimizing**. -/
theorem exists_isSlice_centralizer_comm (hP : IsIdempotentElem (P : H →L[ℂ] H)) :
    ∃ (V : Set (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace)
      (τ : RestrictedUnitary p P →
        (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace)
      (hS : MBLieGroup.IsSlice 𝔲res
        (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace
        (Subgroup.centralizer {symmetry (p := p) hP}) V
        (fun x ↦ UnitaryGroup.exp (x : 𝔲res)) τ),
      hS.lieKer = (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).fixedSpace ∧
      (∀ g h : RestrictedUnitary p P,
        (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist (hS.proj g) (hS.proj h) =
        ⨅ k : Subgroup.centralizer {symmetry (p := p) hP},
          (MBLieGroup.leftFinsler (commFinsler p P)).dist g (h * k)) ∧
      (∀ x y : hS.Space,
        (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist x y = 0 → x = y) ∧
      ∀ (g : RestrictedUnitary p P) (X : 𝔲res),
        X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace →
        ‖comm (X : Restricted p P)‖ < Real.pi / 2 →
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
  obtain ⟨V, τ, hS, e, hd⟩ :=
    hK.exists_isSlice_dist UnitaryGroup.isExp_exp (isAdInvariantOn_commFinsler hP)
  refine ⟨V, τ, hS, e, hd, fun x y hxy ↦ ?_, fun g X hX hπ ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hS.proj_surjective x
    obtain ⟨h, rfl⟩ := hS.proj_surjective y
    rw [hd] at hxy
    have hle : (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲p)).dist
        (cartan hH hP g) (cartan hH hP h) ≤
        2 * ⨅ k : Subgroup.centralizer {symmetry (p := p) hP},
          (MBLieGroup.leftFinsler (commFinsler p P)).dist g (h * k) := by
      rw [ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
      refine le_iInf fun k ↦ ?_
      have h1 := dist_cartan_le hH hP g (h * k)
      rwa [cartan_mul_of_mem hH hP h k.2] at h1
    rw [hxy, mul_zero] at hle
    exact (hS.proj_eq_iff g h).2 (inv_mul_mem_centralizer_of_cartan_eq hH hP
      (eq_of_dist_schatten_eq_zero hH (le_antisymm hle bot_le)))
  · rw [hd g (g * UnitaryGroup.exp X)]
    exact iInf_dist_exp_mul_centralizer hH hP hX hπ g

end Restricted

end LocallyConvex.LieGroups
