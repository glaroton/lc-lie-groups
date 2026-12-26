/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.GrassmannianRestrictedMetric
public import LocallyConvexLieGroups.Metric.QuotientSeparation

/-!
# The topology of the distance of the `p`-norm on the restricted Grassmannian

Let `P` be an orthogonal projection of the infinite-dimensional Hilbert space `H`,
`1 ≤ p < ∞`, and `d` the quotient distance on the restricted Grassmannian
`U_res / Z(2P - 1)` of the seminorm `ν(X) = ‖[P, X]‖_p`
(`Metric/GrassmannianRestrictedMetric.lean`). Then **`d` induces the topology of the manifold
`U_res / Z(2P - 1)`**: `y_i → x` if and only if `d(x, y_i) → 0`
(`Restricted.tendsto_iff_dist_tendsto_zero`).

That the distance is continuous is general ([Lar19, Theorem 3.26(5)],
`MBLieGroup.IsSlice.continuous_dist_quotientMetric`). The converse in [Lar19, Theorem 3.26(3)]
asks that the distance of `ν` controls the topology of the group
(`MBLieGroup.DistControlsNhds`), which is false here: `ν` vanishes on the Lie algebra of the
isotropy, so the distance of `ν` in `U_res` vanishes between the points of each coset. What
holds is the control modulo the isotropy (`Restricted.exists_mul_mem_of_dist_lt`): for each
neighborhood `W` of `1` in `U_res` there is `ε > 0` such that `d_ν(1, u) < ε` implies
`u k ∈ W` for some `k ∈ Z(2P - 1)`.

## Proof

Let `Φ(u) = u s u⁻¹ s`, `s = 2P - 1`, be the Cartan embedding into the unitary group `U_p` of
`ℝ 1 + B_p(H)`, so that `d_p(1, Φ(u)) ≤ 2 d_ν(1, u)`. In `U_p` the balls of the distance are
the images by the exponential of the balls of the `p`-norm ([Lar19, Theorem 4.11]), so
`Φ(u) = e^y` with `‖y‖_p < 2ε`. Since `s Φ(u) s = Φ(u)⁻¹` and the exponential is injective on
the ball of radius `π`, `s y s = -y`: `y` is codiagonal
(`Restricted.codiagonal_of_cartan_eq_exp`). Then `X = y/2` is in the Lie algebra of `U_res`,
with norm at most `‖y‖_p`, and `Φ(e^X) = e^{2X} = Φ(u)`, so `u⁻¹ e^X` is in the isotropy.

## Main results

* `Restricted.codiagonal_of_cartan_eq_exp`: the logarithm of `u s u⁻¹ s` is codiagonal.
* `Restricted.exists_mul_mem_of_dist_lt`: control of the topology of `U_res` modulo the
  isotropy.
* `Restricted.exists_dist_ball_subset`, `Restricted.tendsto_iff_dist_tendsto_zero`: the distance
  of the `p`-norm induces the topology of the restricted Grassmannian.

## Subtleties

* The distance of `ν` in the group `U_res` is degenerate and does not induce its topology; only
  the quotient distance does.
* The statements are for any slice `hS` of the isotropy, which gives the manifold
  `U_res / Z(2P - 1)`; one exists by `Restricted.exists_isSlice_centralizer_comm`.
* That the Cartan embedding is a homeomorphism onto its image in `U_p` is not stated. The
  completeness of the distance is proved for `p = 2` only, in
  `Metric/GrassmannianRestrictedComplete.lean`.
* `H` is infinite-dimensional, as in `Metric/UnitarySchatten.lean`.

## References

* [Lar19] G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their
  homogeneous spaces*, Forum Math. 31 (2019), §3, §4.
* [AL08] E. Andruchow, G. Larotonda, *Hopf–Rinow theorem in the Sato Grassmannian*, J. Funct.
  Anal. 255 (2008), 1692–1712 (the case `p = 2`).
-/

@[expose] public section

open Set Filter WithLp
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {p : ℝ} [Fact (1 ≤ p)] {P : selfAdjoint (H →L[ℂ] H)}

namespace Restricted

local notation "𝔲res" => skewAdjoint.submodule ℝ (Restricted p P)

local notation "𝔲p" => skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ (Schatten H p)))

/-- The operator of a `p`-Schatten operator in the restricted algebra. -/
@[simp] theorem toCLM_ofSchatten (x : Schatten H p) :
    (ofSchatten x : Restricted p P).toCLM = x.toCLM := toCLM_mk _ _

/-- A skew-adjoint `p`-Schatten operator, as an element of the Lie algebra of `U_res`. -/
def skewOfSchatten (y : Schatten H p) (hy : star y = -y) : 𝔲res :=
  ⟨ofSchatten y, by
    refine skewAdjoint.mem_iff.2 (Restricted.ext ?_)
    rw [toCLM_star, toCLM_neg, toCLM_ofSchatten]
    exact congrArg Schatten.toCLM hy⟩

/-- The operator of `skewOfSchatten y`. -/
@[simp] theorem toCLM_skewOfSchatten (y : Schatten H p) (hy : star y = -y) :
    ((skewOfSchatten y hy : 𝔲res) : Restricted p P).toCLM = y.toCLM := toCLM_ofSchatten y

variable (hH : ¬ FiniteDimensional ℂ H)

include hH in
/-- **The logarithm of the Cartan embedding is codiagonal**: if `u s u⁻¹ s = e^y` with `y`
skew-adjoint and `‖y‖_p < π`, then `P y + y P = y`. -/
theorem codiagonal_of_cartan_eq_exp (hP : IsIdempotentElem (P : H →L[ℂ] H))
    {u : RestrictedUnitary p P} {y : Schatten H p} (hy : star y = -y) (hπ : ‖y‖ < Real.pi)
    (e : cartan hH hP u = UnitaryGroup.exp (A := WithLp 1 (Unitization ℝ (Schatten H p)))
      (skewOfIdeal y hy)) :
    (P : H →L[ℂ] H) * y.toCLM + y.toCLM * P = y.toCLM := by
  have hI := isSymmetricNormIdeal_schatten (p := p) hH
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  set S : H →L[ℂ] H := (2 : ℝ) • (P : H →L[ℂ] H) - 1 with hSdef
  have hSu := UnitaryGroup.two_smul_sub_one_mem_unitary (p := (P : H →L[ℂ] H)) ⟨hP, P.2⟩
  have hSS : S * S = 1 :=
    congrArg (fun v : RestrictedUnitary p P ↦ (UnitaryGroup.val v).toCLM) (symmetry_mul_self hP)
  -- the conjugate `S y S`
  set y' : Schatten H p := Schatten.mk (S * y.toCLM * S) (by
    rw [schattenENorm_mul_unitary hSu, schattenENorm_unitary_mul hSu]
    exact y.schattenENorm_lt_top) with hy'
  have hy'n : ‖y'‖ = ‖y‖ := by
    refine Schatten.norm_eq_of_eq ?_
    change schattenENorm p (S * y.toCLM * S) = _
    rw [schattenENorm_mul_unitary hSu, schattenENorm_unitary_mul hSu]
  have hSstar : star S = S := by
    rw [hSdef, star_sub, star_smul, star_one, star_trivial, P.2.star_eq]
  have hy's : star y' = -y' := by
    refine Subtype.ext ?_
    change star (S * y.toCLM * S) = -(S * y.toCLM * S)
    have h : star y.toCLM = -y.toCLM := congrArg Schatten.toCLM hy
    rw [star_mul, star_mul, hSstar, h]
    noncomm_ring
  -- `e^{S y S} = (e^y)⁻¹` in the unitary group of `ℝ 1 + B_p`
  have hexp := UnitaryGroup.isExp_exp (A := WithLp 1 (Unitization ℝ (Schatten H p)))
  have key : UnitaryGroup.exp (A := WithLp 1 (Unitization ℝ (Schatten H p)))
      (skewOfIdeal y' hy's) =
      UnitaryGroup.exp (A := WithLp 1 (Unitization ℝ (Schatten H p))) (-skewOfIdeal y hy) := by
    rw [hexp.exp_neg, ← e]
    refine Subtype.ext (hI.injective_unitizationHom ?_)
    change unitizationHom (Schatten.incl H p) (UnitaryGroup.val (UnitaryGroup.exp
        (A := WithLp 1 (Unitization ℝ (Schatten H p))) (skewOfIdeal y' hy's))) =
      unitizationHom (Schatten.incl H p) (UnitaryGroup.val (cartan hH hP u)⁻¹)
    rw [hI.unitizationHom_exp_skewOfIdeal y' hy's, UnitaryGroup.val_inv, map_star,
      unitizationHom_val_cartan]
    have h1 : Schatten.incl H p y' = (Units.mk S S hSS hSS : (H →L[ℂ] H)ˣ) * y.toCLM *
        ((Units.mk S S hSS hSS : (H →L[ℂ] H)ˣ)⁻¹ : (H →L[ℂ] H)ˣ) := rfl
    let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℝ _
    rw [h1, NormedSpace.exp_units_conj]
    have h2 : NormedSpace.exp y.toCLM =
        (UnitaryGroup.val (u * symmetry hP * u⁻¹ * symmetry hP)).toCLM := by
      rw [← unitizationHom_val_cartan hH hP u, e, hI.unitizationHom_exp_skewOfIdeal y hy]
      rfl
    rw [h2]
    have h3 : symmetry (p := p) hP * (u * symmetry hP * u⁻¹ * symmetry hP) * symmetry hP =
        (u * symmetry hP * u⁻¹ * symmetry hP)⁻¹ := by
      have hs := symmetry_mul_self (p := p) hP
      have hsinv : (symmetry (p := p) hP)⁻¹ = symmetry hP := inv_eq_of_mul_eq_one_left hs
      rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, hsinv]
      simp only [mul_assoc, hs, mul_one]
    have h4 := congrArg (fun v : RestrictedUnitary p P ↦ (UnitaryGroup.val v).toCLM) h3
    exact h4
  have hB := hI.isExpBall
  have hn1 : (MBLieGroup.normFinsler 𝔲p) (skewOfIdeal y' hy's) < Real.pi := by
    change ‖skewOfIdeal y' hy's‖ < Real.pi
    rw [norm_skewOfIdeal, hy'n]
    exact hπ
  have hn2 : (MBLieGroup.normFinsler 𝔲p) (-skewOfIdeal y hy) < Real.pi := by
    change ‖-skewOfIdeal y hy‖ < Real.pi
    rw [norm_neg, norm_skewOfIdeal]
    exact hπ
  have h5 : skewOfIdeal y' hy's = -skewOfIdeal y hy := by
    rw [← hB.log_exp _ hn1, key, hB.log_exp _ hn2]
  have h6 : S * y.toCLM * S = -y.toCLM :=
    congrArg (fun z : 𝔲p ↦ (ofLp (z : WithLp 1 (Unitization ℝ (Schatten H p)))).snd.toCLM) h5
  -- `S y S = -y` means `P y + y P = y`
  have h7 : y.toCLM * S + S * y.toCLM = 0 := by
    have : S * (S * y.toCLM * S) = y.toCLM * S := by
      rw [← mul_assoc, ← mul_assoc, hSS, one_mul]
    rw [← this, h6]
    noncomm_ring
  have h8 : (2 : ℝ) • ((P : H →L[ℂ] H) * y.toCLM + y.toCLM * P - y.toCLM) =
      y.toCLM * S + S * y.toCLM := by
    simp only [hSdef, two_smul]
    noncomm_ring
  rw [h7] at h8
  exact sub_eq_zero.1 ((smul_eq_zero_iff_right two_ne_zero).1 h8)

include hH in
/-- **The distance of `‖[P, X]‖_p` controls the topology of `U_res` modulo the isotropy**: each
neighborhood `W` of `1` in `U_res` contains, up to the isotropy `Z(2P - 1)`, a ball of the
(degenerate) distance of the seminorm `‖[P, X]‖_p`. -/
theorem exists_mul_mem_of_dist_lt (hP : IsIdempotentElem (P : H →L[ℂ] H))
    {W : Set (RestrictedUnitary p P)} (hW : W ∈ 𝓝 (1 : RestrictedUnitary p P)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : RestrictedUnitary p P,
      (MBLieGroup.leftFinsler (commFinsler p P)).dist 1 u < ENNReal.ofReal ε →
      ∃ k ∈ Subgroup.centralizer {symmetry (p := p) hP}, u * k ∈ W := by
  have hI := isSymmetricNormIdeal_schatten (p := p) hH
  have hexpR := UnitaryGroup.isExp_exp (A := Restricted p P)
  have hexp := UnitaryGroup.isExp_exp (A := WithLp 1 (Unitization ℝ (Schatten H p)))
  have hpre : (UnitaryGroup.exp (A := Restricted p P)) ⁻¹' W ∈ 𝓝 (0 : 𝔲res) :=
    hexpR.continuous.continuousAt.preimage_mem_nhds (by rwa [hexpR.exp_zero])
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hpre
  have hm : 0 < min r Real.pi := lt_min hr Real.pi_pos
  refine ⟨min r Real.pi / 2, by positivity, fun u hu ↦ ?_⟩
  have h1 := dist_cartan_le hH hP 1 u
  rw [cartan_one] at h1
  have h2 : (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲p)).dist 1 (cartan hH hP u) <
      ENNReal.ofReal (min r Real.pi) := by
    refine h1.trans_lt ?_
    have e2 : ENNReal.ofReal (min r Real.pi) = 2 * ENNReal.ofReal (min r Real.pi / 2) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      congr 1
      ring
    rw [e2]
    exact (ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).2 hu
  have himg := hI.isExpBall.image_ball_eq hexp
    (UnitaryGroup.isAdInvariant_of_norm_conj hI.norm_conj_unitization) (min_le_right r Real.pi)
  have hmem : cartan hH hP u ∈ UnitaryGroup.exp (A := WithLp 1 (Unitization ℝ (Schatten H p))) ''
      {v | (MBLieGroup.normFinsler 𝔲p) v < min r Real.pi} := by
    rw [himg]
    exact h2
  obtain ⟨z, hz, hzu⟩ := hmem
  have hzn : ‖z‖ < min r Real.pi := hz
  have hfst := fst_eq_zero_of_mem_skewAdjoint z.2
  set y : Schatten H p := (ofLp (z : WithLp 1 (Unitization ℝ (Schatten H p)))).snd with hydef
  have hy : star y = -y := congrArg
    (fun b : WithLp 1 (Unitization ℝ (Schatten H p)) ↦ (ofLp b).snd) (skewAdjoint.mem_iff.1 z.2)
  have hzy : z = skewOfIdeal y hy := by
    refine Subtype.ext ?_
    have h : ofLp (z : WithLp 1 (Unitization ℝ (Schatten H p))) = Unitization.inr y :=
      Unitization.ext (by rw [hfst, Unitization.fst_inr]) (by rw [Unitization.snd_inr])
    exact congrArg (toLp 1) h
  have hyn : ‖y‖ = ‖z‖ := (norm_eq_norm_snd hfst).symm
  have e : cartan hH hP u = UnitaryGroup.exp (A := WithLp 1 (Unitization ℝ (Schatten H p)))
      (skewOfIdeal y hy) := by
    rw [← hzy]
    exact hzu.symm
  have hcod := codiagonal_of_cartan_eq_exp hH hP hy
    (by rw [hyn]; exact hzn.trans_le (min_le_right _ _)) e
  -- the codiagonal element `X = y / 2` of the Lie algebra of `U_res`
  set X : 𝔲res := (1 / 2 : ℝ) • skewOfSchatten y hy with hXdef
  have hXc : (X : Restricted p P).toCLM = (1 / 2 : ℝ) • y.toCLM := by
    rw [show ((X : 𝔲res) : Restricted p P) = (1 / 2 : ℝ) • ofSchatten y from rfl, toCLM_smul,
      toCLM_ofSchatten]
  have hX : X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace := by
    rw [mem_antiFixedSpace_symmetry_iff, hXc, mul_smul_comm, smul_mul_assoc, ← smul_add, hcod]
  have h2c : (2 : ℝ) • codiag hP X hX = y := by
    refine Subtype.ext ?_
    change (2 : ℝ) • (X : Restricted p P).toCLM = y.toCLM
    rw [hXc, smul_smul]
    norm_num
  have hc : cartan hH hP (UnitaryGroup.exp X) = cartan hH hP u := by
    have h := cartan_exp_mul hH hP hX (Subgroup.one_mem _)
    rw [mul_one] at h
    rw [h, e]
    congr 1
    exact Subtype.ext (congrArg (fun w : Schatten H p ↦ toLp 1 (Unitization.inr w)) h2c)
  refine ⟨u⁻¹ * UnitaryGroup.exp X, inv_mul_mem_centralizer_of_cartan_eq hH hP hc.symm, ?_⟩
  rw [mul_inv_cancel_left]
  refine hsub ?_
  rw [Metric.mem_ball, dist_zero_right]
  have a1 : ‖(X : Restricted p P).toCLM‖ ≤ ‖y‖ / 2 := by
    rw [hXc, norm_smul]
    have := Schatten.opNorm_le y
    norm_num
    linarith
  have a2 : ‖codiag hP X hX‖ = ‖y‖ / 2 := by
    have := congrArg norm h2c
    rw [norm_smul, Real.norm_ofNat] at this
    linarith
  have a3 : ‖X‖ = ‖(X : Restricted p P).toCLM‖ + ‖comm (X : Restricted p P)‖ := rfl
  rw [a3, ← norm_codiag hP X hX, a2]
  have := hzn.trans_le (min_le_left r Real.pi)
  linarith

/-! ### The topology of the quotient distance -/

include hH in
/-- **Small balls of the distance of the `p`-norm are small in the topology of the restricted
Grassmannian** `U_res / Z(2P - 1)`: each neighborhood of `x` contains a ball
`{y : d(x, y) < ε}`. -/
theorem exists_dist_ball_subset
    {hP : IsIdempotentElem (P : H →L[ℂ] H)}
    {V : Set (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    {τ : RestrictedUnitary p P →
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    (hS : MBLieGroup.IsSlice 𝔲res
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace
      (Subgroup.centralizer {symmetry (p := p) hP}) V
      (fun x ↦ UnitaryGroup.exp (x : 𝔲res)) τ)
    {x : hS.Space} {W : Set hS.Space} (hW : W ∈ 𝓝 x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : hS.Space,
      (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist x y < ENNReal.ofReal ε →
        y ∈ W := by
  have := MBLieGroup.isTopologicalGroup 𝔲res (RestrictedUnitary p P)
  obtain ⟨g, rfl⟩ := hS.proj_surjective x
  have hcont : Continuous fun u : RestrictedUnitary p P ↦ hS.proj (g * u) :=
    (continuousOn_univ.1 (hS.smoothMBM_proj 0).1).comp (continuous_const.mul continuous_id)
  have h1 : (fun u : RestrictedUnitary p P ↦ hS.proj (g * u)) ⁻¹' W ∈
      𝓝 (1 : RestrictedUnitary p P) :=
    hcont.continuousAt.preimage_mem_nhds (by rwa [mul_one])
  obtain ⟨ε, hε, hball⟩ := exists_mul_mem_of_dist_lt hH hP h1
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  obtain ⟨h, rfl⟩ := hS.proj_surjective y
  rw [hS.dist_quotientMetric_eq_iInf UnitaryGroup.isExp_exp (isAdInvariantOn_commFinsler hP)]
    at hy
  obtain ⟨k, hk⟩ := iInf_lt_iff.1 hy
  have e : (MBLieGroup.leftFinsler (commFinsler p P)).dist g (h * k) =
      (MBLieGroup.leftFinsler (commFinsler p P)).dist 1 (g⁻¹ * (h * k)) := by
    rw [← MBLieGroup.dist_mul_left (ν := commFinsler p P) g⁻¹ g (h * k), inv_mul_cancel]
  rw [e] at hk
  obtain ⟨k', hk', hmem⟩ := hball _ hk
  have hmem' : hS.proj (g * (g⁻¹ * (h * k) * k')) ∈ W := hmem
  have e2 : hS.proj (g * (g⁻¹ * (h * k) * k')) = hS.proj h := by
    refine ((hS.proj_eq_iff h _).2 ?_).symm
    have : h⁻¹ * (g * (g⁻¹ * (h * k) * k')) = k * k' := by group
    rw [this]
    exact mul_mem k.2 hk'
  rwa [e2] at hmem'

include hH in
/-- **The distance of the `p`-norm induces the topology of the restricted Grassmannian**
`U_res / Z(2P - 1)`: `y_i → x` if and only if `d(x, y_i) → 0`. -/
theorem tendsto_iff_dist_tendsto_zero
    {hP : IsIdempotentElem (P : H →L[ℂ] H)}
    {V : Set (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    {τ : RestrictedUnitary p P →
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    (hS : MBLieGroup.IsSlice 𝔲res
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace
      (Subgroup.centralizer {symmetry (p := p) hP}) V
      (fun x ↦ UnitaryGroup.exp (x : 𝔲res)) τ)
    {ι : Type*} {l : Filter ι} {y : ι → hS.Space} {x : hS.Space} :
    Tendsto y l (𝓝 x) ↔ Tendsto (fun i ↦
      (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist x (y i)) l (𝓝 0) := by
  constructor
  · intro h
    have hc := (hS.continuous_dist_quotientMetric (isAdInvariantOn_commFinsler hP)).tendsto (x, x)
    have h2 : Tendsto (fun i ↦ (x, y i)) l (𝓝 (x, x)) := tendsto_const_nhds.prodMk_nhds h
    have h3 := hc.comp h2
    simpa [Function.comp_def] using h3
  · intro h
    rw [tendsto_def]
    intro W hW
    obtain ⟨ε, hε, hball⟩ := exists_dist_ball_subset hH hS hW
    filter_upwards [h (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε))] with i hi
    exact hball _ hi

end Restricted

end LocallyConvex.LieGroups
