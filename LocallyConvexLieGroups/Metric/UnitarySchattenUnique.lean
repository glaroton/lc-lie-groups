/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitarySchattenRadius
public import LocallyConvexLieGroups.ForMathlib.SchattenStrictConvex

/-!
# Uniqueness of the minimizing curves in the `p`-Schatten unitary groups

Let `H` be an infinite-dimensional complex Hilbert space, `1 < p < ∞`, and `d_p` the distance of
the bi-invariant Finsler metric of the `p`-Schatten norm in the unitary group of
`ℝ 1 + B_p(H)`. For `x ∈ B_p(H)` skew-adjoint with `‖x‖ ≤ π` (the operator norm), the curve
`t ↦ g e^{tx}`, `t ∈ [0, 1]`, is minimizing (`Metric/UnitarySchattenRadius.lean`). Here we show
that for `‖x‖ < π` it is the only minimizing curve between its endpoints, up to
reparametrization ([ALV14, Theorem A.2] for the strictly convex symmetric norms), and the same
for the geodesics of the restricted Grassmannian with `‖X‖ < π/2` ([AL08, Theorem 5.5],
[ALV14, Corollary A.3]).

## Main results

* `Schatten.dist_one_exp_mul_exp_le`: `d_p(1, e^x e^y) ≤ ‖x + y‖_p`.
* `Schatten.exists_eq_exp_smul_of_dist_add_le`: if `d_p(1, g) + d_p(g, e^x) ≤ ‖x‖_p`, then
  `g = e^{sx}` with `s ∈ [0, 1]`.
* `Schatten.eq_exp_smul_of_length_le`: uniqueness of the minimizing curves.
* `Restricted.exists_proj_eq_of_dist_add_le`, `Restricted.eq_proj_exp_smul_of_length_le`: the
  same in the restricted Grassmannian.

## Proof

A point `g` of a minimizing curve from `1` to `e^x` satisfies
`d_p(1, g) + d_p(g, e^x) = ‖x‖_p`. Let `g = e^y` and `g⁻¹ e^x = e^z` with `‖y‖_p = d_p(1, g)` and
`‖z‖_p = d_p(g, e^x)` (`Schatten.exists_exp_eq_dist`). The metric is bi-invariant, so
`d_p(1, e^y e^z) = d_p(e^{-y}, e^z) ≤ ‖y + z‖_p` [Lar19, Lemma 2.13]. Hence

  `‖y‖_p + ‖z‖_p = ‖x‖_p = d_p(1, e^y e^z) ≤ ‖y + z‖_p ≤ ‖y‖_p + ‖z‖_p`,

and by the strict convexity of the norm (`ForMathlib/SchattenStrictConvex.lean`) `y` and `z` are
nonnegative multiples of `w = y + z`. Then `e^w = e^y e^z = e^x` and `‖w‖_p = ‖x‖_p`, so `w = x`
because `‖x‖ < π` (`Schatten.eq_of_exp_eq`). For the restricted Grassmannian the Cartan embedding
`Φ` doubles at most the distances and `Φ(e^X) = e^{2X}`: the points between `P` and `e^X P e^{-X}`
go to points between `1` and `e^{2X}`.

## Subtleties

* For `p = 1` the norm is not strictly convex and the statement is not claimed. For `‖x‖ = π` it
  is not claimed either: if `i π` is an eigenvalue of `x`, changing its sign in an eigenvector
  gives another logarithm of `e^x` of the same norm.
* The curves are of class `C¹` on `ℝ`, restricted to `[a, b]`. The statements on points
  (`..._of_dist_add_le`) apply to the points of any chain of `C¹` arcs of minimal length.
* The parameter `s(t)` is the length of `γ` on `[a, t]` divided by `‖x‖_p`; in the
  Grassmannian only its existence is stated for curves.
* `H` is infinite-dimensional, as in `Metric/UnitarySchatten.lean`.

## References

* [AL08] E. Andruchow, G. Larotonda, *Hopf–Rinow theorem in the Sato Grassmannian*, J. Funct.
  Anal. 255 (2008), 1692–1712.
* [ALV14] J. Antezana, G. Larotonda, A. Varela, *Optimal paths for symmetric actions in the
  unitary group*, Comm. Math. Phys. 328 (2014), 481–497.
* [Lar19] G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their
  homogeneous spaces*, Forum Math. 31 (2019), §2, §5.3.
-/

@[expose] public section

open Set Filter WithLp MeasureTheory
open scoped Topology ENNReal InnerProductSpace
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {p : ℝ} [Fact (1 ≤ p)]

namespace Schatten

local notation "Aₚ" => WithLp 1 (Unitization ℝ (Schatten H p))

local notation "𝔲ₚ" => skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ (Schatten H p)))

/-- `x ↦ (0, x)` is compatible with the multiplication by real numbers. -/
theorem skewOfIdeal_eq_smul {r : ℝ} {v w : Schatten H p} (hv : star v = -v) (hw : star w = -w)
    (h : v = r • w) : skewOfIdeal v hv = r • skewOfIdeal w hw := by
  subst h
  refine Subtype.ext ?_
  change toLp 1 (Unitization.inr (r • w) : Unitization ℝ (Schatten H p)) =
    r • toLp 1 (Unitization.inr w)
  rw [Unitization.inr_smul]
  rfl

/-- The scalar part of the unitaries is constant along a chain of `C¹` arcs. -/
theorem fst_eq_of_reach {g h : UnitaryGroup Aₚ} {ℓ : ℝ} (hr : (MBLieGroup.leftFinsler
    (MBLieGroup.normFinsler 𝔲ₚ)).toFinslerLengthStructure.Reach g h ℓ) :
    (ofLp (UnitaryGroup.val h)).fst = (ofLp (UnitaryGroup.val g)).fst := by
  induction hr with
  | refl x => rfl
  | @cons γ a c y ℓ hγ hac hr ih =>
    rw [ih]
    have hvc : Continuous fun t ↦ UnitaryGroup.val (γ t) :=
      continuous_iff_continuousAt.2 fun t ↦
        (UnitaryGroup.hasDerivAt_val_velocity hγ t).continuousAt
    have hc : Continuous fun t ↦ (ofLp (UnitaryGroup.val (γ t))).fst :=
      continuous_scalarPart.comp hvc
    have hsq : ∀ t, (ofLp (UnitaryGroup.val (γ t))).fst ^ 2 = 1 := fun t ↦ by
      rcases fst_unitary (γ t) with e | e <;> rw [e] <;> norm_num
    rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq hc.continuousOn
      (fun t _ ↦ hsq t) with e | e
    · exact (e (mem_univ c)).trans (e (mem_univ a)).symm
    · exact (e (mem_univ c)).trans (e (mem_univ a)).symm

/-- Unitaries at finite distance have the same scalar part. -/
theorem fst_eq_of_dist_ne_top {g h : UnitaryGroup Aₚ}
    (hd : (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).dist g h ≠ ⊤) :
    (ofLp (UnitaryGroup.val h)).fst = (ofLp (UnitaryGroup.val g)).fst := by
  rcases isEmpty_or_nonempty {ℓ : ℝ // (MBLieGroup.leftFinsler
    (MBLieGroup.normFinsler 𝔲ₚ)).toFinslerLengthStructure.Reach g h ℓ} with hE | ⟨⟨ℓ, hℓ⟩⟩
  · exact absurd (by simp [FinslerLengthStructure.dist]) hd
  · exact fst_eq_of_reach hℓ

variable (hH : ¬ FiniteDimensional ℂ H)

include hH in
/-- **`d_p(1, e^x e^y) ≤ ‖x + y‖_p`** for `x`, `y` skew-adjoint in `B_p(H)`. -/
theorem dist_one_exp_mul_exp_le {x y : Schatten H p} (hx : star x = -x) (hy : star y = -y) :
    (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).dist 1
      (UnitaryGroup.exp (A := Aₚ) (skewOfIdeal x hx) *
        UnitaryGroup.exp (A := Aₚ) (skewOfIdeal y hy)) ≤ ENNReal.ofReal ‖x + y‖ := by
  have hexp := UnitaryGroup.isExp_exp (A := Aₚ)
  have h := hexp.dist_exp_le_of_isAdInvariant (ν := MBLieGroup.normFinsler 𝔲ₚ)
    (UnitaryGroup.isAdInvariant_of_norm_conj
      (isSymmetricNormIdeal_schatten hH).norm_conj_unitization)
    (-(skewOfIdeal x hx)) (skewOfIdeal y hy)
  have h2 := MBLieGroup.dist_mul_left (MBLieGroup.normFinsler 𝔲ₚ)
    (UnitaryGroup.exp (A := Aₚ) (skewOfIdeal x hx))
    (UnitaryGroup.exp (A := Aₚ) (-(skewOfIdeal x hx)))
    (UnitaryGroup.exp (A := Aₚ) (skewOfIdeal y hy))
  rw [hexp.exp_neg, mul_inv_cancel] at h2
  rw [h2, ← hexp.exp_neg]
  refine h.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
  have e : skewOfIdeal y hy - -(skewOfIdeal x hx) =
      skewOfIdeal (x + y) (by rw [star_add, hx, hy, neg_add]) := by
    refine Subtype.ext ?_
    rw [sub_neg_eq_add, add_comm]
    change toLp 1 (Unitization.inr x) + toLp 1 (Unitization.inr y) =
      toLp 1 (Unitization.inr (x + y) : Unitization ℝ (Schatten H p))
    rw [Unitization.inr_add]
    rfl
  change ‖skewOfIdeal y hy - -(skewOfIdeal x hx)‖ = _
  rw [e]
  exact norm_skewOfIdeal _ _

include hH in
/-- **The points between `1` and `e^x`**, for `1 < p < ∞` and `x ∈ B_p(H)` skew-adjoint with
`‖x‖ < π` (the operator norm): if `d_p(1, g) + d_p(g, e^x) ≤ ‖x‖_p`, then `g = e^{sx}` for some
`s ∈ [0, 1]`, and `d_p(1, g) = s ‖x‖_p`. -/
theorem exists_eq_exp_smul_of_dist_add_le (hp : 1 < p) {x : Schatten H p} (hx : star x = -x)
    (hπ : ‖x.toCLM‖ < Real.pi) {g : UnitaryGroup Aₚ}
    (hg : (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).dist 1 g +
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).dist g
        (UnitaryGroup.exp (A := Aₚ) (skewOfIdeal x hx)) ≤ ENNReal.ofReal ‖x‖) :
    ∃ s ∈ Icc (0 : ℝ) 1, g = UnitaryGroup.exp (A := Aₚ) (s • skewOfIdeal x hx) ∧
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).dist 1 g =
        ENNReal.ofReal (s * ‖x‖) := by
  have hexp := UnitaryGroup.isExp_exp (A := Aₚ)
  set d := (MBLieGroup.leftFinsler (G := UnitaryGroup Aₚ) (MBLieGroup.normFinsler 𝔲ₚ)).dist
    with hd
  set e := UnitaryGroup.exp (A := Aₚ) (skewOfIdeal x hx) with he
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg
  have hf1 : (ofLp (UnitaryGroup.val g)).fst = 1 :=
    (fst_eq_of_dist_ne_top (ENNReal.add_ne_top.1 hfin).1).trans rfl
  have hdl : d 1 (g⁻¹ * e) = d g e := by
    have h := MBLieGroup.dist_mul_left (MBLieGroup.normFinsler 𝔲ₚ) g 1 (g⁻¹ * e)
    rw [mul_one, mul_inv_cancel_left] at h
    exact h.symm
  have hf2 : (ofLp (UnitaryGroup.val (g⁻¹ * e))).fst = 1 :=
    (fst_eq_of_dist_ne_top (g := 1) (by
      change d 1 (g⁻¹ * e) ≠ ⊤
      rw [hdl]
      exact (ENNReal.add_ne_top.1 hfin).2)).trans rfl
  obtain ⟨y, hy, -, hyg, hyd⟩ := exists_exp_eq_dist hH g hf1
  obtain ⟨z, hz, -, hzg, hzd⟩ := exists_exp_eq_dist hH (g⁻¹ * e) hf2
  have hw : star (y + z) = -(y + z) := by rw [star_add, hy, hz, neg_add]
  have hyz : e = UnitaryGroup.exp (A := Aₚ) (skewOfIdeal y hy) *
      UnitaryGroup.exp (A := Aₚ) (skewOfIdeal z hz) := by
    rw [hyg, hzg, mul_inv_cancel_left]
  have hx1 : d 1 e = ENNReal.ofReal ‖x‖ := dist_one_exp_of_opNorm_le hH hx hπ.le
  have hsum : ‖y‖ + ‖z‖ ≤ ‖x‖ := by
    have h : d 1 g + d g e ≤ ENNReal.ofReal ‖x‖ := hg
    rw [← hdl, show d 1 g = _ from hyd, show d 1 (g⁻¹ * e) = _ from hzd,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h
  have hle : ‖x‖ ≤ ‖y + z‖ := by
    have h := dist_one_exp_mul_exp_le hH hy hz
    rw [← hyz, show (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).dist 1 e = _ from hx1]
      at h
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h
  have hadd : ‖y + z‖ = ‖y‖ + ‖z‖ := le_antisymm (norm_add_le _ _) (hsum.trans hle)
  -- strict convexity
  have := strictConvexSpace_skewAdjoint (H := H) hp
  have hray : SameRay ℝ (⟨y, hy⟩ : skewAdjoint.submodule ℝ (Schatten H p)) ⟨z, hz⟩ :=
    sameRay_iff_norm_add.2 hadd
  obtain ⟨a, b, ha, hb, hab, hya, hzb⟩ := hray.exists_eq_smul_add
  have hya' : y = a • (y + z) := congrArg Subtype.val hya
  have hzb' : z = b • (y + z) := congrArg Subtype.val hzb
  have hew : e = UnitaryGroup.exp (A := Aₚ) (skewOfIdeal (y + z) hw) := by
    rw [hyz, skewOfIdeal_eq_smul hy hw hya', skewOfIdeal_eq_smul hz hw hzb',
      ← hexp.map_add_smul, hab, one_smul]
  have hop : NormedSpace.exp x.toCLM = NormedSpace.exp (y + z).toCLM := by
    have h := congrArg (fun u ↦ unitizationHom (Schatten.incl H p) (UnitaryGroup.val u)) hew
    exact ((isSymmetricNormIdeal_schatten hH).unitizationHom_exp_skewOfIdeal x hx).symm.trans
      (h.trans ((isSymmetricNormIdeal_schatten hH).unitizationHom_exp_skewOfIdeal _ hw))
  have hwx : y + z = x := eq_of_exp_eq hx hw hπ hop (hadd.le.trans hsum)
  rw [hwx] at hya'
  refine ⟨a, ⟨ha, by linarith⟩, ?_, ?_⟩
  · rw [← hyg, skewOfIdeal_eq_smul hy hx hya']
  · rw [show d 1 g = _ from hyd]
    conv_lhs => rw [hya', norm_smul, Real.norm_of_nonneg ha]

include hH in
/-- `Schatten.exists_eq_exp_smul_of_dist_add_le` for a general initial point. -/
theorem exists_eq_mul_exp_smul_of_dist_add_le (hp : 1 < p) {x : Schatten H p}
    (hx : star x = -x) (hπ : ‖x.toCLM‖ < Real.pi) {g h : UnitaryGroup Aₚ}
    (hg : (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).dist g h +
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).dist h
        (g * UnitaryGroup.exp (A := Aₚ) (skewOfIdeal x hx)) ≤ ENNReal.ofReal ‖x‖) :
    ∃ s ∈ Icc (0 : ℝ) 1, h = g * UnitaryGroup.exp (A := Aₚ) (s • skewOfIdeal x hx) ∧
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).dist g h =
        ENNReal.ofReal (s * ‖x‖) := by
  have h1 := MBLieGroup.dist_mul_left (MBLieGroup.normFinsler 𝔲ₚ) g 1 (g⁻¹ * h)
  have h2 := MBLieGroup.dist_mul_left (MBLieGroup.normFinsler 𝔲ₚ) g (g⁻¹ * h)
    (UnitaryGroup.exp (A := Aₚ) (skewOfIdeal x hx))
  rw [mul_one, mul_inv_cancel_left] at h1
  rw [mul_inv_cancel_left] at h2
  rw [h1, h2] at hg
  obtain ⟨s, hs, e, hd⟩ := exists_eq_exp_smul_of_dist_add_le hH hp hx hπ hg
  exact ⟨s, hs, by rw [← e, mul_inv_cancel_left], h1.trans hd⟩

include hH in
/-- **Uniqueness of the minimizing curves in the `p`-Schatten unitary group**, `1 < p < ∞`
([ALV14, Theorem A.2]): let `x ∈ B_p(H)` be skew-adjoint with `‖x‖ < π` (the operator norm). A
`C¹` curve `γ` on `[a, b]` from `g` to `g e^x`, of length at most `‖x‖_p`, is a reparametrization
of `t ↦ g e^{tx}`: `γ(t) = g e^{s(t) x}` with `s(t) ∈ [0, 1]` and `s(t) ‖x‖_p` the length of `γ` on
`[a, t]`. -/
theorem eq_exp_smul_of_length_le (hp : 1 < p) {x : Schatten H p} (hx : star x = -x)
    (hπ : ‖x.toCLM‖ < Real.pi) {g : UnitaryGroup Aₚ} {γ : ℝ → UnitaryGroup Aₚ}
    (hγ : IsCkCurve 𝔲ₚ 1 γ) {a b : ℝ} (ha : γ a = g)
    (hb : γ b = g * UnitaryGroup.exp (A := Aₚ) (skewOfIdeal x hx))
    (hL : (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).toFinslerLengthStructure.length
      γ a b ≤ ‖x‖) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ s ∈ Icc (0 : ℝ) 1, γ t = g * UnitaryGroup.exp (A := Aₚ) (s • skewOfIdeal x hx) ∧
      (MBLieGroup.leftFinsler (MBLieGroup.normFinsler 𝔲ₚ)).toFinslerLengthStructure.length
        γ a t = s * ‖x‖ := by
  set μ := (MBLieGroup.leftFinsler (G := UnitaryGroup Aₚ)
    (MBLieGroup.normFinsler 𝔲ₚ)).toFinslerLengthStructure with hμ
  have h1 := μ.dist_le hγ ht.1
  have h2 := μ.dist_le hγ ht.2
  have hadd := μ.length_add hγ a t b
  have n1 := μ.length_nonneg γ ht.1
  have n2 := μ.length_nonneg γ ht.2
  rw [ha] at h1
  rw [hb] at h2
  obtain ⟨s, hs, e, hd⟩ := exists_eq_mul_exp_smul_of_dist_add_le hH hp hx hπ
    ((add_le_add h1 h2).trans (by
      rw [← ENNReal.ofReal_add n1 n2, hadd]
      exact ENNReal.ofReal_le_ofReal hL))
  refine ⟨s, hs, e, le_antisymm ?_ ?_⟩
  · -- the rest of the curve has length at least `(1 - s) ‖x‖`
    have h3 : ENNReal.ofReal ‖x‖ ≤ ENNReal.ofReal (s * ‖x‖ + μ.length γ t b) := by
      have h4 := μ.dist_triangle g (γ t) (g * UnitaryGroup.exp (A := Aₚ) (skewOfIdeal x hx))
      have h5 := MBLieGroup.dist_mul_left (MBLieGroup.normFinsler 𝔲ₚ) g 1
        (UnitaryGroup.exp (A := Aₚ) (skewOfIdeal x hx))
      rw [mul_one, dist_one_exp_of_opNorm_le hH hx hπ.le] at h5
      rw [ENNReal.ofReal_add (mul_nonneg hs.1 (norm_nonneg _)) n2, ← hd, ← h5]
      exact h4.trans (add_le_add_right h2 _)
    have h6 := (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg hs.1 (norm_nonneg _)) n2)).1 h3
    linarith
  · have h3 : ENNReal.ofReal (s * ‖x‖) ≤ ENNReal.ofReal (μ.length γ a t) := hd ▸ h1
    exact (ENNReal.ofReal_le_ofReal_iff n1).1 h3

end Schatten

/-! ### The restricted Grassmannian -/

namespace Restricted

variable {P : selfAdjoint (H →L[ℂ] H)} (hH : ¬ FiniteDimensional ℂ H)

local notation "𝔲res" => skewAdjoint.submodule ℝ (Restricted p P)

include hH in
/-- **The points between `π(g)` and `π(g e^X)` in the restricted Grassmannian**, for
`1 < p < ∞`, `X` codiagonal and `‖X‖ < π/2` (the operator norm): if
`d(π(g), π(h)) + d(π(h), π(g e^X)) ≤ ‖[P, X]‖_p`, then `π(h) = π(g e^{sX})` for some
`s ∈ [0, 1]`. -/
theorem exists_proj_eq_of_dist_add_le (hp : 1 < p) {hP : IsIdempotentElem (P : H →L[ℂ] H)}
    {V : Set (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    {τ : RestrictedUnitary p P →
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    (hS : MBLieGroup.IsSlice 𝔲res
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace
      (Subgroup.centralizer {symmetry (p := p) hP}) V
      (fun x ↦ UnitaryGroup.exp (x : 𝔲res)) τ) {X : 𝔲res}
    (hX : X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace)
    (hπ : ‖(X : Restricted p P).toCLM‖ < Real.pi / 2) {g h : RestrictedUnitary p P}
    (hd : (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist (hS.proj g) (hS.proj h) +
      (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist (hS.proj h)
        (hS.proj (g * UnitaryGroup.exp X)) ≤ ENNReal.ofReal ‖comm (X : Restricted p P)‖) :
    ∃ s ∈ Icc (0 : ℝ) 1, hS.proj h = hS.proj (g * UnitaryGroup.exp (s • X)) ∧
      (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist (hS.proj g) (hS.proj h) =
        ENNReal.ofReal (s * ‖comm (X : Restricted p P)‖) := by
  set D := (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist with hD
  set d := (MBLieGroup.leftFinsler (G := UnitaryGroup (WithLp 1 (Unitization ℝ (Schatten H p))))
    (MBLieGroup.normFinsler
      (skewAdjoint.submodule ℝ (WithLp 1 (Unitization ℝ (Schatten H p)))))).dist with hdd
  -- the Cartan embedding doubles at most the distance of the quotient
  have hcart : ∀ k l : RestrictedUnitary p P,
      d (cartan hH hP k) (cartan hH hP l) ≤ 2 * D (hS.proj k) (hS.proj l) := fun k l ↦ by
    rw [hD, hS.dist_quotientMetric_eq_iInf UnitaryGroup.isExp_exp (isAdInvariantOn_commFinsler hP),
      ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
    refine le_iInf fun q ↦ ?_
    have h1 := dist_cartan_le hH hP k (l * q)
    rwa [cartan_mul_of_mem hH hP l q.2] at h1
  have hinv : ∀ k l : RestrictedUnitary p P,
      D (hS.proj (g⁻¹ * k)) (hS.proj (g⁻¹ * l)) = D (hS.proj k) (hS.proj l) := fun k l ↦ by
    rw [hS.proj_mul, hS.proj_mul]
    exact hS.dist_quotientMetric_act (isAdInvariantOn_commFinsler hP) g⁻¹ _ _
  have e1 := hinv g h
  have e2 := hinv h (g * UnitaryGroup.exp X)
  rw [inv_mul_cancel] at e1
  rw [inv_mul_cancel_left] at e2
  set x : Schatten H p := (2 : ℝ) • codiag hP X hX with hx
  have hxs : star x = -x := by rw [hx, star_smul, star_trivial, star_codiag, smul_neg]
  have hxn : ‖x‖ = 2 * ‖comm (X : Restricted p P)‖ := by
    rw [hx, norm_smul, Real.norm_ofNat, norm_codiag]
  have hop : ‖x.toCLM‖ < Real.pi := by
    change ‖(2 : ℝ) • (X : Restricted p P).toCLM‖ < Real.pi
    rw [norm_smul, Real.norm_ofNat]
    linarith
  have hcX : cartan hH hP (UnitaryGroup.exp X) = UnitaryGroup.exp
      (A := WithLp 1 (Unitization ℝ (Schatten H p))) (skewOfIdeal x hxs) := by
    have h1 := cartan_exp_mul hH hP hX (Subgroup.one_mem _)
    rwa [mul_one] at h1
  have hkey : d 1 (cartan hH hP (g⁻¹ * h)) + d (cartan hH hP (g⁻¹ * h))
      (UnitaryGroup.exp (A := WithLp 1 (Unitization ℝ (Schatten H p))) (skewOfIdeal x hxs)) ≤
        ENNReal.ofReal ‖x‖ := by
    have h1 := hcart 1 (g⁻¹ * h)
    have h2 := hcart (g⁻¹ * h) (UnitaryGroup.exp X)
    rw [cartan_one, e1] at h1
    rw [hcX, e2] at h2
    refine (add_le_add h1 h2).trans ?_
    rw [← mul_add, hxn, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    gcongr
  obtain ⟨s, hs, hsg, -⟩ := Schatten.exists_eq_exp_smul_of_dist_add_le hH hp hxs hop hkey
  have hsX : s • X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace :=
    Submodule.smul_mem _ s hX
  have hcs : cartan hH hP (g⁻¹ * h) = cartan hH hP (UnitaryGroup.exp (s • X)) := by
    have h1 := cartan_exp_mul hH hP hsX (Subgroup.one_mem _)
    rw [mul_one] at h1
    rw [h1, hsg]
    have h2 : (2 : ℝ) • codiag hP (s • X) hsX = s • x := by
      rw [hx, smul_comm]
      rfl
    exact congrArg _ (Schatten.skewOfIdeal_eq_smul _ hxs h2).symm
  have hproj : hS.proj h = hS.proj (g * UnitaryGroup.exp (s • X)) := by
    refine (hS.proj_eq_iff _ _).2 ?_
    have h1 := inv_mul_mem_centralizer_of_cartan_eq hH hP hcs
    rwa [mul_inv_rev, inv_inv, mul_assoc] at h1
  refine ⟨s, hs, hproj, ?_⟩
  have hsn : ‖((s • X : 𝔲res) : Restricted p P).toCLM‖ ≤ Real.pi / 2 := by
    change ‖s • (X : Restricted p P).toCLM‖ ≤ Real.pi / 2
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hπ.le
  have hsc : ‖comm ((s • X : 𝔲res) : Restricted p P)‖ = s * ‖comm (X : Restricted p P)‖ :=
    (commFinsler p P).smul_eq hs.1 X
  rw [hproj, hD, hS.dist_quotientMetric_eq_iInf UnitaryGroup.isExp_exp
    (isAdInvariantOn_commFinsler hP),
    iInf_dist_exp_mul_centralizer_of_opNorm_le hH hP hsX hsn g, hsc]

include hH in
/-- **Uniqueness of the minimizing curves in the restricted Grassmannian**, for the metric of
the `p`-norm, `1 < p < ∞` ([AL08, Theorem 5.5] and [ALV14, Corollary A.3]): let `X` be codiagonal
with `‖X‖ < π/2` (the operator norm). A `C¹` curve `γ` on `[a, b]` from `π(g)` to `π(g e^X)`, of
length at most `‖[P, X]‖_p`, is a reparametrization of `t ↦ π(g e^{tX})`. -/
theorem eq_proj_exp_smul_of_length_le (hp : 1 < p) {hP : IsIdempotentElem (P : H →L[ℂ] H)}
    {V : Set (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    {τ : RestrictedUnitary p P →
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    (hS : MBLieGroup.IsSlice 𝔲res
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace
      (Subgroup.centralizer {symmetry (p := p) hP}) V
      (fun x ↦ UnitaryGroup.exp (x : 𝔲res)) τ) {X : 𝔲res}
    (hX : X ∈ (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace)
    (hπ : ‖(X : Restricted p P).toCLM‖ < Real.pi / 2) {g : RestrictedUnitary p P}
    {γ : ℝ → hS.Space}
    (hγ : IsCkCurve (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace 1 γ)
    {a b : ℝ} (ha : γ a = hS.proj g) (hb : γ b = hS.proj (g * UnitaryGroup.exp X))
    (hL : (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).length γ a b ≤
      ‖comm (X : Restricted p P)‖) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ s ∈ Icc (0 : ℝ) 1, γ t = hS.proj (g * UnitaryGroup.exp (s • X)) := by
  set μ := hS.quotientMetric (isAdInvariantOn_commFinsler hP) with hμ
  have h1 := μ.dist_le hγ ht.1
  have h2 := μ.dist_le hγ ht.2
  obtain ⟨h, hh⟩ := hS.proj_surjective (γ t)
  rw [ha, ← hh] at h1
  rw [hb, ← hh] at h2
  obtain ⟨s, hs, e, -⟩ := exists_proj_eq_of_dist_add_le hH hp hS hX hπ
    ((add_le_add h1 h2).trans (by
      rw [← ENNReal.ofReal_add (μ.length_nonneg γ ht.1) (μ.length_nonneg γ ht.2),
        μ.length_add hγ a t b]
      exact ENNReal.ofReal_le_ofReal hL))
  exact ⟨s, hs, hh ▸ e⟩

end Restricted

end LocallyConvex.LieGroups
