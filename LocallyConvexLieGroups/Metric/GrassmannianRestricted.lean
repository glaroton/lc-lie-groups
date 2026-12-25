/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.UnitaryRestricted
public import LocallyConvexLieGroups.Metric.Grassmannian
public import LocallyConvexLieGroups.Metric.LeftInvariantBounded

/-!
# The restricted Grassmannian

Let `P` be an orthogonal projection of the Hilbert space `H` (a polarization `H = H₊ ⊕ H₋`),
`1 ≤ p < ∞`, and `U_res` the restricted unitary group, the unitary group of
`B_res = {a : [P, a] ∈ B_p(H)}` (`Metric/UnitaryRestricted.lean`). The restricted Grassmannian
is the orbit of `P`,

  `Gr_res = {u P u* : u ∈ U_res} ≃ U_res / Z(2P - 1)`,

where the isotropy `Z(2P - 1)` is the group of the unitaries of `U_res` that commute with `P`
(block diagonal). The symmetry `2P - 1` is in `U_res`, so its centralizer is a split Lie
subgroup (`UnitaryGroup.isSplitLieSubgroup_centralizer`, for Banach `*`-algebras), and the
quotient is a manifold modeled on the codiagonal skew-adjoint elements of `B_res`.

## Main results

* `Restricted.symmetry`, `Restricted.symmetry_mul_self`: the symmetry `2P - 1` in `U_res`.
* `Restricted.mem_centralizer_symmetry_iff`: the isotropy is the group of unitaries of `U_res`
  commuting with `P`.
* `Restricted.inv_mul_mem_centralizer_symmetry_iff`: `g Z = h Z` if and only if
  `g P g* = h P h*`.
* `Restricted.mem_fixedSpace_symmetry_iff`, `Restricted.mem_antiFixedSpace_symmetry_iff`: the
  Lie algebra of the isotropy (`P X = X P`) and its complement, the tangent space at `P`
  (`P X + X P = X`).
* `Restricted.norm_conj_of_commute`, `Restricted.isAdInvariantOn_centralizer`: the norm
  `‖X‖ + ‖[P, X]‖_p` is invariant under the isotropy.
* `Restricted.exists_isSlice_centralizer`: **the manifold `U_res / Z(2P - 1)`**, the distance
  `inf {d(g, h k) : k ∈ Z(2P - 1)}` of the quotient metric of `‖X‖ + ‖[P, X]‖_p`
  ([Lar19, Theorem 3.26(2)]), which separates points ([Lar19, Theorem 3.26(3)]).

## Subtleties

* The norm of `B_res` is not `Ad`-invariant under `U_res`, only under the isotropy: the quotient
  metric is defined and `U_res` acts on the quotient by isometries of the left invariant
  structure, but the results for bi-invariant metrics (short one-parameter groups,
  [Lar19, Theorem 4.11]) do not apply.
* On the tangent space at `P` (codiagonal `X`) one has `[P, X] = (2P - 1) X`, so
  `‖[P, X]‖_p = ‖X‖_p` and the norm of `B_res` is `‖X‖ + ‖X‖_p` there. The quotient metric of
  the seminorm `‖[P, X]‖_p` alone (the `p`-norm of the tangent vector, the Hilbert–Schmidt
  Riemannian metric for `p = 2`) is not treated: that it is the quotient norm is not proved.
* The manifold is the quotient `U_res / Z(2P - 1)`; the orbit `{u P u*}` is identified with it
  as a set. Its topology is finer than the one of the operator norm on the orbit in general.
* Only the orbit of `P` under `U_res` is considered (one connected piece of the Grassmannian of
  [SW85, §2], and with `p`-Schatten instead of compact off-diagonal blocks); the description
  by subspaces `W` with Fredholm and `p`-Schatten projections is not formalized.

## References

* [SW85] G. Segal, G. Wilson, *Loop groups and equations of KdV type*, Publ. Math. Inst.
  Hautes Études Sci. 61 (1985), 5–65, §2.
* [Lar19] G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their
  homogeneous spaces*, Forum Math. 31 (2019).
* [Upm85] H. Upmeier, *Symmetric Banach Manifolds and Jordan C\*-Algebras*, North-Holland, 1985.
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {p : ℝ} [Fact (1 ≤ p)] {P : selfAdjoint (H →L[ℂ] H)}

namespace Restricted

/-! ### Conjugation by unitaries commuting with `P` -/

/-- `[P, u a u*] = u [P, a] u*` for `u` commuting with `P`. -/
theorem opComm_conj_of_commute {u : H →L[ℂ] H} (hc : u * (P : H →L[ℂ] H) = P * u)
    (a : H →L[ℂ] H) :
    opComm (P : H →L[ℂ] H) (u * a * star u) = u * opComm (P : H →L[ℂ] H) a * star u := by
  have hc' : star u * (P : H →L[ℂ] H) = P * star u := by
    have h := congrArg star hc
    rw [star_mul, star_mul, P.2.star_eq] at h
    exact h.symm
  simp only [opComm, mul_sub, sub_mul, mul_assoc]
  rw [hc', ← mul_assoc (P : H →L[ℂ] H) u, ← hc, mul_assoc u]

/-- **The norm of the restricted algebra is invariant under conjugation by the unitaries that
commute with `P`.** -/
theorem norm_conj_of_commute {u : Restricted p P} (hu : u ∈ unitary (Restricted p P))
    (hc : u.toCLM * (P : H →L[ℂ] H) = P * u.toCLM) (a : Restricted p P) :
    ‖u * a * star u‖ = ‖a‖ := by
  have hu' := mem_unitary_iff.1 hu
  rw [norm_def, norm_def]
  congr 1
  · rw [toCLM_mul, toCLM_mul, toCLM_star, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu'),
      CStarRing.norm_mem_unitary_mul _ hu']
  · refine Schatten.norm_eq_of_eq ?_
    rw [toCLM_comm, toCLM_comm, toCLM_mul, toCLM_mul, toCLM_star, opComm_conj_of_commute hc,
      schattenENorm_mul_unitary (Unitary.star_mem hu'), schattenENorm_unitary_mul hu']

/-! ### The symmetry `2P - 1` -/

/-- **The symmetry `2P - 1`** of a projection `P`, as an element of `U_res`. -/
def symmetry (hP : IsIdempotentElem (P : H →L[ℂ] H)) : RestrictedUnitary p P :=
  (⟨(2 : ℝ) • self - 1, mem_unitary_iff.2 (by
    rw [toCLM_sub, toCLM_smul, toCLM_one, toCLM_self]
    exact UnitaryGroup.two_smul_sub_one_mem_unitary ⟨hP, P.2⟩)⟩ : unitary (Restricted p P))

/-- The operator of the symmetry is `2P - 1`. -/
theorem toCLM_val_symmetry (hP : IsIdempotentElem (P : H →L[ℂ] H)) :
    (UnitaryGroup.val (symmetry (p := p) hP)).toCLM = (2 : ℝ) • (P : H →L[ℂ] H) - 1 := rfl

/-- `(2P - 1)² = 1`. -/
theorem symmetry_mul_self (hP : IsIdempotentElem (P : H →L[ℂ] H)) :
    symmetry (p := p) hP * symmetry hP = 1 :=
  Subtype.ext (ext (congrArg UnitaryGroup.val
    (UnitaryGroup.symmetryOf_mul_self (p := (P : H →L[ℂ] H)) ⟨hP, P.2⟩)))

/-- The underlying unitary operator of an element of `U_res`. -/
def toUnitary (u : RestrictedUnitary p P) : UnitaryGroup (H →L[ℂ] H) :=
  (⟨(UnitaryGroup.val u).toCLM, mem_unitary_iff.1 (UnitaryGroup.val_mem u)⟩ :
    unitary (H →L[ℂ] H))

/-- **The centralizer of `2P - 1` in `U_res` is the group of the unitaries of `U_res` that
commute with `P`**: the block diagonal unitaries. -/
theorem mem_centralizer_symmetry_iff (hP : IsIdempotentElem (P : H →L[ℂ] H))
    (u : RestrictedUnitary p P) :
    u ∈ Subgroup.centralizer {symmetry hP} ↔
      (UnitaryGroup.val u).toCLM * (P : H →L[ℂ] H) = P * (UnitaryGroup.val u).toCLM := by
  refine Iff.trans ?_ (UnitaryGroup.mem_centralizer_symmetryOf_iff (p := (P : H →L[ℂ] H))
    ⟨hP, P.2⟩ (toUnitary u))
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    exact Subtype.ext (congrArg (fun v : RestrictedUnitary p P ↦ (UnitaryGroup.val v).toCLM) h)
  · intro h
    exact Subtype.ext (ext (congrArg UnitaryGroup.val h))

/-- **Two elements of `U_res` are in the same coset of the centralizer of `2P - 1` if and only
if they conjugate `P` to the same projection**: `U_res / Z(2P - 1)` is the orbit
`{u P u* : u ∈ U_res}`. -/
theorem inv_mul_mem_centralizer_symmetry_iff (hP : IsIdempotentElem (P : H →L[ℂ] H))
    (g h : RestrictedUnitary p P) :
    g⁻¹ * h ∈ Subgroup.centralizer {symmetry hP} ↔
      (UnitaryGroup.val g).toCLM * (P : H →L[ℂ] H) * star (UnitaryGroup.val g).toCLM =
        (UnitaryGroup.val h).toCLM * P * star (UnitaryGroup.val h).toCLM := by
  rw [mem_centralizer_symmetry_iff]
  set a := (UnitaryGroup.val g).toCLM
  set b := (UnitaryGroup.val h).toCLM
  have ha := mem_unitary_iff.1 (UnitaryGroup.val_mem g)
  have hb := mem_unitary_iff.1 (UnitaryGroup.val_mem h)
  have ha1 : a * star a = 1 := ha.2
  have ha2 : star a * a = 1 := ha.1
  have hb1 : b * star b = 1 := hb.2
  have hb2 : star b * b = 1 := hb.1
  change star a * b * (P : H →L[ℂ] H) = P * (star a * b) ↔ _
  constructor
  · intro e
    calc a * (P : H →L[ℂ] H) * star a = a * (P * (star a * b)) * star b := by
          simp only [mul_assoc, hb1, mul_one]
      _ = a * (star a * b * P) * star b := by rw [e]
      _ = b * P * star b := by simp only [← mul_assoc, ha1, one_mul]
  · intro e
    calc star a * b * (P : H →L[ℂ] H) = star a * (b * P * star b) * b := by
          simp only [mul_assoc, hb2, mul_one]
      _ = star a * (a * P * star a) * b := by rw [e]
      _ = P * (star a * b) := by simp only [← mul_assoc, ha2, one_mul]

/-! ### The Lie algebra of the isotropy and its complement -/

omit [CompleteSpace H] in
/-- For a symmetry `S = 2P - 1`: `S x S = x` if and only if `x` commutes with `P`, and
`S x S = -x` if and only if `P x + x P = x` (`x` is codiagonal). -/
theorem symmetry_conj_iff {Q x : H →L[ℂ] H} (hS : ((2 : ℝ) • Q - 1) * ((2 : ℝ) • Q - 1) = 1) :
    (((2 : ℝ) • Q - 1) * x * ((2 : ℝ) • Q - 1) = x ↔ Q * x = x * Q) ∧
      (((2 : ℝ) • Q - 1) * x * ((2 : ℝ) • Q - 1) = -x ↔ Q * x + x * Q = x) := by
  set S := (2 : ℝ) • Q - 1 with hSdef
  have e1 : S * x - x * S = (2 : ℝ) • (Q * x - x * Q) := by
    simp only [hSdef, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have e2 : S * x + x * S = (2 : ℝ) • (Q * x + x * Q - x) := by
    simp only [hSdef, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have k1 : S * x * S = x ↔ S * x = x * S :=
    ⟨fun h ↦ by
      calc S * x = S * x * S * S := by rw [mul_assoc (S * x), hS, mul_one]
        _ = x * S := by rw [h],
      fun h ↦ by rw [h, mul_assoc, hS, mul_one]⟩
  have k2 : S * x * S = -x ↔ S * x = -(x * S) :=
    ⟨fun h ↦ by
      calc S * x = S * x * S * S := by rw [mul_assoc (S * x), hS, mul_one]
        _ = -(x * S) := by rw [h, neg_mul],
      fun h ↦ by rw [h, neg_mul, mul_assoc, hS, mul_one]⟩
  constructor
  · rw [k1, ← sub_eq_zero, e1, smul_eq_zero_iff_right (two_ne_zero (α := ℝ)), sub_eq_zero]
  · rw [k2, ← add_eq_zero_iff_eq_neg, e2, smul_eq_zero_iff_right (two_ne_zero (α := ℝ)),
      sub_eq_zero]

/-- The operator of `Ad(2P - 1) X` is `(2P - 1) X (2P - 1)`. -/
theorem toCLM_lieEnd_symmetry (hP : IsIdempotentElem (P : H →L[ℂ] H))
    (X : skewAdjoint.submodule ℝ (Restricted p P)) :
    (((MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
      (symmetry (p := p) hP)).lieEnd X : skewAdjoint.submodule ℝ (Restricted p P)) :
        Restricted p P).toCLM =
      ((2 : ℝ) • (P : H →L[ℂ] H) - 1) * (X : Restricted p P).toCLM *
        ((2 : ℝ) • (P : H →L[ℂ] H) - 1) := by
  set s := symmetry (p := p) hP
  have e : (((MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P)) s).lieEnd X :
      skewAdjoint.submodule ℝ (Restricted p P)) : Restricted p P) =
      UnitaryGroup.val s * X * star (UnitaryGroup.val s) :=
    UnitaryGroup.coe_Ad _ X
  have hsa : star ((2 : ℝ) • (P : H →L[ℂ] H) - 1) = (2 : ℝ) • (P : H →L[ℂ] H) - 1 := by
    rw [star_sub, star_smul, P.2.star_eq, star_one, star_trivial]
  rw [e, toCLM_mul, toCLM_mul, toCLM_star, toCLM_val_symmetry, hsa]

/-- **The Lie algebra of the isotropy**: the skew-adjoint elements of the restricted algebra
that commute with `P` (block diagonal). -/
theorem mem_fixedSpace_symmetry_iff (hP : IsIdempotentElem (P : H →L[ℂ] H))
    (X : skewAdjoint.submodule ℝ (Restricted p P)) :
    X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
      (symmetry (p := p) hP)).fixedSpace ↔
      (P : H →L[ℂ] H) * (X : Restricted p P).toCLM = (X : Restricted p P).toCLM * P := by
  have hS : ((2 : ℝ) • (P : H →L[ℂ] H) - 1) * ((2 : ℝ) • (P : H →L[ℂ] H) - 1) = 1 :=
    congrArg (fun v : RestrictedUnitary p P ↦ (UnitaryGroup.val v).toCLM) (symmetry_mul_self hP)
  rw [MBLieGroup.IsHom.mem_fixedSpace, ← (symmetry_conj_iff hS).1, ← toCLM_lieEnd_symmetry hP]
  exact ⟨fun h ↦ congrArg (fun Y : skewAdjoint.submodule ℝ (Restricted p P) ↦
    (Y : Restricted p P).toCLM) h, fun h ↦ Subtype.ext (ext h)⟩

/-- **The tangent space of the restricted Grassmannian at `P`**: the skew-adjoint elements `X`
of the restricted algebra with `P X + X P = X` (codiagonal). -/
theorem mem_antiFixedSpace_symmetry_iff (hP : IsIdempotentElem (P : H →L[ℂ] H))
    (X : skewAdjoint.submodule ℝ (Restricted p P)) :
    X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
      (symmetry (p := p) hP)).antiFixedSpace ↔
      (P : H →L[ℂ] H) * (X : Restricted p P).toCLM + (X : Restricted p P).toCLM * P =
        (X : Restricted p P).toCLM := by
  have hS : ((2 : ℝ) • (P : H →L[ℂ] H) - 1) * ((2 : ℝ) • (P : H →L[ℂ] H) - 1) = 1 :=
    congrArg (fun v : RestrictedUnitary p P ↦ (UnitaryGroup.val v).toCLM) (symmetry_mul_self hP)
  rw [MBLieGroup.IsHom.mem_antiFixedSpace, ← (symmetry_conj_iff hS).2, ← toCLM_lieEnd_symmetry hP]
  exact ⟨fun h ↦ congrArg (fun Y : skewAdjoint.submodule ℝ (Restricted p P) ↦
    (Y : Restricted p P).toCLM) h, fun h ↦ Subtype.ext (ext h)⟩

/-! ### The manifold `U_res / Z(2P - 1)` -/

/-- **The norm of the restricted algebra is `Ad`-invariant under the unitaries of `U_res` that
commute with `P`.** -/
theorem isAdInvariantOn_centralizer (hP : IsIdempotentElem (P : H →L[ℂ] H)) :
    MBLieGroup.IsAdInvariantOn (Subgroup.centralizer {symmetry (p := p) hP})
      (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ (Restricted p P))) :=
  fun k hk X ↦ by
    change ‖((MBLieGroup.LieAlg.toModel (MBLieGroup.Ad (skewAdjoint.submodule ℝ (Restricted p P))
      k X) : skewAdjoint.submodule ℝ (Restricted p P)) : Restricted p P)‖ = ‖(X : Restricted p P)‖
    rw [UnitaryGroup.coe_Ad]
    exact norm_conj_of_commute (UnitaryGroup.val_mem k)
      ((mem_centralizer_symmetry_iff hP k).1 hk) _

/-- **The restricted Grassmannian** `U_res / Z(2P - 1) ≃ {u P u* : u ∈ U_res}` of a projection
`P`: the centralizer of `2P - 1` in `U_res` is a split Lie subgroup, so the quotient is a
manifold modeled on the skew-adjoint elements of the restricted algebra that anticommute with
`2P - 1`, with `ker π_{*1}` those that commute with it. The norm `‖X‖ + ‖[P, X]‖_p` is invariant
under the isotropy, the distance of its quotient metric is `inf {d(g, h k) : k ∈ Z(2P - 1)}`
([Lar19, Theorem 3.26(2)]), and it separates points ([Lar19, Theorem 3.26(3)]). -/
theorem exists_isSlice_centralizer (hP : IsIdempotentElem (P : H →L[ℂ] H)) :
    ∃ (V : Set (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
        (symmetry (p := p) hP)).antiFixedSpace)
      (τ : RestrictedUnitary p P → (MBLieGroup.isHom_conjHom
        (skewAdjoint.submodule ℝ (Restricted p P)) (symmetry (p := p) hP)).antiFixedSpace)
      (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ (Restricted p P))
        (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
          (symmetry (p := p) hP)).antiFixedSpace
        (Subgroup.centralizer {symmetry (p := p) hP}) V
        (fun x ↦ UnitaryGroup.exp (x : skewAdjoint.submodule ℝ (Restricted p P))) τ),
      hS.lieKer = (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ (Restricted p P))
        (symmetry (p := p) hP)).fixedSpace ∧
      (∀ g h : RestrictedUnitary p P,
        (hS.quotientMetric (isAdInvariantOn_centralizer hP)).dist (hS.proj g) (hS.proj h) =
        ⨅ k : Subgroup.centralizer {symmetry (p := p) hP}, (MBLieGroup.leftFinsler
          (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ (Restricted p P)))).dist g (h * k)) ∧
      ∀ x y : hS.Space,
        (hS.quotientMetric (isAdInvariantOn_centralizer hP)).dist x y = 0 → x = y := by
  have hcl : IsClosed ((skewAdjoint.submodule ℝ (Restricted p P) :
      Submodule ℝ (Restricted p P)) : Set (Restricted p P)) :=
    isClosed_eq continuous_star continuous_neg
  have : CompleteSpace (skewAdjoint.submodule ℝ (Restricted p P)) := hcl.completeSpace_coe
  have : T2Space (RestrictedUnitary p P) :=
    inferInstanceAs (T2Space (unitary (Restricted p P) : Set (Restricted p P)))
  have hK := UnitaryGroup.isSplitLieSubgroup_centralizer (symmetry_mul_self (p := p) hP)
  exact hK.exists_isSlice_dist_separates UnitaryGroup.isExp_exp
    (isAdInvariantOn_centralizer hP) one_pos fun v ↦ by rw [one_mul]; rfl

end Restricted

end LocallyConvex.LieGroups
