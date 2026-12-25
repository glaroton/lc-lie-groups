/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.SymmetryOrbit
public import LocallyConvexLieGroups.ForMathlib.PolarDecomposition
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Close symmetries of a C⋆-algebra are unitarily conjugate

Let `s`, `r` be symmetries (self-adjoint, with square `1`) of a unital C⋆-algebra `A`, with
`‖r - s‖ < 2`. Then `a = (1 + r s) / 2` is invertible, `a s = r a`, and `a* a` commutes with
`s`; hence the unitary part `u = a |a|⁻¹` of its polar decomposition satisfies `u s u* = r`
([H. Porta, L. Recht, *Minimality of geodesics in Grassmann manifolds*][PR87], statement (2)).

Therefore the classes of `U(A) / Z(s)` are the fibers of `g ↦ g s g*`, and the image of this
map (the unitary orbit of `s`) contains each symmetry at distance `< 2` from one of its points:
the orbit is open and closed in the set of symmetries. Moreover `u` depends continuously on
`r`, with `u = 1` for `r = s`, so the orbit map has continuous local sections and

  `U(A) / Z(s) → A`, `g Z(s) ↦ g s g*`

is a homeomorphism onto the orbit with the norm topology.

## Main results

* `exists_mem_unitary_mul_eq_mul`: the unitary `u` with `u s = r u`.
* `exists_mem_unitary_mul_eq_mul_of_isStarProjection`: projections at distance `< 1` are
  unitarily equivalent.
* `UnitaryGroup.mk_eq_mk_centralizer_iff`: `g Z(s) = h Z(s)` if and only if
  `g s g⁻¹ = h s h⁻¹`.
* `UnitaryGroup.exists_conj_eq_of_norm_sub_lt`: symmetries of `U(A)` at distance `< 2` are
  conjugate.
* `symmetryIntertwiner`, `symmetryIntertwiner_spec`, `continuousAt_symmetryIntertwiner`: the
  explicit unitary and its continuity.
* `UnitaryGroup.isEmbedding_orbitMap`, `UnitaryGroup.isClosedEmbedding_orbitMap`: the orbit map
  is a closed embedding of `U(A) / Z(s)`, with the quotient topology, into `A`.

## Subtleties

* The bound `2` is sharp: `s` and `-s` are at distance `2` and are not conjugate in general
  (take `s = 1`).
* The quotient `U(A) / Z(s)` carries the quotient topology, which is the topology of the
  manifold of `UnitaryGroup.exists_isSlice_centralizer`. That the orbit is a submanifold of `A`
  (the differentiable structures agree) is not stated.

## References

* [H. Porta, L. Recht, *Minimality of geodesics in Grassmann manifolds*][PR87]
-/

@[expose] public section

open scoped Topology

namespace LocallyConvex.LieGroups

universe u

variable {A : Type u} [CStarAlgebra A]

section Order

variable [PartialOrder A] [StarOrderedRing A]

/-- The unitary part `a (a* a)^{-1/2}` of `a = (1 + r s) / 2` ([PR87], (2)). For symmetries
`s`, `r` with `‖r - s‖ < 2` it is a unitary which conjugates `s` to `r`
(`symmetryIntertwiner_spec`). -/
noncomputable def symmetryIntertwiner (s r : A) : A :=
  CStarAlgebra.polarUnitary ((1 / 2 : ℝ) • (1 + r * s))

/-- `symmetryIntertwiner s s = 1`. -/
theorem symmetryIntertwiner_self {s : A} (hs2 : s * s = 1) : symmetryIntertwiner s s = 1 := by
  have h : (1 / 2 : ℝ) • (1 + s * s) = (1 : A) := by
    rw [hs2, ← two_smul ℝ (1 : A), smul_smul]
    norm_num
  rw [symmetryIntertwiner, h, CStarAlgebra.polarUnitary, star_one, mul_one, CFC.sqrt_one,
    Ring.inverse_one, mul_one]

/-- `r ↦ symmetryIntertwiner s r` is continuous at `s`. -/
theorem continuousAt_symmetryIntertwiner {s : A} (hs2 : s * s = 1) :
    ContinuousAt (symmetryIntertwiner s) s := by
  have ha : Continuous fun r : A ↦ (1 / 2 : ℝ) • (1 + r * s) :=
    (continuous_const.add (continuous_id.mul continuous_const)).const_smul _
  have hp : Continuous fun r : A ↦
      CFC.sqrt (star ((1 / 2 : ℝ) • (1 + r * s)) * ((1 / 2 : ℝ) • (1 + r * s))) :=
    CFC.continuousOn_sqrt.comp_continuous (ha.star.mul ha) fun r ↦ star_mul_self_nonneg _
  have h1 : (1 / 2 : ℝ) • (1 + s * s) = (1 : A) := by
    rw [hs2, ← two_smul ℝ (1 : A), smul_smul]
    norm_num
  have hinv : ContinuousAt Ring.inverse
      (CFC.sqrt (star ((1 / 2 : ℝ) • (1 + s * s)) * ((1 / 2 : ℝ) • (1 + s * s)))) := by
    rw [h1, star_one, mul_one, CFC.sqrt_one]
    exact NormedRing.inverse_continuousAt (1 : Aˣ)
  exact ha.continuousAt.mul (ContinuousAt.comp (f := fun r : A ↦
    CFC.sqrt (star ((1 / 2 : ℝ) • (1 + r * s)) * ((1 / 2 : ℝ) • (1 + r * s)))) hinv
    hp.continuousAt)

/-- **Close symmetries are unitarily conjugate** ([PR87], (2)), with the explicit unitary:
if `s`, `r` are self-adjoint with square `1` and `‖r - s‖ < 2`, then
`u = symmetryIntertwiner s r` is unitary and `u s = r u`. -/
theorem symmetryIntertwiner_spec {s r : A} (hs : IsSelfAdjoint s) (hs2 : s * s = 1)
    (hr : IsSelfAdjoint r) (hr2 : r * r = 1) (hd : ‖r - s‖ < 2) :
    symmetryIntertwiner s r ∈ unitary A ∧
      symmetryIntertwiner s r * s = r * symmetryIntertwiner s r := by
  rw [symmetryIntertwiner]
  set a : A := (1 / 2 : ℝ) • (1 + r * s) with ha
  -- `a s = r a`
  have h1 : a * s = r * a := by
    rw [ha, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, mul_assoc, hs2,
      mul_one, ← mul_assoc, hr2, one_mul, add_comm]
  -- `a` is invertible
  have hru : r ∈ unitary A := ⟨by rw [hr.star_eq, hr2], by rw [hr.star_eq, hr2]⟩
  have h2 : 1 - a = (1 / 2 : ℝ) • (r * (r - s)) := by
    rw [ha, mul_sub, hr2, smul_add, smul_sub]
    have : (1 : A) = (1 / 2 : ℝ) • (1 : A) + (1 / 2 : ℝ) • (1 : A) := by
      rw [← add_smul]; norm_num
    nth_rewrite 1 [this]
    abel
  have h3 : ‖1 - a‖ < 1 := by
    rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num), CStarRing.norm_mem_unitary_mul _ hru]
    linarith
  have hau : IsUnit a := by
    have h := isUnit_one_sub_of_norm_lt_one h3
    rwa [sub_sub_cancel] at h
  exact ⟨CStarAlgebra.polarUnitary_mem_unitary hau,
    CStarAlgebra.polarUnitary_mul_eq_mul hau hs hr h1⟩

end Order

/-- **Close symmetries are unitarily conjugate** ([PR87], (2)): if `s`, `r` are self-adjoint
with square `1` and `‖r - s‖ < 2`, there is a unitary `u` with `u s = r u`. -/
theorem exists_mem_unitary_mul_eq_mul {s r : A} (hs : IsSelfAdjoint s) (hs2 : s * s = 1)
    (hr : IsSelfAdjoint r) (hr2 : r * r = 1) (hd : ‖r - s‖ < 2) :
    ∃ u ∈ unitary A, u * s = r * u := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact ⟨_, (symmetryIntertwiner_spec hs hs2 hr hr2 hd).1,
    (symmetryIntertwiner_spec hs hs2 hr hr2 hd).2⟩

/-- **Close projections are unitarily equivalent**: if `p`, `q` are self-adjoint idempotents
with `‖q - p‖ < 1`, there is a unitary `u` with `u p = q u`, that is `u p u* = q`. The
symmetries `2p - 1`, `2q - 1` are at distance `2 ‖q - p‖ < 2`. -/
theorem exists_mem_unitary_mul_eq_mul_of_isStarProjection {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hd : ‖q - p‖ < 1) : ∃ u ∈ unitary A, u * p = q * u := by
  have sym : ∀ {e : A}, IsStarProjection e → IsSelfAdjoint ((2 : ℝ) • e - 1) ∧
      ((2 : ℝ) • e - 1) * ((2 : ℝ) • e - 1) = 1 := fun {e} he ↦ by
    refine ⟨((IsSelfAdjoint.all (2 : ℝ)).smul he.isSelfAdjoint).sub (.one A), ?_⟩
    have h : ((2 : ℝ) • e - 1) * ((2 : ℝ) • e - 1) = (4 : ℝ) • (e * e) - (4 : ℝ) • e + 1 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [h, he.isIdempotentElem.eq, sub_self, zero_add]
  have hd' : ‖(2 : ℝ) • q - 1 - ((2 : ℝ) • p - 1)‖ < 2 := by
    have h : (2 : ℝ) • q - 1 - ((2 : ℝ) • p - 1) = (2 : ℝ) • (q - p) := by module
    rw [h, norm_smul, Real.norm_ofNat]
    linarith
  obtain ⟨u, hu, e⟩ := exists_mem_unitary_mul_eq_mul (sym hp).1 (sym hp).2 (sym hq).1
    (sym hq).2 hd'
  refine ⟨u, hu, ?_⟩
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at e
  exact smul_right_injective A (two_ne_zero (α := ℝ)) (sub_left_injective e)

namespace UnitaryGroup

/-- The classes of `U(A) / Z(s)` are the fibers of `g ↦ g s g⁻¹`. -/
theorem mk_eq_mk_centralizer_iff (s g h : UnitaryGroup A) :
    (QuotientGroup.mk g : UnitaryGroup A ⧸ Subgroup.centralizer {s}) = QuotientGroup.mk h ↔
      g * s * g⁻¹ = h * s * h⁻¹ := by
  rw [QuotientGroup.eq, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro e
    have : h * s * h⁻¹ = g * (g⁻¹ * h * s) * h⁻¹ := by group
    rw [this, e]
    group
  · intro e
    have : g⁻¹ * h * s = g⁻¹ * (h * s * h⁻¹) * h := by group
    rw [this, ← e]
    group

/-- **Symmetries of `U(A)` at distance `< 2` are conjugate** ([PR87], (2)): the unitary orbit of
a symmetry contains each symmetry at distance `< 2` from it. -/
theorem exists_conj_eq_of_norm_sub_lt {s r : UnitaryGroup A} (hs : s * s = 1) (hr : r * r = 1)
    (hd : ‖val r - val s‖ < 2) : ∃ u : UnitaryGroup A, u * s * u⁻¹ = r := by
  have hsa : ∀ {t : UnitaryGroup A}, t * t = 1 → IsSelfAdjoint (val t) ∧ val t * val t = 1 :=
    fun {t} ht ↦ by
      have h2 : val t * val t = 1 := by rw [← val_mul, ht, val_one]
      refine ⟨?_, h2⟩
      have h3 : star (val t) * val t = 1 := (val_mem t).1
      change star (val t) = val t
      calc star (val t) = star (val t) * (val t * val t) := by rw [h2, mul_one]
        _ = val t := by rw [← mul_assoc, h3, one_mul]
  obtain ⟨u, hu, e⟩ := exists_mem_unitary_mul_eq_mul (hsa hs).1 (hsa hs).2 (hsa hr).1
    (hsa hr).2 hd
  let U : UnitaryGroup A := (⟨u, hu⟩ : unitary A)
  have e' : U * s = r * U := Subtype.ext e
  exact ⟨U, by rw [e', mul_inv_cancel_right]⟩

/-- A symmetry of `U(A)` is self-adjoint with square `1` in `A`. -/
theorem isSelfAdjoint_val_of_mul_self {t : UnitaryGroup A} (ht : t * t = 1) :
    IsSelfAdjoint (val t) ∧ val t * val t = 1 := by
  have h2 : val t * val t = 1 := by rw [← val_mul, ht, val_one]
  refine ⟨?_, h2⟩
  have h3 : star (val t) * val t = 1 := (val_mem t).1
  change star (val t) = val t
  calc star (val t) = star (val t) * (val t * val t) := by rw [h2, mul_one]
    _ = val t := by rw [← mul_assoc, h3, one_mul]

/-- **A continuous local section of the orbit map** `g ↦ g s g⁻¹`: the symmetries close to `s`
are `u s u⁻¹` with `u` close to `1`. -/
theorem exists_conj_eq_of_mem_nhds {s : UnitaryGroup A} (hs : s * s = 1)
    {W : Set (UnitaryGroup A)} (hW : W ∈ 𝓝 (1 : UnitaryGroup A)) :
    ∃ δ > 0, ∀ r : UnitaryGroup A, r * r = 1 → ‖val r - val s‖ < δ →
      ∃ u ∈ W, u * s * u⁻¹ = r := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨V, hV, hVW⟩ := (mem_nhds_subtype (unitary A : Set A) (1 : UnitaryGroup A) W).1 hW
  have hs' := isSelfAdjoint_val_of_mul_self hs
  have hc := continuousAt_symmetryIntertwiner hs'.2
  rw [ContinuousAt, symmetryIntertwiner_self hs'.2] at hc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc hV)
  refine ⟨min ε 2, lt_min hε two_pos, fun r hr hd ↦ ?_⟩
  have hr' := isSelfAdjoint_val_of_mul_self hr
  obtain ⟨hu, e⟩ := symmetryIntertwiner_spec hs'.1 hs'.2 hr'.1 hr'.2
    (hd.trans_le (min_le_right _ _))
  let U : UnitaryGroup A := (⟨_, hu⟩ : unitary A)
  have e' : U * s = r * U := Subtype.ext e
  refine ⟨U, hVW ?_, by rw [e', mul_inv_cancel_right]⟩
  exact hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hd.trans_le (min_le_left _ _))

/-- **The orbit map** `U(A) / Z(s) → A`, `g Z(s) ↦ g s g⁻¹`. -/
def orbitMap (s : UnitaryGroup A) (x : UnitaryGroup A ⧸ Subgroup.centralizer {s}) : A :=
  Quotient.liftOn' x (fun g ↦ val (g * s * g⁻¹)) fun g h hgh ↦
    congrArg val ((mk_eq_mk_centralizer_iff s g h).1 (Quotient.sound' hgh))

@[simp] theorem orbitMap_mk (s g : UnitaryGroup A) :
    orbitMap s (QuotientGroup.mk g) = val (g * s * g⁻¹) := rfl

/-- The orbit map is injective. -/
theorem injective_orbitMap (s : UnitaryGroup A) : Function.Injective (orbitMap s) := by
  intro x y
  induction x using QuotientGroup.induction_on with | _ g => ?_
  induction y using QuotientGroup.induction_on with | _ h => ?_
  intro e
  exact (mk_eq_mk_centralizer_iff s g h).2 (Subtype.ext e)

/-- The orbit map is continuous, for the quotient topology and the norm of `A`. -/
theorem continuous_orbitMap (s : UnitaryGroup A) : Continuous (orbitMap s) := by
  refine Continuous.quotient_liftOn' ?_ _
  have hv : Continuous (val : UnitaryGroup A → A) :=
    continuous_subtype_val (p := (· ∈ (unitary A : Set A)))
  exact (hv.mul continuous_const).mul hv.star

/-- **The unitary orbit of a symmetry is homeomorphic to `U(A) / Z(s)`**: the orbit map
`g Z(s) ↦ g s g⁻¹` is an embedding of the quotient space into `A` with the norm topology. Its
image is open and closed in the set of symmetries (`exists_conj_eq_of_norm_sub_lt`). -/
theorem isEmbedding_orbitMap {s : UnitaryGroup A} (hs : s * s = 1) :
    Topology.IsEmbedding (orbitMap s) := by
  have htg : IsTopologicalGroup (UnitaryGroup A) :=
    MBLieGroup.isTopologicalGroup (skewAdjoint.submodule ℝ A) (UnitaryGroup A)
  refine ⟨Topology.isInducing_iff_nhds.2 fun x ↦ le_antisymm
    ((continuous_orbitMap s).tendsto x).le_comap fun O hO ↦ ?_, injective_orbitMap s⟩
  induction x using QuotientGroup.induction_on with | _ g => ?_
  have hπ : Continuous (QuotientGroup.mk : UnitaryGroup A → UnitaryGroup A ⧸
      Subgroup.centralizer {s}) := continuous_quot_mk
  have hW : (fun u : UnitaryGroup A ↦ (QuotientGroup.mk (g * u) : UnitaryGroup A ⧸
      Subgroup.centralizer {s})) ⁻¹' O ∈ 𝓝 (1 : UnitaryGroup A) := by
    have hc : Continuous fun u : UnitaryGroup A ↦ (QuotientGroup.mk (g * u) :
        UnitaryGroup A ⧸ Subgroup.centralizer {s}) := hπ.comp (continuous_const.mul continuous_id)
    exact hc.continuousAt (by simpa using hO)
  obtain ⟨δ, hδ, hsec⟩ := exists_conj_eq_of_mem_nhds hs hW
  refine Filter.mem_comap.2 ⟨Metric.ball (orbitMap s (QuotientGroup.mk g)) δ,
    Metric.ball_mem_nhds _ hδ, fun y hy ↦ ?_⟩
  induction y using QuotientGroup.induction_on with | _ h => ?_
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, orbitMap_mk, orbitMap_mk] at hy
  -- the symmetry `r = g⁻¹ (h s h⁻¹) g` is close to `s`
  set r : UnitaryGroup A := g⁻¹ * (h * s * h⁻¹) * g with hr
  have hrr : r * r = 1 := by
    have : r * r = g⁻¹ * (h * (s * s) * h⁻¹) * g := by rw [hr]; group
    rw [this, hs]
    group
  have hnorm : ‖val r - val s‖ < δ := by
    have e : val r - val s =
        val g⁻¹ * (val (h * s * h⁻¹) - val (g * s * g⁻¹)) * val g := by
      rw [mul_sub, sub_mul, hr, ← val_mul, ← val_mul, ← val_mul, ← val_mul]
      congr 2
      group
    rw [e, CStarRing.norm_mul_mem_unitary _ (val_mem g),
      CStarRing.norm_mem_unitary_mul _ (val_mem g⁻¹)]
    exact hy
  obtain ⟨u, hu, e⟩ := hsec r hrr hnorm
  have hmk : (QuotientGroup.mk (g * u) : UnitaryGroup A ⧸ Subgroup.centralizer {s}) =
      QuotientGroup.mk h := by
    rw [mk_eq_mk_centralizer_iff]
    have : g * u * s * (g * u)⁻¹ = g * (u * s * u⁻¹) * g⁻¹ := by group
    rw [this, e, hr]
    group
  rw [← hmk]
  exact hu

/-- **The unitary orbit of a symmetry is closed in `A`**: it is closed in the set of
symmetries, which is closed. -/
theorem isClosed_range_orbitMap {s : UnitaryGroup A} (hs : s * s = 1) :
    IsClosed (Set.range (orbitMap s)) := by
  have hS : IsClosed {x : A | star x = x ∧ x * x = 1} :=
    (isClosed_eq continuous_star continuous_id).inter
      (isClosed_eq (continuous_id.mul continuous_id) continuous_const)
  have hc : ∀ g : UnitaryGroup A, (g * s * g⁻¹) * (g * s * g⁻¹) = 1 := fun g ↦ by
    have : (g * s * g⁻¹) * (g * s * g⁻¹) = g * (s * s) * g⁻¹ := by group
    rw [this, hs]
    group
  have hsub : Set.range (orbitMap s) ⊆ {x : A | star x = x ∧ x * x = 1} := by
    rintro _ ⟨q, rfl⟩
    induction q using QuotientGroup.induction_on with | _ g => ?_
    exact ⟨(isSelfAdjoint_val_of_mul_self (hc g)).1, (isSelfAdjoint_val_of_mul_self (hc g)).2⟩
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  have hxS := closure_minimal hsub hS hx
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx 2 two_pos
  obtain ⟨q, rfl⟩ := hy
  induction q using QuotientGroup.induction_on with | _ g => ?_
  let X : UnitaryGroup A :=
    (⟨x, by rw [hxS.1]; exact hxS.2, by rw [hxS.1]; exact hxS.2⟩ : unitary A)
  have hXX : X * X = 1 := Subtype.ext hxS.2
  obtain ⟨u, hu⟩ := exists_conj_eq_of_norm_sub_lt (hc g) hXX (by
    rw [← dist_eq_norm]
    exact hd)
  refine ⟨QuotientGroup.mk (u * g), ?_⟩
  have e : u * g * s * (u * g)⁻¹ = u * (g * s * g⁻¹) * u⁻¹ := by group
  rw [orbitMap_mk, e, hu]
  rfl

/-- **The orbit map is a closed embedding** of `U(A) / Z(s)` into `A`. -/
theorem isClosedEmbedding_orbitMap {s : UnitaryGroup A} (hs : s * s = 1) :
    Topology.IsClosedEmbedding (orbitMap s) :=
  ⟨isEmbedding_orbitMap hs, isClosed_range_orbitMap hs⟩

end UnitaryGroup

end LocallyConvex.LieGroups
