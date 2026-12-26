/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.ForMathlib.Schatten

/-!
# The restricted algebra of a polarized Hilbert space

Let `H` be a Hilbert space with a polarization `H = H₊ ⊕ H₋`, given by the orthogonal projection
`P` onto `H₊`. The restricted general linear group of Segal and Wilson [SW85, §2] consists of
the invertible operators whose off-diagonal blocks, for this decomposition, are small. Here
small means of `p`-Schatten class, `1 ≤ p < ∞` (in [SW85, §2] the blocks are compact; the
Hilbert–Schmidt case `p = 2` is the one of [SW85, §10]).

The off-diagonal blocks of `a` are `P a (1 - P)` and `(1 - P) a P`, and
`[P, a] = P a (1 - P) - (1 - P) a P`. So the operators with small off-diagonal blocks are those
with `[P, a]` small, and this makes sense for any self-adjoint operator `P`:

  `B_res = {a ∈ B(H) : [P, a] ∈ B_p(H)}`, with the norm `‖a‖_res = ‖a‖ + ‖[P, a]‖_p`.

It is a unital Banach `*`-algebra, since `a ↦ [P, a]` is a derivation and the `p`-Schatten norm
satisfies `‖x a‖_p ≤ ‖x‖_p ‖a‖`. It is inverse closed in `B(H)`.

## Main definitions

* `opComm P a`: the commutator `[P, a] = P a - a P`.
* `Restricted p P`: the restricted algebra, for `P` self-adjoint.
* `Restricted.comm`: `a ↦ [P, a]`, with values in the `p`-Schatten operators.
* `Restricted.incl`: the inclusion in `B(H)`, a `*`-homomorphism.

## Main results

* `schattenENorm_opComm_lt_top_iff`: **for a projection `P`, `[P, a]` is `p`-Schatten if and
  only if the off-diagonal blocks of `a` are.**
* `Restricted.instNormedRing`, `Restricted.instCompleteSpace`, `Restricted.norm_star_eq`: the
  restricted algebra is a Banach `*`-algebra with isometric involution.
* `Restricted.isUnit_iff`, `Restricted.mem_unitary_iff`: an element is invertible (unitary) if
  and only if it is invertible (unitary) in `B(H)`.
* `Restricted.self`, `Restricted.ofSchatten`: `P` and the `p`-Schatten operators are in the
  restricted algebra.

## Subtleties

* The norm is not invariant under conjugation by unitaries of the restricted algebra:
  `‖[P, u a u*]‖_p = ‖[u* P u, a]‖_p`.
* `P` is any self-adjoint operator; it is a projection only in the block description.
* The `p`-Schatten norm is the one of `ForMathlib/Schatten.lean` (without singular values).
* The case of compact off-diagonal blocks, a C⋆-subalgebra of `B(H)`, is not covered.
* The restricted algebra is a real Banach algebra here (as `Schatten H p`).

## References

* [SW85] G. Segal, G. Wilson, *Loop groups and equations of KdV type*, Publ. Math. Inst.
  Hautes Études Sci. 61 (1985), 5–65, §2 and §10.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal NNReal

noncomputable section

namespace LocallyConvex.LieGroups

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### The commutator with a fixed operator -/

/-- The commutator `[P, a] = P a - a P`. -/
def opComm (P a : H →L[ℂ] H) : H →L[ℂ] H := P * a - a * P

section Comm

variable (P a b : H →L[ℂ] H)

/-- `[P, a + b] = [P, a] + [P, b]`. -/
theorem opComm_add : opComm P (a + b) = opComm P a + opComm P b := by
  simp only [opComm, mul_add, add_mul]; abel

/-- `[P, a - b] = [P, a] - [P, b]`. -/
theorem opComm_sub : opComm P (a - b) = opComm P a - opComm P b := by
  simp only [opComm, mul_sub, sub_mul]; abel

/-- `[P, -a] = -[P, a]`. -/
theorem opComm_neg : opComm P (-a) = -opComm P a := by
  simp only [opComm, mul_neg, neg_mul]; abel

@[simp] theorem opComm_zero : opComm P 0 = 0 := by simp [opComm]

@[simp] theorem opComm_self : opComm P P = 0 := sub_self _

/-- `[P, c a] = c [P, a]` for `c` real. -/
theorem opComm_real_smul (c : ℝ) : opComm P (c • a) = c • opComm P a := by
  simp only [opComm, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- Scalars commute with `P`. -/
theorem opComm_algebraMap (r : ℝ) : opComm P (algebraMap ℝ (H →L[ℂ] H) r) = 0 := by
  rw [opComm, Algebra.commutes, sub_self]

/-- The commutator is a derivation: `[P, a b] = [P, a] b + a [P, b]`. -/
theorem opComm_mul : opComm P (a * b) = opComm P a * b + a * opComm P b := by
  simp only [opComm, mul_sub, sub_mul, mul_assoc]; abel

/-- `[P, c] = -c [P, a] c` for `c` the inverse of `a`. -/
theorem opComm_of_inverse {a c : H →L[ℂ] H} (hac : a * c = 1) (hca : c * a = 1) :
    opComm P c = -(c * opComm P a * c) := by
  have e1 : c * (P * a) * c = c * P := by rw [mul_assoc, mul_assoc, hac, mul_one]
  have e2 : c * (a * P) * c = P * c := by rw [← mul_assoc, hca, one_mul]
  rw [opComm, opComm, mul_sub, sub_mul, e1, e2, neg_sub]

/-- `[P, a] = P a (1 - P) - (1 - P) a P`: for a projection `P`, the commutator is the
off-diagonal part of `a`, up to a sign. -/
theorem opComm_eq_blocks :
    opComm P a = P * a * (1 - P) - (1 - P) * a * P := by
  simp only [opComm, mul_sub, sub_mul, mul_one, one_mul]; abel

/-- For an idempotent `P`, the block `P a (1 - P)` is `[P, a] (1 - P)`. -/
theorem opComm_mul_compl (hP : P * P = P) : opComm P a * (1 - P) = P * a * (1 - P) := by
  simp only [opComm, mul_sub, sub_mul, mul_one, mul_assoc, hP]; abel

/-- For an idempotent `P`, the block `(1 - P) a P` is `-(1 - P) [P, a]`. -/
theorem compl_mul_opComm (hP : P * P = P) : (1 - P) * opComm P a = -((1 - P) * a * P) := by
  have h : P * (P * a) = P * a := by rw [← mul_assoc, hP]
  simp only [opComm, mul_sub, sub_mul, one_mul, mul_assoc, h]; abel

/-- The commutator with `P` is continuous. -/
theorem continuous_opComm : Continuous (opComm P) :=
  (continuous_const.mul continuous_id).sub (continuous_id.mul continuous_const)

end Comm

variable [CompleteSpace H]

/-- `[P, a*] = -[P, a]*` for `P` self-adjoint. -/
theorem opComm_star {P : H →L[ℂ] H} (hP : IsSelfAdjoint P) (a : H →L[ℂ] H) :
    opComm P (star a) = -star (opComm P a) := by
  simp only [opComm, star_sub, star_mul, hP.star_eq]; abel


/-! ### Operators with a `p`-Schatten commutator -/

section Mem

variable {p : ℝ} (P a b : H →L[ℂ] H)

/-- **Block description of the restricted algebra**: for a projection `P`, the commutator
`[P, a]` has finite `p`-Schatten norm if and only if the off-diagonal blocks `P a (1 - P)` and
`(1 - P) a P` do. -/
theorem schattenENorm_opComm_lt_top_iff (hp : 1 ≤ p) (hP : P * P = P) :
    schattenENorm p (opComm P a) < ⊤ ↔
      schattenENorm p (P * a * (1 - P)) < ⊤ ∧ schattenENorm p ((1 - P) * a * P) < ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  constructor
  · intro h
    constructor
    · rw [← opComm_mul_compl P a hP]
      exact (schattenENorm_mul_le' hp _ _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h)
    · rw [← schattenENorm_neg hp0, ← compl_mul_opComm P a hP]
      exact (schattenENorm_mul_le hp _ _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h)
  · rintro ⟨h1, h2⟩
    rw [opComm_eq_blocks P a, sub_eq_add_neg]
    refine (schattenENorm_add_le hp _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h1, ?_⟩)
    rwa [schattenENorm_neg hp0]

/-- Operators of finite `p`-Schatten norm have a commutator of finite `p`-Schatten norm. -/
theorem schattenENorm_opComm_lt_top (hp : 1 ≤ p) (ha : schattenENorm p a < ⊤) :
    schattenENorm p (opComm P a) < ⊤ := by
  rw [opComm, sub_eq_add_neg]
  refine (schattenENorm_add_le hp _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · exact (schattenENorm_mul_le hp _ _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ha)
  · rw [schattenENorm_neg (zero_lt_one.trans_le hp)]
    exact (schattenENorm_mul_le' hp _ _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ha)

end Mem

/-! ### The restricted algebra -/

section Algebra

variable (p : ℝ) [Fact (1 ≤ p)] (P : selfAdjoint (H →L[ℂ] H))

/-- The operators `a` with `[P, a]` of finite `p`-Schatten norm, as a star subalgebra of
`B(H)`. -/
def restrictedSubalgebra : StarSubalgebra ℝ (H →L[ℂ] H) where
  carrier := {a | schattenENorm p (opComm (P : H →L[ℂ] H) a) < ⊤}
  mul_mem' {a b} ha hb := by
    change schattenENorm p (opComm (P : H →L[ℂ] H) (a * b)) < ⊤
    rw [opComm_mul]
    exact (schattenENorm_add_le (Fact.out : 1 ≤ p) _ _).trans_lt (ENNReal.add_lt_top.2
      ⟨(schattenENorm_mul_le' (Fact.out : 1 ≤ p) _ _).trans_lt
          (ENNReal.mul_lt_top ENNReal.coe_lt_top ha),
        (schattenENorm_mul_le (Fact.out : 1 ≤ p) _ _).trans_lt
          (ENNReal.mul_lt_top ENNReal.coe_lt_top hb)⟩)
  add_mem' {a b} ha hb := by
    change schattenENorm p (opComm (P : H →L[ℂ] H) (a + b)) < ⊤
    rw [opComm_add]
    exact (schattenENorm_add_le (Fact.out : 1 ≤ p) _ _).trans_lt (ENNReal.add_lt_top.2 ⟨ha, hb⟩)
  algebraMap_mem' r := by
    change schattenENorm p (opComm (P : H →L[ℂ] H) (algebraMap ℝ (H →L[ℂ] H) r)) < ⊤
    rw [opComm_algebraMap, schattenENorm_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p))]
    exact ENNReal.zero_lt_top
  star_mem' {a} ha := by
    change schattenENorm p (opComm (P : H →L[ℂ] H) (star a)) < ⊤
    rw [opComm_star P.2, schattenENorm_neg (zero_lt_one.trans_le (Fact.out : 1 ≤ p)),
      schattenENorm_star]
    exact ha

/-- **The restricted algebra** `B_res = {a ∈ B(H) : [P, a] ∈ B_p(H)}` of a self-adjoint
operator `P`, with the norm `‖a‖ + ‖[P, a]‖_p`. For an orthogonal projection `P` these are the
operators whose off-diagonal blocks are `p`-Schatten ([SW85, §2] for compact blocks). -/
def Restricted : Type u := ↥(restrictedSubalgebra p P)

variable {p P}

namespace Restricted

instance : Ring (Restricted p P) := inferInstanceAs (Ring ↥(restrictedSubalgebra p P))
instance : Algebra ℝ (Restricted p P) := inferInstanceAs (Algebra ℝ ↥(restrictedSubalgebra p P))
instance : StarRing (Restricted p P) := inferInstanceAs (StarRing ↥(restrictedSubalgebra p P))
instance : StarModule ℝ (Restricted p P) :=
  inferInstanceAs (StarModule ℝ ↥(restrictedSubalgebra p P))

/-- The underlying bounded operator. -/
def toCLM (a : Restricted p P) : H →L[ℂ] H := a.1

/-- A bounded operator with `[P, a]` of finite `p`-Schatten norm, as an element of the restricted
algebra. -/
def mk (a : H →L[ℂ] H) (ha : schattenENorm p (opComm (P : H →L[ℂ] H) a) < ⊤) :
    Restricted p P := ⟨a, ha⟩

@[simp] theorem toCLM_mk (a : H →L[ℂ] H)
    (ha : schattenENorm p (opComm (P : H →L[ℂ] H) a) < ⊤) : (mk a ha : Restricted p P).toCLM = a :=
  rfl

@[simp] theorem toCLM_zero : (0 : Restricted p P).toCLM = 0 := rfl
@[simp] theorem toCLM_one : (1 : Restricted p P).toCLM = 1 := rfl
@[simp] theorem toCLM_add (a b : Restricted p P) : (a + b).toCLM = a.toCLM + b.toCLM := rfl
@[simp] theorem toCLM_sub (a b : Restricted p P) : (a - b).toCLM = a.toCLM - b.toCLM := rfl
@[simp] theorem toCLM_neg (a : Restricted p P) : (-a).toCLM = -a.toCLM := rfl
@[simp] theorem toCLM_mul (a b : Restricted p P) : (a * b).toCLM = a.toCLM * b.toCLM := rfl
@[simp] theorem toCLM_smul (c : ℝ) (a : Restricted p P) : (c • a).toCLM = c • a.toCLM := rfl
@[simp] theorem toCLM_star (a : Restricted p P) : (star a).toCLM = star a.toCLM := rfl

/-- Elements of the restricted algebra with the same operator are equal. -/
theorem ext {a b : Restricted p P} (h : a.toCLM = b.toCLM) : a = b := Subtype.ext h

/-- The commutator `[P, a]`, as a `p`-Schatten operator. -/
def comm (a : Restricted p P) : Schatten H p :=
  Schatten.mk (opComm (P : H →L[ℂ] H) a.toCLM) a.2

@[simp] theorem toCLM_comm (a : Restricted p P) :
    (comm a).toCLM = opComm (P : H →L[ℂ] H) a.toCLM := rfl

/-- `[P, 0] = 0`. -/
theorem comm_zero : comm (0 : Restricted p P) = 0 := Subtype.ext (opComm_zero _)

/-- `[P, 1] = 0`. -/
theorem comm_one : comm (1 : Restricted p P) = 0 :=
  Subtype.ext (by
    change opComm (P : H →L[ℂ] H) 1 = 0
    simp [opComm])

/-- `[P, a + b] = [P, a] + [P, b]`. -/
theorem comm_add (a b : Restricted p P) : comm (a + b) = comm a + comm b :=
  Subtype.ext (opComm_add _ _ _)

/-- `[P, a - b] = [P, a] - [P, b]`. -/
theorem comm_sub (a b : Restricted p P) : comm (a - b) = comm a - comm b :=
  Subtype.ext (opComm_sub _ _ _)

/-- `[P, -a] = -[P, a]`. -/
theorem comm_neg (a : Restricted p P) : comm (-a) = -comm a := Subtype.ext (opComm_neg _ _)

/-- `[P, c a] = c [P, a]` for `c` real. -/
theorem comm_smul (c : ℝ) (a : Restricted p P) : comm (c • a) = c • comm a :=
  Subtype.ext (opComm_real_smul _ _ _)

/-- `[P, a*] = -[P, a]*`. -/
theorem comm_star (a : Restricted p P) : comm (star a) = -star (comm a) :=
  Subtype.ext (opComm_star P.2 _)

/-- The norm `‖a‖ + ‖[P, a]‖_p`, as a group norm. -/
def groupNorm : AddGroupNorm (Restricted p P) where
  toFun a := ‖a.toCLM‖ + ‖comm a‖
  map_zero' := by rw [toCLM_zero, comm_zero, norm_zero, norm_zero, add_zero]
  add_le' a b := by
    rw [toCLM_add, comm_add]
    linarith [norm_add_le a.toCLM b.toCLM, norm_add_le (comm a) (comm b)]
  neg' a := by rw [toCLM_neg, comm_neg, norm_neg, norm_neg]
  eq_zero_of_map_eq_zero' a ha := by
    have h : ‖a.toCLM‖ = 0 := by linarith [norm_nonneg a.toCLM, norm_nonneg (comm a)]
    exact ext (norm_eq_zero.1 h)

instance : NormedAddCommGroup (Restricted p P) := groupNorm.toNormedAddCommGroup

/-- The norm of the restricted algebra is `‖a‖ + ‖[P, a]‖_p`. -/
theorem norm_def (a : Restricted p P) : ‖a‖ = ‖a.toCLM‖ + ‖comm a‖ := rfl

/-- The operator norm is at most the norm of the restricted algebra. -/
theorem opNorm_le (a : Restricted p P) : ‖a.toCLM‖ ≤ ‖a‖ :=
  le_add_of_nonneg_right (norm_nonneg _)

/-- `‖[P, a]‖_p` is at most the norm of the restricted algebra. -/
theorem norm_comm_le (a : Restricted p P) : ‖comm a‖ ≤ ‖a‖ :=
  le_add_of_nonneg_left (norm_nonneg _)

/-- `‖[P, a b]‖_p ≤ ‖[P, a]‖_p ‖b‖ + ‖a‖ ‖[P, b]‖_p`. -/
theorem norm_comm_mul_le (a b : Restricted p P) :
    ‖comm (a * b)‖ ≤ ‖comm a‖ * ‖b.toCLM‖ + ‖a.toCLM‖ * ‖comm b‖ := by
  refine Schatten.norm_le_of_le (by positivity) ?_
  rw [toCLM_comm, toCLM_mul, opComm_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _), Schatten.ofReal_norm,
    Schatten.ofReal_norm]
  refine (schattenENorm_add_le (Fact.out : 1 ≤ p) _ _).trans (add_le_add ?_ ?_)
  · refine (schattenENorm_mul_le' (Fact.out : 1 ≤ p) _ _).trans (le_of_eq ?_)
    rw [mul_comm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
    rfl
  · refine (schattenENorm_mul_le (Fact.out : 1 ≤ p) _ _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
    rfl

instance : NormedRing (Restricted p P) :=
  { (inferInstance : NormedAddCommGroup (Restricted p P)),
    (inferInstance : Ring (Restricted p P)) with
    dist_eq := fun _ _ ↦ rfl
    norm_mul_le := fun a b ↦ by
      rw [norm_def, norm_def, norm_def, toCLM_mul]
      nlinarith [norm_mul_le a.toCLM b.toCLM, norm_comm_mul_le a b,
        mul_nonneg (norm_nonneg (comm a)) (norm_nonneg (comm b))] }

instance : NormedAlgebra ℝ (Restricted p P) :=
  { (inferInstance : Algebra ℝ (Restricted p P)) with
    norm_smul_le := fun c a ↦ by
      rw [norm_def, norm_def, toCLM_smul, comm_smul, norm_smul, norm_smul, mul_add] }

/-- The identity has norm `1`. -/
theorem norm_one [Nontrivial H] : ‖(1 : Restricted p P)‖ = 1 := by
  rw [norm_def, comm_one, norm_zero, add_zero, toCLM_one, NormOneClass.norm_one]

/-- `‖a*‖ = ‖a‖`. -/
theorem norm_star_eq (a : Restricted p P) : ‖star a‖ = ‖a‖ := by
  rw [norm_def, norm_def, toCLM_star, comm_star, norm_neg, norm_star, Schatten.norm_star_eq]

instance : NormedStarGroup (Restricted p P) := ⟨fun a ↦ (norm_star_eq a).le⟩

/-- **The restricted algebra is complete.** -/
instance : CompleteSpace (Restricted p P) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have h1 : LipschitzWith 1 (toCLM (p := p) (P := P)) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← toCLM_sub]
      exact opNorm_le _
  have h2 : LipschitzWith 1 (comm (p := p) (P := P)) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← comm_sub]
      exact norm_comm_le _
  have h3 : LipschitzWith 1 (Schatten.toCLM (p := p) (H := H)) :=
    LipschitzWith.of_dist_le_mul fun S T ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← Schatten.toCLM_sub]
      exact Schatten.opNorm_le _
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (h1.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (h2.uniformContinuous.comp_cauchySeq hu)
  have ha' : Tendsto (fun n ↦ (u n).toCLM) atTop (𝓝 a) := ha
  have hx' : Tendsto (fun n ↦ comm (u n)) atTop (𝓝 x) := hx
  have hlim : opComm (P : H →L[ℂ] H) a = x.toCLM :=
    tendsto_nhds_unique (((continuous_opComm (P : H →L[ℂ] H)).tendsto a).comp ha')
      ((h3.continuous.tendsto x).comp hx')
  have hmem : schattenENorm p (opComm (P : H →L[ℂ] H) a) < ⊤ := by
    rw [hlim]
    exact x.schattenENorm_lt_top
  refine ⟨mk a hmem, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  have hcx : comm (mk a hmem : Restricted p P) = x := Subtype.ext hlim
  have e : ∀ n, dist (u n) (mk a hmem) = dist (u n).toCLM a + dist (comm (u n)) x := fun n ↦ by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_def, toCLM_sub, comm_sub, toCLM_mk, hcx]
  simp only [e]
  simpa using (tendsto_iff_dist_tendsto_zero.1 ha').add (tendsto_iff_dist_tendsto_zero.1 hx')

/-! ### The inclusion in `B(H)` -/

variable (p P) in
/-- The inclusion of the restricted algebra in `B(H)`, as a `*`-homomorphism. -/
def incl : Restricted p P →⋆ₐ[ℝ] (H →L[ℂ] H) := (restrictedSubalgebra p P).subtype

@[simp] theorem incl_apply (a : Restricted p P) : incl p P a = a.toCLM := rfl

/-- The inclusion is injective. -/
theorem incl_injective : Function.Injective (incl p P) := Subtype.val_injective

/-- **The restricted algebra is inverse closed in `B(H)`.** -/
theorem isUnit_of_isUnit_toCLM {a : Restricted p P} (h : IsUnit a.toCLM) : IsUnit a := by
  obtain ⟨v, hv⟩ := h
  set c : H →L[ℂ] H := ↑v⁻¹
  have hac : a.toCLM * c = 1 := by rw [← hv]; exact v.mul_inv
  have hca : c * a.toCLM = 1 := by rw [← hv]; exact v.inv_mul
  have hmem : schattenENorm p (opComm (P : H →L[ℂ] H) c) < ⊤ := by
    rw [opComm_of_inverse (P : H →L[ℂ] H) hac hca,
      schattenENorm_neg (zero_lt_one.trans_le (Fact.out : 1 ≤ p))]
    refine (schattenENorm_mul_le' (Fact.out : 1 ≤ p) _ _).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
    exact (schattenENorm_mul_le (Fact.out : 1 ≤ p) _ _).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top a.2)
  exact ⟨⟨a, mk c hmem, ext hac, ext hca⟩, rfl⟩

/-- An element of the restricted algebra is invertible if and only if it is invertible in
`B(H)`. -/
theorem isUnit_iff {a : Restricted p P} : IsUnit a ↔ IsUnit a.toCLM :=
  ⟨fun h ↦ h.map (incl p P), isUnit_of_isUnit_toCLM⟩

/-- An element of the restricted algebra is unitary if and only if it is unitary in `B(H)`. -/
theorem mem_unitary_iff {a : Restricted p P} :
    a ∈ unitary (Restricted p P) ↔ a.toCLM ∈ unitary (H →L[ℂ] H) :=
  ⟨fun h ↦ ⟨congrArg toCLM h.1, congrArg toCLM h.2⟩, fun h ↦ ⟨ext h.1, ext h.2⟩⟩

/-- The operator `P` is in the restricted algebra. -/
def self : Restricted p P :=
  mk (P : H →L[ℂ] H) (by
    rw [opComm_self, schattenENorm_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p))]
    exact ENNReal.zero_lt_top)

@[simp] theorem toCLM_self : (self : Restricted p P).toCLM = P := rfl

/-- The `p`-Schatten operators are in the restricted algebra. -/
def ofSchatten (x : Schatten H p) : Restricted p P :=
  mk x.toCLM (schattenENorm_opComm_lt_top _ _ (Fact.out : 1 ≤ p) x.schattenENorm_lt_top)

/-! ### The bilinear map `(a, b) ↦ [P, a] b` -/

/-- The commutator with `P` is continuous from the restricted algebra to the `p`-Schatten
operators. -/
theorem continuous_comm : Continuous (comm (p := p) (P := P)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← comm_sub]
    exact norm_comm_le _).continuous

/-- `[P, a] b`, as a `p`-Schatten operator. -/
def commMul (a b : Restricted p P) : Schatten H p :=
  Schatten.mk (opComm (P : H →L[ℂ] H) a.toCLM * b.toCLM)
    ((schattenENorm_mul_le' (Fact.out : 1 ≤ p) _ _).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top a.2))

@[simp] theorem toCLM_commMul (a b : Restricted p P) :
    (commMul a b).toCLM = opComm (P : H →L[ℂ] H) a.toCLM * b.toCLM := rfl

/-- `‖[P, a] b‖_p ≤ ‖[P, a]‖_p ‖b‖`. -/
theorem norm_commMul_le (a b : Restricted p P) : ‖commMul a b‖ ≤ ‖comm a‖ * ‖b.toCLM‖ := by
  refine Schatten.norm_le_of_le (by positivity) ?_
  rw [toCLM_commMul, ENNReal.ofReal_mul (norm_nonneg _), Schatten.ofReal_norm]
  refine (schattenENorm_mul_le' (Fact.out : 1 ≤ p) _ _).trans (le_of_eq ?_)
  rw [mul_comm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
  rfl

/-- `(a, b) ↦ [P, a] b`, as a continuous bilinear map from the restricted algebra to the
`p`-Schatten operators. -/
def commMulL : Restricted p P →L[ℝ] Restricted p P →L[ℝ] Schatten H p :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ commMul
      (fun a a' b ↦ Subtype.ext (by
        change opComm (P : H →L[ℂ] H) (a.toCLM + a'.toCLM) * b.toCLM =
          opComm (P : H →L[ℂ] H) a.toCLM * b.toCLM + opComm (P : H →L[ℂ] H) a'.toCLM * b.toCLM
        rw [opComm_add, add_mul]))
      (fun c a b ↦ Subtype.ext (by
        change opComm (P : H →L[ℂ] H) (c • a.toCLM) * b.toCLM =
          c • (opComm (P : H →L[ℂ] H) a.toCLM * b.toCLM)
        rw [opComm_real_smul, smul_mul_assoc]))
      (fun a b b' ↦ Subtype.ext (by
        change opComm (P : H →L[ℂ] H) a.toCLM * (b.toCLM + b'.toCLM) =
          opComm (P : H →L[ℂ] H) a.toCLM * b.toCLM + opComm (P : H →L[ℂ] H) a.toCLM * b'.toCLM
        rw [mul_add]))
      (fun c a b ↦ Subtype.ext (by
        change opComm (P : H →L[ℂ] H) a.toCLM * (c • b.toCLM) =
          c • (opComm (P : H →L[ℂ] H) a.toCLM * b.toCLM)
        rw [mul_smul_comm])))
    1 fun a b ↦ by
      rw [one_mul]
      exact (norm_commMul_le a b).trans
        (mul_le_mul (norm_comm_le a) (opNorm_le b) (norm_nonneg _) (norm_nonneg _))

@[simp] theorem commMulL_apply (a b : Restricted p P) : commMulL a b = commMul a b := rfl

end Restricted

end Algebra

end LocallyConvex.LieGroups
