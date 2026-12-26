/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Singular values of bounded operators of a Hilbert space

Mathlib has the singular values of a linear map between finite-dimensional inner product spaces
(`LinearMap.singularValues`). For a bounded operator `T` of a complex Hilbert space `H`,
possibly of infinite dimension, this file defines the `n`-th singular value as the distance
from `T` to the operators of rank at most `n`,

  `sₙ(T) = inf {‖T - F‖ : rank F ≤ n}`,  `n = 0, 1, 2, …`

(the `n`-th *approximation number* of `T`). No compactness is assumed in the definition.

## Main definitions and results

* `rankLE n`: the operators of rank at most `n`; `rankLE_add`, `rankLE_mul_left`,
  `rankLE_mul_right`, `rankLE_star`.
* `singularValue T n`: the number `sₙ(T)`. It is nonnegative and antitone in `n`, and
  `s₀(T) = ‖T‖` (`singularValue_zero`).
* `singularValue_add_le`, `singularValue_mul_le`: the inequalities of Ky Fan,
  `s_{m+n}(S + T) ≤ s_m(S) + s_n(T)` and `s_{m+n}(S T) ≤ s_m(S) s_n(T)`
  ([GK69, Chapter II, Corollary 2.2], for compact operators).
* `singularValue_mul_le_norm_mul`, `singularValue_mul_le_mul_norm`: `sₙ(S T) ≤ ‖S‖ sₙ(T)` and
  `sₙ(T S) ≤ sₙ(T) ‖S‖`; `singularValue_unitary_mul`, `singularValue_mul_unitary`: unitary
  invariance.
* `abs_singularValue_sub_le`: `|sₙ(S) - sₙ(T)| ≤ ‖S - T‖` ([GK69, Chapter II, Corollary 2.3]).
* `singularValue_star`: `sₙ(T*) = sₙ(T)`.
* `isCompactOperator_iff_tendsto_singularValue`: `T` is compact if and only if `sₙ(T) → 0`.
  `exists_pos_le_singularValue`: if `T` is not compact, the `sₙ(T)` are bounded away from `0`.

## Subtleties

* For a compact operator, `sₙ(T)` is the `n`-th eigenvalue of `|T|`, counted with multiplicity
  in decreasing order ([GK69, Chapter II, Theorem 2.1], due to Allahverdiev). In this form
  the statement is not formalized: the comparison with the eigenvalues of `T* T` is in
  `ForMathlib/SchmidtBasis.lean`, without ordering the eigenvalues.
* If `T` is not compact, `sₙ(T)` decreases to the distance from `T` to the compact operators,
  the essential norm of `T` (not formalized), and the `sₙ(T)` are not eigenvalues of `|T|`.
* The sequence starts at `n = 0`, so `s₀(T) = ‖T‖`; in [GK69] it starts at `1`, and
  `s_{n+1}` there is `sₙ` here.
* That `T` compact implies `sₙ(T) → 0` uses the Hilbert space structure (orthogonal
  projections onto finite-dimensional subspaces): in a Banach space without the approximation
  property it fails.
* The relation with `LinearMap.singularValues` of Mathlib in finite dimension is not proved.

## References

* [GK69] I. C. Gohberg, M. G. Kreĭn, *Introduction to the theory of linear nonselfadjoint
  operators*, Transl. Math. Monogr. 18, Amer. Math. Soc., 1969, Chapter II, §2.
* [Sim15] B. Simon, *Operator Theory. A Comprehensive Course in Analysis, Part 4*, Amer. Math.
  Soc., 2015, §3.5.
-/

@[expose] public section

open Set Filter
open scoped Topology InnerProductSpace Cardinal

noncomputable section

namespace LocallyConvex.LieGroups

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Operators of rank at most `n` -/

/-- The bounded operators of rank at most `n`. -/
def rankLE (n : ℕ) : Set (H →L[ℂ] H) := {F | (F : H →ₗ[ℂ] H).rank ≤ n}

theorem mem_rankLE {n : ℕ} {F : H →L[ℂ] H} : F ∈ rankLE n ↔ (F : H →ₗ[ℂ] H).rank ≤ n :=
  Iff.rfl

theorem zero_mem_rankLE (n : ℕ) : (0 : H →L[ℂ] H) ∈ rankLE n := by
  rw [mem_rankLE, ContinuousLinearMap.toLinearMap_zero, LinearMap.rank_zero]
  exact bot_le

theorem rankLE_mono {m n : ℕ} (h : m ≤ n) : rankLE (H := H) m ⊆ rankLE n := fun _ hF ↦
  mem_rankLE.2 (le_trans (mem_rankLE.1 hF) (Nat.cast_le.2 h))

/-- The only operator of rank `0` is `0`. -/
theorem eq_zero_of_mem_rankLE_zero {F : H →L[ℂ] H} (hF : F ∈ rankLE 0) : F = 0 := by
  rw [mem_rankLE, Nat.cast_zero, nonpos_iff_eq_zero] at hF
  have h := LinearMap.range_eq_bot.1 (Submodule.rank_eq_zero.1 hF)
  exact ContinuousLinearMap.coe_injective h

theorem rankLE_add {m n : ℕ} {F G : H →L[ℂ] H} (hF : F ∈ rankLE m) (hG : G ∈ rankLE n) :
    F + G ∈ rankLE (m + n) := by
  rw [mem_rankLE, ContinuousLinearMap.toLinearMap_add, Nat.cast_add]
  exact (LinearMap.rank_add_le _ _).trans (add_le_add hF hG)

/-- Left multiples of operators of rank at most `n` have rank at most `n`. -/
theorem rankLE_mul_left {n : ℕ} (S : H →L[ℂ] H) {F : H →L[ℂ] H} (hF : F ∈ rankLE n) :
    S * F ∈ rankLE n :=
  (LinearMap.rank_comp_le_right (F : H →ₗ[ℂ] H) (S : H →ₗ[ℂ] H)).trans hF

/-- Right multiples of operators of rank at most `n` have rank at most `n`. -/
theorem rankLE_mul_right {n : ℕ} {F : H →L[ℂ] H} (hF : F ∈ rankLE n) (S : H →L[ℂ] H) :
    F * S ∈ rankLE n :=
  (LinearMap.rank_comp_le_left (S : H →ₗ[ℂ] H) (F : H →ₗ[ℂ] H)).trans hF

/-- Operators of finite rank are compact. -/
theorem isCompactOperator_of_mem_rankLE {n : ℕ} {F : H →L[ℂ] H} (hF : F ∈ rankLE n) :
    IsCompactOperator F := by
  have hfin : Module.Finite ℂ (LinearMap.range (F : H →ₗ[ℂ] H)) :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hF Cardinal.natCast_lt_aleph0)
  set K : Submodule ℂ H := LinearMap.range (F : H →ₗ[ℂ] H) with hK
  have hmem : ∀ x, F x ∈ K := fun x ↦ ⟨x, rfl⟩
  have h := (isCompactOperator_of_locallyCompactSpace_rng (K.subtypeL)).comp_clm
    (F.codRestrict K hmem)
  exact h

/-- The orthogonal projection onto a subspace of dimension at most `n` has rank at most `n`. -/
theorem starProjection_mem_rankLE {n : ℕ} (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (hK : Module.rank ℂ K ≤ n) : K.starProjection ∈ rankLE n := by
  rw [mem_rankLE]
  change Module.rank ℂ (K.starProjection.range) ≤ n
  rwa [Submodule.range_starProjection]

/-- The orthogonal projection onto a subspace of finite dimension has finite rank. -/
theorem exists_starProjection_mem_rankLE (K : Submodule ℂ H) [FiniteDimensional ℂ K] :
    ∃ n, K.starProjection ∈ rankLE n := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (Module.rank_lt_aleph0 ℂ K)
  exact ⟨n, starProjection_mem_rankLE K hn.le⟩

section Complete

variable [CompleteSpace H]

/-- The adjoint of an operator of rank at most `n` has rank at most `n`. -/
theorem rankLE_star {n : ℕ} {F : H →L[ℂ] H} (hF : F ∈ rankLE n) : star F ∈ rankLE n := by
  have hfin : Module.Finite ℂ (LinearMap.range (F : H →ₗ[ℂ] H)) :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hF Cardinal.natCast_lt_aleph0)
  set K : Submodule ℂ H := LinearMap.range (F : H →ₗ[ℂ] H) with hK
  have hP : K.starProjection ∈ rankLE n := starProjection_mem_rankLE K hF
  have hker : ∀ y ∈ Kᗮ, star F y = 0 := fun y hy ↦ by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact inner_eq_zero_symm.1 ((Submodule.mem_orthogonal' K y).1 hy _ ⟨_, rfl⟩)
  have heq : star F = star F * K.starProjection := by
    ext x
    have h1 := hker _ (K.sub_starProjection_mem_orthogonal x)
    rw [map_sub, sub_eq_zero] at h1
    exact h1
  rw [heq]
  exact rankLE_mul_left _ hP

end Complete

/-! ### Singular values -/

/-- **The `n`-th singular value** (approximation number) of a bounded operator: the distance
to the operators of rank at most `n`. -/
def singularValue (T : H →L[ℂ] H) (n : ℕ) : ℝ := ⨅ F : rankLE (H := H) n, ‖T - F.1‖

instance (n : ℕ) : Nonempty (rankLE (H := H) n) := ⟨⟨0, zero_mem_rankLE n⟩⟩

theorem bddBelow_range_norm_sub (T : H →L[ℂ] H) (n : ℕ) :
    BddBelow (Set.range fun F : rankLE (H := H) n ↦ ‖T - F.1‖) :=
  ⟨0, by rintro _ ⟨F, rfl⟩; exact norm_nonneg _⟩

theorem singularValue_le_norm_sub (T : H →L[ℂ] H) {n : ℕ} {F : H →L[ℂ] H}
    (hF : F ∈ rankLE n) : singularValue T n ≤ ‖T - F‖ :=
  ciInf_le (bddBelow_range_norm_sub T n) ⟨F, hF⟩

theorem le_singularValue {T : H →L[ℂ] H} {n : ℕ} {c : ℝ}
    (h : ∀ F ∈ rankLE (H := H) n, c ≤ ‖T - F‖) : c ≤ singularValue T n :=
  le_ciInf fun F ↦ h F.1 F.2

theorem exists_mem_rankLE_norm_sub_lt {T : H →L[ℂ] H} {n : ℕ} {c : ℝ}
    (h : singularValue T n < c) : ∃ F ∈ rankLE (H := H) n, ‖T - F‖ < c := by
  obtain ⟨F, hF⟩ := exists_lt_of_ciInf_lt h
  exact ⟨F.1, F.2, hF⟩

theorem singularValue_nonneg (T : H →L[ℂ] H) (n : ℕ) : 0 ≤ singularValue T n :=
  le_singularValue fun _ _ ↦ norm_nonneg _

theorem singularValue_le_norm (T : H →L[ℂ] H) (n : ℕ) : singularValue T n ≤ ‖T‖ := by
  simpa using singularValue_le_norm_sub T (zero_mem_rankLE n)

/-- `s₀(T) = ‖T‖`. -/
theorem singularValue_zero (T : H →L[ℂ] H) : singularValue T 0 = ‖T‖ := by
  refine le_antisymm (singularValue_le_norm T 0) (le_singularValue fun F hF ↦ ?_)
  rw [eq_zero_of_mem_rankLE_zero hF, sub_zero]

/-- The singular values decrease. -/
theorem singularValue_antitone (T : H →L[ℂ] H) : Antitone (singularValue T) := fun _ _ h ↦
  le_singularValue fun _ hF ↦ singularValue_le_norm_sub T (rankLE_mono h hF)

/-- An operator of rank at most `n` has `sₙ = 0`. -/
theorem singularValue_eq_zero_of_mem_rankLE {T : H →L[ℂ] H} {n : ℕ} (hT : T ∈ rankLE n) :
    singularValue T n = 0 :=
  le_antisymm (by simpa using singularValue_le_norm_sub T hT) (singularValue_nonneg T n)

/-- **Ky Fan's inequality for sums**: `s_{m+n}(S + T) ≤ s_m(S) + s_n(T)`. -/
theorem singularValue_add_le (S T : H →L[ℂ] H) (m n : ℕ) :
    singularValue (S + T) (m + n) ≤ singularValue S m + singularValue T n := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨F, hF, hF'⟩ := exists_mem_rankLE_norm_sub_lt
    (show singularValue S m < singularValue S m + ε / 2 by linarith)
  obtain ⟨G, hG, hG'⟩ := exists_mem_rankLE_norm_sub_lt
    (show singularValue T n < singularValue T n + ε / 2 by linarith)
  have h1 := singularValue_le_norm_sub (S + T) (rankLE_add hF hG)
  have h2 : ‖S + T - (F + G)‖ ≤ ‖S - F‖ + ‖T - G‖ := by
    rw [add_sub_add_comm]
    exact norm_add_le _ _
  linarith

/-- **Ky Fan's inequality for products**: `s_{m+n}(S T) ≤ s_m(S) s_n(T)`. -/
theorem singularValue_mul_le (S T : H →L[ℂ] H) (m n : ℕ) :
    singularValue (S * T) (m + n) ≤ singularValue S m * singularValue T n := by
  have key : ∀ t : ℝ, 0 < t →
      singularValue (S * T) (m + n) ≤ (singularValue S m + t) * (singularValue T n + t) := by
    intro t ht
    obtain ⟨F, hF, hF'⟩ := exists_mem_rankLE_norm_sub_lt
      (show singularValue S m < singularValue S m + t by linarith)
    obtain ⟨G, hG, hG'⟩ := exists_mem_rankLE_norm_sub_lt
      (show singularValue T n < singularValue T n + t by linarith)
    have h1 := singularValue_le_norm_sub (S * T)
      (rankLE_add (rankLE_mul_right hF (T - G)) (rankLE_mul_left S hG))
    have h2 : S * T - (F * (T - G) + S * G) = (S - F) * (T - G) := by noncomm_ring
    rw [h2] at h1
    refine h1.trans ((norm_mul_le _ _).trans ?_)
    exact mul_le_mul hF'.le hG'.le (norm_nonneg _)
      (add_nonneg (singularValue_nonneg S m) ht.le)
  have hcont : Tendsto (fun t : ℝ ↦ (singularValue S m + t) * (singularValue T n + t))
      (𝓝[>] 0) (𝓝 (singularValue S m * singularValue T n)) := by
    have hc : Continuous fun t : ℝ ↦ (singularValue S m + t) * (singularValue T n + t) := by
      fun_prop
    exact (hc.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hcont (eventually_mem_nhdsWithin.mono fun t ht ↦ key t ht)

/-- `sₙ(S T) ≤ ‖S‖ sₙ(T)`. -/
theorem singularValue_mul_le_norm_mul (S T : H →L[ℂ] H) (n : ℕ) :
    singularValue (S * T) n ≤ ‖S‖ * singularValue T n := by
  have h := singularValue_mul_le S T 0 n
  rwa [zero_add, singularValue_zero] at h

/-- `sₙ(T S) ≤ sₙ(T) ‖S‖`. -/
theorem singularValue_mul_le_mul_norm (T S : H →L[ℂ] H) (n : ℕ) :
    singularValue (T * S) n ≤ singularValue T n * ‖S‖ := by
  have h := singularValue_mul_le T S n 0
  rwa [add_zero, singularValue_zero] at h

/-- The singular values are `1`-Lipschitz for the operator norm. -/
theorem abs_singularValue_sub_le (S T : H →L[ℂ] H) (n : ℕ) :
    |singularValue S n - singularValue T n| ≤ ‖S - T‖ := by
  have h1 := singularValue_add_le (S - T) T 0 n
  have h2 := singularValue_add_le (T - S) S 0 n
  rw [zero_add, singularValue_zero, sub_add_cancel] at h1 h2
  rw [norm_sub_rev] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

section Complete

variable [CompleteSpace H]

/-- `sₙ(T*) = sₙ(T)`. -/
theorem singularValue_star (T : H →L[ℂ] H) (n : ℕ) :
    singularValue (star T) n = singularValue T n := by
  have key : ∀ T : H →L[ℂ] H, singularValue (star T) n ≤ singularValue T n := fun T ↦
    le_singularValue fun F hF ↦ by
      have h := singularValue_le_norm_sub (star T) (rankLE_star hF)
      rwa [← star_sub, norm_star] at h
  refine le_antisymm (key T) ?_
  have h := key (star T)
  rwa [star_star] at h

/-- `sₙ(u T) = sₙ(T)` for `u` unitary. -/
theorem singularValue_unitary_mul {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (T : H →L[ℂ] H) (n : ℕ) : singularValue (u * T) n = singularValue T n := by
  have h1 : ∀ v ∈ unitary (H →L[ℂ] H), ∀ S : H →L[ℂ] H,
      singularValue (v * S) n ≤ singularValue S n := fun v hv S ↦ by
    have hv1 : ‖v‖ ≤ 1 := by
      rcases subsingleton_or_nontrivial (H →L[ℂ] H) with h | h
      · rw [Subsingleton.elim v 0, norm_zero]
        exact zero_le_one
      · exact (CStarRing.norm_of_mem_unitary hv).le
    exact (singularValue_mul_le_norm_mul v S n).trans
      (mul_le_of_le_one_left (singularValue_nonneg S n) hv1)
  refine le_antisymm (h1 u hu T) ?_
  have h2 := h1 (star u) (Unitary.star_mem hu) (u * T)
  rwa [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul] at h2

/-- `sₙ(T u) = sₙ(T)` for `u` unitary. -/
theorem singularValue_mul_unitary {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (T : H →L[ℂ] H) (n : ℕ) : singularValue (T * u) n = singularValue T n := by
  rw [← singularValue_star, star_mul, singularValue_unitary_mul (Unitary.star_mem hu),
    singularValue_star]

/-! ### Compact operators -/

omit [CompleteSpace H] in
/-- A compact operator of a Hilbert space is at distance at most `ε` of an operator of finite
rank, for each `ε > 0`. -/
theorem exists_singularValue_le_of_isCompactOperator {T : H →L[ℂ] H}
    (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) : ∃ n, singularValue T n ≤ ε := by
  have hc : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    hT.isCompact_closure_image_closedBall 1
  have htb : TotallyBounded (T '' Metric.closedBall 0 1) :=
    hc.totallyBounded.subset subset_closure
  obtain ⟨t, htf, ht⟩ := Metric.totallyBounded_iff.1 htb ε hε
  set K : Submodule ℂ H := Submodule.span ℂ t with hK
  have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ htf
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (Module.rank_lt_aleph0 ℂ K)
  refine ⟨n, (singularValue_le_norm_sub T
    (rankLE_mul_right (starProjection_mem_rankLE K hn.le) T)).trans ?_⟩
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hε.le fun x hx ↦ ?_
  have hx' : T x ∈ T '' Metric.closedBall 0 1 :=
    ⟨x, by rw [mem_closedBall_zero_iff, hx], rfl⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx')
  have hyK : K.starProjection y = y :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span hy)
  have h1 : (T - K.starProjection * T) x = Kᗮ.starProjection (T x - y) := by
    have h2 := K.starProjection_add_starProjection_orthogonal (T x - y)
    have h3 : K.starProjection (T x - y) = K.starProjection (T x) - y := by rw [map_sub, hyK]
    change T x - K.starProjection (T x) = _
    rw [eq_sub_of_add_eq' h2, h3]
    abel
  rw [h1]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg Kᗮ.starProjection_norm_le).trans
    (Metric.mem_ball.1 hxy).le

/-- An operator whose singular values are arbitrarily small is compact. -/
theorem isCompactOperator_of_forall_exists_singularValue_lt {T : H →L[ℂ] H}
    (h : ∀ ε > 0, ∃ n, singularValue T n < ε) : IsCompactOperator T := by
  have hex : ∀ k : ℕ, ∃ F : H →L[ℂ] H, IsCompactOperator F ∧ ‖T - F‖ < 1 / ((k : ℝ) + 1) :=
    fun k ↦ by
      obtain ⟨n, hn⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨F, hF, hF'⟩ := exists_mem_rankLE_norm_sub_lt hn
      exact ⟨F, isCompactOperator_of_mem_rankLE hF, hF'⟩
  choose F hFc hF using hex
  have hlim : Tendsto F atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]
    exact (hF k).le
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hFc)

/-- **An operator of a Hilbert space is compact if and only if its singular values tend to
zero.** -/
theorem isCompactOperator_iff_tendsto_singularValue {T : H →L[ℂ] H} :
    IsCompactOperator T ↔ Tendsto (singularValue T) atTop (𝓝 0) := by
  constructor
  · intro hT
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_singularValue_le_of_isCompactOperator hT (half_pos hε)
    refine ⟨n, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (singularValue_nonneg T m)]
    exact lt_of_le_of_lt ((singularValue_antitone T hm).trans hn) (half_lt_self hε)
  · intro h
    refine isCompactOperator_of_forall_exists_singularValue_lt fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 h ε hε)
    have h1 := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (singularValue_nonneg T n)] at h1
    exact ⟨n, h1⟩

/-- The singular values of an operator which is not compact are bounded away from zero. -/
theorem exists_pos_le_singularValue {T : H →L[ℂ] H} (hT : ¬ IsCompactOperator T) :
    ∃ c > 0, ∀ n, c ≤ singularValue T n := by
  by_contra hcon
  push Not at hcon
  exact hT (isCompactOperator_of_forall_exists_singularValue_lt hcon)

end Complete

end LocallyConvex.LieGroups
