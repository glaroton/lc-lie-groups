/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.GrassmannianRestrictedComponent
public import LocallyConvexLieGroups.Metric.QuotientDist
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The restricted Grassmannian is complete for the metric of the `p`-norm

Let `P` be an orthogonal projection of the infinite-dimensional Hilbert space `H`, and `d` the
quotient distance on the restricted Grassmannian `U_res / Z(2P - 1)` of the seminorm
`‖[P, X]‖_p`, `1 ≤ p < ∞`. We prove that **`d` is complete** ([AL08] for `p = 2`): each Cauchy
sequence `xₙ` has a limit `x`, with `d(xₙ, x) → 0`
(`Restricted.isForwardComplete_quotientMetric`) and `xₙ → x` in the topology of the quotient
(`Restricted.exists_tendsto_of_isForwardCauchy`).

## Proof

It suffices to consider a sequence with `d(xᵢ, xᵢ₊₁) < 2⁻ⁱ⁻¹`
(`isForwardComplete_of_controlled`). By the Hopf–Rinow theorem of
`Metric/GrassmannianRestrictedComponent.lean`, it lifts step by step to a sequence of `U_res`
with `gᵢ₊₁ = gᵢ e^{Xᵢ}`, where `Xᵢ` is codiagonal and `‖Xᵢ‖_p = d(xᵢ, xᵢ₊₁)`. Since
`‖Xᵢ‖ ≤ ‖Xᵢ‖_p` for the operator norm, the norm of `Xᵢ` in the restricted algebra is at most
`2⁻ⁱ`, hence `gᵢ` is a Cauchy sequence of the restricted algebra (`cauchySeq_of_mul_exp`, in
any Banach algebra). Its limit `g` is unitary and `d(xᵢ, π(g)) → 0`, because `π` and `d` are
continuous.

## Main results

* `isForwardComplete_of_controlled`: completeness from sequences with controlled steps.
* `norm_exp_sub_one_le_mul_exp`, `cauchySeq_of_mul_exp`: products of exponentials in a Banach
  algebra.
* `Restricted.isForwardComplete_quotientMetric`: completeness.
* `Restricted.dist_quotientMetric_comm`: the distance is symmetric.
* `Restricted.exists_tendsto_of_isForwardCauchy`: Cauchy sequences converge in the topology.

## Subtleties

* The distance takes the value `∞` between different components, and it is stated as a
  function with values in `ℝ≥0∞`, without a `MetricSpace` or `CompleteSpace` instance on the
  quotient. Completeness is `IsForwardComplete`, with the forward Cauchy sequences of
  `Metric/QuotientDist.lean`; the distance is symmetric here, so these are the Cauchy
  sequences.
* [Lar19, Theorem 3.12] (`IsRightInvariantDist.isForwardComplete_quotDist`) is not used: it
  asks for the completeness of `U_res` for the pseudo-distance of the seminorm, which
  vanishes on the Lie algebra of the isotropy. Here the lift is built with the minimizing
  geodesics, and it converges in the norm of the restricted algebra.
* The proof uses Hopf–Rinow, hence the optimal radius of `Metric/UnitarySchattenRadius.lean`.

## References

* [AL08] E. Andruchow, G. Larotonda, *Hopf–Rinow theorem in the Sato Grassmannian*, J. Funct.
  Anal. 255 (2008), 1692–1712.
* [Lar19] G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their
  homogeneous spaces*, Forum Math. 31 (2019), 1567–1605.
-/

@[expose] public section

open Set Filter WithLp
open scoped Topology ENNReal InnerProductSpace
open LocallyConvex.Analysis LocallyConvex.Manifolds

noncomputable section

namespace LocallyConvex.LieGroups

/-! ### Sequences with controlled steps -/

/-- **Completeness from sequences with controlled steps**: if the sequences with
`d(sᵢ, sᵢ₊₁) < rᵢ` have a limit, then `d` is forward complete. -/
theorem isForwardComplete_of_controlled {X : Type*} {d : X → X → ℝ≥0∞}
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (r : ℕ → ℝ≥0∞) (hr : ∀ i, 0 < r i)
    (h : ∀ s : ℕ → X, (∀ i, d (s i) (s (i + 1)) < r i) →
      ∃ x, Tendsto (fun i ↦ d (s i) x) atTop (𝓝 0)) :
    IsForwardComplete d := by
  intro u hu
  choose N hN using fun i ↦ hu (r i) (hr i)
  let φ : ℕ → ℕ := fun i ↦ Nat.rec (N 0) (fun i a ↦ max (a + 1) (N (i + 1))) i
  have hφs : ∀ i, φ (i + 1) = max (φ i + 1) (N (i + 1)) := fun _ ↦ rfl
  have hφN : ∀ i, N i ≤ φ i := fun i ↦ by
    cases i with
    | zero => exact le_rfl
    | succ i => rw [hφs]; exact le_max_right _ _
  have hφm : ∀ i, φ i ≤ φ (i + 1) := fun i ↦ by
    rw [hφs]; exact (Nat.le_succ _).trans (le_max_left _ _)
  have hφi : ∀ i, i ≤ φ i := fun i ↦ by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => rw [hφs]; exact (Nat.succ_le_succ ih).trans (le_max_left _ _)
  obtain ⟨x, hx⟩ := h (fun i ↦ u (φ i)) fun i ↦ hN i _ (hφN i) _ (hφm i)
  refine ⟨x, ENNReal.tendsto_atTop_zero.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hu (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨I, hI⟩ := (ENNReal.tendsto_atTop_zero.1 hx) (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hni : n ≤ φ (max I n) := (le_max_right I n).trans (hφi _)
  calc d (u n) x ≤ d (u n) (u (φ (max I n))) + d (u (φ (max I n))) x := htri _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN₁ n hn _ hni).le (hI _ (le_max_left I n))
    _ = ε := ENNReal.add_halves ε

/-! ### Products of exponentials in a Banach algebra -/

section BanachAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- `‖e^x - 1‖ ≤ ‖x‖ e^‖x‖` in a Banach algebra. -/
theorem norm_exp_sub_one_le_mul_exp (x : 𝔸) :
    ‖NormedSpace.exp x - 1‖ ≤ ‖x‖ * Real.exp ‖x‖ := by
  have hs : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • x ^ n) (NormedSpace.exp x) := by
    have h := (NormedSpace.expSeries_summable' (𝕂 := ℝ) x).hasSum
    rwa [← congrFun (NormedSpace.exp_eq_tsum ℝ) x] at h
  have hs' := (hasSum_nat_add_iff' 1).2 hs
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, one_smul] at hs'
  have hr : HasSum (fun n : ℕ ↦ ‖x‖ ^ n / n.factorial) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖x‖
  refine hs'.norm_le_of_bounded (hr.mul_left ‖x‖) fun n ↦ ?_
  rw [norm_smul, norm_inv, Real.norm_natCast]
  have h1 : ‖x ^ (n + 1)‖ ≤ ‖x‖ ^ (n + 1) := norm_pow_le' x (Nat.succ_pos n)
  have h2 : (((n + 1).factorial : ℝ))⁻¹ ≤ ((n.factorial : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  calc (((n + 1).factorial : ℝ))⁻¹ * ‖x ^ (n + 1)‖
      ≤ ((n.factorial : ℝ))⁻¹ * ‖x‖ ^ (n + 1) := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = ‖x‖ * (‖x‖ ^ n / n.factorial) := by rw [pow_succ]; ring

/-- A sequence `aᵢ₊₁ = aᵢ e^{xᵢ}` with `‖xᵢ‖ ≤ 2⁻ⁱ` is a Cauchy sequence. -/
theorem cauchySeq_of_mul_exp {a : ℕ → 𝔸}
    (h : ∀ i, ∃ x : 𝔸, ‖x‖ ≤ (1 / 2 : ℝ) ^ i ∧ a (i + 1) = a i * NormedSpace.exp x) :
    CauchySeq a := by
  have hhalf : ∀ i : ℕ, (1 / 2 : ℝ) ^ i ≤ 1 := fun i ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have hexp : ∀ x : 𝔸, ‖x‖ ≤ 1 → ‖NormedSpace.exp x - 1‖ ≤ 3 * ‖x‖ := fun x hx ↦ by
    refine (norm_exp_sub_one_le_mul_exp x).trans ?_
    have h1 : Real.exp ‖x‖ ≤ 3 :=
      (Real.exp_le_exp.2 hx).trans Real.exp_one_lt_three.le
    nlinarith [norm_nonneg x]
  have hstep : ∀ i, ‖a (i + 1) - a i‖ ≤ ‖a i‖ * (3 * (1 / 2 : ℝ) ^ i) := fun i ↦ by
    obtain ⟨x, hx, e⟩ := h i
    have e' : a (i + 1) - a i = a i * (NormedSpace.exp x - 1) := by rw [e, mul_sub, mul_one]
    rw [e']
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (hexp x (hx.trans (hhalf i))).trans (by linarith)
  have hbound : ∀ n, ‖a n‖ ≤ ‖a 0‖ * Real.exp (3 * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : ‖a (n + 1)‖ ≤ ‖a n‖ * (1 + 3 * (1 / 2 : ℝ) ^ n) := by
        have h2 : a (n + 1) = a n + (a (n + 1) - a n) := by abel
        rw [h2]
        refine (norm_add_le _ _).trans ?_
        rw [mul_add, mul_one]
        exact add_le_add_right (hstep n) _
      have h3 : 1 + 3 * (1 / 2 : ℝ) ^ n ≤ Real.exp (3 * (1 / 2 : ℝ) ^ n) := by
        rw [add_comm]
        exact Real.add_one_le_exp _
      rw [Finset.sum_range_succ, mul_add, Real.exp_add, ← mul_assoc]
      exact h1.trans (mul_le_mul ih h3 (by positivity) (by positivity))
  have hC : ∀ n, ‖a n‖ ≤ ‖a 0‖ * Real.exp 6 := fun n ↦
    (hbound n).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith [sum_geometric_two_le n])) (norm_nonneg _))
  refine cauchySeq_of_le_geometric_two (C := 6 * (‖a 0‖ * Real.exp 6)) fun n ↦ ?_
  rw [dist_comm, dist_eq_norm]
  refine (hstep n).trans ?_
  have e : 6 * (‖a 0‖ * Real.exp 6) / 2 / 2 ^ n = ‖a 0‖ * Real.exp 6 * (3 * (1 / 2 : ℝ) ^ n) := by
    rw [one_div_pow]
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (hC n) (by positivity)

end BanachAlgebra

namespace Restricted

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {p : ℝ} [Fact (1 ≤ p)] {P : selfAdjoint (H →L[ℂ] H)} (hH : ¬ FiniteDimensional ℂ H)

local notation "𝔲res" => skewAdjoint.submodule ℝ (Restricted p P)

include hH in
/-- **The restricted Grassmannian is complete for the metric of the `p`-norm** ([AL08] for
`p = 2`), `1 ≤ p < ∞`: each
Cauchy sequence `xₙ` of `U_res / Z(2P - 1)` for the quotient distance of the seminorm
`‖[P, X]‖_p` has a limit `x`, in the sense that `d(xₙ, x) → 0`. -/
theorem isForwardComplete_quotientMetric
    {hP : IsIdempotentElem (P : H →L[ℂ] H)}
    {V : Set (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    {τ : RestrictedUnitary p P →
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    (hS : MBLieGroup.IsSlice 𝔲res
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace
      (Subgroup.centralizer {symmetry (p := p) hP}) V
      (fun x ↦ UnitaryGroup.exp (x : 𝔲res)) τ) :
    IsForwardComplete fun x y : hS.Space ↦
      (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist x y := by
  refine isForwardComplete_of_controlled
    (fun x y z ↦ (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist_triangle x y z)
    (fun i ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1)))
    (fun i ↦ ENNReal.ofReal_pos.2 (by positivity)) fun s hs ↦ ?_
  -- lift the sequence step by step, along minimizing geodesics
  have step : ∀ (i : ℕ) (g : {g : RestrictedUnitary p P // hS.proj g = s i}),
      ∃ g' : {g : RestrictedUnitary p P // hS.proj g = s (i + 1)}, ∃ X : 𝔲res,
        ‖(X : Restricted p P)‖ ≤ (1 / 2 : ℝ) ^ i ∧ g'.1 = g.1 * UnitaryGroup.exp X := by
    rintro i ⟨g, hg⟩
    obtain ⟨h, hh⟩ := hS.proj_surjective (s (i + 1))
    have hlt : (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist (hS.proj g)
        (hS.proj h) < ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1)) := by
      rw [hg, hh]
      exact hs i
    obtain ⟨X, hX, -, hproj, hd⟩ :=
      exists_minimizing_geodesic_of_dist_lt_top hH hS g h (hlt.trans ENNReal.ofReal_lt_top)
    rw [hd, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
    refine ⟨⟨g * UnitaryGroup.exp X, by rw [← hproj, hh]⟩, X, ?_, rfl⟩
    have h1 := Schatten.opNorm_le (codiag hP X hX)
    rw [norm_codiag] at h1
    rw [codiag, Schatten.toCLM_mk] at h1
    rw [norm_def]
    have h2 : (1 / 2 : ℝ) ^ (i + 1) = (1 / 2 : ℝ) ^ i / 2 := by rw [pow_succ]; ring
    linarith
  choose next hnext using step
  obtain ⟨g₀, hg₀⟩ := hS.proj_surjective (s 0)
  let σ : (i : ℕ) → {g : RestrictedUnitary p P // hS.proj g = s i} :=
    fun i ↦ Nat.rec ⟨g₀, hg₀⟩ (fun i g ↦ next i g) i
  have hσ : ∀ i, ∃ X : 𝔲res, ‖(X : Restricted p P)‖ ≤ (1 / 2 : ℝ) ^ i ∧
      (σ (i + 1)).1 = (σ i).1 * UnitaryGroup.exp X := fun i ↦ hnext i (σ i)
  -- the lift converges in `U_res`
  have hstep : ∀ i, ∃ x : Restricted p P, ‖x‖ ≤ (1 / 2 : ℝ) ^ i ∧
      UnitaryGroup.val (σ (i + 1)).1 = UnitaryGroup.val (σ i).1 * NormedSpace.exp x := by
    intro i
    obtain ⟨X, hX, e⟩ := hσ i
    exact ⟨X, hX, by rw [e]; rfl⟩
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_mul_exp (a := fun i ↦ UnitaryGroup.val (σ i).1) hstep)
  have hmem : b ∈ unitary (Restricted p P) :=
    isClosed_unitary.mem_of_tendsto hb
      (Eventually.of_forall fun n ↦ UnitaryGroup.val_mem (σ n).1)
  obtain ⟨g, hg⟩ : ∃ g : RestrictedUnitary p P, UnitaryGroup.val g = b :=
    ⟨(⟨b, hmem⟩ : (unitary (Restricted p P) : Set (Restricted p P))), rfl⟩
  have hind : Topology.IsInducing
      (UnitaryGroup.val : RestrictedUnitary p P → Restricted p P) :=
    Topology.IsInducing.subtypeVal
  have hlim : Tendsto (fun i ↦ (σ i).1) atTop (𝓝 g) := by
    rw [hind.tendsto_nhds_iff, hg]
    exact hb
  have hcont : Continuous (hS.proj : RestrictedUnitary p P → hS.Space) :=
    QuotientGroup.continuous_mk
  have hπ : Tendsto s atTop (𝓝 (hS.proj g)) := by
    have h1 := (hcont.tendsto g).comp hlim
    have h2 : (hS.proj ∘ fun i ↦ (σ i).1) = s := funext fun i ↦ (σ i).2
    rwa [h2] at h1
  refine ⟨hS.proj g, ?_⟩
  have hc := (hS.continuous_dist_quotientMetric (isAdInvariantOn_commFinsler hP)).tendsto
    (hS.proj g, hS.proj g)
  have h3 := hc.comp (hπ.prodMk_nhds (tendsto_const_nhds (x := hS.proj g)))
  simpa [Function.comp_def] using h3

/-- The seminorm `‖[P, X]‖_p` is reversible. -/
theorem isReversible_commFinsler : (commFinsler p P).IsReversible := fun X ↦ by
  change ‖comm (-(X : Restricted p P))‖ = ‖comm (X : Restricted p P)‖
  rw [comm_neg, norm_neg]

/-- **The distance of the restricted Grassmannian is symmetric.** -/
theorem dist_quotientMetric_comm
    {hP : IsIdempotentElem (P : H →L[ℂ] H)}
    {V : Set (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    {τ : RestrictedUnitary p P →
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    (hS : MBLieGroup.IsSlice 𝔲res
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace
      (Subgroup.centralizer {symmetry (p := p) hP}) V
      (fun x ↦ UnitaryGroup.exp (x : 𝔲res)) τ) (x y : hS.Space) :
    (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist x y =
      (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist y x := by
  obtain ⟨g, rfl⟩ := hS.proj_surjective x
  obtain ⟨h, rfl⟩ := hS.proj_surjective y
  rw [hS.dist_quotientMetric_eq_iInf UnitaryGroup.isExp_exp (isAdInvariantOn_commFinsler hP),
    hS.dist_quotientMetric_eq_iInf UnitaryGroup.isExp_exp (isAdInvariantOn_commFinsler hP)]
  refine (Equiv.inv ↥(Subgroup.centralizer {symmetry (p := p) hP})).iInf_congr fun k ↦ ?_
  have h1 := (isAdInvariantOn_commFinsler (p := p) hP).isRightInvariantDist.mul_right
    ((k : RestrictedUnitary p P)⁻¹) (inv_mem k.2) (h * k) g
  rw [mul_inv_cancel_right] at h1
  change (MBLieGroup.leftFinsler (commFinsler p P)).dist h (g * (k : RestrictedUnitary p P)⁻¹) =
    (MBLieGroup.leftFinsler (commFinsler p P)).dist g (h * k)
  rw [MBLieGroup.dist_comm_of_isReversible isReversible_commFinsler g (h * k), h1]

include hH in
/-- **Cauchy sequences of the restricted Grassmannian converge**, for the `p`-norm
metric: there is `x` such that `xₙ → x` in the topology of `U_res / Z(2P - 1)` and
`d(xₙ, x) → 0`. -/
theorem exists_tendsto_of_isForwardCauchy
    {hP : IsIdempotentElem (P : H →L[ℂ] H)}
    {V : Set (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    {τ : RestrictedUnitary p P →
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace}
    (hS : MBLieGroup.IsSlice 𝔲res
      (MBLieGroup.isHom_conjHom 𝔲res (symmetry (p := p) hP)).antiFixedSpace
      (Subgroup.centralizer {symmetry (p := p) hP}) V
      (fun x ↦ UnitaryGroup.exp (x : 𝔲res)) τ) {u : ℕ → hS.Space}
    (hu : IsForwardCauchy (fun x y : hS.Space ↦
      (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist x y) u) :
    ∃ x : hS.Space, Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n ↦
      (hS.quotientMetric (isAdInvariantOn_commFinsler hP)).dist (u n) x) atTop (𝓝 0) := by
  obtain ⟨x, hx⟩ := isForwardComplete_quotientMetric hH hS u hu
  refine ⟨x, (tendsto_iff_dist_tendsto_zero hH hS).2 ?_, hx⟩
  simpa only [dist_quotientMetric_comm hS x] using hx

end Restricted

end LocallyConvex.LieGroups
