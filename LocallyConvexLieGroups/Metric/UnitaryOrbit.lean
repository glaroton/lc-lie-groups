/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.SymmetryOrbit
public import LocallyConvexLieGroups.Metric.QuotientSplit
public import LocallyConvexLieGroups.Metric.QuotientSeparation
public import LocallyConvexLieGroups.Metric.SymmetricSpace
public import LocallyConvexLieGroups.Metric.UnitaryBall

/-!
# The unitary orbit of a symmetry in a C⋆-algebra

Let `A` be a unital C⋆-algebra and `s ∈ U(A)` a symmetry, `s² = 1` (equivalently `s = 2p - 1`
for an orthogonal projection `p`). The centralizer `Z(s)` of `s` in `U(A)` is a split Lie
subgroup, with Lie algebra the skew-adjoint elements commuting with `s`, and complement the
skew-adjoint elements anticommuting with `s`. Hence the unitary orbit of `s`,

`U(A) / Z(s) ≃ {u s u* : u ∈ U(A)}`

(the Grassmannian of `p`, when `s = 2p - 1`) is a manifold modeled on
`𝔪 = {X* = -X : s X = -X s}`. The operator norm is `Ad`-invariant, and its quotient metric on
the orbit has distance

`d(g Z(s), h Z(s)) = inf {d(g, h k) : k ∈ Z(s)}`

([Lar19, Theorem 3.26(2)]), where `d` is the bi-invariant distance of `U(A)`; this distance
separates the points of the orbit ([Lar19, Theorem 3.26(3)]).

## Main results

* `UnitaryGroup.mem_fixedSpace_conj`, `UnitaryGroup.mem_antiFixedSpace_conj`: the Lie algebra of
  `Z(s)` and its complement.
* `UnitaryGroup.isMinimalVector_of_mem_antiFixedSpace`: the elements of `𝔪` are minimal
  vectors.
* `UnitaryGroup.distControlsNhds`: the bi-invariant distance of `U(A)` controls its topology.
* `UnitaryGroup.exists_isSlice_centralizer`: the manifold `U(A) / Z(s)` and the distance of its
  quotient metric.

## Infinite-dimensional subtleties

* The quotient metric is `μ(π_* (g X)) = inf {‖X - Z‖ : Z ∈ 𝔨}`, the quotient norm of
  `𝔲(A) / 𝔨`. On `𝔪` it is the operator norm (`UnitaryGroup.isMinimalVector_of_mem_antiFixedSpace`),
  since the projection onto `𝔪` along `𝔨`, `X ↦ (X - s X s)/2`, has norm one.
* Nothing is claimed here on the existence of minimizing curves in the orbit: that
  `t ↦ e^{tX} Z(s)`, `X ∈ 𝔪`, is short for `‖X‖ ≤ π/2` is a global statement
  ([Lar19, Theorem 3.29] reduces it to `d(1, e^X) = inf_k d(1, e^X k)`), not formalized.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
* [H. Upmeier, *Symmetric Banach Manifolds and Jordan C\*-Algebras*][Upm85]
-/

@[expose] public section

open Set
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.UnitaryGroup

universe u

variable {A : Type u} [CStarAlgebra A]

theorem coe_lieEnd_conjHom (s : UnitaryGroup A) (X : skewAdjoint.submodule ℝ A) :
    (((MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).lieEnd X :
      skewAdjoint.submodule ℝ A) : A) = val s * X * star (val s) :=
  coe_Ad s X

/-- The Lie algebra of the centralizer of `s`: the skew-adjoint `X` with `s X s* = X`. -/
theorem mem_fixedSpace_conj {s : UnitaryGroup A} {X : skewAdjoint.submodule ℝ A} :
    X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).fixedSpace ↔
      val s * X * star (val s) = X := by
  rw [MBLieGroup.IsHom.mem_fixedSpace, Subtype.ext_iff, coe_lieEnd_conjHom]

/-- The complement: the skew-adjoint `X` with `s X s* = -X`. -/
theorem mem_antiFixedSpace_conj {s : UnitaryGroup A} {X : skewAdjoint.submodule ℝ A} :
    X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).antiFixedSpace ↔
      val s * X * star (val s) = -(X : A) := by
  rw [MBLieGroup.IsHom.mem_antiFixedSpace, Subtype.ext_iff, coe_lieEnd_conjHom]
  rfl

/-- **The skew-adjoint elements anticommuting with `s` are minimal vectors** for the operator
norm ([Lar19, Definition 3.27]): `‖X‖ = inf {‖X - Z‖ : Z ∈ 𝔨}` for `X ∈ 𝔪`. Hence the quotient
norm of `𝔲(A) / 𝔨` is the operator norm on `𝔪`, and `t ↦ e^{tX}` is an isometric lift of its
projection to the orbit. -/
theorem isMinimalVector_of_mem_antiFixedSpace {s : UnitaryGroup A}
    {X : skewAdjoint.submodule ℝ A}
    (hX : X ∈ (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).antiFixedSpace) :
    MBLieGroup.IsMinimalVector (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))
      (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).fixedSpace X :=
  (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).isMinimalVector_of_mem_antiFixedSpace
    (fun v ↦ isAdInvariant s v) (fun v ↦ norm_neg v) hX

/-- **The distance of the operator norm controls the topology of `U(A)`**: each neighborhood of
`1` contains a ball of the bi-invariant distance. -/
theorem distControlsNhds :
    MBLieGroup.DistControlsNhds (UnitaryGroup A)
      (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A)) :=
  isExpBall.distControlsNhds isExp_exp isAdInvariant fun U hU ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨r, hr, fun v hv ↦ hsub (mem_ball_zero_iff.2 hv)⟩

/-- **The unitary orbit of a symmetry `s` of a C⋆-algebra**: `U(A) / Z(s)` is a manifold modeled
on `𝔪 = {X : s X s* = -X}`, with `ker π_{*1} = 𝔨 = {X : s X s* = X}`, the distance of the
quotient metric of the operator norm is `inf {d(g, h k) : k ∈ Z(s)}`
([Lar19, Theorem 3.26(2)]), and it separates points ([Lar19, Theorem 3.26(3)]). -/
theorem exists_isSlice_centralizer {s : UnitaryGroup A} (hs : s * s = 1) :
    ∃ (V : Set (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).antiFixedSpace)
      (τ : UnitaryGroup A → (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).antiFixedSpace)
      (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A)
        (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).antiFixedSpace
        (Subgroup.centralizer {s}) V (fun x ↦ exp (x : skewAdjoint.submodule ℝ A)) τ),
      hS.lieKer = (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s).fixedSpace ∧
      (∀ g h : UnitaryGroup A,
        (hS.quotientMetric (isAdInvariant.isAdInvariantOn (K := Subgroup.centralizer {s}))).dist
          (hS.proj g) (hS.proj h) =
        ⨅ k : Subgroup.centralizer {s}, (MBLieGroup.leftFinsler
          (MBLieGroup.normFinsler (skewAdjoint.submodule ℝ A))).dist g (h * k)) ∧
      ∀ x y : hS.Space,
        (hS.quotientMetric (isAdInvariant.isAdInvariantOn (K := Subgroup.centralizer {s}))).dist
          x y = 0 → x = y := by
  obtain ⟨V, τ, hS, e, hd⟩ :=
    (isSplitLieSubgroup_centralizer hs).exists_isSlice_dist isExp_exp
      (isAdInvariant.isAdInvariantOn (K := Subgroup.centralizer {s}))
  exact ⟨V, τ, hS, e, hd, fun x y hxy ↦
    hS.eq_of_dist_quotientMetric_eq_zero isExp_exp _ distControlsNhds hxy⟩

/-- **`ker π_{*1}` is the space of skew-adjoint elements commuting with `s`**, for every slice
of `Z(s)` in `U(A)`. -/
theorem lieKer_centralizer_eq {s₀ : UnitaryGroup A} (hs : s₀ * s₀ = 1) {F : Type u}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ) :
    hS.lieKer = (MBLieGroup.isHom_conjHom (skewAdjoint.submodule ℝ A) s₀).fixedSpace := by
  obtain ⟨V', τ', hS', e, -⟩ := exists_isSlice_centralizer hs
  exact (hS.lieKer_eq_of_isSlice isExp_exp hS').trans e

/-- **The quotient distance of the operator norm induces the topology of `U(A) / Z(s)`.** -/
theorem tendsto_iff_dist_tendsto_zero {s₀ : UnitaryGroup A} {F : Type u}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] {V : Set F}
    {s : F → UnitaryGroup A} {τ : UnitaryGroup A → F}
    (hS : MBLieGroup.IsSlice (skewAdjoint.submodule ℝ A) F (Subgroup.centralizer {s₀}) V s τ)
    {ι : Type*} {l : Filter ι} {y : ι → hS.Space} {x : hS.Space} :
    Filter.Tendsto y l (nhds x) ↔ Filter.Tendsto
      (fun i ↦ (hS.quotientMetric (isAdInvariant.isAdInvariantOn
        (K := Subgroup.centralizer {s₀}))).dist x (y i)) l (nhds 0) :=
  hS.tendsto_iff_dist_quotientMetric_tendsto_zero isExp_exp _ distControlsNhds

end LocallyConvex.LieGroups.UnitaryGroup
