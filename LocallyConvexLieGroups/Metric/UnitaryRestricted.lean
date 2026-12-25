/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.ForMathlib.RestrictedAlgebra
public import LocallyConvexLieGroups.Metric.UnitarySymmetricNorm

/-!
# The restricted groups of a polarized Hilbert space

Let `P` be a self-adjoint operator on the Hilbert space `H` (an orthogonal projection, for a
polarization `H = H₊ ⊕ H₋`), `1 ≤ p < ∞`, and `B_res = {a : [P, a] ∈ B_p(H)}` the restricted
algebra, with the norm `‖a‖ + ‖[P, a]‖_p` (`ForMathlib/RestrictedAlgebra.lean`). The restricted
groups of [SW85, §2] are the group of units and the unitary group of `B_res`:

* `RestrictedGL p P`: `GL_res = {g ∈ GL(H) : [P, g] ∈ B_p(H)}`, a Banach–Lie group modeled on
  `B_res` (an open subset of it);
* `RestrictedUnitary p P`: `U_res = {u ∈ U(H) : [P, u] ∈ B_p(H)}`, a Banach–Lie group modeled
  on the skew-adjoint elements of `B_res`.

Both are instances of the general constructions for Banach (`*`-)algebras: nothing is proved
here for the Lie group structures. By `Restricted.isUnit_iff` and `Restricted.mem_unitary_iff`
the underlying sets are the ones displayed.

## Main results

* `Restricted.isPiBall`: the exponential function of `U_res` is injective on the ball of
  radius `π` of the norm `‖X‖ + ‖[P, X]‖_p`, and `e^X + 1` is invertible there.
* `Restricted.isExpBall`: the exponential function is a chart on that ball, in the sense of
  [Lar19, Definition 4.8].

## Subtleties

* The topology of the restricted groups is the one of the norm of `B_res`, strictly finer than
  the one of the operator norm in general: they are not embedded submanifolds of `GL(H)` and
  `U(H)`.
* The norm `‖X‖ + ‖[P, X]‖_p` is not `Ad`-invariant under `U_res`. The left invariant Finsler
  metric that it defines is not bi-invariant, and [Lar19, Theorem 4.11] (one-parameter groups
  are short) does not apply to it.
* The restricted Grassmannian, the orbit of `P` under `U_res`, is in
  `Metric/GrassmannianRestricted.lean`.

## References

* [SW85] G. Segal, G. Wilson, *Loop groups and equations of KdV type*, Publ. Math. Inst.
  Hautes Études Sci. 61 (1985), 5–65, §2.
* [Lar19] G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their
  homogeneous spaces*, Forum Math. 31 (2019).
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

variable (p P) in
/-- **The restricted general linear group** `GL_res`: the invertible operators `g` with
`[P, g]` in the `p`-Schatten class, the group of units of the restricted algebra
([SW85, §2] for compact off-diagonal blocks). It is a Banach–Lie group modeled on the
restricted algebra. -/
abbrev RestrictedGL : Type u := UnitGroup (Restricted p P)

variable (p P) in
/-- **The restricted unitary group** `U_res`: the unitary operators `u` with `[P, u]` in the
`p`-Schatten class, the unitary group of the restricted algebra. It is a Banach–Lie group
modeled on the skew-adjoint elements of the restricted algebra. -/
abbrev RestrictedUnitary : Type u := UnitaryGroup (Restricted p P)

example : MBLieGroup (Restricted p P) (RestrictedGL p P) := inferInstance

example : MBLieGroup (skewAdjoint.submodule ℝ (Restricted p P)) (RestrictedUnitary p P) :=
  inferInstance

/-- **The ball of radius `π` in the Lie algebra of the restricted unitary group**: the
exponential function is injective on `{‖X‖ + ‖[P, X]‖_p < π}`, and `e^X + 1` is invertible
there. -/
theorem Restricted.isPiBall : UnitaryGroup.IsPiBall (Restricted p P) :=
  UnitaryGroup.isPiBall_of_starAlgHom (Restricted.incl p P) Restricted.incl_injective
    Restricted.opNorm_le fun _ hb ↦ Restricted.isUnit_of_isUnit_toCLM hb

/-- **The exponential function of the restricted unitary group is a chart on the ball of radius
`π`**, in the sense of [Lar19, Definition 4.8], for the norm `‖X‖ + ‖[P, X]‖_p`. -/
theorem Restricted.isExpBall :
    MBLieGroup.IsExpBall (skewAdjoint.submodule ℝ (Restricted p P))
      (MBLieGroup.normFinsler _) UnitaryGroup.exp
      (Restricted.isPiBall (p := p) (P := P)).log Real.pi :=
  Restricted.isPiBall.isExpBall

end LocallyConvex.LieGroups
