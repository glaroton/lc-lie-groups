/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.LieGroup.SplitSubgroup
public import LocallyConvexLieGroups.Exponential.Unique
public import LocallyConvexLieGroups.LieAlgebra.Adjoint

/-!
# Fixed points of an involution: symmetric subgroups of Banach–Lie groups

Let `G` be a Lie group modeled on a Banach space `E`, with exponential map, and `σ : G → G` an
involutive automorphism of Lie groups. With `θ = L(σ)`, the model splits as
`E = 𝔪 ⊕ 𝔨`, where `𝔨 = {v : θ v = v}` and `𝔪 = {v : θ v = -v}`, and the subgroup
`G^σ = {g : σ g = g}` is a split Lie subgroup with Lie algebra `𝔨`. Hence `G / G^σ` is a manifold
modeled on `𝔪`: a symmetric space.

For `σ = c_s`, the conjugation by a symmetry `s ∈ G`, `s² = 1`, the subgroup `G^σ` is the
centralizer of `s`, and `G / G^σ` is the conjugacy class of `s`.

## Main definitions

* `MBLieGroup.IsHom.fixedSpace hσ`, `MBLieGroup.IsHom.antiFixedSpace hσ`: the eigenspaces `𝔨` and
  `𝔪` of `L(σ)`.

## Main results

* `MBLieGroup.IsHom.isTopCompl_fixedSpace`: `E = 𝔪 ⊕ 𝔨` topologically, if `σ² = 1`.
* `MBLieGroup.isSplitLieSubgroup_eqLocus`: `G^σ` is a split Lie subgroup.
* `MBLieGroup.isSplitLieSubgroup_centralizer`: the centralizer of a symmetry is a split Lie
  subgroup.

## Infinite-dimensional subtleties

* Completeness of `E` is used twice: for the local injectivity of `exp` (inverse function
  theorem), and for the continuity of the projections of `E = 𝔪 ⊕ 𝔨` (which here also follows
  from the formula `(1 ± θ)/2`).
* No further hypothesis is needed on `G^σ`: that it is locally `exp(𝔨)` follows from the
  naturality of `exp` and its local injectivity.

## References

* [H. Upmeier, *Symmetric Banach Manifolds and Jordan C\*-Algebras*][Upm85]
-/

@[expose] public section

open Set Filter
open scoped Topology
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  {σ : G →* G}

namespace IsHom

variable (hσ : IsHom E E σ)

/-- `L(σ)` on the model space. -/
noncomputable def lieEnd (v : E) : E := LieAlg.toModel (hσ.lieHom (LieAlg.toModel.symm v))

theorem lieEnd_add (v w : E) : hσ.lieEnd (v + w) = hσ.lieEnd v + hσ.lieEnd w := by
  simp only [lieEnd, map_add]

theorem lieEnd_smul (c : ℝ) (v : E) : hσ.lieEnd (c • v) = c • hσ.lieEnd v := by
  simp only [lieEnd, map_smul]

theorem lieEnd_neg (v : E) : hσ.lieEnd (-v) = -hσ.lieEnd v := by
  simp only [lieEnd, map_neg]

theorem lieEnd_sub (v w : E) : hσ.lieEnd (v - w) = hσ.lieEnd v - hσ.lieEnd w := by
  simp only [lieEnd, map_sub]

theorem continuous_lieEnd : Continuous hσ.lieEnd := hσ.continuous_lieHom

/-- **`L(σ)² = 1`** for an involution `σ`. -/
theorem lieEnd_lieEnd (hinv : ∀ g, σ (σ g) = g) (v : E) : hσ.lieEnd (hσ.lieEnd v) = v := by
  have e1 := IsHom.lieHom_congr (φ := σ.comp σ) (ψ := MonoidHom.id G)
    (by ext g; exact hinv g) (IsHom.comp (E := E) (F := E) (D := E) hσ hσ) (IsHom.id (E := E))
  have e2 := IsHom.lieHom_comp hσ hσ
  have e3 := (e2.symm.trans e1).trans (IsHom.lieHom_id (E := E) (G := G))
  exact congrArg (fun L : LieAlg E G →ₗ⁅ℝ⁆ LieAlg E G ↦
    LieAlg.toModel (L (LieAlg.toModel.symm v))) e3

/-- **The fixed space** `𝔨 = {v : L(σ) v = v}`. -/
noncomputable def fixedSpace : Submodule ℝ E where
  carrier := {v | hσ.lieEnd v = v}
  add_mem' {a b} ha hb := by
    rw [mem_ofPred_eq] at ha hb ⊢
    rw [lieEnd_add, ha, hb]
  zero_mem' := by
    rw [mem_ofPred_eq]
    have := hσ.lieEnd_smul 0 0
    rwa [zero_smul, zero_smul] at this
  smul_mem' c {a} ha := by
    rw [mem_ofPred_eq] at ha ⊢
    rw [lieEnd_smul, ha]

/-- **The space** `𝔪 = {v : L(σ) v = -v}`. -/
noncomputable def antiFixedSpace : Submodule ℝ E where
  carrier := {v | hσ.lieEnd v = -v}
  add_mem' {a b} ha hb := by
    rw [mem_ofPred_eq] at ha hb ⊢
    rw [lieEnd_add, ha, hb, neg_add]
  zero_mem' := by
    rw [mem_ofPred_eq, neg_zero]
    have := hσ.lieEnd_smul 0 0
    rwa [zero_smul, zero_smul] at this
  smul_mem' c {a} ha := by
    rw [mem_ofPred_eq] at ha ⊢
    rw [lieEnd_smul, ha, smul_neg]

theorem mem_fixedSpace {v : E} : v ∈ hσ.fixedSpace ↔ hσ.lieEnd v = v := Iff.rfl

theorem mem_antiFixedSpace {v : E} : v ∈ hσ.antiFixedSpace ↔ hσ.lieEnd v = -v := Iff.rfl

theorem isClosed_fixedSpace : IsClosed (hσ.fixedSpace : Set E) :=
  isClosed_eq hσ.continuous_lieEnd continuous_id

theorem isClosed_antiFixedSpace : IsClosed (hσ.antiFixedSpace : Set E) :=
  isClosed_eq hσ.continuous_lieEnd continuous_neg

/-- `E = 𝔪 ⊕ 𝔨` for an involution: `v = (v - θ v)/2 + (v + θ v)/2`. -/
theorem isCompl_fixedSpace (hinv : ∀ g, σ (σ g) = g) :
    IsCompl hσ.antiFixedSpace hσ.fixedSpace := by
  refine ⟨Submodule.disjoint_def.2 fun x hx hx' ↦ ?_, codisjoint_iff.2
    ((Submodule.eq_top_iff').2 fun x ↦ ?_)⟩
  · rw [mem_antiFixedSpace] at hx
    rw [mem_fixedSpace] at hx'
    have h : x = -x := hx'.symm.trans hx
    exact (smul_eq_zero.1 ((two_smul ℝ x).trans (eq_neg_iff_add_eq_zero.1 h))).resolve_left
      two_ne_zero
  · refine Submodule.mem_sup.2 ⟨(2⁻¹ : ℝ) • (x - hσ.lieEnd x), ?_,
      (2⁻¹ : ℝ) • (x + hσ.lieEnd x), ?_, ?_⟩
    · rw [mem_antiFixedSpace, lieEnd_smul, lieEnd_sub, hσ.lieEnd_lieEnd hinv, ← smul_neg,
        neg_sub]
    · rw [mem_fixedSpace, lieEnd_smul, lieEnd_add, hσ.lieEnd_lieEnd hinv, add_comm]
    · rw [← smul_add, sub_add_add_cancel, ← two_smul ℝ x, smul_smul]
      norm_num

/-- **`E = 𝔪 ⊕ 𝔨` topologically**, for an involution of a Banach–Lie group. -/
theorem isTopCompl_fixedSpace [CompleteSpace E] (hinv : ∀ g, σ (σ g) = g) :
    Submodule.IsTopCompl hσ.antiFixedSpace hσ.fixedSpace :=
  Submodule.IsCompl.isTopCompl_of_isClosed (hσ.isCompl_fixedSpace hinv)
    hσ.isClosed_antiFixedSpace hσ.isClosed_fixedSpace

end IsHom

variable [CompleteSpace E] {exp : E → G}

/-- **The fixed point subgroup of an involution of a Banach–Lie group is a split Lie
subgroup**, with Lie algebra `𝔨 = {v : L(σ) v = v}` and complement `𝔪 = {v : L(σ) v = -v}`.
Hence `G / G^σ` is a manifold modeled on `𝔪`. -/
theorem isSplitLieSubgroup_eqLocus (hexp : IsExp E exp) (hσ : IsHom E E σ)
    (hinv : ∀ g, σ (σ g) = g) :
    IsSplitLieSubgroup exp (σ.eqLocus (MonoidHom.id G)) hσ.fixedSpace hσ.antiFixedSpace := by
  have hnat : ∀ v : E, σ (exp v) = exp (hσ.lieEnd v) := fun v ↦ hexp.map_hom hexp hσ v
  obtain ⟨ψ, h0ψ, hψU, hψf⟩ := hexp.exists_openPartialHomeomorph
  have h00 : hσ.lieEnd 0 = 0 := by
    have := hσ.lieEnd_smul 0 0
    rwa [zero_smul, zero_smul] at this
  refine IsSplitLieSubgroup.of_log hexp (hσ.isTopCompl_fixedSpace hinv) (fun y hy ↦ ?_)
    (U := ψ.source ∩ hσ.lieEnd ⁻¹' ψ.source) ?_ fun v hv hvK ↦ ?_
  · change σ (exp y) = exp y
    rw [hnat, (hσ.mem_fixedSpace).1 hy]
  · refine inter_mem (ψ.open_source.mem_nhds h0ψ)
      (hσ.continuous_lieEnd.continuousAt.preimage_mem_nhds ?_)
    rw [h00]
    exact ψ.open_source.mem_nhds h0ψ
  · have hvK' : σ (exp v) = exp v := hvK
    rw [hnat] at hvK'
    have e : ψ (hσ.lieEnd v) = ψ v := by rw [hψf]; exact congrArg _ hvK'
    exact ψ.injOn hv.2 hv.1 e

/-- **The centralizer of a symmetry `s`, `s² = 1`, of a Banach–Lie group is a split Lie
subgroup**, with Lie algebra `{v : Ad(s) v = v}` and complement `{v : Ad(s) v = -v}`. Hence the
conjugacy class `G / Z(s)` of `s` is a manifold. -/
theorem isSplitLieSubgroup_centralizer (hexp : IsExp E exp) {s : G} (hs : s * s = 1) :
    IsSplitLieSubgroup exp (Subgroup.centralizer {s}) (isHom_conjHom E s).fixedSpace
      (isHom_conjHom E s).antiFixedSpace := by
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have hinv : ∀ g, conjHom s (conjHom s g) = g := fun g ↦ by
    simp only [conjHom_apply, hsinv]
    calc s * (s * g * s) * s = (s * s) * g * (s * s) := by group
      _ = g := by rw [hs, one_mul, mul_one]
  have hK : Subgroup.centralizer {s} = (conjHom s).eqLocus (MonoidHom.id G) := by
    ext g
    rw [Subgroup.mem_centralizer_iff]
    change (∀ h ∈ ({s} : Set G), h * g = g * h) ↔ s * g * s⁻¹ = g
    rw [mul_inv_eq_iff_eq_mul]
    exact ⟨fun h ↦ h s rfl, fun h k hk ↦ by rw [mem_singleton_iff.1 hk]; exact h⟩
  rw [hK]
  exact isSplitLieSubgroup_eqLocus hexp (isHom_conjHom E s) hinv

end LocallyConvex.LieGroups.MBLieGroup
