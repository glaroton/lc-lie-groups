/-
Copyright (c) 2026 glaroton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glaroton
-/
module

public import LocallyConvexLieGroups.Metric.QuotientSection
public import LocallyConvexLieGroups.Regular.Hom

/-!
# The quotient metric of a morphism of Lie groups with local sections

Let `φ : G → H` be a morphism of Lie groups with `C¹` local sections
(`MBLieGroup.HasLocalSections`), for instance the projection of a semidirect product
`N ⋊ H → H`. Then `H` is the homogeneous space `G / ker φ`, in general for a subgroup that is
not discrete, and all the hypotheses of [Lar19, Section 3] hold with `K = ker φ` and
`𝔨 = ker L(φ)`:

* `φ` is a homogeneous projection ([Lar19, Definition 3.1]);
* its differential is a quotient by `g 𝔨` ([Lar19, Lemma 3.16]), so the quotient metric exists
  ([Lar19, Definition 3.17]);
* the quotient metric is the left invariant metric of `H` of the seminorm
  `ν̃(L(φ) v) = inf {ν(v - z) : z ∈ ker L(φ)}`, and for an `Ad(ker φ)`-invariant `ν`
  ([Lar19, Theorem 3.26(2)])

  `d_ν̃(φ g, φ h) = inf {d_ν(g, h k) : k ∈ ker φ}`.

## Main definitions

* `MBLieGroup.IsHom.lieKer hφ`: the subspace `ker L(φ)` of the model `E` of `G`.
* `MBLieGroup.IsHom.quotSeminormHom`: the seminorm `ν̃` on the model of `H`.

## Main results

* `MBLieGroup.IsHom.tangentMap_one`, `MBLieGroup.IsHom.leftTriv_tangentMap`:
  `φ_*(1, v) = (1, L(φ) v)` and `φ(g)⁻¹ φ_* ġ = L(φ)(g⁻¹ ġ)`.
* `MBLieGroup.IsHom.isAdStable_lieKer`: `Ad(k) ker L(φ) ⊆ ker L(φ)` for `k ∈ ker φ`.
* `MBLieGroup.IsHom.exp_mem_ker`: `exp(ker L(φ)) ⊆ ker φ`.
* `MBLieGroup.IsHom.isHomogeneousProjection`, `MBLieGroup.IsHom.hasQuotientDifferential`.
* `MBLieGroup.IsHom.quotSeminormHom_lieHom`: `ν̃(L(φ) v) = q(v)`.
* `MBLieGroup.IsHom.isQuotientField_leftFinsler`: the left invariant metric of `ν̃` is the
  quotient metric.
* `MBLieGroup.IsHom.dist_eq_pathDist`, `MBLieGroup.IsHom.dist_eq_iInf_dist`: the distance.
* `MBLieGroup.hasLocalSections_of_rightInverse`: a global `C¹` right inverse gives local
  sections.

## Infinite-dimensional subtleties

* Local sections are a hypothesis: a surjective morphism of Banach–Lie groups need not have
  them, since `ker L(φ)` need not be complemented.
* `ker φ` need not be a Lie subgroup in any sense: only `Ad`-stability of `ker L(φ)` and
  `exp(ker L(φ)) ⊆ ker φ` are used, and both are proved.
* The exponential map is needed only for the formula with the infimum over `ker φ`.

## References

* [G. Larotonda, *Metric geometry of infinite-dimensional Lie groups and their homogeneous
  spaces*][Lar19]
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology ENNReal
open LocallyConvex.Analysis LocallyConvex.Manifolds

namespace LocallyConvex.LieGroups.MBLieGroup

universe u

variable {E F : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [MBLieGroup E G]
  {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H] [MBLieGroup F H]
  {φ : G →* H}

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F] [Group G]
  [MBLieGroup E G] in
/-- A global `C¹` right inverse gives local sections. -/
theorem hasLocalSections_of_rightInverse {M : Type*} [TopologicalSpace M] [ChartedSpace F M]
    {pr : G → M} {σ : M → G} (hσ : ContMDiffMB F E 1 σ) (h : ∀ y, pr (σ y) = y) :
    HasLocalSections E F pr :=
  fun x ↦ ⟨univ, isOpen_univ, mem_univ x, σ, hσ, fun y _ ↦ h y⟩

namespace IsHom

variable (hφ : IsHom E F φ)

/-- `L(φ)` on the model spaces. -/
noncomputable def lieMap (v : E) : F := LieAlg.toModel (hφ.lieHom (LieAlg.toModel.symm v))

theorem lieMap_add (v w : E) : hφ.lieMap (v + w) = hφ.lieMap v + hφ.lieMap w := by
  simp only [lieMap, map_add]

theorem lieMap_smul (c : ℝ) (v : E) : hφ.lieMap (c • v) = c • hφ.lieMap v := by
  simp only [lieMap, map_smul]

theorem lieMap_sub (v w : E) : hφ.lieMap (v - w) = hφ.lieMap v - hφ.lieMap w := by
  simp only [lieMap, map_sub]

/-- **The kernel of `L(φ)`**, a subspace of the model of `G`. -/
noncomputable def lieKer : Submodule ℝ E where
  carrier := {v | hφ.lieMap v = 0}
  add_mem' {a b} ha hb := by
    rw [mem_ofPred_eq] at ha hb ⊢
    rw [lieMap_add, ha, hb, add_zero]
  zero_mem' := by
    rw [mem_ofPred_eq]
    have := hφ.lieMap_smul 0 0
    rwa [zero_smul, zero_smul] at this
  smul_mem' c {a} ha := by
    rw [mem_ofPred_eq] at ha ⊢
    rw [lieMap_smul, ha, smul_zero]

theorem mem_lieKer {v : E} : v ∈ hφ.lieKer ↔ hφ.lieMap v = 0 := Iff.rfl

/-- **`φ_*(1, v) = (1, L(φ) v)`**. -/
theorem tangentMap_one (v : E) :
    tangentMap E F φ (⟨1, v⟩ : TangentBundle E G) = ⟨1, hφ.lieMap v⟩ := by
  have key : ∀ a : H, a = 1 →
      (⟨a, (dMB (chartAt F a ∘ φ ∘ (chartAt E (1 : G)).symm) (chartAt E (1 : G) 1, v) : F)⟩ :
        TangentBundle F H) = ⟨1, hφ.lieMap v⟩ := by
    rintro a rfl
    rfl
  exact key (φ 1) (map_one φ)

/-- **`φ(g)⁻¹ φ_* ġ = L(φ)(g⁻¹ ġ)`**: `φ_*` in the left trivializations. -/
theorem leftTriv_tangentMap (p : TangentBundle E G) :
    leftTriv F (tangentMap E F φ p) = hφ.lieMap (leftTriv E p) := by
  have h1 := tangentMap_comp (hφ 1) (smoothMBM_mul_left (E := E) p.proj⁻¹ 1) p
  have h2 := tangentMap_comp (smoothMBM_mul_left (E := F) (φ p.proj)⁻¹ 1) (hφ 1) p
  have e : (⇑φ ∘ fun x : G ↦ p.proj⁻¹ * x) = (fun y : H ↦ (φ p.proj)⁻¹ * y) ∘ ⇑φ := by
    funext x
    simp [map_mul, map_inv]
  rw [e, ← h2, tangentMap_inv_mul, hφ.tangentMap_one] at h1
  have h3 := tangentMap_inv_mul (E := F) (tangentMap E F φ p)
  exact (TotalSpace.mk_inj.mp (h1.trans h3)).symm

/-- **`Ad(k) ker L(φ) ⊆ ker L(φ)`** for `k ∈ ker φ` (cf. [Lar19, Remark 3.15]). -/
theorem isAdStable_lieKer : IsAdStable φ.ker hφ.lieKer := by
  intro k hk z hz
  rw [mem_lieKer] at hz ⊢
  have hc : φ.comp (conjHom k) = φ := by
    ext x
    have hk1 : φ k = 1 := hk
    change φ (k * x * k⁻¹) = φ x
    rw [map_mul, map_mul, map_inv, hk1, one_mul, inv_one, mul_one]
  have e1 := IsHom.lieHom_congr hc (hφ.comp (isHom_conjHom E k)) hφ
  clear hc
  replace e1 := (IsHom.lieHom_comp (isHom_conjHom E k) hφ).symm.trans e1
  have e2 := congrArg (fun L : LieAlg E G →ₗ⁅ℝ⁆ LieAlg F H ↦ L (LieAlg.toModel.symm z)) e1
  exact (congrArg LieAlg.toModel e2).trans hz

/-- **`exp(ker L(φ)) ⊆ ker φ`** (cf. [Lar19, Remark 3.5(3)]). -/
theorem exp_mem_ker {exp : E → G} (hexp : IsExp E exp) {z : E} (hz : z ∈ hφ.lieKer) :
    exp z ∈ φ.ker := by
  have hP : ∀ t : ℝ, HasLogDerivAt F (fun s : ℝ ↦ φ (exp (s • z))) 0 t := fun t ↦ by
    have h := (hexp.hasLogDerivAt_smul z t).map hφ
    have e : dMB (IsHom.localRep (E := E) (F := F) φ) (chartAt E (1 : G) 1, z) = 0 := hz
    rwa [e] at h
  have h := eq_of_hasLogDerivAt_zero hP 1 0
  simp only [one_smul, zero_smul, hexp.exp_zero, map_one] at h
  exact h

/-- **A morphism of Lie groups with local sections is a homogeneous projection**, with
`K = ker φ` ([Lar19, Definition 3.1]). -/
theorem isHomogeneousProjection (hφ : IsHom E F φ) (hsec : HasLocalSections E F φ) :
    IsHomogeneousProjection E F φ.ker φ :=
  isHomogeneousProjection_of_sections (hφ 1)
    (fun g h ↦ by rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]) hsec

/-- **The differential of a morphism with local sections is a quotient by `g ker L(φ)`**
([Lar19, Lemma 3.16]). -/
theorem hasQuotientDifferential (hsec : HasLocalSections E F φ) :
    HasQuotientDifferential E F hφ.lieKer φ :=
  hasQuotientDifferential_of_sections (hφ.isHomogeneousProjection hsec) hsec fun p q _ h ↦ by
    rw [mem_lieKer, lieMap_sub, ← hφ.leftTriv_tangentMap, ← hφ.leftTriv_tangentMap, h, sub_self]

variable {ν : FinslerSeminorm E}

/-- **The quotient seminorm on the model of `H`**: `ν̃(L(φ) v) = inf {ν(v - z) : L(φ) z = 0}`. -/
noncomputable def quotSeminormHom (hsec : HasLocalSections E F φ)
    (hν : IsAdInvariantOn φ.ker ν) : FinslerSeminorm F :=
  (quotientField (hφ.isHomogeneousProjection hsec) (hφ.hasQuotientDifferential hsec) hν
    hφ.isAdStable_lieKer).fiber 1

/-- **`ν̃(L(φ) v) = q(v)`**, the quotient seminorm of `ν` by `ker L(φ)`. -/
theorem quotSeminormHom_lieMap (hsec : HasLocalSections E F φ) (hν : IsAdInvariantOn φ.ker ν)
    (v : E) : hφ.quotSeminormHom hsec hν (hφ.lieMap v) = quotSeminorm ν hφ.lieKer v := by
  have h := isQuotientField_quotientField (hφ.isHomogeneousProjection hsec)
    (hφ.hasQuotientDifferential hsec) hν hφ.isAdStable_lieKer (⟨1, v⟩ : TangentBundle E G)
  rw [hφ.tangentMap_one, leftTriv_one] at h
  exact h

/-- **The left invariant metric of `ν̃` on `H` is the quotient metric** of `ν`
([Lar19, Definition 3.17]). -/
theorem isQuotientField_leftFinsler (hsec : HasLocalSections E F φ)
    (hν : IsAdInvariantOn φ.ker ν) :
    IsQuotientField ν hφ.lieKer φ
      (leftFinsler (G := H)
        (hφ.quotSeminormHom hsec hν)).toFinslerLengthStructure.toFinslerSeminormField := by
  intro p
  change hφ.quotSeminormHom hsec hν (leftTriv F (tangentMap E F φ p)) = _
  rw [hφ.leftTriv_tangentMap, hφ.quotSeminormHom_lieMap]

/-- **[Lar19, Theorem 3.26(1)] for a morphism with local sections**: the distance in `H` of
the left invariant metric of `ν̃` is the distance `d_M` of `G / ker φ`. -/
theorem dist_eq_pathDist (hsec : HasLocalSections E F φ) (hν : IsAdInvariantOn φ.ker ν)
    (g h : G) :
    (leftFinsler (G := H) (hφ.quotSeminormHom hsec hν)).dist (φ g) (φ h) =
      pathDist ν hφ.lieKer φ.ker (g : G ⧸ φ.ker) (h : G ⧸ φ.ker) :=
  MBLieGroup.dist_eq_pathDist (hφ.isHomogeneousProjection hsec)
    (hφ.isQuotientField_leftFinsler hsec hν) hν hφ.isAdStable_lieKer g h

/-- **[Lar19, Theorem 3.26(2)] for a morphism with local sections**:
`d_ν̃(φ g, φ h) = inf {d_ν(g, h k) : k ∈ ker φ}`. -/
theorem dist_eq_iInf_dist {exp : E → G} (hexp : IsExp E exp) (hsec : HasLocalSections E F φ)
    (hν : IsAdInvariantOn φ.ker ν) (g h : G) :
    (leftFinsler (G := H) (hφ.quotSeminormHom hsec hν)).dist (φ g) (φ h) =
      ⨅ k : φ.ker, (leftFinsler ν).dist g (h * k) :=
  MBLieGroup.dist_eq_iInf_dist hexp (hφ.isHomogeneousProjection hsec)
    (hφ.isQuotientField_leftFinsler hsec hν) hν hφ.isAdStable_lieKer
    (fun _ hz ↦ hφ.exp_mem_ker hexp hz) g h

end IsHom

end LocallyConvex.LieGroups.MBLieGroup
