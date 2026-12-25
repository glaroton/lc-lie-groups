/-
Prints the axioms used by the main theorems of LocallyConvex.LieGroups.
Run with `lake env lean scripts/Axioms.lean`; every line should read
`[propext, Classical.choice, Quot.sound]` (the standard axioms of Lean and Mathlib).
-/
import LocallyConvexLieGroups

open LocallyConvex.LieGroups LocallyConvex.Manifolds

-- Lie groups (`LieGroup/Basic.lean`)
#print axioms MBLieGroup.smoothMBM_mul_left
#print axioms MBLieGroup.smoothMBM_mul_right
#print axioms MBLieGroup.smoothMBM_conj
#print axioms MBLieGroup.isTopologicalGroup
#print axioms MBLieGroup.t2Space
#print axioms MBLieGroup.IsHom.comp
-- The group `Diff(K)` (`Diffeomorphism/Basic.lean`)
#print axioms smooth_inv
#print axioms isVaryingLieGroup_diffeos
#print axioms Diffeo.instMBLieGroup
-- Lie groups from atlases with varying models (`LieGroup/OfVaryingAtlas.lean`)
#print axioms IsVaryingLieGroup.hasGroupoid
#print axioms IsVaryingLieGroup.mbLieGroup
-- The Lie algebra (`LieAlgebra/Local.lean`, `LieAlgebra/Basic.lean`)
#print axioms LocalGroupLaw.bracket_jacobi
#print axioms LocalGroupLaw.continuous_bracket
#print axioms LocalGroupLaw.dMB_bracket_of_hom
#print axioms LocalGroupLaw.bracket_eq_zero_of_comm
#print axioms MBLieGroup.LieAlg.instLieRing
#print axioms MBLieGroup.LieAlg.instLieAlgebraReal
#print axioms MBLieGroup.LieAlg.continuous_lie
#print axioms MBLieGroup.LieAlg.lie_eq_zero_of_comm
#print axioms MBLieGroup.IsHom.lieHom
#print axioms MBLieGroup.IsHom.continuous_lieHom
#print axioms MBLieGroup.IsHom.lieHom_comp
-- The Lie algebra of `Diff(K)` (`Diffeomorphism/LieAlgebra.lean`)
#print axioms LocalGroupLaw.clm_dMB_xl
#print axioms Diffeo.law_mul_apply
#print axioms Diffeo.evalAt_dMB_xl
#print axioms Diffeo.evalAt_lie
#print axioms Diffeo.toField_lie
-- Regularity of `Diff(K)` (`Diffeomorphism/ParamODE.lean` … `Diffeomorphism/Regular.lean`)
#print axioms ParamODE.smoothMBOn_sol
#print axioms ParamODE.hasDerivWithinAt_sol
#print axioms Diffeo.smoothMBOn_rep
#print axioms Diffeo.rep_transition
#print axioms Diffeo.IsIntCurve.eqOn
#print axioms Diffeo.flowCurve_eq_local
#print axioms Diffeo.flowCurve_shiftField
#print axioms Diffeo.smooth_flowOne
#print axioms Diffeo.dMB_Ψ
#print axioms Diffeo.isEvolOn_flow
#print axioms Diffeo.isC0Regular
#print axioms Diffeo.isHom_idHom
#print axioms Diffeo.isC0Regular'
#print axioms MBLieGroup.isEvolOn_of_flow
#print axioms MBLieGroup.isC0Regular_of_nhds_isEvolOn
-- Left invariant vector fields (`LieAlgebra/LeftInvariant.lean`)
#print axioms MBLieGroup.lieBracket_leftField
#print axioms MBLieGroup.lieBracket_leftField_one
#print axioms MBLieGroup.tangentMap_leftField
-- Taylor expansions (`LieAlgebra/Taylor.lean`)
#print axioms LocalGroupLaw.dMB_dMB_mul_one
#print axioms LocalGroupLaw.bracket_eq_b2_sub_b2
#print axioms LocalGroupLaw.LocalInverse.dMB_dMB_inv_one
#print axioms LocalGroupLaw.LocalInverse.dMB_dMB_conj_one
#print axioms LocalGroupLaw.LocalInverse.dMB_dMB_commutator_one
#print axioms MBLieGroup.LieAlg.dMB_dMB_commutator
-- Unit groups of continuous inverse algebras (`LieGroup/Units.lean`)
#print axioms UnitGroup.instMBLieGroup
#print axioms sliceChartedSpace_hasGroupoid
#print axioms smoothMBM_val_slice
#print axioms contMDiffMBOn_of_val_slice
#print axioms UnitaryGroup.isSliceChart_chart
#print axioms UnitaryGroup.instMBLieGroup
#print axioms UnitaryGroup.mbLieGroup_clm
#print axioms UnitaryGroup.isExp_exp
#print axioms UnitaryGroup.coe_dexp
#print axioms UnitaryGroup.norm_le_dexp
#print axioms UnitaryGroup.coe_Ad
#print axioms UnitaryGroup.exists_hasFDerivAt_chart_exp
#print axioms UnitaryGroup.contDiffMBOn_log_comp
#print axioms UnitaryGroup.isExpBall
#print axioms UnitaryGroup.isAdInvariant
#print axioms UnitaryGroup.dist_one_exp
#print axioms UnitaryGroup.ballTwo_eq
#print axioms UnitaryGroup.val_apply_mem_unitary
#print axioms UnitaryGroup.val_exp_apply
#print axioms UnitaryGroup.norm_eq_iSup
#print axioms UnitaryGroup.existsUnique_exp_eq_of_forall_norm_lt
#print axioms MBLieGroup.IsExpBall.of_le
#print axioms UnitaryGroup.isExpBall_of_le
#print axioms UnitaryGroup.dist_one_exp_of_le
#print axioms quasiLaw_bracket
#print axioms UnitGroup.lie_eq
-- Vector groups and products (`LieGroup/Vector.lean`, `LieGroup/Prod.lean`)
#print axioms VectorGroup.instMBLieGroup
#print axioms VectorGroup.lie_eq_zero
#print axioms MBLieGroup.instProd
#print axioms LocalGroupLaw.bracket_prod
#print axioms MBLieGroup.LieAlg.prodEquiv
-- Open subgroups and `Diff⁺(S¹)` (`LieGroup/OpenSubgroup.lean`, `Diffeomorphism/Circle.lean`)
#print axioms OpenSubgroup.instMBLieGroup
#print axioms OpenSubgroup.lieEquiv
#print axioms MBLieGroup.identityComponent
#print axioms DiffPlusCircle.toField_lie
-- The universal cover of `Diff⁺(S¹)` (`CircleCover/Periodic.lean`, `CircleCover/Group.lean`)
#print axioms CInfPer.smoothMBOn_precomp
#print axioms CInfPer.hasDirDerivAt_precomp
#print axioms CircleCover.coverLaw_bracket
#print axioms CircleCover.contDiffMBOn_G
#print axioms CircleCover.smoothMBOn_η
#print axioms CircleCover.CoverGroup.instMBLieGroup
#print axioms CircleCover.CoverGroup.lie_eq
#print axioms CircleCover.smoothMBOn_flow
#print axioms CircleCover.isExp_exp
#print axioms CircleCover.isC0Regular
#print axioms MBLieGroup.IsC0Regular.isRegular
#print axioms MBLieGroup.IsCkRegular.mono
#print axioms CircleCover.isRegular
#print axioms MBLieGroup.IsC0Regular.of_hom_of_rightInverse
#print axioms IsVaryingLieGroup.smoothMBM_of_smooth
#print axioms CircleCover.rotU_relAng
#print axioms CircleCover.isHom_coverHom
#print axioms CircleCover.coverHom_rho
#print axioms CircleCover.isC0Regular_diffCircle
#print axioms CircleCover.isC0Regular_diffPlusCircle
#print axioms CircleCover.isRegular_diffCircle
#print axioms CircleCover.isRegular_diffPlusCircle
#print axioms CircleCover.ker_coverHom
#print axioms CircleCover.kerEquivInt
#print axioms CircleCover.ker_coverHom_le_center
#print axioms CircleCover.coverHom_eq_iff
#print axioms CircleCover.range_coverHom
#print axioms CircleCover.isOpenMap_coverHom
#print axioms CircleCover.quotientEquiv
#print axioms CircleCover.isHom_quotientMulEquiv
#print axioms CircleCover.isHom_quotientMulEquiv_symm
#print axioms IsSmoothQuotientMap.mbManifold
#print axioms IsSmoothQuotientMap.contMDiffMBOn_of_lift
#print axioms IsSmoothQuotientMap.contMDiffMB_of_comp
#print axioms MBLieGroup.isSmoothQuotientMap_mk
#print axioms MBLieGroup.instMBLieGroupQuotient
#print axioms MBLieGroup.isHom_mk
#print axioms MBLieGroup.exists_smooth_local_inverse
#print axioms MBLieGroup.smoothMBM_symm_of_local
#print axioms VectorGroup.isCkRegular
#print axioms VectorGroup.isRegular_of_mackeyComplete
#print axioms MackeyConverse.mackeyComplete_of_integratesSmooth
#print axioms VectorGroup.isCkRegular_iff
#print axioms VectorGroup.isRegular_iff
#print axioms MBLieGroup.logDeriv_maurerCartan
#print axioms MBLieGroup.eq_zero_of_hasDirDerivAt_bracket
#print axioms MBLieGroup.exists_logDeriv_eq
#print axioms MBLieGroup.isCoveringMap_proj
#print axioms MBLieGroup.exists_logDeriv_eq_of_simplyConnected
#print axioms MBLieGroup.PrimSystem.exists_prim_univ
#print axioms MBLieGroup.PrimSystem.eqOn_univ
#print axioms MBLieGroup.logDeriv_comp
#print axioms MBLieGroup.isLogPrimitiveM_comp
#print axioms MBLieGroup.IsLogPrimitiveM.comp_symm
#print axioms MBLieGroup.isMaurerCartan_of_logDeriv
#print axioms MBLieGroup.exists_logDeriv_eq_of_simplyConnected_manifold
#print axioms MBLieGroup.eq_of_logDeriv_eq
#print axioms MBLieGroup.PrimSystem.per
#print axioms MBLieGroup.PrimSystem.exists_prim_univ_iff_per_eq_one
#print axioms MBLieGroup.perForm
#print axioms MBLieGroup.exists_logDeriv_eq_iff_perForm_eq_one
#print axioms MBLieGroup.IsLogPrimitiveM.hasLogDerivAt_comp
#print axioms MBLieGroup.perForm_eq_evol
#print axioms MBLieGroup.isRegular_of_completeSpace
-- Exponential functions (`Exponential/Basic.lean`)
#print axioms MBLieGroup.IsExp.exp_neg
#print axioms MBLieGroup.IsExp.toIdentityComponent
#print axioms MBLieGroup.IsExp.prod
#print axioms VectorGroup.isExp
#print axioms UnitGroup.isExp_exp
#print axioms MBLieGroup.IsOneParam.eq
#print axioms MBLieGroup.IsExp.unique
#print axioms MBLieGroup.IsExp.map_hom
-- Morphisms of connected Lie groups (`LieAlgebra/Morphisms.lean`)
#print axioms MBLieGroup.IsHom.eventuallyEq_of_lieHom_eq
#print axioms MBLieGroup.IsHom.eq_of_lieHom_eq
-- The adjoint representation (`LieAlgebra/Adjoint.lean`)
#print axioms MBLieGroup.Ad_mul
#print axioms MBLieGroup.Ad_eq_id_iff
#print axioms UnitGroup.Ad_apply
#print axioms MBLieGroup.dMB_Ad
#print axioms MBLieGroup.comm_iff_lie_eq_zero
#print axioms MBLieGroup.smoothMBM_AdAction
-- Semidirect products (`LieGroup/Semidirect.lean`)
#print axioms SDProd.mbLieGroup
#print axioms MBLieGroup.isSmoothAction_AdMulAut
#print axioms LocalGroupLaw.bracket_semidirect
#print axioms SDProd.bracket_eq
#print axioms MBLieGroup.TangentGroup.bracket_eq
#print axioms AffineGroup.bracket_eq
-- Regular Lie groups (`Regular/`)
#print axioms MBLieGroup.eq_of_hasLogDerivAt
#print axioms MBLieGroup.IsC0Regular.isExp
#print axioms MBLieGroup.isC0Regular_of_nhds
#print axioms MBLieGroup.isC0Regular_iff
#print axioms UnitGroup.isC0Regular
#print axioms MBLieGroup.isC0Regular_of_completeSpace
#print axioms MBLieGroup.IsC0Regular.of_hom
#print axioms MBLieGroup.IsC0Regular.of_localDiffeo
#print axioms MBLieGroup.isC0Regular_openSubgroup_iff
#print axioms MBLieGroup.isC0Regular_identityComponent_iff
#print axioms VectorGroup.isC0Regular
-- Invariant Finsler metrics (`Metric/LeftInvariant.lean`, `Metric/Uniform.lean`)
#print axioms MBLieGroup.continuous_leftTriv
#print axioms MBLieGroup.leftFinsler
#print axioms MBLieGroup.dist_mul_left
#print axioms MBLieGroup.eq_leftFinsler
#print axioms MBLieGroup.leftFinsler_isNondegenerate_iff
#print axioms MBLieGroup.leftFinsler_isReversible_iff
#print axioms MBLieGroup.leftTriv_tangentMap_mul_right
#print axioms MBLieGroup.dist_mul_right
#print axioms MBLieGroup.tendsto_dist_mul
#print axioms MBLieGroup.tendsto_dist_inv
-- The product rule and the derivative of `exp` (`Regular/ProductRule.lean`,
-- `Exponential/Derivative.lean`)
#print axioms MBLieGroup.HasLogDerivAt.mul
#print axioms MBLieGroup.IsExp.dexp_eq_leftTriv
#print axioms MBLieGroup.IsExp.dexp_add
#print axioms MBLieGroup.IsExp.hasWeakIntegral_dexp
-- Invariant metrics and `exp` (`Metric/Exponential.lean`)
#print axioms MBLieGroup.leftTriv_velocity
#print axioms MBLieGroup.length_eq_integral
#print axioms MBLieGroup.IsExp.AdAction_exp_self
#print axioms MBLieGroup.IsExp.dexp_le_of_isAdInvariant
#print axioms MBLieGroup.IsExp.dexp_le_of_isRUniform
#print axioms MBLieGroup.IsExp.dist_exp_le_of_isAdInvariant
#print axioms MBLieGroup.IsExp.dist_exp_le_of_isRUniform
#print axioms MBLieGroup.isAdInvariant_iff
-- Bi-invariant metrics (`Metric/BiInvariant.lean`, `Metric/LocalMinimality.lean`)
#print axioms MBLieGroup.hasDirDerivAt_AdAction_one
#print axioms MBLieGroup.IsNorming.apply_lie_eq_zero
#print axioms MBLieGroup.IsExp.apply_AdAction_exp
#print axioms MBLieGroup.IsExp.apply_dexp
#print axioms MBLieGroup.IsExp.hasLogDerivAt_comp
#print axioms MBLieGroup.IsExp.sub_le_length_of_lift
#print axioms MBLieGroup.IsExp.sub_le_length
#print axioms MBLieGroup.IsExpBall.reach_mem
#print axioms MBLieGroup.IsExpBall.length_ge_of_not_mem
#print axioms MBLieGroup.IsExpBall.dist_exp
#print axioms MBLieGroup.IsExpBall.dist_mul_exp
#print axioms MBLieGroup.IsExpBall.of_closure_subset
#print axioms MBLieGroup.IsExpBall.mem_of_dist_lt
#print axioms MBLieGroup.IsExpBall.image_ball_eq
#print axioms MBLieGroup.IsExpBall.closure_subset
-- The Banach case (`Metric/LocalMinimalityBanach.lean`)
#print axioms MBLieGroup.IsExp.norm_sub_le_length_of_lift
#print axioms MBLieGroup.IsExp.curve_limit_of_norm_le
#print axioms MBLieGroup.IsExp.isExpBall_of_norm_le
-- Uniqueness of segments, EMD, short paths (`Metric/Uniqueness.lean`, `Metric/ShortPaths.lean`)
#print axioms MBLieGroup.IsExp.AdAction_exp_of_lieE_eq_zero
#print axioms MBLieGroup.IsExp.exp_add_of_lieE_eq_zero
#print axioms MBLieGroup.IsExpBall.dist_exp_of_le
#print axioms MBLieGroup.IsExpBall.eq_exp_smul_of_short
#print axioms MBLieGroup.IsExpBall.dist_exp_exp_of_lieE_eq_zero
#print axioms MBLieGroup.IsExpBall.log_mul_le
#print axioms MBLieGroup.IsExpBall.apply_logDeriv_start_of_short
#print axioms MBLieGroup.IsExpBall.isNorming_log_of_short
#print axioms MBLieGroup.IsExpBall.apply_deriv_log_of_short
#print axioms MBLieGroup.IsExpBall.apply_logDeriv_of_short
#print axioms MBLieGroup.IsExpBall.length_eq_of_apply_deriv_log
#print axioms MBLieGroup.IsExpBall.length_eq_of_apply_logDeriv
-- Global uniqueness, polygonal paths (`Metric/GlobalUniqueness.lean`)
#print axioms MBLieGroup.forall_mem_Icc_of_local
#print axioms MBLieGroup.dist_eq_of_short
#print axioms MBLieGroup.IsExp.sameRay_of_dist_le
#print axioms MBLieGroup.IsExpBall.exists_eq_exp_smul_of_short
#print axioms MBLieGroup.IsExpBall.exists_eq_exp_div_smul_of_short
#print axioms MBLieGroup.IsExpBall.lieE_eq_zero_of_dist_eq
#print axioms MBLieGroup.IsExpBall.exists_polygonal_of_reach
#print axioms MBLieGroup.IsExpBall.dist_eq_zero_iff
-- Short paths in the Lie algebra, relative minimality (`Metric/RelativeMinimality.lean`)
#print axioms MBLieGroup.tfae_short_of_isNorming
#print axioms MBLieGroup.IsExp.length_exp_comp_eq_of_short
#print axioms MBLieGroup.IsExp.length_exp_comp_le_of_short
#print axioms MBLieGroup.IsExp.seminorm_dexp_eq_of_short
#print axioms MBLieGroup.IsExp.apply_dexp_of_short
#print axioms MBLieGroup.IsExpBall.dist_exp_comp_of_short
#print axioms MBLieGroup.IsExpChart.le_length
#print axioms MBLieGroup.IsExpChart.length_exp_comp_le_of_short
#print axioms MBLieGroup.IsExpChart.exists_exp_of_short
-- The quotient distance (`Metric/QuotientDist.lean`)
#print axioms quotDist
#print axioms IsRightInvariantDist.quotDist_mk_eq_iInf_right
#print axioms IsRightInvariantDist.quotDist_mk_eq_iInf_left
#print axioms IsRightInvariantDist.quotDist_mk_le
#print axioms IsRightInvariantDist.quotDist_triangle
#print axioms IsRightInvariantDist.quotDist_comm
#print axioms IsRightInvariantDist.quotDist_mk_eq_iInf_inv_mul
#print axioms IsRightInvariantDist.quotDist_smul
#print axioms IsRightInvariantDist.eq_of_quotDist_eq_zero
#print axioms IsRightInvariantDist.completeSpace_quotient
#print axioms MBLieGroup.isRightInvariantDist_leftFinsler
-- The quotient seminorm and the two quotient distances (`Metric/QuotientSeminorm.lean`)
#print axioms MBLieGroup.quotSeminorm
#print axioms MBLieGroup.quotSeminorm_le_add
#print axioms MBLieGroup.quotSeminorm_add_mem
#print axioms MBLieGroup.IsAdInvariantOn.dist_mul_right
#print axioms MBLieGroup.IsAdInvariantOn.isRightInvariantDist
#print axioms MBLieGroup.IsAdInvariantOn.quotSeminorm
#print axioms MBLieGroup.dist_quotSeminorm_le
#print axioms MBLieGroup.pathDist_le_coDist
-- Almost isometric lifts and `d_M = ḋ` (`Metric/QuotientLift.lean`)
#print axioms MBLieGroup.hasLogDerivAt_leftTriv_velocity
#print axioms MBLieGroup.exists_mem_dist_le_integral_sub
#print axioms MBLieGroup.exists_mem_dist_le_integral_quotSeminorm
#print axioms MBLieGroup.exists_mem_dist_le_of_reach
#print axioms MBLieGroup.pathDist_eq_coDist
#print axioms MBLieGroup.pathDist_mk
#print axioms MBLieGroup.eq_of_pathDist_eq_zero
#print axioms MBLieGroup.completeSpace_pathDist
#print axioms MBLieGroup.length_quotSeminorm_le
#print axioms MBLieGroup.length_eq_iInf_dist_iff
#print axioms MBLieGroup.ChainLengths.le
#print axioms MBLieGroup.ChainLengths.eq_iInf_dist_iff
#print axioms MBLieGroup.isMinimalVector_of_length_eq
#print axioms MBLieGroup.length_eq_of_subinterval
#print axioms MBLieGroup.isMinimalVector_of_length_eq_iInf_dist
#print axioms MBLieGroup.length_eq_iInf_dist_of_subinterval
-- Tangent vectors of `G ⧸ K` by lifting (`Metric/QuotientTangent.lean`)
#print axioms MBLieGroup.isAdStable_of_hasTangentIn
#print axioms MBLieGroup.sameTangent_equivalence
#print axioms MBLieGroup.SameTangent.mul_left
#print axioms MBLieGroup.SameTangent.quotSeminorm_eq
#print axioms MBLieGroup.sameTangent_mul_curve
#print axioms MBLieGroup.sameTangent_of_mk_eq
#print axioms MBLieGroup.quotSeminorm_velocity_eq_of_mk_eq
#print axioms MBLieGroup.length_quotSeminorm_eq_of_mk_eq
#print axioms MBLieGroup.continuous_quotSeminorm_velocity
#print axioms MBLieGroup.coDist_smul
#print axioms MBLieGroup.pathDist_smul
-- The quotient Finsler metric on a homogeneous manifold (`Metric/QuotientManifold.lean`)
#print axioms MBLieGroup.quotientLengthStructure
#print axioms MBLieGroup.quotientFinslerMetric
#print axioms MBLieGroup.length_comp_eq_length_quotSeminorm
#print axioms MBLieGroup.dist_le_pathDist
#print axioms MBLieGroup.pathDist_le_length
#print axioms MBLieGroup.pathDist_le_of_reach
#print axioms MBLieGroup.dist_eq_pathDist
#print axioms MBLieGroup.dist_eq_iInf_dist
#print axioms MBLieGroup.isHomogeneousProjection_id
#print axioms MBLieGroup.isQuotientField_id
-- The quotient by a discrete subgroup (`Metric/QuotientDiscrete.lean`)
#print axioms LocallyConvex.Manifolds.IsCkCurve.comp_contDiffMBOn
#print axioms LocallyConvex.Manifolds.IsCkCurve.comp_of_mapsTo
#print axioms LocallyConvex.LieGroups.tangentMap_comp_of_eventuallyEq
#print axioms MBLieGroup.exists_lift_mk
#print axioms MBLieGroup.isHomogeneousProjection_mk
#print axioms MBLieGroup.discreteQuotientField
#print axioms MBLieGroup.isQuotientField_mk
#print axioms MBLieGroup.dist_discreteQuotient
-- Continuity of the quotient distance (`Metric/QuotientContinuity.lean`)
#print axioms LocallyConvex.LieGroups.continuous_of_triangle_of_tendsto
#print axioms MBLieGroup.continuous_pathDist_mk
#print axioms MBLieGroup.continuous_dist_of_isOpenMap
#print axioms MBLieGroup.continuous_dist_quotientFinslerMetric
#print axioms MBLieGroup.continuous_dist_discreteQuotient
-- Existence of the quotient metric (`Metric/QuotientField.lean`)
#print axioms MBLieGroup.fiberMap_add
#print axioms MBLieGroup.sameTangent_of_tangentMap_eq
#print axioms MBLieGroup.exists_fiberMap_eq
#print axioms MBLieGroup.quotientField
#print axioms MBLieGroup.isQuotientField_quotientField
#print axioms MBLieGroup.IsQuotientField.eq_of_surjective
#print axioms MBLieGroup.dist_quotientField
-- Projections with local sections (`Metric/QuotientSection.lean`)
#print axioms LocallyConvex.LieGroups.tangentMap_comp_of_eventuallyEq_of_mem
#print axioms MBLieGroup.exists_lift_of_sections
#print axioms MBLieGroup.isHomogeneousProjection_of_sections
#print axioms MBLieGroup.fiberMap_fiberMap_section
#print axioms MBLieGroup.isOpenMap_fiberMap_of_sections
#print axioms MBLieGroup.surjective_tangentMap_of_sections
#print axioms MBLieGroup.hasQuotientDifferential_of_sections
-- Morphisms with local sections (`Metric/QuotientHom.lean`)
#print axioms MBLieGroup.IsHom.tangentMap_one
#print axioms MBLieGroup.IsHom.leftTriv_tangentMap
#print axioms MBLieGroup.IsHom.isAdStable_lieKer
#print axioms MBLieGroup.IsHom.exp_mem_ker
#print axioms MBLieGroup.IsHom.isHomogeneousProjection
#print axioms MBLieGroup.IsHom.hasQuotientDifferential
#print axioms MBLieGroup.IsHom.quotSeminormHom_lieMap
#print axioms MBLieGroup.IsHom.isQuotientField_leftFinsler
#print axioms MBLieGroup.IsHom.dist_eq_pathDist
#print axioms MBLieGroup.IsHom.dist_eq_iInf_dist
-- Semidirect products and products (`Metric/QuotientSemidirect.lean`)
#print axioms LocallyConvex.LieGroups.SDProd.dist_proj
#print axioms LocallyConvex.LieGroups.SDProd.dist_proj_eq_iInf
#print axioms MBLieGroup.dist_fst
#print axioms MBLieGroup.dist_fst_eq_iInf
#print axioms MBLieGroup.dist_tangentGroup_proj
-- Homogeneous spaces from a slice (`LieGroup/HomogeneousSpace.lean`, `Metric/QuotientSlice.lean`)
#print axioms MBLieGroup.IsSlice.quotChart
#print axioms MBLieGroup.IsSlice.smoothMBOn_trans
#print axioms MBLieGroup.IsSlice.instMBManifold
#print axioms MBLieGroup.IsSlice.smoothMBM_proj
#print axioms MBLieGroup.IsSlice.smoothMBMOn_section
#print axioms MBLieGroup.IsSlice.smoothMBM_act
#print axioms MBLieGroup.IsSlice.hasLocalSections
#print axioms MBLieGroup.IsSlice.isHomogeneousProjection
#print axioms MBLieGroup.IsSlice.tangentMap_proj_mul_left
#print axioms MBLieGroup.IsSlice.tangentMap_proj_eq_iff
#print axioms MBLieGroup.IsSlice.hasQuotientDifferential
#print axioms MBLieGroup.IsSlice.tangentMap_proj_Ad
#print axioms MBLieGroup.IsSlice.isAdStable_lieKer
#print axioms MBLieGroup.IsSlice.quotientMetric
#print axioms MBLieGroup.IsSlice.dist_quotientMetric
#print axioms MBLieGroup.IsSlice.dist_quotientMetric_act
#print axioms MBLieGroup.IsSlice.tangentMap_proj_mul_right
#print axioms MBLieGroup.IsSlice.tangentMap_proj_mul_right_of_mem
#print axioms MBLieGroup.IsSlice.act_proj_eq_iff
#print axioms MBLieGroup.IsSlice.tangentMap_orbit_eq_iff
#print axioms MBLieGroup.IsSlice.hasDirDerivAt_proj_exp
#print axioms MBLieGroup.IsSlice.exp_mem_of_mem_lieKer
#print axioms MBLieGroup.IsSlice.dist_quotientMetric_eq_iInf
#print axioms MBLieGroup.IsSlice.continuous_dist_quotientMetric
#print axioms MBLieGroup.IsLocalSlice.isSlice
#print axioms MBLieGroup.IsSlice.isClosed_subgroup
#print axioms MBLieGroup.IsSlice.t2Space
-- Split Lie subgroups of Banach–Lie groups (`LieGroup/SplitSubgroup.lean`,
-- `Metric/QuotientSplit.lean`)
#print axioms MBLieGroup.isSplitLieSubgroup_bot
#print axioms MBLieGroup.IsSplitLieSubgroup.dMB_chart_exp_mul_exp
#print axioms MBLieGroup.IsSplitLieSubgroup.exists_isLocalSlice
#print axioms MBLieGroup.IsSplitLieSubgroup.exists_isSlice
#print axioms MBLieGroup.IsSlice.fiberMap_proj_one
#print axioms MBLieGroup.IsSlice.lieKer_eq
#print axioms MBLieGroup.IsSplitLieSubgroup.exists_isSlice_lieKer
#print axioms MBLieGroup.IsSplitLieSubgroup.isAdStable
-- Fixed points of involutions (`LieGroup/SymmetricSubgroup.lean`, `LieGroup/SymmetryOrbit.lean`)
#print axioms MBLieGroup.IsExp.exists_openPartialHomeomorph
#print axioms MBLieGroup.IsSplitLieSubgroup.of_log
#print axioms MBLieGroup.IsHom.lieEnd_lieEnd
#print axioms MBLieGroup.IsHom.isCompl_fixedSpace
#print axioms MBLieGroup.IsHom.isTopCompl_fixedSpace
#print axioms MBLieGroup.isSplitLieSubgroup_eqLocus
#print axioms MBLieGroup.isSplitLieSubgroup_centralizer
#print axioms UnitGroup.isSplitLieSubgroup_centralizer
#print axioms UnitGroup.mem_fixedSpace_conj
#print axioms UnitGroup.mem_antiFixedSpace_conj
#print axioms UnitaryGroup.isSplitLieSubgroup_centralizer
#print axioms symmetryIntertwiner_self
#print axioms continuousAt_symmetryIntertwiner
#print axioms symmetryIntertwiner_spec
#print axioms UnitaryGroup.exists_conj_eq_of_mem_nhds
#print axioms UnitaryGroup.injective_orbitMap
#print axioms UnitaryGroup.continuous_orbitMap
#print axioms UnitaryGroup.isEmbedding_orbitMap
#print axioms exists_mem_unitary_mul_eq_mul
#print axioms exists_mem_unitary_mul_eq_mul_of_isStarProjection
#print axioms UnitaryGroup.mk_eq_mk_centralizer_iff
#print axioms UnitaryGroup.exists_conj_eq_of_norm_sub_lt
#print axioms MBLieGroup.IsSplitLieSubgroup.exists_isSlice_dist
#print axioms UnitaryGroup.mem_fixedSpace_conj
#print axioms UnitaryGroup.mem_antiFixedSpace_conj
#print axioms MBLieGroup.IsSlice.inv_mul_mem_of_iInf_dist_eq_zero
#print axioms MBLieGroup.IsSlice.eq_of_dist_quotientMetric_eq_zero
#print axioms MBLieGroup.IsExpBall.distControlsNhds
#print axioms MBLieGroup.tangentCoordChange_eq_dMB_mul_left
#print axioms MBLieGroup.isBoundedBelow_leftFinsler
#print axioms MBLieGroup.distControlsNhds_of_norm_le
#print axioms MBLieGroup.IsSplitLieSubgroup.exists_isSlice_dist_separates
#print axioms UnitGroup.distControlsNhds
#print axioms LocallyConvex.Manifolds.FinslerLengthStructure.reach_norm_sub_le
#print axioms MBLieGroup.exists_tendsto_of_cauchy
#print axioms MBLieGroup.completeSpace_dist_of_norm_le
#print axioms MBLieGroup.completeSpace_pathDist_of_norm_le
#print axioms UnitGroup.completeSpace_quotient
#print axioms MBLieGroup.IsMinimalVector.length_exp_eq
#print axioms MBLieGroup.IsHom.isMinimalVector_of_mem_antiFixedSpace
#print axioms MBLieGroup.IsHom.length_exp_eq_of_mem_antiFixedSpace
#print axioms UnitaryGroup.isMinimalVector_of_mem_antiFixedSpace
#print axioms UnitGroup.isHom_starInv
#print axioms UnitGroup.lieEnd_starInv
#print axioms UnitGroup.isSplitLieSubgroup_unitary
#print axioms UnitGroup.isAdInvariantOn_unitary
#print axioms UnitGroup.isMinimalVector_of_isSelfAdjoint
#print axioms UnitGroup.quotSeminorm_skewAdjoint
#print axioms UnitGroup.exists_isSlice_unitary
#print axioms UnitGroup.inv_mul_mem_eqLocus_starInv_iff
#print axioms UnitGroup.mk_eq_mk_iff
#print axioms UnitGroup.exists_val_mul_star_eq
#print axioms UnitGroup.injective_coneMap
#print axioms UnitGroup.continuous_coneMap
#print axioms UnitGroup.exists_val_eq_sqrt
#print axioms UnitGroup.isEmbedding_coneMap
#print axioms UnitaryGroup.distControlsNhds
#print axioms UnitaryGroup.exists_isSlice_centralizer
#print axioms UnitaryGroup.norm_val_sub_val_le
#print axioms UnitaryGroup.completeSpace_dist
#print axioms UnitaryGroup.completeSpace_orbit
-- Equality cases, null elements, small subgroups (`Metric/Rigidity.lean`)
#print axioms MBLieGroup.nullSubgroup
#print axioms MBLieGroup.isClosed_nullSubgroup
#print axioms MBLieGroup.nullSubgroup_normal
#print axioms MBLieGroup.dist_eq_zero_iff_inv_mul_mem
#print axioms MBLieGroup.IsExp.hasLogDerivAt_exp_smul
#print axioms MBLieGroup.IsExpBall.coe_nullSubgroup
#print axioms MBLieGroup.IsExpBall.dist_exp_exp_eq_iff
#print axioms MBLieGroup.IsExp.dist_exp_smul_exp_smul
#print axioms MBLieGroup.IsExpBall.eq_exp_of_short_of_exposed
#print axioms MBLieGroup.IsExpChart.eq_bot_of_subset
#print axioms MBLieGroup.IsExpChart.exists_noSmallSubgroups
-- The null subgroup as a Lie subgroup (`Metric/NullSubgroup.lean`)
#print axioms trans_mem_maximalAtlas
#print axioms LocallyConvex.Manifolds.IsEmbeddedSubmanifold.contMDiffMBOn_of_coe
#print axioms MBLieGroup.nullSpace
#print axioms MBLieGroup.Ad_mem_nullSpace
#print axioms MBLieGroup.IsExpBall.mem_nullSubgroup_iff
#print axioms MBLieGroup.IsExpBall.mul_mem_ball
#print axioms MBLieGroup.IsExpBall.log_mul_null
#print axioms MBLieGroup.IsExpBall.image_ball_inter
#print axioms MBLieGroup.IsExpBall.forall_exp_smul_mem_iff
#print axioms MBLieGroup.IsExpBall.isEmbeddedSubmanifold_nullSubgroup
#print axioms MBLieGroup.IsExpBall.mbLieGroup_nullSubgroup
#print axioms MBLieGroup.IsExpBall.isHom_subtype_nullSubgroup
#print axioms MBLieGroup.IsExp.inv_exp_mul_exp_mem
#print axioms MBLieGroup.IsExpBall.sub_mem_nullSpace_iff
-- The quotient Lie group `G/K_μ` (`Metric/NullQuotient.lean`)
#print axioms locallyConvexSpace_quotient
#print axioms ContDiffMBOn.of_comp_surjective
#print axioms MBLieGroup.IsExpBall.dexp_injective
#print axioms MBLieGroup.IsExpBall.log_exp_mul_exp_sub_mem
#print axioms MBLieGroup.prod_mem_maximalAtlas
#print axioms MBLieGroup.IsNeebData.quotChart
#print axioms MBLieGroup.IsNeebData.quotHasGroupoid
#print axioms MBLieGroup.IsNeebData.quotMBLieGroup
#print axioms MBLieGroup.IsNeebData.isHom_mk
#print axioms MBLieGroup.quotNorm_eq_zero_iff
#print axioms MBLieGroup.quotNorm_isReversible
#print axioms MBLieGroup.IsNeebData.quotExp_comp_mkQ
#print axioms MBLieGroup.IsNeebData.isExp_quotExp
#print axioms MBLieGroup.IsNeebData.isLogChart_quot
#print axioms MBLieGroup.IsExp.dist_one_prod_le
#print axioms MBLieGroup.IsNeebData.Ad_quot_mkQ
#print axioms MBLieGroup.IsNeebData.isAdInvariant_quot
#print axioms MBLieGroup.IsNeebData.closure_quotExp_subset
#print axioms MBLieGroup.IsNeebData.isExpBall_quot
#print axioms MBLieGroup.IsNeebData.dist_quot

-- Normal subgroups (`Metric/NormalSubgroup.lean`)
#print axioms MBLieGroup.IsExpBall.log_exp_mul_exp_sub_mem_of_path
#print axioms MBLieGroup.IsExpBall.iInf_dist_exp_mul_eq
#print axioms MBLieGroup.Ad_map
#print axioms MBLieGroup.IsQuotSeminorm.isAdInvariant
#print axioms MBLieGroup.IsQuotSeminorm.dist_map_le
#print axioms MBLieGroup.IsQuotSeminorm.iInf_dist_le
#print axioms MBLieGroup.IsQuotSeminorm.dist_map_eq_iInf
#print axioms MBLieGroup.IsQuotSeminorm.dist_exp_map_eq
-- The derivative of `exp` in a Banach algebra, Mathlib only (`ForMathlib/ExpDerivative.lean`)
#print axioms NormedSpace.exp_sub_exp_eq_integral
#print axioms NormedSpace.hasFDerivAt_exp_integral
#print axioms NormedSpace.fderiv_exp_apply'
-- Equality in the triangle inequality at an extreme point (`ForMathlib/ExtremePointRay.lean`)
#print axioms eq_smul_add_of_norm_add_of_mem_extremePoints
#print axioms sameRay_of_norm_add_of_mem_extremePoints
-- The inverse of `δ(exp)` in unit groups of Banach algebras (`Metric/UnitGroupBound.lean`)
#print axioms UnitGroup.sum_antidiagonal_bernoulli
#print axioms UnitGroup.abs_bernoulli_div_factorial_le
#print axioms UnitGroup.exp_mul_mul_exp
#print axioms UnitGroup.dexp_eq
#print axioms UnitGroup.bernoulliOp_mul_expIntegral
#print axioms UnitGroup.expIntegral_mul_bernoulliOp
#print axioms UnitGroup.bernoulliOp_dexp
#print axioms UnitGroup.dexp_bernoulliOp
#print axioms UnitGroup.norm_le_dexp
#print axioms UnitGroup.norm_Ad_le
#print axioms UnitGroup.continuous_norm_mul_norm_inv
#print axioms UnitGroup.isRUniform_normFinsler
#print axioms UnitGroup.dist_mul_right_le
#print axioms UnitGroup.exists_norm_le_dexp
