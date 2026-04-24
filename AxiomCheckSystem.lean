/-
  AxiomCheckSystem.lean — Axiom Audit for the Base System

  Verifies that every public declaration in the base system
  depends only on the expected logical axioms. Organized by
  source file.
-/

import OUFoundation
import OUDiscrete
import OUSymmetry
import OUArithmetic
import OUTransformation
import OUMembrane
import Continuum

-- ════════════════════════════════════════════════════════════════
-- OUFoundation — OU namespace: Core types and axiom system
-- ════════════════════════════════════════════════════════════════
#print axioms OU.ObjKind
#print axioms OU.System
#print axioms OU.System.ind
#print axioms OU.System.bd
#print axioms OU.System.cmp
#print axioms OU.System.Grounded
#print axioms OU.System.Void
#print axioms OU.System.Positive
#print axioms OU.System.Negative
#print axioms OU.label_inheritance_positive
#print axioms OU.label_inheritance_negative

-- OUFoundation — OU namespace: Concrete model (MObj)
#print axioms OU.MObj
#print axioms OU.mKind
#print axioms OU.mMem
#print axioms OU.mDrawnIn
#print axioms OU.mIndication
#print axioms OU.mComplement
#print axioms OU.mBd
#print axioms OU.mHost
#print axioms OU.mMemDecidable
#print axioms OU.mDrawnInDecidable
#print axioms OU.model
#print axioms OU.consistent
#print axioms OU.model_c1_positive
#print axioms OU.model_c1_indication_grounded
#print axioms OU.model_c2_negative
#print axioms OU.model_c2_indication_void
#print axioms OU.model_c3_positive
#print axioms OU.model_c3_indication_grounded
#print axioms OU.recursive_chain
#print axioms OU.only_positive_marks
#print axioms OU.only_negative_mark

-- OUFoundation — OU namespace: Relativized axioms and holarchy
#print axioms OU.existence_relativized
#print axioms OU.distinction_relativized
#print axioms OU.distinction_indication_splits
#print axioms OU.conservation_relativized
#print axioms OU.nontriviality_relativized
#print axioms OU.iteration_relativized
#print axioms OU.bd_kind_relativized
#print axioms OU.complement_kind_relativized
#print axioms OU.holarchy
#print axioms OU.System.GroundIndistinguishable
#print axioms OU.System.HasMarkExistence
#print axioms OU.System.locusAt

-- OUFoundation — OUGaps namespace: Gap closures
#print axioms OUGaps.model_ground_indistinguishable
#print axioms OUGaps.kind_exhaustive
#print axioms OUGaps.mark_trichotomy
#print axioms OUGaps.positive_negative_exclusive
#print axioms OUGaps.holarchy_containment_transitive
#print axioms OUGaps.holarchy_chain

-- OUFoundation — OU namespace: Reachable, Observer
#print axioms OU.Reachable
#print axioms OU.Observer
#print axioms OU.Observer.indOf
#print axioms OU.Observer.cmpOf
#print axioms OU.Observer.chainLocusAux
#print axioms OU.Observer.chainLocus
#print axioms OU.Observer.chainLocus_locus
#print axioms OU.Observer.mem_chainLocus_origin
#print axioms OU.Observer.mem_chainLocus_mono
#print axioms OU.Observer.chainLocus_strict
#print axioms OU.Observer.markOf_chainLocus_injective
#print axioms OU.Observer.markOf_mem_chainLocus
#print axioms OU.Observer.inexhaustible
#print axioms OU.Observer.locusAt
#print axioms OU.Observer.locusAt_eq_system
#print axioms OU.Observer.ground_mem_locusAt
#print axioms OU.Observer.ground_determined

-- OUFoundation — OUUnrestricted namespace
#print axioms OUUnrestricted.ObjKind
#print axioms OUUnrestricted.UnrestrictedSystem
#print axioms OUUnrestricted.unrestricted_every_indication_marks_ground
#print axioms OUUnrestricted.unrestricted_collapses
#print axioms OUUnrestricted.UnrestrictedSystemFull
#print axioms OUUnrestricted.unrestricted_full_collapses

-- ════════════════════════════════════════════════════════════════
-- OUDiscrete — Infinite model and Cayley-Dickson algebra
-- ════════════════════════════════════════════════════════════════

-- OUDiscrete: Infinite model core types and functions
#print axioms OUDiscrete.InfObj
#print axioms OUDiscrete.infKind
#print axioms OUDiscrete.infMem
#print axioms OUDiscrete.infIndication
#print axioms OUDiscrete.infComplement
#print axioms OUDiscrete.infBd
#print axioms OUDiscrete.infDrawnIn
#print axioms OUDiscrete.infHost
#print axioms OUDiscrete.Visible

-- OUDiscrete: List helpers
#print axioms OUDiscrete.list_append_nil
#print axioms OUDiscrete.list_append_assoc
#print axioms OUDiscrete.list_append_cancel_left

-- OUDiscrete: Visibility theorems
#print axioms OUDiscrete.visible_refl
#print axioms OUDiscrete.visible_decompose
#print axioms OUDiscrete.not_visible_cross
#print axioms OUDiscrete.visible_children_disjoint
#print axioms OUDiscrete.ground_mem_of_append_true
#print axioms OUDiscrete.replicate_true_all

-- OUDiscrete: Infinite model properties
#print axioms OUDiscrete.infModel
#print axioms OUDiscrete.infModel_hasMarkExistence
#print axioms OUDiscrete.infModel_positive_at_depth
#print axioms OUDiscrete.infModel_negative_at_depth
#print axioms OUDiscrete.infModel_recursive_chain
#print axioms OUDiscrete.infModel_ground_indistinguishable

-- OUDiscrete: Swap involution
#print axioms OUDiscrete.infSwap
#print axioms OUDiscrete.list_map_not_not
#print axioms OUDiscrete.infSwap_involutive
#print axioms OUDiscrete.infSwap_kind
#print axioms OUDiscrete.infSwap_bd
#print axioms OUDiscrete.infSwap_drawnIn
#print axioms OUDiscrete.infSwap_host
#print axioms OUDiscrete.infSwap_indication
#print axioms OUDiscrete.infSwap_complement

-- OUDiscrete: Cayley-Dickson generic combinators
#print axioms OUDiscrete.cdMul
#print axioms OUDiscrete.cdConj
#print axioms OUDiscrete.cdAdd
#print axioms OUDiscrete.cdNeg
#print axioms OUDiscrete.cdSub

-- OUDiscrete: Type abbreviations
#print axioms OUDiscrete.CD0
#print axioms OUDiscrete.CD1
#print axioms OUDiscrete.CD2
#print axioms OUDiscrete.CD3
#print axioms OUDiscrete.CD4

-- OUDiscrete: Level 0 (ℤ)
#print axioms OUDiscrete.cd0_mul
#print axioms OUDiscrete.cd0_conj
#print axioms OUDiscrete.cd0_add
#print axioms OUDiscrete.cd0_neg
#print axioms OUDiscrete.cd0_sub

-- OUDiscrete: Level 1 (ℂ)
#print axioms OUDiscrete.cd1_mul
#print axioms OUDiscrete.cd1_conj
#print axioms OUDiscrete.cd1_add
#print axioms OUDiscrete.cd1_neg
#print axioms OUDiscrete.cd1_sub

-- OUDiscrete: Level 2 (ℍ)
#print axioms OUDiscrete.cd2_mul
#print axioms OUDiscrete.cd2_conj
#print axioms OUDiscrete.cd2_add
#print axioms OUDiscrete.cd2_neg
#print axioms OUDiscrete.cd2_sub

-- OUDiscrete: Level 3 (𝕆)
#print axioms OUDiscrete.cd3_mul
#print axioms OUDiscrete.cd3_conj
#print axioms OUDiscrete.cd3_add
#print axioms OUDiscrete.cd3_neg
#print axioms OUDiscrete.cd3_sub

-- OUDiscrete: Level 4 (𝕊)
#print axioms OUDiscrete.cd4_mul
#print axioms OUDiscrete.cd4_add
#print axioms OUDiscrete.cd4_sub

-- OUDiscrete: Zeros and basis elements
#print axioms OUDiscrete.cd1_zero
#print axioms OUDiscrete.cd2_zero
#print axioms OUDiscrete.cd3_zero
#print axioms OUDiscrete.cd4_zero
#print axioms OUDiscrete.cd1_one
#print axioms OUDiscrete.cd1_i
#print axioms OUDiscrete.cd2_one
#print axioms OUDiscrete.cd2_i
#print axioms OUDiscrete.cd2_j
#print axioms OUDiscrete.cd2_k
#print axioms OUDiscrete.cd3_one
#print axioms OUDiscrete.cd3_e1
#print axioms OUDiscrete.cd3_e2
#print axioms OUDiscrete.cd3_e3
#print axioms OUDiscrete.cd3_e4
#print axioms OUDiscrete.cd3_e5
#print axioms OUDiscrete.cd3_e6
#print axioms OUDiscrete.cd3_e7
#print axioms OUDiscrete.cd4_e3
#print axioms OUDiscrete.cd4_e10
#print axioms OUDiscrete.cd4_e6
#print axioms OUDiscrete.cd4_e15

-- OUDiscrete: Commutativity and associativity
#print axioms OUDiscrete.cd0_conj_trivial
#print axioms OUDiscrete.cd1_conj_nontrivial
#print axioms OUDiscrete.cd1_mul_comm
#print axioms OUDiscrete.cd2_mul_ij
#print axioms OUDiscrete.cd2_mul_ji
#print axioms OUDiscrete.cd2_not_commutative
#print axioms OUDiscrete.QBasis
#print axioms OUDiscrete.qbasis_to_cd2
#print axioms OUDiscrete.cd2_assoc_basis
#print axioms OUDiscrete.cd3_not_associative
#print axioms OUDiscrete.OBasis
#print axioms OUDiscrete.obasis_to_cd3
#print axioms OUDiscrete.cd3_basis_no_zero_divisor
#print axioms OUDiscrete.cd4_zd_left
#print axioms OUDiscrete.cd4_zd_right
#print axioms OUDiscrete.cd4_has_zero_divisor

-- OUDiscrete: Cascade theorem
#print axioms OUDiscrete.cayley_dickson_cascade

-- OUDiscrete: Alternativity
#print axioms OUDiscrete.cd2_left_alternative
#print axioms OUDiscrete.cd2_right_alternative
#print axioms OUDiscrete.cd3_left_alternative
#print axioms OUDiscrete.cd3_right_alternative

-- OUDiscrete: Power associativity
#print axioms OUDiscrete.cd1_power_assoc
#print axioms OUDiscrete.cd2_power_assoc
#print axioms OUDiscrete.cd3_power_assoc
#print axioms OUDiscrete.cd4_power_assoc_witnesses

-- OUDiscrete: Norm multiplicativity
#print axioms OUDiscrete.cdNormSq
#print axioms OUDiscrete.normSq0
#print axioms OUDiscrete.normSq1
#print axioms OUDiscrete.normSq2
#print axioms OUDiscrete.normSq3
#print axioms OUDiscrete.normSq0_mul
#print axioms OUDiscrete.normSq1_mul
#print axioms OUDiscrete.normSq2_mul
#print axioms OUDiscrete.normSq3_mul
#print axioms OUDiscrete.norm_multiplicativity

-- OUDiscrete: Moufang identities
#print axioms OUDiscrete.cd2_moufang_left
#print axioms OUDiscrete.cd2_moufang_right
#print axioms OUDiscrete.cd2_moufang_middle
#print axioms OUDiscrete.cd3_moufang_left
#print axioms OUDiscrete.cd3_moufang_right
#print axioms OUDiscrete.cd3_moufang_middle

-- OUDiscrete: Conjugation properties
#print axioms OUDiscrete.conj_norm_0
#print axioms OUDiscrete.conj_norm_1
#print axioms OUDiscrete.conj_norm_2
#print axioms OUDiscrete.conj_norm_3
#print axioms OUDiscrete.conj_antimul_0
#print axioms OUDiscrete.conj_antimul_1
#print axioms OUDiscrete.conj_antimul_2
#print axioms OUDiscrete.conj_antimul_3
#print axioms OUDiscrete.conjugation_properties

-- OUDiscrete: Distinction's triplet
#print axioms OUDiscrete.observer_is_boundary
#print axioms OUDiscrete.identity_is_ground
#print axioms OUDiscrete.void_is_shadow
#print axioms OUDiscrete.boundary_absorbs
#print axioms OUDiscrete.identity_preserves
#print axioms OUDiscrete.cdNeg_preserves_zero
#print axioms OUDiscrete.cdConj_preserves_one
#print axioms OUDiscrete.observer_persists_1
#print axioms OUDiscrete.observer_persists_2
#print axioms OUDiscrete.observer_persists_3
#print axioms OUDiscrete.ground_persists_1
#print axioms OUDiscrete.ground_persists_2
#print axioms OUDiscrete.ground_persists_3
#print axioms OUDiscrete.distinction_triplet

-- OUDiscrete: Square roots and kMul
#print axioms OUDiscrete.kMul
#print axioms OUDiscrete.kMul_new_sq
#print axioms OUDiscrete.sqrt_neg_one
#print axioms OUDiscrete.sqrt_zero
#print axioms OUDiscrete.new_ne_zero
#print axioms OUDiscrete.two_square_roots
#print axioms OUDiscrete.sqrt_pos_one

-- OUDiscrete: Transit witnesses
#print axioms OUDiscrete.transit_C
#print axioms OUDiscrete.transit_H_i
#print axioms OUDiscrete.transit_H_j
#print axioms OUDiscrete.transit_H_k
#print axioms OUDiscrete.transit_O_e1
#print axioms OUDiscrete.transit_O_e2
#print axioms OUDiscrete.transit_O_e3
#print axioms OUDiscrete.transit_O_e4
#print axioms OUDiscrete.transit_O_e5
#print axioms OUDiscrete.transit_O_e6
#print axioms OUDiscrete.transit_O_e7
#print axioms OUDiscrete.all_imaginaries_square_to_neg_one
#print axioms OUDiscrete.transit_direction_count

-- OUDiscrete: Level index type
#print axioms OUDiscrete.CayleyDicksonLevel
#print axioms OUDiscrete.CayleyDicksonLevel.algDim
#print axioms OUDiscrete.algDim_pow_two
#print axioms OUDiscrete.CayleyDicksonLevel.doublingIndex
#print axioms OUDiscrete.algDim_eq_pow
#print axioms OUDiscrete.CayleyDicksonLevel.sphereDim
#print axioms OUDiscrete.sphereDim_eq
#print axioms OUDiscrete.CayleyDicksonLevel.isCommutative
#print axioms OUDiscrete.CayleyDicksonLevel.isAssociative
#print axioms OUDiscrete.CayleyDicksonLevel.isDivision
#print axioms OUDiscrete.commutative_iff_dim_le_two
#print axioms OUDiscrete.associative_iff_dim_le_four

-- OUDiscrete: Transit classification
#print axioms OUDiscrete.TransitResult
#print axioms OUDiscrete.CayleyDicksonLevel.transitResult
#print axioms OUDiscrete.transit_fibration_iff_noncommutative

-- OUDiscrete: Uniqueness of ℍ
#print axioms OUDiscrete.quaternion_first_noncommutative
#print axioms OUDiscrete.quaternion_unique_noncommutative_associative
#print axioms OUDiscrete.no_other_noncommutative_associative

-- ════════════════════════════════════════════════════════════════
-- OUSymmetry
-- ════════════════════════════════════════════════════════════════
#print axioms OUSymmetry.flipFirst
#print axioms OUSymmetry.flipFirst_involutive
#print axioms OUSymmetry.sigmaAt
#print axioms OUSymmetry.sigmaAt_involutive
#print axioms OUSymmetry.sigmaAt_preserves_kind
#print axioms OUSymmetry.sigmaAt_swaps_forward
#print axioms OUSymmetry.sigmaAt_swaps_back
#print axioms OUSymmetry.sigmaAt_fixes_ground
#print axioms OUSymmetry.sigmaAt_ne_id
#print axioms OUSymmetry.subtreeEmbed
#print axioms OUSymmetry.subtreeEmbed_preserves_kind
#print axioms OUSymmetry.sigmaAt_commutes_with_embed
#print axioms OUSymmetry.discrete_wall
#print axioms OUSymmetry.no_quarter_turn
#print axioms OUSymmetry.sigma_reverses_ground
#print axioms OUSymmetry.sigma_flips_sign

-- ════════════════════════════════════════════════════════════════
-- OUArithmetic
-- ════════════════════════════════════════════════════════════════
#print axioms OUArithmetic.Field
#print axioms OUArithmetic.fieldModel
#print axioms OUArithmetic.field_construction_complete
#print axioms OUComplete.FieldComplete
#print axioms OUComplete.CObj
#print axioms OUComplete.cKind
#print axioms OUComplete.cMem
#print axioms OUComplete.cIndication
#print axioms OUComplete.cBd
#print axioms OUComplete.cDrawnIn
#print axioms OUComplete.cProportion
#print axioms OUComplete.cConcat
#print axioms OUComplete.cScale
#print axioms OUComplete.cSystem
#print axioms OUComplete.cField
#print axioms OUComplete.completeModel
#print axioms OUComplete.complete_consistent
#print axioms OUComplete.archimedean_model
#print axioms OUComplete.convergence_model
#print axioms OUComplete.complete_field
#print axioms OUArithmeticGaps.concat_commutative_model
#print axioms OUArithmeticGaps.concat_commutative_principle
#print axioms OUArithmeticGaps.scale_distributes_model
#print axioms OUArithmeticGaps.scale_distributes_principle
#print axioms OUArithmeticGaps.model_sign_inverse
#print axioms OUArithmeticGaps.convergence_nontrivial
#print axioms OUArithmeticGaps.cSubdiv
#print axioms OUArithmeticGaps.subdiv_proportion
#print axioms OUArithmeticGaps.subdiv_inverse_scale
#print axioms OUArithmeticGaps.rationals_constructible

-- ════════════════════════════════════════════════════════════════
-- OUTransformation
-- ════════════════════════════════════════════════════════════════
#print axioms OUTransformation.TransitField
#print axioms OUTransformation.transitMap
#print axioms OUTransformation.transitModel
#print axioms OUTransformation.extension_consistent
#print axioms OUTransformation.complex_from_transit
#print axioms OUTransformation.transit_interaction_table
#print axioms OUTransformation.transit_provides_sqrt_neg

-- ════════════════════════════════════════════════════════════════
-- OUMembrane
-- ════════════════════════════════════════════════════════════════
#print axioms OUMembrane.project
#print axioms OUMembrane.project_length
#print axioms OUMembrane.project_compatible
#print axioms OUMembrane.project_resolution
#print axioms OUMembrane.project_not_injective
#print axioms OUMembrane.no_finite_inverse
#print axioms OUMembrane.resolution_converges
#print axioms OUMembrane.asymptotic_return
#print axioms OUMembrane.sqrt_neg_iff_transit

-- ════════════════════════════════════════════════════════════════
-- Continuum
-- ════════════════════════════════════════════════════════════════

-- Continuum: Within the observer's boundary
#print axioms Continuum.visible_both_of_neq
#print axioms Continuum.visible_false_ext_discriminator
#print axioms Continuum.observer_identity
#print axioms Continuum.infinityWitness
#print axioms Continuum.infinityWitness_injective
#print axioms Continuum.infinityWitness_mem
#print axioms Continuum.fin_pigeonhole
#print axioms Continuum.observer_inexhaustibility
#print axioms Continuum.observer_directionality
#print axioms Continuum.observer_directionality_strong

-- Continuum: Across the observer's boundary
#print axioms Continuum.empty_set_across
#print axioms Continuum.pairing_across
#print axioms Continuum.union_across
#print axioms Continuum.power_set_across
#print axioms Continuum.separation_across
#print axioms Continuum.replacement_across

-- Continuum: ContinuumAcross structure and derived axioms
#print axioms Continuum.ContinuumAcross
#print axioms Continuum.ContinuumAcross.nullCollection
#print axioms Continuum.ContinuumAcross.nullCollection_spec
#print axioms Continuum.null
#print axioms Continuum.empty_unique
#print axioms Continuum.powerset_empty_spec
#print axioms Continuum.singleton_exists
#print axioms Continuum.two_element_set_exists
#print axioms Continuum.separation
#print axioms Continuum.pairing

-- Continuum: ZFSet consistency model
#print axioms Continuum.zfImage
#print axioms Continuum.mem_zfImage
#print axioms Continuum.zfsetModel

-- Continuum: Crossing
#print axioms Continuum.Crossing
#print axioms Continuum.Crossing.cross
#print axioms Continuum.Crossing.cross_length
#print axioms Continuum.Crossing.cross_compatible
#print axioms Continuum.zfsetCrossing

-- Continuum: Membrane re-exports
#print axioms Continuum.membrane_not_injective
#print axioms Continuum.membrane_no_inverse
#print axioms Continuum.membrane_resolution_converges
#print axioms Continuum.membrane_asymptotic_return

-- Continuum: Distribution verification
#print axioms Continuum.six_across
#print axioms Continuum.three_within
#print axioms Continuum.ground_essential

-- Continuum: Observer categoricity infrastructure (in OU.Observer namespace)
#print axioms OU.Observer.locusAt_is_locus'
#print axioms OU.Observer.obsMap
#print axioms OU.Observer.locusAt_append
#print axioms OU.Observer.locusAt_is_locus
#print axioms OU.Observer.locusAt_mem_subset
#print axioms OU.Observer.locusAt_disjoint
#print axioms OU.Observer.locusAt_has_member
#print axioms OU.Observer.locusAt_strict
#print axioms OU.Observer.locusAt_injective
#print axioms OU.Observer.obsMap_kind
#print axioms OU.Observer.obsMap_injective
#print axioms OU.Observer.obsMap_Indication
#print axioms OU.Observer.obsMap_Complement
#print axioms OU.Observer.obsMap_Bd
#print axioms OU.Observer.obsMap_surj_locus
#print axioms OU.Observer.obsMap_surjective
#print axioms OU.Observer.mark_mem_of_visible
#print axioms OU.Observer.bd_mem_of_visible
#print axioms OU.Observer.mark_in_complement
#print axioms OU.Observer.bd_in_complement
#print axioms OU.Observer.bd_not_in_indication
#print axioms OU.Observer.mark_locusAt_in_child
#print axioms OU.Observer.markOf_in_complement_descent_allFalse
#print axioms OU.Observer.markOf_mem_locusAt_allFalse
#print axioms OU.Observer.bd_in_complement_descent_allFalse
#print axioms OU.Observer.bd_mem_locusAt_allFalse
#print axioms OU.Observer.visible_cons_of_visible
#print axioms OU.Observer.visible_of_mark_mem_gen
#print axioms OU.Observer.visible_of_bd_mem_gen
#print axioms OU.Observer.visible_of_mark_mem
#print axioms OU.Observer.visible_of_bd_mem
#print axioms OU.Observer.obsMap_mark_mem
#print axioms OU.Observer.obsMap_bd_mem
#print axioms OU.Observer.obsMap_mem

-- Continuum: Infinite observer and categoricity
#print axioms Continuum.infMarkOf
#print axioms Continuum.infMarkOf_kind
#print axioms Continuum.infMarkOf_drawn
#print axioms Continuum.infLocusAt_locus
#print axioms Continuum.infObserver
#print axioms Continuum.observer_categoricity
