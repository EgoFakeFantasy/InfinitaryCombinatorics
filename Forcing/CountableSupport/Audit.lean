import HechlerSentence
import EventuallyDifferentSentence
import CohenCheck
import DefinableCohen
import MillerProper
import MathiasProper
import FamilyReading
import FactorAt
import MathiasSplitting
import MathiasValues
import MathiasExact
import MillerLower
import PrefixContinuum
import DensePrefixes
import OmegaTwo
import Separative
import RowSeparative
import LimitBasis
import LongIterations
import ValueSentences
import ReapingSentence
import SmallSentences
import MillerLimits
import MillerSplitter
import MillerUnbounded
import MillerSuccessor
import MillerCuts
import OmegaSplitLimit
import MillerReaping
import MillerPPoint
import PPointSentence
import MillerIterationValues
import PPointMaster
import QuotientSides
import QuotientAdvance
import UniformMoves
import UniformStart
import MillerSerialValues
import SplitPreservation
import MillerReapingValues
import TracePreservation
import TraceSuccessor
import MillerOmegaTwoExact
import MillerPBaseForced
import MillerJointBases
import LocalizationContinuum
import LaverValues
import MathiasMadForced
import MadCommonGround
import MillerMadValues
import MadSharedTheory
import BinaryProper
import BoundPrefix
import BoundSentence
import BinaryTerminal
import FiniteCharacter
import ChainResult
import HechlerContinuum
import StemValues
import StemDifference
import WidthMaps
import DenseBounding
import LocalCountable
import RelationalMinima
import FiniteLocalValues
import FrechetPreservation
import WeakValue
import PromiseValues
import BlockModels
import MadBlockModels
import CategoryModels
import CategoryFour
import CategoryHechler
import CategoryEstimates
import CategoryHitReduction
import CategoryEquality
import CategorySimultaneous
import CategoryUniformity
import SlalomPrefix
import SlalomSentence
import SacksProperty
import OldSlaloms
import LaverProperty
import CategorySmallCover
import MathiasProperty
import PseudoCategory
import LaverSplitSentence
import GuardedPreservation
import LaverSplitIteration
import LaverSmall
import TraceReflection
import MathiasDenseValue
import GroupwiseLaws
import RecordModels
import SilverReaping
import SacksReaping
import BinaryPreservation
import CantorIdeal
import CantorCharacterization
import CantorCross
import CantorLaver
import CantorSplitting
import CenteredValue
import StemNullCover
import CantorFatou
import RandomResponse
import RandomReadback
import RandomTreeLaw
import RandomZero
import RandomTrialImage
import RandomInduction
import RandomFusion
import RandomStageSeed
import RandomUniformity
import MatrixProducts
import VerticalCohen
import RectangleCapture
import MatrixSmallFamily
import ConeChoice
import SubmatrixOpposite
import HullTargets
import DiagramSuborder
import MaximumModel
import GuardrailPreservation
import GuardrailConclusion
import GuardrailChoiceLaw
import EDStageLaw
import SmallCohen
import EscapeLaw
import PredictionGood
import PredictionFamily
import RestrictedRandomLaw
import RestrictedLaw
import BookkeepingLaw
import CichonMaximum
import TowerGap
import TowerEquality
import Lean

open InfinitaryCombinatorics.CountableSupport
#print axioms Definable.derives_rows
#print axioms Definable.derives_chain
#print axioms Definable.preserve_cardinals
#print axioms Definable.supported_model
#print axioms Cohen.derives_iteration
#print axioms Cohen.long_extension
#print axioms Hechler.derives_iteration
#print axioms Hechler.long_extension
#print axioms EventuallyDifferent.derives_iteration
#print axioms EventuallyDifferent.long_extension
#print axioms AntiLocalization.derives_iteration
#print axioms AntiLocalization.long_extension
#print axioms Laver.derives_iteration
#print axioms Laver.long_extension
#print axioms Sacks.derives_iteration
#print axioms Sacks.long_extension
#print axioms Silver.derives_iteration
#print axioms Silver.long_extension
#print axioms Miller.derives_iteration
#print axioms Mathias.derives_iteration
#print axioms Localization.derives_iteration
#print axioms Localization.long_extension
#print axioms Localization.derives_chain_iteration
#print axioms Localization.preserving_extension
#print axioms Random.compatible
#print axioms Random.derives_iteration
#print axioms Random.long_extension
#print axioms read_with_cover
#print axioms bounds_of_dominating
#print axioms Localization.slalom
#print axioms Localization.exact_values
#print axioms Values.derives_localizationBD
#print axioms Values.localization_consistent
#print axioms Stem.natural_real
#print axioms Hechler.exact_values
#print axioms Values.derives_hechlerBD
#print axioms Values.hechler_consistent
#print axioms EventuallyDifferent.small_families
#print axioms Values.derives_edForced
#print axioms Values.ed_consistent
#print axioms rules
#print axioms read_reals
#print axioms read_subsets
#print axioms stage_formula
#print axioms read_families
#print axioms iterate
#print axioms extension
#print axioms cohen_reading
#print axioms Definable.canonical
#print axioms Definable.factor
#print axioms Definable.Presentation.iteration
#print axioms Definable.omegaCohen_model
#print axioms Miller.iteration
#print axioms Miller.fuse
#print axioms Miller.master
#print axioms Miller.proper
#print axioms Miller.proper_iteration
#print axioms Mathias.iteration
#print axioms Mathias.master
#print axioms Mathias.proper
#print axioms Mathias.proper_iteration
#print axioms successor_generic
#print axioms factor_at
#print axioms Mathias.real
#print axioms Mathias.splitting_lower
#print axioms Mathias.dominates
#print axioms cofinal_bounds
#print axioms exact_bd
#print axioms Mathias.exact_values
#print axioms splitting_upper
#print axioms Mathias.exact_bds
#print axioms Miller.branch
#print axioms Miller.unbounded
#print axioms Miller.dominating_lower
#print axioms continuum_iff
#print axioms exact_dc
#print axioms Miller.continuum_criterion
#print axioms Mathias.continuum_criterion
#print axioms dense_code
#print axioms proper_continuum
#print axioms prefix_bound_of_density
#print axioms Miller.values_of_density
#print axioms Mathias.values_of_density
#print axioms reflecting_cut
#print axioms antichain_cut
#print axioms prefix_chain
#print axioms preserve_successor
#print axioms preserve_two
#print axioms two_model
#print axioms Miller.omega_two_of_density
#print axioms Mathias.omega_two_of_density
#print axioms Mathias.append_point
#print axioms Mathias.separative
#print axioms Miller.separative
#print axioms Mathias.size_le
#print axioms Miller.size_le
#print axioms two_separative
#print axioms Miller.sepFactor
#print axioms Mathias.sepFactor
#print axioms row_separative
#print axioms small_refiners
#print axioms small_traces
#print axioms bounded_basis
#print axioms trace_master
#print axioms make_trace
#print axioms trace_compare
#print axioms limit_basis
#print axioms two_basis
#print axioms injection_name
#print axioms successor_basis
#print axioms countable_density
#print axioms prefix_density
#print axioms Miller.omega_two
#print axioms Mathias.omega_two
#print axioms ch_ground
#print axioms Miller.extension_model
#print axioms Mathias.extension_model
#print axioms Values.models
#print axioms Values.consistency
#print axioms Values.independence
#print axioms cofinal_range
#print axioms later_point
#print axioms Mathias.thin_side
#print axioms countable_bounds
#print axioms Mathias.countable_unsplit
#print axioms unbounded_of_reaping
#print axioms small_bsr
#print axioms Values.derives_reapBound
#print axioms Values.derives_smallValues
#print axioms reaping_lower
#print axioms reaping_upper
#print axioms Mathias.exact_reaping
#print axioms Mathias.omega_two_reaping
#print axioms Values.mathias_reaping_model
#print axioms Values.reaping_consistency
#print axioms Mad.unbounded_of_mad
#print axioms Mad.exists_mad
#print axioms Values.read_mad_least
#print axioms Values.derives_madSandwich
#print axioms Values.mad_least_of_unbounded
#print axioms Values.old_mad_loses
#print axioms Values.mathias_mad_generic
#print axioms Values.mathias_mad_model
#print axioms Values.mathias_mad_consistency
#print axioms Values.read_mathias_history
#print axioms Values.derives_mathiasMadForced
#print axioms Mad.overlap_graph
#print axioms Mad.escaping_range
#print axioms Mad.image_overlap
#print axioms Mad.loses_of_dominating
#print axioms Mathias.dominates_after
#print axioms Mathias.destroys_prefix_mad
#print axioms Values.derives_mathiasBreaksPrefix
#print axioms Values.derives_mathiasBreaksOld
#print axioms Values.chosen_cap
#print axioms Values.forced_minimum
#print axioms Values.derives_commonMad
#print axioms Mad.finite_cut
#print axioms Mad.escape_tail
#print axioms Mad.maximal_of_one_hit
#print axioms Mad.diagonal
#print axioms Mad.choose_history
#print axioms Mad.meets_swap
#print axioms Mad.one_hit_of_ch
#print axioms Mad.OneHit_d.indexed
#print axioms Mad.avoid_one
#print axioms Mad.sections
#print axioms Mad.select_member
#print axioms Mad.mad_requests
#print axioms Mad.trace_realization
#print axioms Mad.one_hit_of_trace
#print axioms Miller.one_hit_all
#print axioms Miller.mad_all
#print axioms Values.derives_diagonalMadCH
#print axioms Values.derives_millerKeepsMad
#print axioms Values.miller_preserves_mad
#print axioms Values.miller_mad_generic
#print axioms Values.miller_mad_over
#print axioms Values.miller_mad_model
#print axioms Values.miller_mad_consistency
#print axioms Values.derives_millerMadForced
#print axioms Mad.common_budget
#print axioms Mad.positive_over_small
#print axioms Mad.member_small
#print axioms Mad.tight_of_one_hit
#print axioms Mad.ideal_diagonalization
#print axioms Mad.small_checked
#print axioms Mad.tight_and_maximal
#print axioms Values.derives_millerKeepsOneHit
#print axioms Values.miller_preserves_one_hit
#print axioms Miller.tight_mad_all
#print axioms Values.derives_millerKeepsTightMad
#print axioms Values.miller_small_tight
#print axioms Values.mathias_no_small_tight
#print axioms Values.tight_dc_models
#print axioms Values.tight_dc_consistency
#print axioms Values.tight_dc_independence
#print axioms split_iff
#print axioms reflect_survival
#print axioms preserved_prefix
#print axioms survival_limit
#print axioms omega_tests_iff
#print axioms full_families
#print axioms Miller.values_of_omega_tests
#print axioms Miller.local_fusion
#print axioms Miller.options
#print axioms Miller.split_options
#print axioms Miller.resolve
#print axioms Miller.old_splitters
#print axioms Miller.omega_one_split
#print axioms Miller.approximate
#print axioms Miller.win
#print axioms Miller.preserve_unbounded
#print axioms Miller.omega_one_bs
#print axioms successor_over
#print axioms Miller.unbounded_successor
#print axioms leStar_iff
#print axioms unbounded_prefix
#print axioms unbounded_limit
#print axioms values_of_ch
#print axioms Miller.prefix_values
#print axioms Miller.unbounded_omega_iff
#print axioms OmegaSplit_d.splitting
#print axioms OmegaSplit_d.indexed
#print axioms omega_split_power
#print axioms Miller.colour_rows
#print axioms Miller.resolve_rows
#print axioms Miller.preserve_omega_split
#print axioms Miller.checked_successor
#print axioms Miller.omega_split_successor
#print axioms omega_split_limit
#print axioms Mathias.sparse_inclusive
#print axioms Miller.advance_thin
#print axioms Miller.run_guided
#print axioms Miller.thin_fusion
#print axioms Miller.deciding
#print axioms Miller.fan_step
#print axioms Miller.predict
#print axioms Miller.preference
#print axioms Miller.deadlines
#print axioms Miller.homogeneous
#print axioms Miller.old_homogeneous
#print axioms Miller.old_reaping
#print axioms Miller.omega_one_bsr
#print axioms Miller.homogeneous_in
#print axioms Miller.old_homogeneous_in
#print axioms PBase_d.reaping
#print axioms PBase_d.reservoir
#print axioms pbase_of_decisions
#print axioms Miller.preserve_pbase
#print axioms Miller.pbase_successor
#print axioms pbase_limit
#print axioms Mathias.countable_tower
#print axioms PPoint.tower
#print axioms PPoint.of_ch
#print axioms Values.derives_chBase
#print axioms Miller.checked_truth
#print axioms Miller.checked_induction
#print axioms Miller.checked_zero
#print axioms Miller.checked_iteration
#print axioms Miller.finite_preservation
#print axioms Miller.omega_split_iteration
#print axioms Miller.pbase_iteration
#print axioms Miller.pbase_of_limit_decisions
#print axioms Miller.values_of_countable_steps
#print axioms PPoint.diagonal
#print axioms PPoint.finite_levels
#print axioms PPoint.level_diagonal
#print axioms PPoint.reflect_diagonal
#print axioms PPoint.lift_at
#print axioms PPoint.master_diagonal
#print axioms PPoint.master_family
#print axioms RowQuotient.active_iff
#print axioms RowQuotient.dense
#print axioms RowQuotient.carrier
#print axioms RowQuotient.name_bits
#print axioms RowQuotient.active_decision
#print axioms RowQuotient.quotient_bits
#print axioms RowQuotient.predict
#print axioms RowQuotient.possible_side
#print axioms RowQuotient.reflect_possible
#print axioms RowQuotient.alternative
#print axioms RowQuotient.switch_side
#print axioms RowQuotient.denied_iff
#print axioms RowQuotient.denial_truth
#print axioms RowQuotient.localize
#print axioms RowQuotient.stabilize
#print axioms RowQuotient.window
#print axioms RowQuotient.windows
#print axioms RowQuotient.choose_candidate
#print axioms RowQuotient.retain
#print axioms RowQuotient.advance
#print axioms RowQuotient.meet_or_avoid
#print axioms RowQuotient.extend
#print axioms RowQuotient.continue_iff
#print axioms RowQuotient.continue_truth
#print axioms RowQuotient.continuation_table
#print axioms RowQuotient.ready
#print axioms RowQuotient.realize
#print axioms RowQuotient.transfer_ready
#print axioms RowQuotient.relation
#print axioms RowQuotient.next_windows
#print axioms RowQuotient.move_of_diagonal
#print axioms RowQuotient.move_family
#print axioms RowQuotient.stable_moves
#print axioms RowQuotient.moves_on_tail
#print axioms RowQuotient.name_selector
#print axioms RowQuotient.hull_witness
#print axioms RowQuotient.row_tables
#print axioms RowQuotient.fit_exists
#print axioms RowQuotient.fit_at
#print axioms RowQuotient.decode_move
#print axioms RowQuotient.hull_advance
#print axioms RowQuotient.finite_requests
#print axioms RowQuotient.prepare_hull
#print axioms RowQuotient.uniform_moves
#print axioms RowQuotient.start_below
#print axioms RowQuotient.master_below
#print axioms RowQuotient.uniform_start
#print axioms RowQuotient.meets_request
#print axioms RowQuotient.fuse_requests
#print axioms RowQuotient.fuse_serial
#print axioms RowQuotient.dense_requests
#print axioms RowQuotient.request_graph
#print axioms RowQuotient.generic_requests
#print axioms RowQuotient.force_obstruction
#print axioms RowQuotient.row_options_below
#print axioms RowQuotient.split_of_serial
#print axioms RowQuotient.realize_bits
#print axioms RowQuotient.decisions_of_serial
#print axioms Miller.values_of_serial_steps
#print axioms RowQuotient.split_hull
#print axioms RowQuotient.rich_active
#print axioms RowQuotient.choices_infinite
#print axioms RowQuotient.hull_colours
#print axioms RowQuotient.split_advance
#print axioms RowQuotient.uniform_split_moves
#print axioms RowQuotient.read_quotient
#print axioms RowQuotient.select_move_name
#print axioms RowQuotient.advance_quotient
#print axioms RowQuotient.split_master_iff
#print axioms RowQuotient.split_state_iff
#print axioms RowQuotient.advance_split_state
#print axioms RowQuotient.split_zero
#print axioms RowQuotient.first_split_master
#print axioms RowQuotient.split_start
#print axioms RowQuotient.split_serial
#print axioms RowQuotient.split_steps_of_intervals
#print axioms RowQuotient.omega_split_of_intervals
#print axioms small_br
#print axioms RowQuotient.splice_seed
#print axioms RowQuotient.possible_splice
#print axioms RowQuotient.live_of_generics
#print axioms RowQuotient.possible_of_live
#print axioms RowQuotient.commit_move
#print axioms RowQuotient.base_invariant_law
#print axioms RowQuotient.move_subset
#print axioms RowQuotient.commit_request
#print axioms RowQuotient.advance_base_state
#print axioms RowQuotient.base_start
#print axioms RowQuotient.base_serial
#print axioms RowQuotient.base_steps
#print axioms Miller.checked_all_induction
#print axioms Miller.pbase_all
#print axioms Miller.reaping_values
#print axioms RowQuotient.thread_hits
#print axioms RowQuotient.serial_thread
#print axioms RowQuotient.split_of_hits
#print axioms RowQuotient.trace_generic
#print axioms RowQuotient.trace_of_generics
#print axioms RowQuotient.refine_seed
#print axioms RowQuotient.refine_prefix
#print axioms RowQuotient.ordinary_master
#print axioms RowQuotient.project_trace
#print axioms RowQuotient.trace_quotient
#print axioms RowQuotient.trace_cut
#print axioms RowQuotient.trace_schedule
#print axioms RowQuotient.advance_trace_state
#print axioms RowQuotient.trace_thread
#print axioms RowQuotient.trace_limit
#print axioms RowQuotient.trace_id
#print axioms RowQuotient.trace_comp
#print axioms RowQuotient.trace_induction
#print axioms RowQuotient.trace_zero
#print axioms RowQuotient.first_trace
#print axioms RowQuotient.trace_options
#print axioms RowQuotient.trace_split_graph
#print axioms RowQuotient.trace_split_hits
#print axioms RowQuotient.split_of_trace
#print axioms RowQuotient.trace_guide
#print axioms RowQuotient.trace_dense_step
#print axioms RowQuotient.force_trace_guide
#print axioms RowQuotient.trace_back
#print axioms RowQuotient.miller_trace_successor
#print axioms RowQuotient.uniform_split_lift
#print axioms RowQuotient.split_of_lifted_trace
#print axioms RowQuotient.miller_trace_seed
#print axioms Miller.omega_split_all
#print axioms Miller.exact_values
#print axioms Values.miller_values_model
#print axioms Values.miller_values_consistent
#print axioms Values.derives_millerSplittingForced
#print axioms Values.derives_millerValuesForced
#print axioms Values.miller_preserves_splitting
#print axioms Values.miller_values
#print axioms Miller.omega_two_exact
#print axioms density_of_rows
#print axioms finite_continuum
#print axioms Localization.captures
#print axioms Localization.terminal_generic
#print axioms Laver.pure
#print axioms Laver.run
#print axioms Laver.fusion
#print axioms Laver.master
#print axioms Laver.proper
#print axioms Laver.proper_iteration
#print axioms Laver.sepFactor
#print axioms Laver.realSized
#print axioms Laver.fast_dense
#print axioms Laver.dominates
#print axioms Laver.exact_values
#print axioms Laver.terminal_generic
#print axioms Values.derives_millerKeepsPBase
#print axioms Values.miller_preserves_pbase
#print axioms Values.derives_millerJointForced
#print axioms Values.miller_joint_model
#print axioms prefix_model
#print axioms PrefixMap.factor
#print axioms Reads.union_of_prefixes

#print axioms BinaryTree.from_digits
#print axioms BinaryTree.graft
#print axioms BinaryTree.handles
#print axioms BinaryTree.raise_height
#print axioms BinaryTree.run
#print axioms BinaryTree.fusion
#print axioms BinaryTree.finite_master
#print axioms BinaryTree.proper
#print axioms BinaryTree.sepFactor
#print axioms BinaryTree.realSized
#print axioms Sacks.derives_proper_iteration
#print axioms Silver.derives_proper_iteration
#print axioms Laver.derives_proper_iteration

#print axioms Bounding.diagonal
#print axioms Bounding.name_table
#print axioms Bounding.preserve
#print axioms Bounding.binary_capture
#print axioms Bounding.bounds
#print axioms Sacks.derives_bounding
#print axioms Silver.derives_bounding
#print axioms Miller.checked_factor
#print axioms Bounding.successor_row
#print axioms Bounding.bounded_limit

#print axioms Bounding.predict_active
#print axioms Bounding.live_dense
#print axioms Bounding.active_option
#print axioms Bounding.live_iff
#print axioms Bounding.envelope
#print axioms Bounding.hull_envelope
#print axioms Bounding.hull_bound
#print axioms Bounding.prepare
#print axioms Bounding.advance
#print axioms Bounding.serial
#print axioms Bounding.countable_limit
#print axioms Bounding.iteration
#print axioms Bounding.cofinal_iteration
#print axioms Bounding.derives
#print axioms Bounding.preserves
#print axioms Sacks.derives_bounding_iteration
#print axioms Silver.derives_bounding_iteration

#print axioms BinaryTree.decides
#print axioms BinaryTree.disagrees
#print axioms BinaryTree.fresh
#print axioms missing_of_fresh
#print axioms continuum_of_missing
#print axioms bds_of_cofinal
#print axioms BinaryTree.fresh_at
#print axioms BinaryTree.exact_values
#print axioms BinaryTree.terminal_generic
#print axioms BinaryTree.model

#print axioms FiniteCharacter.capture
#print axioms FiniteCharacter.maximal
#print axioms Definable.Result.map
#print axioms Definable.Result.model
#print axioms Definable.Result.forces
#print axioms Definable.derives_chain_result
#print axioms Definable.derives_proper_result
#print axioms Stem.size_bound
#print axioms Stem.natural_sized
#print axioms Hechler.realSized
#print axioms EventuallyDifferent.realSized
#print axioms Hechler.terminal_generic

#print axioms Stem.hit
#print axioms Stem.adds_pair
#print axioms Stem.anti_side
#print axioms Definable.finite_prefix
#print axioms Definable.baire_prefix
#print axioms Stem.lower
#print axioms Stem.family_bound
#print axioms finite_upper
#print axioms AntiLocalization.realSized
#print axioms Stem.reap_ceiling
#print axioms Stem.terminal_generic
#print axioms Stem.diff_result
#print axioms Stem.anti_result

#print axioms Mad.infinite_row
#print axioms Stem.target_extension
#print axioms Stem.final_values
#print axioms Stem.colors
#print axioms Stem.adds_matches
#print axioms Stem.thin
#print axioms Stem.insert_slalom
#print axioms AntiLocalization.old_slalom
#print axioms AntiLocalization.avoids_prefix
#print axioms Stem.two_ways
#print axioms Stem.ed_difference
#print axioms Stem.anti_difference

#print axioms InternalRelation.Reduces.dual
#print axioms InternalRelation.Maps.image
#print axioms InternalRelation.Reduces.upper
#print axioms InternalRelation.Reduces.below
#print axioms InternalRelation.equivalent
#print axioms WidthCoding.test_row
#print axioms WidthCoding.encode
#print axioms WidthCoding.project_real
#print axioms WidthCoding.agreement
#print axioms WidthCoding.enumeration
#print axioms WidthCoding.spread_agreement
#print axioms WidthCoding.to_functions
#print axioms WidthCoding.of_functions

#print axioms Characteristics.split_number
#print axioms Characteristics.ph_of_cf_s
#print axioms Characteristics.centered_of_miss
#print axioms Characteristics.existence
#print axioms Characteristics.p_le_h
#print axioms Characteristics.h_le_cf_s
#print axioms Characteristics.h_regular
#print axioms Characteristics.b_number
#print axioms Characteristics.d_number
#print axioms Characteristics.b_le_cf_d
#print axioms Characteristics.s_le_cf_d
#print axioms Characteristics.b_regular
#print axioms Characteristics.regular_of_split_continuum
#print axioms Characteristics.bd_existence
#print axioms Characteristics.sparse_refinement
#print axioms Characteristics.sparse_bound
#print axioms Characteristics.dense_from_unbounded
#print axioms Characteristics.h_le_b

#print axioms WidthCoding.blocks
#print axioms WidthCoding.code_prefixes
#print axioms WidthCoding.unpack
#print axioms WidthCoding.bounded_unpack
#print axioms WidthCoding.capture_unpack
#print axioms WidthCoding.local_reduction
#print axioms WidthCoding.countable_slots
#print axioms InternalRelation.minimum_iff
#print axioms InternalRelation.exists_minimum
#print axioms InternalRelation.Minimum.unique
#print axioms InternalRelation.Reduces.le

#print axioms WidthCoding.difference_family
#print axioms WidthCoding.finite_threshold
#print axioms WidthCoding.distinct_on_tail
#print axioms WidthCoding.take_ed_family
#print axioms WidthCoding.narrow_captured
#print axioms WidthCoding.finite_liminf
#print axioms WidthCoding.narrow
#print axioms WidthCoding.capture_below
#print axioms WidthCoding.no_small_cover
#print axioms WidthCoding.narrow_escape
#print axioms WidthCoding.escaping_codes
#print axioms WidthCoding.no_capture

#print axioms successor_over_for
#print axioms Miller.checked_factor_for
#print axioms Miller.checked_iteration_for
#print axioms unbounded_limit_for
#print axioms WeakBounding.space_directed
#print axioms WeakBounding.escape
#print axioms WeakBounding.witnesses
#print axioms WeakBounding.Witnesses.escape_at
#print axioms WeakBounding.in_row
#print axioms WeakBounding.escape_set
#print axioms WeakBounding.limit
#print axioms WeakBounding.iteration
#print axioms WeakBounding.derives
#print axioms WeakBounding.preserves
#print axioms Frechet.ceiling
#print axioms Frechet.estimate
#print axioms Frechet.good
#print axioms Frechet.name_good
#print axioms Frechet.preserve
#print axioms Frechet.step

#print axioms WeakBounding.full_unbounded
#print axioms WeakBounding.same_first
#print axioms WeakBounding.least
#print axioms WeakBounding.one

#print axioms Stem.Limit.free
#print axioms Stem.Limit.common
#print axioms Stem.Limit.rank
#print axioms Stem.Limit.reflect
#print axioms Stem.Limit.unique_ed
#print axioms Stem.Limit.ed_promise
#print axioms Stem.Limit.slot_size
#print axioms Stem.Limit.anti_promise
#print axioms Stem.Limit.assemble
#print axioms Stem.Limit.linked
#print axioms Stem.Limit.sigma
#print axioms Stem.Limit.ed_sigma
#print axioms Stem.Limit.anti_sigma
#print axioms EventuallyDifferent.derives_sigma_frechet
#print axioms AntiLocalization.derives_sigma_frechet
#print axioms EventuallyDifferent.derives_weak_iteration
#print axioms AntiLocalization.derives_weak_iteration
#print axioms Stem.ed_separated
#print axioms Stem.anti_separated

#print axioms CheckedLaw.derives
#print axioms CheckedLaw.preserves
#print axioms CheckedLaw.iteration
#print axioms CheckedLaw.of_sigma
#print axioms BlockSplitting.endpoints
#print axioms BlockSplitting.countable_cover
#print axioms BlockSplitting.cutter_misses
#print axioms BlockSplitting.task
#print axioms BlockSplitting.thin_range
#print axioms BlockSplitting.family
#print axioms BlockSplitting.tail_test
#print axioms BlockSplitting.exceptions
#print axioms BlockSplitting.omega_split
#print axioms BlockSplitting.piece
#print axioms BlockSplitting.trapped
#print axioms BlockSplitting.preserve
#print axioms BlockSplitting.from_endpoints
#print axioms BlockSplitting.high
#print axioms BlockSplitting.parts
#print axioms BlockSplitting.reflect_test
#print axioms BlockSplitting.row_bound
#print axioms BlockSplitting.countable_by_rows
#print axioms BlockSplitting.low
#print axioms BlockSplitting.step
#print axioms BlockSplitting.iteration
#print axioms BlockSplitting.derives
#print axioms BlockSplitting.preserves
#print axioms BlockSplitting.least
#print axioms BlockSplitting.one
#print axioms EventuallyDifferent.derives_block_iteration
#print axioms AntiLocalization.derives_block_iteration
#print axioms Stem.ed_split
#print axioms Stem.anti_split

#print axioms Mad.Blocks.space
#print axioms Mad.Blocks.omitted
#print axioms Mad.Blocks.of_omitted
#print axioms Mad.Blocks.one_hit
#print axioms Mad.Blocks.maximal
#print axioms Mad.Blocks.seed
#print axioms Mad.Blocks.reserve
#print axioms Mad.Blocks.prefix_bound
#print axioms Mad.Blocks.diagonal
#print axioms Mad.Blocks.extend_at
#print axioms Mad.Blocks.history
#print axioms Mad.Blocks.protected_of_history
#print axioms Mad.Blocks.ground
#print axioms Mad.Blocks.image_space
#print axioms Mad.Blocks.reflect_gaps
#print axioms Mad.Blocks.reflect_live
#print axioms Mad.Blocks.from_code
#print axioms Mad.Blocks.high
#print axioms Mad.Blocks.low
#print axioms Mad.Blocks.cone
#print axioms Mad.Blocks.piece
#print axioms Mad.Blocks.reports_small
#print axioms Mad.Blocks.preserve
#print axioms Mad.Blocks.iteration
#print axioms Mad.Blocks.derives_ch
#print axioms Mad.Blocks.from_ch
#print axioms Mad.Blocks.all_rows
#print axioms Mad.Blocks.derives
#print axioms Mad.Blocks.small
#print axioms Mad.Blocks.least
#print axioms EventuallyDifferent.derives_mad_iteration
#print axioms AntiLocalization.derives_mad_iteration
#print axioms Stem.ed_tight
#print axioms Stem.anti_tight

#print axioms Definable.Result.jointly
#print axioms Definable.split_joint
#print axioms Definable.align_base
#print axioms BaireCategory.restrict_code
#print axioms BaireCategory.meager_iff
#print axioms BaireCategory.pad
#print axioms BaireCategory.code_family
#print axioms BaireCategory.reflect_dense
#print axioms BaireCategory.fusion
#print axioms BaireCategory.comeager
#print axioms BaireCategory.proper
#print axioms BaireCategory.avoided
#print axioms BaireCategory.one_meager
#print axioms BaireCategory.singletons
#print axioms BaireCategory.non_of_avoid
#print axioms BaireCategory.lift_row
#print axioms BaireCategory.adds_cohen
#print axioms BaireCategory.no_cover
#print axioms BaireCategory.category_model
#print axioms BaireCategory.ed_category
#print axioms BaireCategory.anti_category

#print axioms BaireCategory.merge_codes
#print axioms BaireCategory.countable_union
#print axioms BaireCategory.box_thin
#print axioms BaireCategory.advance
#print axioms BaireCategory.estimate
#print axioms BaireCategory.avoid_in_box
#print axioms BaireCategory.bound_boxes
#print axioms BaireCategory.union_test
#print axioms BaireCategory.box_reduction
#print axioms BaireCategory.add_le_b
#print axioms BaireCategory.d_le_cof
#print axioms BaireCategory.non_iff
#print axioms BaireCategory.bounded_meager
#print axioms BaireCategory.cone_reduction
#print axioms BaireCategory.b_le_non
#print axioms BaireCategory.cov_le_d
#print axioms BaireCategory.base_size
#print axioms BaireCategory.add_large
#print axioms BaireCategory.add_one
#print axioms BaireCategory.cof_continuum
#print axioms BaireCategory.add_le_cov
#print axioms BaireCategory.non_le_cof
#print axioms BaireCategory.existence
#print axioms BaireCategory.realizes
#print axioms BaireCategory.derives_laws
#print axioms BaireCategory.full_values
#print axioms BaireCategory.ed_four
#print axioms BaireCategory.anti_four

#print axioms BaireCategory.splice
#print axioms BaireCategory.restore
#print axioms BaireCategory.reach
#print axioms BaireCategory.ready_except
#print axioms BaireCategory.schedule
#print axioms BaireCategory.follow_word
#print axioms BaireCategory.exceptional_set
#print axioms BaireCategory.budgets
#print axioms BaireCategory.successful
#print axioms BaireCategory.respond
#print axioms BaireCategory.common_pattern
#print axioms BaireCategory.common_bound
#print axioms BaireCategory.add_eq_min
#print axioms BaireCategory.product_base
#print axioms BaireCategory.cof_eq_max
#print axioms BaireCategory.equations
#print axioms BaireCategory.derives_identities
#print axioms BaireCategory.at_high_b
#print axioms BaireCategory.high_hechler
#print axioms BaireCategory.hechler_category

#print axioms BaireCategory.avoids_of_bound
#print axioms BaireCategory.decide_digit
#print axioms BaireCategory.visit
#print axioms BaireCategory.guide
#print axioms BaireCategory.fallback
#print axioms BaireCategory.envelope
#print axioms BaireCategory.invariant
#print axioms BaireCategory.play
#print axioms BaireCategory.visit_on_match
#print axioms BaireCategory.run_real
#print axioms BaireCategory.predict
#print axioms BaireCategory.meet_family
#print axioms BaireCategory.below_cov
#print axioms BaireCategory.matches_of_captures
#print axioms BaireCategory.bounded_at
#print axioms BaireCategory.two_ways
#print axioms BaireCategory.add_lower
#print axioms BaireCategory.high_cover

#print axioms BaireCategory.select_envelopes
#print axioms BaireCategory.real_from_pair
#print axioms BaireCategory.product_positive
#print axioms BaireCategory.cofinal_from_hits
#print axioms BaireCategory.matches_of_capture
#print axioms BaireCategory.hit_reduction

#print axioms BaireCategory.state_bounds
#print axioms BaireCategory.play_bounded
#print axioms BaireCategory.motion_real
#print axioms BaireCategory.reservoir
#print axioms BaireCategory.offer
#print axioms BaireCategory.pick_coordinates
#print axioms BaireCategory.offers
#print axioms BaireCategory.copy_offers
#print axioms BaireCategory.partial_matcher
#print axioms BaireCategory.envelope_large
#print axioms BaireCategory.crossing
#print axioms BaireCategory.horizons
#print axioms BaireCategory.below_cut
#print axioms BaireCategory.fits_or_smaller
#print axioms BaireCategory.good_trials
#print axioms BaireCategory.timed_play
#print axioms BaireCategory.timed_visit
#print axioms BaireCategory.first_test
#print axioms BaireCategory.second_test
#print axioms BaireCategory.solve_tests
#print axioms BaireCategory.match_tests
#print axioms BaireCategory.meet_by_matches
#print axioms BaireCategory.below_cov_of_matches
#print axioms BaireCategory.hitting_large
#print axioms BaireCategory.hitting_square
#print axioms BaireCategory.positive_of_hits
#print axioms BaireCategory.miss_set
#print axioms BaireCategory.incidence_to_difference
#print axioms BaireCategory.cover_iff_difference
#print axioms BaireCategory.non_iff_difference
#print axioms BaireCategory.same_minimum
#print axioms BaireCategory.category_equivalence

#print axioms BaireCategory.incidence_to_reaping
#print axioms BaireCategory.common_split
#print axioms BaireCategory.omega_split_of_non
#print axioms BaireCategory.cov_le_reap

#print axioms CheckedLaw.derives_support
#print axioms CheckedLaw.preserves_support
#print axioms RowQuotient.meet_requests
#print axioms BaireCategory.meet_offers
#print axioms BaireCategory.trace_witness
#print axioms BaireCategory.read_meets
#print axioms BaireCategory.preserve_trace
#print axioms BaireCategory.derives_millerNonmeager
#print axioms BaireCategory.miller_uniformity

#print axioms Narrow.split_budget
#print axioms Narrow.diagonal
#print axioms Narrow.absorb
#print axioms Narrow.compose
#print axioms Narrow.successor_row
#print axioms Narrow.bounded_limit

#print axioms CheckedLaw.derives_transfer
#print axioms CheckedLaw.preserves_transfer
#print axioms RowQuotient.Guided.serial
#print axioms Bounding.choose_answers
#print axioms Bounding.slot_sequence
#print axioms Bounding.countable_limit
#print axioms Narrow.captured_of_tables
#print axioms Narrow.envelope
#print axioms Narrow.hull_envelope
#print axioms Narrow.countable_limit
#print axioms Narrow.iteration
#print axioms Narrow.derives
#print axioms Narrow.preserves
#print axioms Narrow.step_of_tables

#print axioms BinaryTree.sacks_thin
#print axioms BinaryTree.silver_thin
#print axioms BinaryTree.run_of_steps
#print axioms BinaryTree.schedule
#print axioms Narrow.assemble
#print axioms BinaryTree.crossing
#print axioms BinaryTree.captures
#print axioms Sacks.derives_laver_iteration
#print axioms Silver.derives_laver_iteration
#print axioms Narrow.derives_sacks
#print axioms Sacks.derives_sacks_iteration
#print axioms Silver.derives_sacks_iteration

#print axioms Narrow.relation_size
#print axioms Narrow.successor_width
#print axioms Narrow.old_slaloms

#print axioms Laver.avoid_barrier
#print axioms Narrow.pure_block
#print axioms Narrow.cover_word
#print axioms Narrow.windows
#print axioms Laver.read_block
#print axioms Laver.finite_cover
#print axioms Laver.play
#print axioms Laver.slow_fusion
#print axioms Laver.table_capture
#print axioms Laver.narrow_step
#print axioms Laver.derives_laver_iteration

#print axioms Narrow.outside
#print axioms Narrow.separate
#print axioms Narrow.derives_separated
#print axioms BaireCategory.old_reals
#print axioms BaireCategory.cov_one
#print axioms BaireCategory.laver_cover

#print axioms Mathias.fusion
#print axioms Mathias.align
#print axioms Mathias.reject_next
#print axioms Mathias.pure_decision
#print axioms Mathias.table_capture
#print axioms Mathias.derives_laver_iteration

#print axioms BaireCategory.Pseudo.trials_centered
#print axioms BaireCategory.Pseudo.below_p
#print axioms BaireCategory.Pseudo.p_le_add
#print axioms BaireCategory.Pseudo.p_of_small_cover
#print axioms BaireCategory.Pseudo.derives_laws

#print axioms Laver.weave
#print axioms Laver.prune
#print axioms Laver.step_by
#print axioms Laver.fusion_branches
#print axioms Miller.omega_split_of_rows
#print axioms Laver.pave_again
#print axioms Laver.stabilize
#print axioms Laver.bounded_tree
#print axioms Laver.pave_colour
#print axioms Laver.paved_fusion
#print axioms Laver.guard_master
#print axioms Laver.guard_club
#print axioms Laver.split_base
#print axioms Laver.guard_hull
#print axioms Laver.resolve_rows
#print axioms Laver.preserve_omega_split
#print axioms Laver.derives_omega_split

#print axioms RowQuotient.advance_selected
#print axioms RowQuotient.padded_table
#print axioms RowQuotient.decode_iff
#print axioms RowQuotient.readers
#print axioms RowQuotient.hull_table
#print axioms RowQuotient.split_by_readings
#print axioms RowQuotient.read_row
#print axioms RowQuotient.respond
#print axioms RowQuotient.reading_seed
#print axioms RowQuotient.split_schedule
#print axioms RowQuotient.guarded_iff
#print axioms RowQuotient.advance_guard
#print axioms RowQuotient.run_enriched
#print axioms RowQuotient.fuse_schedule
#print axioms RowQuotient.guarded_thread
#print axioms RowQuotient.guarded_limit
#print axioms RowQuotient.interval_comp
#print axioms RowQuotient.interval_induction
#print axioms RowQuotient.interval_iff
#print axioms RowQuotient.guarded_induction
#print axioms RowQuotient.split_of_adjacent

#print axioms RowQuotient.select_partial
#print axioms RowQuotient.read_presentation
#print axioms RowQuotient.chart_name
#print axioms RowQuotient.chart_value
#print axioms RowQuotient.chart_selector
#print axioms RowQuotient.identify_base
#print axioms RowQuotient.lifted_club
#print axioms RowQuotient.guarded_read
#print axioms RowQuotient.guarded_lower
#print axioms RowQuotient.force_guarded
#print axioms RowQuotient.recover_rows
#print axioms RowQuotient.chart_answers
#print axioms RowQuotient.chart_crossing
#print axioms RowQuotient.guarded_transfer
#print axioms RowQuotient.laver_guarded_step
#print axioms RowQuotient.laver_guarded_seed
#print axioms Laver.derives_splitting_iteration
#print axioms Laver.preserves_splitting

#print axioms Definable.old_family
#print axioms Laver.small_rows

#print axioms small_layers
#print axioms reflecting_schema
#print axioms RowTrace.local_image
#print axioms RowTrace.decode_image
#print axioms RowTrace.seen_image
#print axioms RowTrace.checked_table
#print axioms RowTrace.tag_table
#print axioms RowTrace.local_code
#print axioms RowTrace.section_in_prefix
#print axioms RowTrace.joint_row
#print axioms RowTrace.early_names
#print axioms RowTrace.eventually_marked
#print axioms RowTrace.approximate
#print axioms RowTrace.tall_pull
#print axioms RowTrace.continuous
#print axioms RowTrace.batch_bound
#print axioms RowTrace.close_layers
#print axioms RowTrace.reflect_family

#print axioms Characteristics.Cone.listing
#print axioms Characteristics.Cone.infinite_image
#print axioms Characteristics.Cone.pull_dense
#print axioms Characteristics.Cone.lift_meet
#print axioms Characteristics.Cone.pullbacks
#print axioms Characteristics.Cone.no_miss
#print axioms Mathias.meet_section
#print axioms Mathias.refinements
#print axioms Mathias.meet_reflected
#print axioms Mathias.diagonal_at
#print axioms Mathias.h_of_diagonal
#print axioms Mathias.high_h
#print axioms Mathias.derives_distributivity

#print axioms Characteristics.Groupwise.dense_open
#print axioms Characteristics.Groupwise.interval
#print axioms Characteristics.Groupwise.pull_blocks
#print axioms Characteristics.Groupwise.pair_escape
#print axioms Characteristics.Groupwise.alternatives
#print axioms Characteristics.Groupwise.thick_gaps
#print axioms Characteristics.Groupwise.cofinal_witness
#print axioms Characteristics.Groupwise.simultaneous
#print axioms Characteristics.Groupwise.intersection
#print axioms Characteristics.Groupwise.g_regular
#print axioms Characteristics.Groupwise.g_le_cf_d
#print axioms Characteristics.Groupwise.g_le_d
#print axioms Characteristics.Groupwise.g_le_continuum
#print axioms Characteristics.Groupwise.derives_laws

#print axioms GroupwiseTrees.miller_pruning
#print axioms GroupwiseTrees.laver_pruning
#print axioms GroupwiseTrees.extend
#print axioms GroupwiseTrees.costs
#print axioms GroupwiseTrees.prune
#print axioms GroupwiseTrees.real
#print axioms GroupwiseTrees.meet_reflected
#print axioms GroupwiseTrees.exact_value
#print axioms GroupwiseTrees.diagonal_at
#print axioms GroupwiseTrees.high_g
#print axioms GroupwiseTrees.derives_miller
#print axioms GroupwiseTrees.derives_laver

#print axioms Silver.splitter
#print axioms Definable.supported_prefix
#print axioms Silver.lower
#print axioms Silver.derives_reaping

#print axioms PPoint.play
#print axioms Sacks.fixed_side
#print axioms Sacks.preserve_pbase
#print axioms Miller.pbase_all_for
#print axioms Sacks.derives_pbase_iteration
#print axioms Sacks.preserves_pbase
#print axioms Sacks.derives_small_point

#print axioms RowQuotient.trace_seed_for
#print axioms BinaryTree.reflect_graft
#print axioms BinaryTree.handles_hull
#print axioms BinaryTree.trace_guide
#print axioms BinaryTree.guides
#print axioms Miller.one_hit_all_for
#print axioms Miller.tight_mad_of_one_hit
#print axioms Miller.omega_split_all_for
#print axioms BaireCategory.derives_nonmeager
#print axioms Mad.derives_tight
#print axioms Mad.small_tight
#print axioms Sacks.derives_hit_iteration
#print axioms Sacks.derives_tight_iteration
#print axioms Sacks.derives_splitting_iteration
#print axioms Sacks.derives_nonmeager_iteration
#print axioms Sacks.tight_one
#print axioms Silver.derives_hit_iteration
#print axioms Silver.derives_tight_iteration
#print axioms Silver.derives_splitting_iteration
#print axioms Silver.derives_nonmeager_iteration
#print axioms Silver.tight_one

#print axioms CantorMass.divide
#print axioms CantorMass.pieces
#print axioms CantorMass.upper_sum
#print axioms CantorMass.lower_sum
#print axioms CantorMass.free_bits
#print axioms CantorMass.start
#print axioms CantorMass.cost_union
#print axioms CantorMass.large_family
#print axioms CantorMass.pair_cost
#print axioms CantorMass.pull_open
#print axioms CantorMass.compact
#print axioms CantorMass.compact_piece
#print axioms CantorMass.sweep
#print axioms CantorMass.tube_bits
#print axioms CantorMass.singleton
#print axioms CantorMass.proper
#print axioms CantorMass.geometric
#print axioms CantorMass.limsup_null
#print axioms CantorMass.countable_union
#print axioms CantorMass.countable
#print axioms CantorMass.derives_laws

#print axioms CantorMass.approximate
#print axioms CantorMass.residuals
#print axioms CantorMass.hits
#print axioms CantorMass.tests
#print axioms CantorMass.countable_book
#print axioms CantorMass.to_local
#print axioms CantorMass.derives_clopenTests

#print axioms InternalRelation.Reduces.trans
#print axioms CantorMass.missed_columns
#print axioms CantorMass.exceptions
#print axioms CantorMass.trap
#print axioms CantorMass.nested_point
#print axioms CantorMass.captures
#print axioms CantorMass.from_local
#print axioms CantorMass.union_iff
#print axioms CantorMass.positive_iff
#print axioms CantorMass.inequalities
#print axioms CantorMass.middle
#print axioms CantorMass.cross

#print axioms CantorMass.derives_null
#print axioms CantorMass.small_cover

#print axioms CantorMass.incidence_to_reaping
#print axioms CantorMass.simultaneous

#print axioms Centered.name_guess
#print axioms Centered.derives_noRandom
#print axioms Centered.predict_limit
#print axioms Centered.small_cover

#print axioms Stem.merge_stem
#print axioms Centered.joint_name
#print axioms Centered.sigma_stems
#print axioms Centered.derives_initial
#print axioms Centered.derives_hechler
#print axioms Centered.derives_ed
#print axioms Centered.derives_anti
#print axioms Centered.hechler_cover
#print axioms Centered.ed_cover
#print axioms Centered.anti_cover

#print axioms CantorMass.supremum
#print axioms CantorMass.sup_bound
#print axioms CantorMass.ccc
#print axioms CantorMass.derives_complete
#print axioms CantorMass.derives_fatou

#print axioms RandomGame.derives_games
#print axioms RandomGame.derives_response

#print axioms RandomCode.derives_coding
#print axioms RandomCode.read_all
#print axioms RandomCode.misses_of_reader

#print axioms RandomTree.survivors
#print axioms RandomTree.protect
#print axioms RandomTree.miller_step
#print axioms RandomTree.laver_step
#print axioms RandomTree.derives_treeLaw

#print axioms RandomPreservation.derives_step
#print axioms RandomIteration.master_iff
#print axioms RandomIteration.read_seed
#print axioms RandomIteration.master_zero

#print axioms RandomIteration.pledge
#print axioms RandomIteration.realize_window
#print axioms RandomIteration.shift_seed
#print axioms RandomIteration.pass_trial

#print axioms RandomIteration.uniform_tail
#print axioms RandomIteration.advance
#print axioms RandomIteration.combine
#print axioms RandomIteration.stages

#print axioms RowQuotient.fuse_schedule_with
#print axioms RandomIteration.Aligned.every_cutoff
#print axioms RandomIteration.fuse
#print axioms RandomIteration.of_adjacent

#print axioms RandomIteration.send_table
#print axioms RandomIteration.force_reply
#print axioms RandomIteration.outcome
#print axioms RandomIteration.transfer
#print axioms RandomIteration.adjacent_step
#print axioms RandomIteration.stage_seed
#print axioms RandomIteration.miller_factor
#print axioms RandomIteration.laver_factor

#print axioms RandomIteration.dense
#print axioms RandomIteration.derives_positive
#print axioms RandomIteration.derives_miller
#print axioms RandomIteration.derives_laver
#print axioms RandomIteration.preserves_positive
#print axioms RandomIteration.miller_small
#print axioms RandomIteration.laver_small

#print axioms Matrix.complete_iff
#print axioms Matrix.model
#print axioms Matrix.limit
#print axioms Matrix.Relative.generic
#print axioms Matrix.Square.complete
#print axioms Matrix.Square.next
#print axioms Matrix.derives_coherence
#print axioms Matrix.derives_lift
#print axioms Matrix.rule
#print axioms Matrix.derives_grids
#print axioms Matrix.derives_chain
#print axioms Matrix.derives_sources
#print axioms Matrix.derives_ground
#print axioms Matrix.derives_products
#print axioms Matrix.derives_cohen

#print axioms Matrix.derives_vertical
#print axioms Matrix.derives_reading
#print axioms Matrix.appears_iff
#print axioms Matrix.appears_function
#print axioms Matrix.appears_family
#print axioms Matrix.derives_support
#print axioms Matrix.derives_cohen_support

#print axioms Matrix.derives_rectangles
#print axioms Matrix.derives_projection
#print axioms Matrix.paired
#print axioms Matrix.paired_embedding
#print axioms Matrix.slot_generic
#print axioms Matrix.derives_axes
#print axioms Matrix.derives_cohen_matrix
#print axioms Matrix.coordinate_value
#print axioms Matrix.simultaneous

#print axioms Matrix.derives_cohen_letters
#print axioms Matrix.strong_matches
#print axioms Matrix.derives_cohen_family
#print axioms Matrix.density
#print axioms proper_continuum_of_codes
#print axioms Matrix.derives_cohen_cardinal
#print axioms Matrix.successor_power
#print axioms Matrix.derives_cohen_two
#print axioms Matrix.cohen_two_consistent
#print axioms Matrix.meeting

#print axioms Cones.derives_laws
#print axioms Cones.derives_transport
#print axioms Cones.lcu_cf
#print axioms Cones.exact_of_lcu_cob
#print axioms Cones.derives_matrix
#print axioms Cones.derives_preservation
#print axioms Cones.derives_uniform
#print axioms Cones.derives_ground_index

#print axioms Submatrix.derives_complete
#print axioms Submatrix.derives_nice
#print axioms Submatrix.derives_order_rule
#print axioms Submatrix.derives_restriction
#print axioms Submatrix.derives_bounded_restriction
#print axioms Submatrix.derives_realization
#print axioms Submatrix.derives_equivalence
#print axioms Submatrix.derives_preservation
#print axioms Submatrix.derives_opposite_preservation

#print axioms Matrix.bound_by_range
#print axioms Matrix.count_by_range
#print axioms Submatrix.derives_hulls
#print axioms Submatrix.derives_thinning
#print axioms Submatrix.derives_simultaneous
#print axioms Submatrix.derives_preparation

#print axioms Submatrix.derives_reduction
#print axioms DiagramCodes.derives_diagramReduction
#print axioms DiagramCodes.derives_suborder

#print axioms DiagramCodes.derives_maximumReduction
#print axioms DiagramCodes.construction_of_inputs
#print axioms DiagramCodes.relative_to_inputs
#print axioms Guardrail.derives_extension
#print axioms Guardrail.derives_delta
#print axioms Guardrail.derives_knaster
#print axioms Guardrail.derives_preservation

#print axioms Guardrail.derives_truth
#print axioms Guardrail.correct
#print axioms Guardrail.derives_maintenance
#print axioms Guardrail.derives_iteration

#print axioms Matrix.initial_run
#print axioms Matrix.adaptive
#print axioms Guardrail.choose_stage
#print axioms Guardrail.derives_choice
#print axioms Guardrail.derives_adaptive

#print axioms Guardrail.Eventual.derives_law
#print axioms Guardrail.Eventual.derives_stage
#print axioms Guardrail.Eventual.generic
#print axioms Guardrail.Eventual.read_stage

#print axioms Guardrail.Small.derives_law
#print axioms Guardrail.Small.derives_stage
#print axioms Guardrail.Small.derives_cohen
#print axioms Guardrail.Small.image_generic
#print axioms Guardrail.Small.read_stage

#print axioms Guardrail.Escape.derives_block
#print axioms Guardrail.Escape.block
#print axioms Guardrail.Escape.edit_cluster

#print axioms Guardrail.Prediction.derives_law
#print axioms Guardrail.Prediction.derives_good
#print axioms Guardrail.Prediction.limit
#print axioms Guardrail.Prediction.successor

#print axioms Guardrail.Prediction.derives_systems
#print axioms Guardrail.Prediction.positive_count
#print axioms Guardrail.Prediction.derives_randomLaw
#print axioms Guardrail.Prediction.derives_familyLaw

#print axioms RandomCode.code_series
#print axioms Guardrail.Random.construct
#print axioms Guardrail.Random.generic
#print axioms Guardrail.Random.derives_law

#print axioms Stem.natural_dense
#print axioms Localization.slalom_of_cells
#print axioms Guardrail.Restricted.trim
#print axioms Guardrail.Restricted.hechler_generic
#print axioms Guardrail.Restricted.loc_generic
#print axioms Guardrail.Restricted.derives_law

#print axioms Submatrix.pack_in
#print axioms Guardrail.Prediction.capture_small
#print axioms Guardrail.Bookkeeping.recover
#print axioms Guardrail.Bookkeeping.family
#print axioms Guardrail.Bookkeeping.derives_law

#print axioms Guardrail.Preliminary.derives_mixture
#print axioms Guardrail.Preliminary.Frame.short_tail
#print axioms Guardrail.Preliminary.Frame.bounds
#print axioms Guardrail.Preliminary.Frame.bands
#print axioms Guardrail.Preliminary.derives_inputs
#print axioms Guardrail.Preliminary.derives_construction
#print axioms DiagramCodes.read_aleph
#print axioms DiagramCodes.derives_maximum
#print axioms DiagramCodes.derives_maximumAleph
#print axioms DiagramCodes.maximum_relative
#print axioms DiagramCodes.maximumAleph_relative
#print axioms DiagramCodes.maximum_model
#print axioms DiagramCodes.maximumAleph_consistent
#print axioms DiagramCodes.maximum_consistent

#print axioms Characteristics.Towers.derives_bounds
#print axioms Characteristics.Towers.chain_select
#print axioms Characteristics.Towers.fuse
#print axioms Characteristics.Towers.gap

#print axioms Characteristics.Towers.colors
#print axioms Characteristics.Towers.Pairs.raise
#print axioms Characteristics.Towers.Pairs.tables
#print axioms Characteristics.Towers.Pairs.bounds
#print axioms Characteristics.Towers.asymmetric
#print axioms Characteristics.Towers.interpolate
#print axioms Characteristics.Towers.tower_at_p
#print axioms Characteristics.Towers.t_le_p
#print axioms Characteristics.Towers.p_eq_t
#print axioms Characteristics.Towers.derives_pseudoTower

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut count : Nat := 0
  let mut thms : Nat := 0
  for (name, info) in env.constants.toList do
    if (name.toString.splitOn ".").contains "InfinitaryCombinatorics" then
      count := count + 1
      if info.isTheorem then thms := thms + 1
      for ax in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {name}"
  unless thms > 0 do throwError "No local theorems found"
  logInfo m!"Audited {count} countable-support declarations including {thms} theorem constants"
