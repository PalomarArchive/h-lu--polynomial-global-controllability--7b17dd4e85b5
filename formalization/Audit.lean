import Bridge

open GC

-- Principal statements, including all hypotheses and the order of quantifiers.
#print GC.Target.theorem_1_3
#print GC.Target.general
#print GC.Target.fixed
#print GC.Target.classification
#print GC.Global
#print GC.Prescribed
#print GC.NoPatch
#print GC.Barrier
#print GC.Trajectory
#print GC.AnyTransfer
#print GC.lastSystem
#print GC.Test.solution
#print GC.Test.Unbounded
#check GC.Test.rounding
#check GC.Test.positive
#check GC.Test.obstruction
#check GC.Test.five
#check GC.Test.proposition_3_4
#check GC.Test.extended
#check GC.Test.Codes.damped_upper
#check GC.Multi.integer_bridge
#check GC.Target.integer_codes
#check GC.Target.restricted_cases
#check GC.Plant.exact_fold
#check GC.Integrator.prescribed
#check GC.Euler.checked_endpoint
#check GC.Arithmetic.total_complete


-- The frozen statement, the two exact code grammars and all eight sides.
#check GC.theorem_1_3
#check GC.Target.theorem_1_3_proved
#check GC.Target.theorem_1_3_AC
#print GC.Arithmetic.Pi2
#print GC.Arithmetic.Sigma2
#print GC.Arithmetic.Complete
#print ManyOneReducible
#print GC.Target.valid
#print GC.Target.inputOK
#print GC.Target.validDrift
#print GC.Target.driftOK
#print GC.Target.field
#print GC.Target.drift
#print GC.Target.restricted
#print GC.Solves
#print GC.Reach
#print GC.Plays
#print GC.AEFlow
#print GC.Target.FreeAC
#print GC.Target.TimedAC
#check GC.Target.general_syntax
#check GC.Target.scalar_syntax
#check GC.Target.dimension_formula
#check GC.Target.scalar_polynomial
#print GC.Quad.Realizes
#check GC.Arithmetic.prefix_matrices
#check GC.Arithmetic.total_matrices
#print GC.Target.Implements
#check GC.Target.fixed_complete
#print GC.Target.Represents
#check GC.Target.total_programs
#check GC.Target.simultaneous_programs
#check GC.Target.simultaneous_failure_programs
#print GC.Cert.pointTest
#print GC.Cert.passes
#print GC.Cert.Verifies
#check GC.Cert.compact_test
#check GC.Cert.checks_iff
#check GC.Cert.ordinary_iff
#check GC.Cert.timed_iff
#check GC.Target.verifier_specs
#check GC.Target.general_free_pi2
#check GC.Target.general_free_failure_sigma2
#check GC.Target.general_timed_pi2
#check GC.Target.general_timed_failure_sigma2
#check GC.Target.scalar_free_pi2
#check GC.Target.scalar_free_failure_sigma2
#check GC.Target.scalar_timed_pi2
#check GC.Target.scalar_timed_failure_sigma2

-- The finite template, the program indices, and the equation it computes.
#print GC.Arithmetic.Decides
#print GC.Arithmetic.search
#print GC.Arithmetic.machine
#check GC.Arithmetic.machine_iff
#check GC.Arithmetic.pinned_prefix
#print GC.Test.Codes.pinCode
#print GC.Test.Height.system
#print GC.Target.rotate
#print GC.Target.FollowsPaper
#print GC.Target.instantiate
#print GC.Target.compilePair
#print GC.Target.compileSearch
#check GC.Target.template_spec
#check GC.Target.template_length
#check GC.Target.reduction_formula
#check GC.Target.pair_spec
#check GC.Target.search_spec
#check GC.Target.uniform_reductions
-- Consequences of individual certificates, including actual trajectories.
#print GC.Cert.Regular
#check GC.Cert.ordinary_rank
#check GC.Cert.clock_rank
#print GC.Cert.Covers
#print GC.Cert.certificate
#print GC.Cert.accept
#print GC.Cert.reject
#print GC.Cert.checkAt
#check GC.Cert.general_box
#check GC.Cert.scalar_box
#check GC.Examples.integrator_certificates
#check GC.Examples.asymmetric_certificates
#check GC.Examples.finite_escape
#check GC.Examples.escape_rejected

-- Two executable certificate formats, including actual successes.
#print GC.Cert.Direct.test
#print GC.Cert.Direct.short
#print GC.Cert.boxTest
#check GC.JointAnalytic.brouwer_parameter
#check GC.Cert.Direct.one_piece
#check GC.Cert.Direct.short_transfer
#check GC.Cert.general_boxTest
#check GC.Cert.scalar_boxTest
#check GC.Target.box_verifier_specs
#print GC.Target.ReturnsBit
#print GC.Target.DecisionPrograms
#check GC.Target.all_decision_programs
#check GC.Examples.escape_accepts
#check GC.Examples.escape_transfers
#check GC.Examples.escape_boundary_rejected
#check GC.Examples.timed_accepts
#check GC.Examples.integrator_timed_box

-- Closed-interval control convention and the literal two endpoint maps.
#print GC.Frozen.Control
#print GC.Frozen.Steers
#print GC.Frozen.FreeTime
#print GC.Frozen.EveryTime
#print GC.Frozen.Certified
#check GC.Frozen.steers_iff
#check GC.Frozen.no_common_bound
#check GC.Frozen.theorem_1_3_partition
#print GC.Cert.OnDomain
#check GC.Cert.free_endpoint_rank
#check GC.Cert.joint_endpoint_rank

-- Section 4, rational closed boxes, including the clocked slice.
#print GC.Cert.outer
#print GC.Cert.UniformFamily
#print GC.Cert.Supported
#print GC.Cert.CoverUsing
#print GC.Cert.FiniteCover
#print GC.Cert.families
#print GC.Cert.Uses
#check GC.Cert.outer_iff
#check GC.Cert.neighborhood
#check GC.Cert.supported_sound
#check GC.Cert.supported_nonempty
#check GC.Cert.ordinary_using
#check GC.Cert.timed_using
#check GC.Cert.checked_covers
#print GC.WordTrajectory
#print GC.Cert.pieces
#print GC.Cert.FromList
#print GC.Cert.CoversWith
#check GC.Cert.FromList.steers
#check GC.Cert.general_words
#check GC.Cert.scalar_words

-- The four signed projection examples have one compiler.
#print GC.SignedExamples.parabola
#print GC.SignedExamples.line
#print GC.SignedExamples.noPoint
#print GC.SignedExamples.Realizes
#print GC.SignedExamples.Positive
#print GC.SignedExamples.Negative
#check GC.SignedExamples.negative_only
#check GC.SignedExamples.line_fibres
#check GC.SignedExamples.compiled_examples

-- The same two output programs serve every source decider.
#print GC.Frozen.Obstructed
#print GC.Frozen.Outputs
#check GC.Frozen.one_compiler

#print axioms GC.reach_iff_trajectory
#print axioms GC.Segment.stable
#print axioms GC.Segment.perturb
#print axioms GC.Solves.unique
#print axioms GC.Joint.append
#print axioms GC.OnPaths.flow
#print axioms GC.Patch.has_interior
#print axioms GC.past_open
#print axioms GC.exact_arrival
#print axioms GC.Tangent.partial
#print axioms GC.NoPatch.lift
#print axioms GC.Adjoin.prescribed
#print axioms GC.Adjoin.noPatch
#print axioms GC.Integrator.ramp
#print axioms GC.Integrator.noPatch
#print axioms GC.Integrator.prescribed
#print axioms GC.Plant.reset
#print axioms GC.Plant.positive
#print axioms GC.Plant.omega_positive
#print axioms GC.Plant.spin_exists
#print axioms GC.Plant.reflection
#print axioms GC.Rotations.half
#print axioms GC.Rotations.total
#print axioms GC.Plant.lift_reach
#print axioms GC.Plant.fold_noPatch
#print axioms GC.Plant.exact_fold
#print axioms GC.rational_prescribed
#print axioms GC.Multi.fold_positive
#print axioms GC.Multi.fold_negative
#print axioms GC.Multi.drift_poly
#print axioms GC.QPoly.common
#print axioms GC.Multi.scaled_equiv
#print axioms GC.Multi.integer_fold
#print axioms GC.Multi.scaled_rational
#print axioms GC.Multi.no_transfer
#print axioms GC.Multi.integer_bridge
#print axioms GC.Arithmetic.total_complete
#print axioms GC.Arithmetic.not_total_complete
#print axioms GC.Arithmetic.prefix_re
#print axioms GC.Arithmetic.initial_complete
#print axioms GC.Euler.step
#print axioms GC.Euler.Checked.sound
#print axioms GC.Euler.checked_endpoint
#print axioms GC.Boxes.exhaust_clock
#print axioms GC.Boxes.ordinary_iff
#print axioms GC.Boxes.timed_iff
#print axioms GC.Boxes.restricted_upper
#print axioms GC.Test.angle
#print axioms GC.Test.round_form
#print axioms GC.Test.rounding
#print axioms GC.Test.cost_bound
#print axioms GC.Test.errors
#print axioms GC.Test.small_form
#print axioms GC.Test.positive
#print axioms GC.Test.bounded
#print axioms GC.Test.V_deriv
#print axioms GC.Test.damping
#print axioms GC.Test.obstruction
#print axioms GC.Test.necessary
#print axioms GC.Test.barrier
#print axioms GC.Test.noPatch
#print axioms GC.Test.piece
#print axioms GC.Test.moving
#print axioms GC.Test.gain
#print axioms GC.Test.reset_piece
#print axioms GC.Test.overshoot
#print axioms GC.Test.choose_duration
#print axioms GC.Test.five
#print axioms GC.Test.proposition_3_4
#print axioms GC.Test.paths
#print axioms GC.Test.quadratic
#print axioms GC.Test.extended
#print axioms GC.Test.Codes.matrices_onto
#print axioms GC.Test.Codes.test_rec
#print axioms GC.Test.Codes.projection_pi
#print axioms GC.Test.Codes.damped_upper
#print axioms GC.Target.valid_codes
#print axioms GC.Target.valid_drifts
#print axioms GC.Target.encode_drift
#print axioms GC.Target.decode_drift
#print axioms GC.Target.general_trajectory
#print axioms GC.Target.restricted_trajectory
#print axioms GC.Target.integer_codes
#print axioms GC.Target.restricted_cases

#print axioms Hilbert10.REPred.dioph
#print axioms Hilbert10.dioph_iff_exists_fin_mvPolynomial
#print axioms dimH_image_le_sardMoreiraBound_of_finrank_le
#print axioms brouwer_fixed_point
#print axioms GC.Quad.Presented.graph
#print axioms GC.Quad.Presented.has_squares
#print axioms GC.Quad.Presented.nonneg
#print axioms GC.Quad.represent
#print axioms GC.Quad.Q.matrix
#print axioms GC.Quad.pin_prim
#print axioms GC.Quad.specialize
#print axioms GC.PR.matrices
#print axioms GC.Arithmetic.prefix_presentation
#print axioms GC.Arithmetic.prefix_matrices
#print axioms GC.Arithmetic.total_matrices
#print axioms GC.Arithmetic.lemma_3_1
#print axioms GC.Arithmetic.damped_complete
#print axioms GC.Transfer.adjoin
#print axioms GC.Transfer.change
#print axioms GC.Test.Height.quartic
#print axioms GC.Test.Height.grouped
#print axioms GC.Test.Height.identity
#print axioms GC.Test.Height.right_deriv
#print axioms GC.Test.Height.aux_transfer
#print axioms GC.Test.Height.along
#print axioms GC.Test.Height.conjugate
#print axioms GC.Test.Height.transfer
#print axioms GC.Test.Codes.K_param
#print axioms GC.Test.Height.cubic_param
#print axioms GC.Test.Height.rows_ok
#print axioms GC.Test.Height.dimensions
#print axioms GC.Test.Height.scalar_dimension
#print axioms GC.Test.Height.compile
#print axioms GC.Target.uniform_drift
#print axioms GC.Multi.Uniform.drift
#print axioms GC.Target.compile_fold
#print axioms GC.Flat.compile
#print axioms GC.Target.embed_prim
#print axioms GC.Target.include_prim
#print axioms GC.Target.include_valid
#print axioms GC.Target.include_free
#print axioms GC.Target.include_timed
#print axioms GC.Target.hard_both
#print axioms GC.Target.total_reduction
#print axioms GC.Target.lower_bounds
#print axioms GC.Target.encode_system
#print axioms GC.Target.decode_system
#print axioms GC.Target.of_form
#print axioms GC.Target.to_form
#print axioms GC.Target.general_syntax
#print axioms GC.Target.scalar_syntax
#print axioms GC.Target.field_analytic
#print axioms GC.APaths.flow
#print axioms GC.Segment.astable
#print axioms GC.JointAnalytic.piece
#print axioms GC.JointAnalytic.family
#print axioms GC.JointAnalytic.invertible
#print axioms GC.regular_point
#print axioms GC.JointAnalytic.append_rank
#print axioms GC.JointAnalytic.rank
#print axioms GC.JointAnalytic.slice
#print axioms GC.JointAnalytic.brouwer
#print axioms GC.Cert.rational_slice
#print axioms GC.Cert.play_pack
#print axioms GC.Cert.has_script
#print axioms GC.Cert.script_sound
#print axioms GC.Cert.cap_pr
#print axioms GC.Cert.scaled_bounds
#print axioms GC.Cert.safe_eventually
#print axioms GC.Cert.recombine
#print axioms GC.Cert.Scan.sound
#print axioms GC.Cert.scan_complete
#print axioms GC.Cert.error_lt
#print axioms GC.Cert.point_sound
#print axioms GC.Cert.point_complete
#print axioms GC.Cert.point_iff
#print axioms GC.Cert.Pol.variation
#print axioms GC.Cert.grid_near
#print axioms GC.Cert.checkAt_iff
#print axioms GC.Cert.Tight.sound
#print axioms GC.Cert.Nested.uniform
#print axioms GC.Cert.passes_sound
#print axioms GC.Cert.passes_complete
#print axioms GC.Cert.compact_test
#print axioms GC.Cert.passes_pr
#print axioms GC.Cert.ev_advanceP
#print axioms GC.Cert.execute_loop
#print axioms GC.Cert.checks_iff
#print axioms GC.Cert.program_pr
#print axioms GC.Cert.program_iff
#print axioms GC.Cert.certificate_pr
#print axioms GC.Cert.cert_sound
#print axioms GC.Cert.cert_complete
#print axioms GC.Cert.stamped_iff
#print axioms GC.Cert.timed_cross
#print axioms GC.Cert.clock_onto
#print axioms GC.Cert.realize_pair
#print axioms GC.Cert.ordinary_sound
#print axioms GC.Cert.ordinary_complete
#print axioms GC.Cert.timed_sound
#print axioms GC.Cert.timed_complete
#print axioms GC.Cert.ordinary_iff
#print axioms GC.Cert.timed_iff
#print axioms GC.Cert.freeCheck_pr
#print axioms GC.Cert.timeCheck_pr
#print axioms GC.Cert.general_free_spec
#print axioms GC.Cert.general_timed_spec
#print axioms GC.Cert.scalar_free_spec
#print axioms GC.Cert.scalar_timed_spec
#print axioms GC.Target.free_upper
#print axioms GC.Target.timed_upper
#print axioms GC.Target.restricted_free_upper
#print axioms GC.Target.restricted_timed_upper
#print axioms GC.Target.general_complete
#print axioms GC.Target.fixed_complete
#print axioms GC.Target.dimension_pos
#print axioms GC.Target.dimension_formula
#print axioms GC.Target.scalar_form
#print axioms GC.Target.scalar_polynomial
#print axioms GC.Target.reduction_spec
#print axioms GC.Target.total_programs
#print axioms GC.Target.simultaneous_programs
#print axioms GC.Target.simultaneous_failure_programs
#print axioms GC.Target.verifier_specs
#print axioms GC.Plays.zero_iff
#print axioms GC.Trajectory.nonneg
#print axioms GC.trajectory_zero_iff
#print axioms GC.Quad.upper_triangular
#print axioms GC.Quad.upper_val
#print axioms GC.Quad.pin_val
#print axioms GC.Quad.pin_triangular
#print axioms GC.Test.Codes.pinCode_prim
#print axioms GC.Test.Codes.read_pin_zero
#print axioms GC.Test.Codes.read_pin_ne
#print axioms GC.Arithmetic.pinned_prefix
#print axioms GC.Arithmetic.total_of_prefix
#print axioms GC.Arithmetic.decision_code
#print axioms GC.Arithmetic.search_pr
#print axioms GC.Arithmetic.search_dom
#print axioms GC.Arithmetic.machine_pr
#print axioms GC.Arithmetic.machine_iff
#print axioms GC.Arithmetic.machine_complete
#print axioms GC.Target.Formula.run_pr
#print axioms GC.Target.Formula.Emits.correct
#print axioms GC.Target.Formula.Emits.maximum
#print axioms GC.Target.rowAt_mul
#print axioms GC.Target.Planned.mul
#print axioms GC.Target.instantiate_pr
#print axioms GC.Target.embed_joint
#print axioms GC.Target.include_joint
#print axioms GC.Target.compilePair_prim
#print axioms GC.Target.compilePair_eq
#print axioms GC.Target.compileSearch_pr
#print axioms GC.Target.template_spec
#print axioms GC.Target.template_length
#print axioms GC.Target.reduction_decode
#print axioms GC.Target.reduction_formula
#print axioms GC.Target.reduction_correct
#print axioms GC.Target.pair_eq
#print axioms GC.Target.pair_spec
#print axioms GC.Target.search_spec
#print axioms GC.Target.uniform_reductions
#print axioms GC.Cert.ordinary_rank
#print axioms GC.Cert.clock_rank
#print axioms GC.Cert.general_box
#print axioms GC.Cert.scalar_box
#print axioms GC.Examples.integrator_valid
#print axioms GC.Examples.integrator_prescribed
#print axioms GC.Examples.integrator_certificates
#print axioms GC.Examples.asym_valid
#print axioms GC.Examples.asym_free
#print axioms GC.Examples.asym_speed
#print axioms GC.Examples.asymmetric_certificates
#print axioms GC.Examples.escape_valid
#print axioms GC.Examples.escape_field
#print axioms GC.Examples.finite_escape
#print axioms GC.Examples.escape_rejected
#print axioms GC.JointAnalytic.brouwer_parameter
#print axioms GC.Cert.generalTest_covers
#print axioms GC.Cert.covers_embed
#print axioms GC.Cert.Direct.test_pr
#print axioms GC.Cert.Direct.term_le
#print axioms GC.Cert.Direct.row_le
#print axioms GC.Cert.Direct.checked_row
#print axioms GC.Cert.Direct.estimate
#print axioms GC.Cert.Direct.trial_pr
#print axioms GC.Cert.Direct.one_piece
#print axioms GC.Cert.Direct.short_transfer
#print axioms GC.Cert.Direct.trial_sound
#print axioms GC.Cert.boxTest_pr
#print axioms GC.Cert.scalarBoxTest_pr
#print axioms GC.Cert.boxTest_short
#print axioms GC.Cert.boxTest_cover
#print axioms GC.Cert.boxTest_covers
#print axioms GC.Cert.general_boxTest
#print axioms GC.Cert.scalar_boxTest
#print axioms GC.Cert.free_box_iff
#print axioms GC.Cert.timed_box_iff
#print axioms GC.Cert.box_specs
#print axioms GC.Target.box_verifier_specs
#print axioms GC.Target.bit_program
#print axioms GC.Target.ReturnsBit.decides
#print axioms GC.Target.ReturnsBit.zero
#print axioms GC.Target.decision_programs
#print axioms GC.Target.all_decision_programs
#print axioms GC.Examples.escape_accepts
#print axioms GC.Examples.escape_transfers
#print axioms GC.Examples.escape_boundary_rejected
#print axioms GC.Examples.timed_accepts
#print axioms GC.Examples.integrator_timed_box
#print axioms GC.Frozen.constant
#print axioms GC.Frozen.zero
#print axioms GC.Frozen.control_of_plays
#print axioms GC.Frozen.plays_of_control
#print axioms GC.Frozen.Control.nonneg
#print axioms GC.Frozen.Control.finite
#print axioms GC.Frozen.Control.bounded
#print axioms GC.Frozen.no_common_bound
#print axioms GC.Frozen.steers_iff
#print axioms GC.Frozen.free_iff
#print axioms GC.Frozen.every_iff
#print axioms GC.Frozen.theorem_1_3_partition
#print axioms GC.Cert.sum_lengths
#print axioms GC.Cert.positive_lengths
#print axioms GC.Cert.on_domain
#print axioms GC.Cert.free_endpoint_rank
#print axioms GC.Cert.joint_endpoint_rank
#print axioms GC.Cert.center_dense
#print axioms GC.Cert.inner_subset
#print axioms GC.Cert.center_in
#print axioms GC.Cert.outer_iff
#print axioms GC.Cert.family_zero
#print axioms GC.Cert.family_open
#print axioms GC.Cert.neighborhood
#print axioms GC.Cert.supported_zero
#print axioms GC.Cert.supported_sound
#print axioms GC.Cert.family_nonempty
#print axioms GC.Cert.supported_nonempty
#print axioms GC.Cert.cover_iff
#print axioms GC.Cert.certificate_iff_cover
#print axioms GC.Cert.sides_mem
#print axioms GC.Cert.ordinary_finite_iff
#print axioms GC.Cert.compact_slice
#print axioms GC.Cert.timed_finite_iff
#print axioms GC.Cert.checked_covers
#print axioms GC.SignedExamples.parabola_solution
#print axioms GC.SignedExamples.line_solution
#print axioms GC.SignedExamples.no_solution
#print axioms GC.SignedExamples.negative_only
#print axioms GC.SignedExamples.parabola_unbounded
#print axioms GC.SignedExamples.line_fibres
#print axioms GC.SignedExamples.line_bounded
#print axioms GC.SignedExamples.empty_bounded
#print axioms GC.SignedExamples.example_dimension
#print axioms GC.SignedExamples.compiled_examples
#print axioms GC.Cert.families_pr
#print axioms GC.Cert.certificate_with
#print axioms GC.Cert.uses_all
#print axioms GC.Cert.uses_own
#print axioms GC.Cert.family_hit
#print axioms GC.Cert.ordinary_using
#print axioms GC.Cert.timed_using
#print axioms GC.Run.wordTrajectory
#print axioms GC.WordTrajectory.run
#print axioms GC.WordTrajectory.steers
#print axioms GC.WordTrajectory.map_input
#print axioms GC.Cert.pieces_pr
#print axioms GC.Cert.pieces_bound
#print axioms GC.Cert.CoverUsing.hit
#print axioms GC.Cert.FromList.steers
#print axioms GC.Cert.ordinary_words
#print axioms GC.Cert.timed_words
#print axioms GC.Cert.general_words
#print axioms GC.Cert.scalar_words
#print axioms GC.Frozen.embed_obstruction
#print axioms GC.Frozen.outputs_of_implements
#print axioms GC.Frozen.one_compiler
#print axioms GC.Target.general_free_pi2
#print axioms GC.Target.general_free_failure_sigma2
#print axioms GC.Target.general_timed_pi2
#print axioms GC.Target.general_timed_failure_sigma2
#print axioms GC.Target.scalar_free_pi2
#print axioms GC.Target.scalar_free_failure_sigma2
#print axioms GC.Target.scalar_timed_pi2
#print axioms GC.Target.scalar_timed_failure_sigma2
#print axioms GC.Target.theorem_1_3_proved
#print axioms GC.Target.theorem_1_3_AC
#print axioms GC.theorem_1_3
