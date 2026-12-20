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
