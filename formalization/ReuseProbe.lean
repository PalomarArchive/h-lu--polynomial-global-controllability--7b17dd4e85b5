import Bridge
import Mathlib.NumberTheory.Dioph
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.NumberTheory.SumFourSquares

#print Dioph
#check IsPoly
#check Dioph.pow_dioph
#check Nat.sum_four_squares
#check Nat.Partrec.Code.primrec_evaln
#check Nat.Partrec.Code.evaln_complete
#check Nat.Partrec.Code.eval_curry
#check Partrec.dom_re
#print ManyOneReducible
#check ManyOneReducible.trans
#check IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt
#check ODE_solution_unique_of_mem_Icc_right
#check dist_le_of_approx_trajectories_ODE
#check ContDiffAt.to_localInverse
#check HasStrictFDerivAt.map_nhds_eq_of_equiv
#check IsCompact.elim_finite_subcover
#check IsCompact.elim_finite_subcover_image
#check isCompact_closedBall
#check ContractingWith.fixedPoint
#print axioms GC.Arithmetic.prefix_re
#print axioms GC.Test.proposition_3_4
#print axioms GC.Target.integer_codes
