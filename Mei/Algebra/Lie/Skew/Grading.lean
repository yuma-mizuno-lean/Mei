/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.SkewForm.Radical
public import Mei.Algebra.Lie.Graded.Ray
public import Mei.Algebra.Lie.Graded.Subalgebra

/-!
# Tau Ceti's skew Lie algebra

Expose the common generators and grading in the namespace used by Mei's ray
and factorization constructions.
-/

public section

namespace Mei

export TauCeti (SkewLieAlgebra)

namespace SkewLieAlgebra

export TauCeti.SkewLieAlgebra
  (toFinsupp single single_def toFinsupp_single single_eq_zero ext induction_on
   single_lie_single single_zsmul_lie_single_zsmul lie_eq_zero_of_eq_zero
   action action_single action_single_apply grading grading_def mem_grading_iff decompose_grading
   positiveLieAlgebra positiveLieAlgebra_def mem_positiveLieAlgebra_iff
   isHomogeneous_positiveLieAlgebra positiveGrading positiveGrading_def mem_positiveGrading_iff
   single_lie_single_eq_zero_of_flip_add_eq_zero lie_eq_zero_of_flip_add_eq_zero
   positiveGrading_lie_eq_zero_of_flip_add_eq_zero action_single_eq_zero_of_flip_eq_zero
   action_eq_zero_of_eq_zero)

end SkewLieAlgebra

end Mei
