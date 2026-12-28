import Target
import Finish
import Rows

theorem wishpool_solution : wishpool_target_prop :=
  Hanna.reduce (Hanna.initial_proof Hanna.table (by decide) Hanna.check_all) Hanna.full_step
