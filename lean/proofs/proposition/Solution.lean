import Target
import Tongjun.Identity

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  rw [← Tongjun.lhs n hn, Tongjun.expand, Tongjun.mirror, Tongjun.first_sum,
    Tongjun.second_sum, Tongjun.third_sum]
  ring
