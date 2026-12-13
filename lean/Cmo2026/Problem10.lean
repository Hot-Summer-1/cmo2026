module

public import Cmo2026.Problem10.Lemmas

set_option autoImplicit false

@[expose] public section

namespace CMO2026

/-- 加赛第 4 题所求的最大点数 m。 -/
def your_answer_to_problem10 : ℕ := sorry

/-- 存在一个三边长度两两不等的三角形，恰有 m 个不同的点 P 满足条件。 -/
def prop_problem10_part1 : Prop :=
  ∃ t : PlaneTriangle, IsScalene t ∧
    (problem10Points t).encard = your_answer_to_problem10

/-- 对任意三边长度两两不等的三角形，满足条件的点 P 至多有 m 个。 -/
def prop_problem10_part2 : Prop :=
  ∀ t : PlaneTriangle, IsScalene t →
    (problem10Points t).encard ≤ your_answer_to_problem10

def prop_problem10 : Prop := prop_problem10_part1 ∧ prop_problem10_part2

theorem problem10 : prop_problem10 := by
  sorry

end CMO2026
