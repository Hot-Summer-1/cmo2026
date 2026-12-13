module
public import  Cmo2026.Problem8.Lemmas

set_option autoImplicit false

@[expose] public section
namespace CMO2026

/-- 加赛第 2 题所求的最小非负整数 `n`。 -/
def your_answer_to_problem8:ℕ := sorry

/-- 以给出的答案为半径，能用 100 个格点覆盖整个 `S`。
    对任何更小的非负整数半径，无论如何选择这 100 个点都无法覆盖 `S`。 -/
def prop_problem8:Prop:=OK8 your_answer_to_problem8∧ ∀ n<your_answer_to_problem8, ¬OK8 n

/-- 加赛第 2 题的证明。 -/
theorem problem8:prop_problem8:=sorry

end CMO2026
