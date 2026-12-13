module
public import Cmo2026.Problem9.Lemmas
set_option autoImplicit false
@[expose] public section
namespace CMO2026

/-- 加赛第 3 题所求的最小实数常量 `Cᵣ`，其值只依赖于 `r`。 -/
def your_answer_to_problem9:ℕ→ℝ:=sorry

/-- 对每个整数 `r ≥ 3`，给出的 `Cᵣ` 使不等式恒成立，
    而对任何更小的实数，都存在一组使不等式不成立的正整数。 -/
def prop_problem9:Prop:= ∀ r:ℕ ,3≤r→(OK9 r (your_answer_to_problem9 r)∧ ∀ x <your_answer_to_problem9 r, ¬OK9 r x)

/-- 加赛第 3 题的证明。 -/
theorem problem9: prop_problem9:=sorry

end CMO2026
