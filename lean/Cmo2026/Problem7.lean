module

public import Cmo2026.Problem7.Lemmas

set_option autoImplicit false

@[expose] public section

namespace CMO2026

/-- 加赛第 1 题所求的最小绝对误差。 -/
def your_answer_to_problem7:ℝ:=sorry

/-- 对所有允许的 `(m, n)`，计算 `n / m` 与 `√20 + √26` 的差的绝对值。
    这些误差中的最小值等于给出的答案。 -/
def prop_problem7:Prop:=(mnFinset.image (fun (m,n)=> |(n:ℝ)/m-(Real.sqrt 20 +Real.sqrt 26)|)).min' (by simp [mnFinset])=your_answer_to_problem7

/-- 加赛第 1 题的证明。 -/
theorem problem7:prop_problem7:=sorry

end CMO2026
