module
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic

set_option autoImplicit false

@[expose] public section

namespace CMO2026

/-- 加赛第 2 题的格点集 `S`，包含正方形 `[0, 100] × [0, 100]` 内部和边界上的所有整点。 -/
abbrev S:=(Finset.Icc (0:ℤ) 100) ×ˢ (Finset.Icc (0:ℤ) 100)

/-- 能从 `S` 中选出恰好 100 个不同的点组成 `T`，使 `S` 中每个点到
    `T` 中至少一个点的曼哈顿距离不超过 `n`。 -/
def OK8(n:ℕ):=∃ T:Finset _,T⊆S∧T.card=100∧
(∀ a∈S,∃ b∈T,|a.1-b.1|+|a.2-b.2|≤ n)

end CMO2026
