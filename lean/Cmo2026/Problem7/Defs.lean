module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
set_option autoImplicit false

@[expose] public section

namespace CMO2026

/-- 加赛第 1 题允许的正整数对 `(m, n)`。分母 `m` 从 1 到 42，分子 `n` 从 1 到 2026。 -/
abbrev mnFinset := (Finset.Icc 1 42)×ˢ(Finset.Icc 1 2026)

end CMO2026
