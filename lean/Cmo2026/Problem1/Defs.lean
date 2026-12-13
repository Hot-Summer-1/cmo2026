module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

set_option autoImplicit false

@[expose] public section

namespace CMO2026

/-- 正整数数列（下标从 1 开始，只要求 `n ≥ 1` 处为正）。 -/
def IsPosSeq (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 ≤ a n

/-- 好数列 `{a_n}`：
    `a_{n+1} = a_n - 1`（当 `a_n > 1`），否则 `a_{n+1} = n`。 -/
def IsGood (a : ℕ → ℕ) : Prop :=
  IsPosSeq a ∧
    ∀ n : ℕ, 1 ≤ n → a (n + 1) = if 1 < a n then a n - 1 else n

/-- 前 `t` 项之和 `a_1 + a_2 + ⋯ + a_t`。 -/
def prefixSum (a : ℕ → ℕ) (t : ℕ) : ℕ :=
  (Finset.range (t)).sum (fun i => a (i + 1))

/-- 题设条件：`m, t ≥ 2`，且存在好数列 `{a_n}` 使 `a_1 = m` 且
    `t * m = a_1 + a_2 + ⋯ + a_t`（即 `m = (1/t)(a_1 + ⋯ + a_t)`）。 -/
def Admissible (m t : ℕ) : Prop :=
  2 ≤ m ∧ 2 ≤ t ∧
    ∃ a : ℕ → ℕ, IsGood a ∧ a 1 = m ∧ t * m = prefixSum a t

/-- 第 1 题 (2) 中“上界”的含义：实数 `c` 使得一切可行 `(m, t)` 都满足 `t ≤ c * m`。 -/
def IsUpperBound (c : ℝ) : Prop :=
  ∀ m t : ℕ, Admissible m t → (t : ℝ) ≤ c * (m : ℝ)

end CMO2026
