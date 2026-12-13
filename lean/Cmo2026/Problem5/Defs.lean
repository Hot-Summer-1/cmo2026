module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card

set_option autoImplicit false

@[expose] public section

namespace CMO2026

def SumOfIndex{d:ℕ}(S:Finset (Fin d→ℕ))(i:Fin d):ℕ:=
  S.sum (fun v=>v i)
def AvgOfIndex{d:ℕ}(S:Finset (Fin d→ℕ))(i:Fin d):ℚ:=
  ((SumOfIndex S i):ℚ)/S.card
/-- 第 5 题的平均值条件：前 `d-1` 个分量（0-based 下标 `i.val ≠ d-1`）的平均值
    不超过 `M`，最后一个分量（`i.val = d-1`）的平均值不超过 `3M+1`。 -/
def IsGoodSet {d : ℕ} (M : ℕ) (S : Finset (Fin d → ℕ)) : Prop :=
  (∀ i : Fin d, i.val ≠ d - 1 → AvgOfIndex S i ≤ (M : ℚ)) ∧
  (∀ i : Fin d, i.val = d - 1 → AvgOfIndex S i ≤ ((3 * M + 1 : ℕ) : ℚ))

end CMO2026
