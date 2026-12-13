module

public import Mathlib.Algebra.Ring.Int.Parity

set_option autoImplicit false

@[expose] public section

namespace CMO2026

/-- 平面整点。跳跃位移都是整向量，非整点不可能被跳到。 -/
abbrev Point : Type := ℤ × ℤ

/-- 一次甲跳跃的四种位移。 -/
def jiaMoves (a b : ℤ) : List Point :=
  [(a, b), (-b, a), (-a, -b), (b, -a)]

/-- 一次乙跳跃的四种位移。 -/
def yiMoves (a b : ℤ) : List Point :=
  [(b, a), (-a, b), (-b, -a), (a, -b)]

/-- 位移 `s` 是某一次甲跳跃。 -/
def IsJiaStep (a b : ℤ) (s : Point) : Prop :=
  s ∈ jiaMoves a b

/-- 位移 `s` 是某一次乙跳跃。 -/
def IsYiStep (a b : ℤ) (s : Point) : Prop :=
  s ∈ yiMoves a b

/-- 一串位移的坐标和（起点为原点）。 -/
def sumPoints : List Point → Point
  | [] => (0, 0)
  | p :: ps => (p.1 + (sumPoints ps).1, p.2 + (sumPoints ps).2)

/-- 用任意次乙跳跃和不超过 `k` 次甲跳跃，可以从原点跳到 `P`。 -/
def ReachableJia (a b : ℤ) (k : ℕ) (P : Point) : Prop :=
  ∃ jia yi : List Point,
    jia.length ≤ k ∧
      (∀ s ∈ jia, IsJiaStep a b s) ∧
      (∀ s ∈ yi, IsYiStep a b s) ∧
      sumPoints (jia ++ yi) = P

/-- 用不超过 `k` 次跳跃（甲、乙任意搭配），可以从原点跳到 `P`。 -/
def ReachableAny (a b : ℤ) (k : ℕ) (P : Point) : Prop :=
  ∃ jia yi : List Point,
    jia.length + yi.length ≤ k ∧
      (∀ s ∈ jia, IsJiaStep a b s) ∧
      (∀ s ∈ yi, IsYiStep a b s) ∧
      sumPoints (jia ++ yi) = P

/-- `a, b` 一奇一偶。 -/
def OneOddOneEven (a b : ℤ) : Prop :=
  (Odd a ∧ Even b) ∨ (Even a ∧ Odd b)

end CMO2026
