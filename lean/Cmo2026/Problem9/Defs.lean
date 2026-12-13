module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Prod
set_option autoImplicit false
@[expose] public section
namespace CMO2026
open scoped BigOperators

/-- 加赛第 3 题中，固定 `i` 后内层求和所用的下标对 `(j, k)`。
    两个下标都要避开 `i`，且 `j < k` 保证每一对只计一次。 -/
abbrev SumFinset{m:ℕ}(i:Fin m):=(Finset.univ.filter (fun p=>p.1<p.2∧p.1≠i∧p.2≠i): Finset ((Fin m)×(Fin m)))

/-- 当 `r ≥ 3` 时，对任意 `m ≥ 3` 和任意 `m` 个正整数，题中不等式都以 `Cr` 为常数成立。
    `x` 的取值为自然数，故非零即为正。当 `x i < r` 时，`Nat.choose (x i) r` 等于 0。
    题目不涉及 `r < 3` 的情形，此时约定谓词为真。 -/
def OK9(r:ℕ)(Cr:ℝ):Prop:=if r<3 then True else
  ∀ {m:ℕ}(x:Fin m→ℕ),3≤m→(∀n,x n≠0)→ ∑ (i:Fin m),Nat.choose (x i) r * (∑ (p∈SumFinset i),x (p.1) * x (p.2)) ≤ Cr * (∑ (i:Fin m),x i)^(r+2)

end CMO2026
