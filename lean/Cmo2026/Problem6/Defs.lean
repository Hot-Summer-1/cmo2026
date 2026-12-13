module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

@[expose] public section

namespace CMO2026

noncomputable def SumOfFinSeq {n:ℕ}(S : Fin n → ℝ) (f:ℝ→ℝ):ℝ :=
  Finset.univ.sum (fun i:Fin n=>f (S (i)))
def IsGoodFinSeq {n:ℕ}(S: Fin n→ℝ):Prop:=
  Antitone S∧SumOfFinSeq S id =0∧
  SumOfFinSeq S (fun x=>x^2)=1
noncomputable def SetOfGoodFinSeq(n:ℕ):Set (Fin n→ℝ):=
  {f:Fin n→ℝ | IsGoodFinSeq f}

noncomputable def SumOfSubFinSeq{n:ℕ}(S:Fin n→ℝ)(K:Finset (Fin n)):=
  K.sum (fun i=>S i)

noncomputable def SetOfSumOfSubFinSeq{n:ℕ}(K:Finset (Fin n)):Set ℝ:=
  {SumOfSubFinSeq S K | S∈SetOfGoodFinSeq n}
def AdmissibleSubSet{n:ℕ}(K:Finset (Fin n)):Prop:=
  ∀(f:Fin n→ℝ),IsGoodFinSeq f→SumOfSubFinSeq f K≥0

/-- 前 `m` 个下标 `{0, …, m-1}` 作为 `Fin n` 的子集（要求 `m ≤ n`）。 -/
def firstIndices {m n : ℕ} (h : m ≤ n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin m)).map
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩,
      fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)⟩

noncomputable def SmallestUpperBoundOfSumOfSubFinSeq{n:ℕ}(K:Finset (Fin n)):ℝ:=
  sSup (SetOfSumOfSubFinSeq K)
/-- 所有**可容许**的 `m` 元子集 `K` 对应的 `sup ∑_{i∈K} x_i` 组成的有限集。 -/
noncomputable def SetOfSmallestUpperBoundOfAdmissibleSubSetWithCard(m:ℕ)(n:ℕ):Finset ℝ:= by
  classical
  exact (((Finset.univ : Finset (Fin n)).powersetCard m).filter AdmissibleSubSet).image
    SmallestUpperBoundOfSumOfSubFinSeq
/-- 题中的 `F(m,n)`：在所有可容许的 `m` 元子集 `K` 上，`∑_{i∈K} x_i` 的上确界的最小值；
    等价于“使题述命题成立的最小正实数 `C`”。

    为便于使用，`F` 写成全函数：参数不合法（`m = 0` 或 `n ≤ m`）时约定返回 `0`。 -/
noncomputable def F (m n : ℕ) : ℝ :=
  let s := SetOfSmallestUpperBoundOfAdmissibleSubSetWithCard m n
  if h : 0 < m ∧ m < n ∧ s.Nonempty then s.min' h.2.2 else 0

noncomputable def ImageOfF(n:ℕ):Finset ℝ:=(Finset.Ico 1 n).image (fun m => F m n)

/-- `min_{1 ≤ m ≤ n-1} F(m,n)`；`n < 2` 时 `ImageOfF n` 为空，约定取 `0`。 -/
noncomputable def minOverM (n : ℕ) : ℝ :=
  if h : (ImageOfF n).Nonempty then (ImageOfF n).min' h else 0

end CMO2026
