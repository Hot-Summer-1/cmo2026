module

public import Cmo2026.Problem6.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace CMO2026

lemma SetOfGoodFinSeqNonEmpty(n:ℕ)(hn:2≤n):(SetOfGoodFinSeq n).Nonempty:= by
  let f:=(fun i:Fin n=>if i = ⟨0,by omega⟩ then Real.sqrt (1/2) else if i=⟨n-1,by omega⟩ then -Real.sqrt (1/2) else 0)
  use f
  simp[SetOfGoodFinSeq,IsGoodFinSeq]
  constructor
  · intro i j hij
    by_cases hi0:i=⟨0,by omega⟩
    · simp[hi0]at hij
      simp[hi0,f]
      split_ifs with hj0 hjn
      · rfl
      · norm_num
      · norm_num
    simp[f,hi0]
    split_ifs with hj hi h1 h2 h3
    · simp[hi,hj] at hij
      omega
    · simp[hj] at hij
      by_contra
      apply hi0
      apply Fin.ext
      exact Nat.le_zero.mp hij
    rfl
    norm_num
    · simp[h3]at hij
      by_contra
      apply h1
      apply Fin.ext
      show j.val=n-1
      have h:j.val≥n-1:=hij
      omega
    rfl

  constructor
  · -- `SumOfFinSeq f id = 0`
    simp only [SumOfFinSeq, id]
    have hn1 : n - 1 ≠ 0 := by omega
    have hzl : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro h
      have h0 : (0 : ℕ) = n - 1 := congrArg Fin.val h
      omega
    have hterm : ∀ i : Fin n,
        f i = (if i = ⟨0, by omega⟩ then Real.sqrt (1 / 2) else 0) +
          (if i = ⟨n - 1, by omega⟩ then -Real.sqrt (1 / 2) else 0) := by
      intro i
      by_cases hi : i = ⟨0, by omega⟩
      · rw [hi]; simp [f, hzl]
      · by_cases hj : i = ⟨n - 1, by omega⟩
        · rw [hj]; simp [f, hn1]
        · simp [f, hi, hj]
    calc ∑ i : Fin n, f i
        = ∑ i : Fin n, ((if i = ⟨0, by omega⟩ then Real.sqrt (1 / 2) else 0) +
            (if i = ⟨n - 1, by omega⟩ then -Real.sqrt (1 / 2) else 0)) :=
          Finset.sum_congr rfl (fun i _ ↦ hterm i)
      _ = (∑ i : Fin n, (if i = ⟨0, by omega⟩ then Real.sqrt (1 / 2) else 0)) +
            (∑ i : Fin n, (if i = ⟨n - 1, by omega⟩ then -Real.sqrt (1 / 2) else 0)) := by
          rw [Finset.sum_add_distrib]
      _ = Real.sqrt (1 / 2) + (-Real.sqrt (1 / 2)) := by
          rw [Fintype.sum_ite_eq', Fintype.sum_ite_eq']
      _ = 0 := by ring
  · -- `SumOfFinSeq f (fun x => x ^ 2) = 1`
    simp only [SumOfFinSeq]
    have hn1 : n - 1 ≠ 0 := by omega
    have hzl : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro h
      have h0 : (0 : ℕ) = n - 1 := congrArg Fin.val h
      omega
    have hterm : ∀ i : Fin n,
        f i ^ 2 = (if i = ⟨0, by omega⟩ then (Real.sqrt (1 / 2)) ^ 2 else 0) +
          (if i = ⟨n - 1, by omega⟩ then (Real.sqrt (1 / 2)) ^ 2 else 0) := by
      intro i
      by_cases hi : i = ⟨0, by omega⟩
      · rw [hi]; simp [f, hzl]
      · by_cases hj : i = ⟨n - 1, by omega⟩
        · rw [hj]; simp [f, hn1]
        · simp [f, hi, hj]
    calc ∑ i : Fin n, f i ^ 2
        = ∑ i : Fin n, ((if i = ⟨0, by omega⟩ then (Real.sqrt (1 / 2)) ^ 2 else 0) +
            (if i = ⟨n - 1, by omega⟩ then (Real.sqrt (1 / 2)) ^ 2 else 0)) :=
          Finset.sum_congr rfl (fun i _ ↦ hterm i)
      _ = (∑ i : Fin n, (if i = ⟨0, by omega⟩ then (Real.sqrt (1 / 2)) ^ 2 else 0)) +
            (∑ i : Fin n, (if i = ⟨n - 1, by omega⟩ then (Real.sqrt (1 / 2)) ^ 2 else 0)) := by
          rw [Finset.sum_add_distrib]
      _ = (Real.sqrt (1 / 2)) ^ 2 + (Real.sqrt (1 / 2)) ^ 2 := by
          rw [Fintype.sum_ite_eq', Fintype.sum_ite_eq']
      _ = 1 := by
          have hc : (Real.sqrt (1 / 2)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
          rw [hc, ← add_div, add_self_div_two]

/-- 一个下标属于 `firstIndices h` 当且仅当它的数值小于 `m`。 -/
lemma mem_firstIndices {m n : ℕ} (h : m ≤ n) {i : Fin n} :
    i ∈ firstIndices h ↔ i.val < m := by
  constructor
  · intro hi
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hi
    have hv : i.val = a.val := (congrArg Fin.val ha).symm
    rw [hv]
    exact a.isLt
  · intro hi
    exact Finset.mem_map.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- 前 `m` 个下标组成恰好 `m` 元集合。 -/
lemma firstIndices_card {m n : ℕ} (h : m ≤ n) : (firstIndices h).card = m := by
  simp [firstIndices]

/-- 前缀下标集是“可容许”的：单调不增且总和为零的序列，其前 `m` 项和非负。

证明思路：设 `P = ∑_{i<m} x_i`、`Q = ∑_{i≥m} x_i`。由于 `x` 单调不增，
前缀中的每个元素都不小于后缀中的每个元素，于是
`m·Q ≤ (n-m)·P`；又 `P + Q = 0`，故 `n·P ≥ 0`，即 `P ≥ 0`。 -/
lemma firstIndices_admissible {m n : ℕ} (h : m < n) :
    AdmissibleSubSet (firstIndices (Nat.le_of_lt h)) := by
  intro f hf
  have hle : m ≤ n := Nat.le_of_lt h
  have hanti : Antitone f := hf.1
  have htot : (∑ i : Fin n, f i) = 0 := by
    simpa [SumOfFinSeq] using hf.2.1
  have hKcard : (firstIndices hle).card = m := firstIndices_card hle
  have hdisj : Disjoint (firstIndices hle) (Finset.univ \ firstIndices hle) :=
    Finset.disjoint_sdiff
  have hunion : firstIndices hle ∪ (Finset.univ \ firstIndices hle) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hsplit : (∑ i ∈ firstIndices hle, f i) +
      (∑ i ∈ Finset.univ \ firstIndices hle, f i) = 0 := by
    rw [← Finset.sum_union hdisj, hunion, htot]
  have hstep : (∑ i ∈ firstIndices hle, ∑ j ∈ Finset.univ \ firstIndices hle, f j) ≤
      (∑ i ∈ firstIndices hle, ∑ j ∈ Finset.univ \ firstIndices hle, f i) := by
    refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ?_))
    have hi' : i.val < m := (mem_firstIndices hle).mp hi
    have hj' : m ≤ j.val := by
      refine Nat.le_of_not_lt (fun hlt => ?_)
      exact (Finset.mem_sdiff.mp hj).2 ((mem_firstIndices hle).mpr hlt)
    exact hanti (Fin.le_iff_val_le_val.mpr (by omega))
  have h1 : (∑ i ∈ firstIndices hle, ∑ j ∈ Finset.univ \ firstIndices hle, f j) =
      ((firstIndices hle).card : ℝ) *
        (∑ j ∈ Finset.univ \ firstIndices hle, f j) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
  have h2 : (∑ i ∈ firstIndices hle, ∑ j ∈ Finset.univ \ firstIndices hle, f i) =
      ((Finset.univ \ firstIndices hle).card : ℝ) *
        (∑ i ∈ firstIndices hle, f i) := by
    simp only [Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hineq : ((firstIndices hle).card : ℝ) *
        (∑ j ∈ Finset.univ \ firstIndices hle, f j) ≤
      ((Finset.univ \ firstIndices hle).card : ℝ) *
        (∑ i ∈ firstIndices hle, f i) := by
    rw [← h1, ← h2]
    exact hstep
  have hLcard : (Finset.univ \ firstIndices hle).card = n - m := by
    rw [Finset.card_sdiff]
    simp [hKcard]
  have hP : 0 ≤ ∑ i ∈ firstIndices hle, f i := by
    have hn : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le m) h)
    have hk : ((firstIndices hle).card : ℝ) = (m : ℝ) := by exact_mod_cast hKcard
    have hl : ((Finset.univ \ firstIndices hle).card : ℝ) = (n : ℝ) - (m : ℝ) := by
      rw [hLcard, Nat.cast_sub hle]
    nlinarith [hineq, hsplit, hk, hl, hn]
  simpa [SumOfSubFinSeq] using hP

/-- 存在可容许的 `m` 元子集：取前 `m` 个下标即可。 -/
lemma exists_admissibleSubSet {m n : ℕ} (hm : m < n) :
    ∃ K : Finset (Fin n), K.card = m ∧ AdmissibleSubSet K :=
  ⟨firstIndices (Nat.le_of_lt hm), firstIndices_card (Nat.le_of_lt hm),
    firstIndices_admissible hm⟩

/-- 好数列的每一项都不超过 `1`：各项平方和为 `1`，故单项平方不超过 `1`。 -/
lemma IsGoodFinSeq_apply_le_one {n : ℕ} {S : Fin n → ℝ} (hS : IsGoodFinSeq S) (i : Fin n) :
    S i ≤ 1 := by
  obtain ⟨-, -, hsq⟩ := hS
  have htot : (∑ j : Fin n, S j ^ 2) = 1 := by
    simpa [SumOfFinSeq] using hsq
  have hle : S i ^ 2 ≤ ∑ j : Fin n, S j ^ 2 := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun j : Fin n ↦ S j ^ 2) (Finset.mem_univ i)
    rw [← hsplit]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ ↦ sq_nonneg (S j)))
  have h2 : S i ^ 2 ≤ 1 := hle.trans_eq htot
  nlinarith [h2, sq_nonneg (S i)]

/-- `SetOfSumOfSubFinSeq K` 非空：任取一个好数列 `S`，`∑_{i∈K} S i` 即是其中元素。 -/
lemma SetOfSumOfSubFinSeqNonempty {n : ℕ} (hn : 2 ≤ n) (K : Finset (Fin n)) :
    (SetOfSumOfSubFinSeq K).Nonempty := by
  obtain ⟨S, hS⟩ := SetOfGoodFinSeqNonEmpty n hn
  exact ⟨SumOfSubFinSeq S K, S, hS, rfl⟩

/-- `SetOfSumOfSubFinSeq K` 有上界 `n`：好数列每项 `≤ 1`，且 `K` 至多 `n` 个元素。 -/
lemma BddAboveSetOfSumOfSubFinSeq {n : ℕ} (K : Finset (Fin n)) :
    BddAbove (SetOfSumOfSubFinSeq K) := by
  refine ⟨(n : ℝ), ?_⟩
  rintro x ⟨S, hS, rfl⟩
  calc SumOfSubFinSeq S K = ∑ i ∈ K, S i := rfl
    _ ≤ ∑ i ∈ K, (1 : ℝ) := Finset.sum_le_sum (fun i _ ↦ IsGoodFinSeq_apply_le_one hS i)
    _ = (K.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by
        have hcard : K.card ≤ n := by
          simpa using Finset.card_le_card (Finset.subset_univ K)
        exact_mod_cast hcard

/-- 合法参数下，取最小值的集合非空。 -/
lemma F_candidates_nonempty {m n : ℕ} (hm : m < n) :
    (SetOfSmallestUpperBoundOfAdmissibleSubSetWithCard m n).Nonempty := by
  classical
  obtain ⟨K, hKcard, hKadm⟩ := exists_admissibleSubSet hm
  unfold SetOfSmallestUpperBoundOfAdmissibleSubSetWithCard
  rw [Finset.image_nonempty]
  exact ⟨K, Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, hKcard⟩, hKadm⟩⟩

/-- `F(m,n)` 恒为正：对 `1 ≤ m < n` 有 `0 < F m n`。

证明用尖峰（归一化）序列 `x`：令 `v i0 = n-1`（其中 `i0 = 0`）、其余 `v i = -1`，
`t = √((n-1)n)`，`x = v / t`。则 `x` 是单调不增、和为 `0`、平方和为 `1` 的好序列；
并且任意可容许的 `m` 元子集 `K` 必含 `0`，此时 `∑_{i∈K} x i = (n-m)/t > 0`。
于是每个 `U_K = sSup {∑_{i∈K} x i}` 都为正，从而 `F = min_K U_K > 0`。 -/
lemma F_pos (m n : ℕ) (h1 : 1 ≤ m) (h2 : m < n) : 0 < F m n := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  -- 尖峰序列（未归一化）`v` 与归一化因子 `t`
  let i0 : Fin n := ⟨0, by omega⟩
  let v : Fin n → ℝ := fun i => if i = i0 then (n : ℝ) - 1 else -1
  let t : ℝ := Real.sqrt (((n : ℝ) - 1) * (n : ℝ))
  have htpos : 0 < t := by
    have t_def : t = Real.sqrt (((n : ℝ) - 1) * (n : ℝ)) := rfl
    rw [t_def]
    exact Real.sqrt_pos_of_pos (by nlinarith)
  have ht2 : t ^ 2 = ((n : ℝ) - 1) * (n : ℝ) := by
    have t_def : t = Real.sqrt (((n : ℝ) - 1) * (n : ℝ)) := rfl
    rw [t_def]
    exact Real.sq_sqrt (by nlinarith)
  have ht2pos : 0 < ((n : ℝ) - 1) * (n : ℝ) := by nlinarith
  let x : Fin n → ℝ := fun i => v i / t
  have hv0 : v i0 = (n : ℝ) - 1 := by simp [v]
  have hvne : ∀ i : Fin n, i ≠ i0 → v i = -1 := by
    intro i hi
    simp [v, hi]
  -- `v` 单调不增
  have hv_anti : Antitone v := by
    intro i j hij
    by_cases hi : i = i0
    · rw [show v i = (n : ℝ) - 1 from by rw [hi]; exact hv0]
      by_cases hj : j = i0
      · rw [show v j = (n : ℝ) - 1 from by rw [hj]; exact hv0]
      · rw [hvne j hj]
        linarith
    · have hj : j ≠ i0 := by
        intro hj
        have hle : i.val ≤ (i0 : Fin n).val := by
          exact Fin.le_iff_val_le_val.mp (hj ▸ hij)
        have hle0 : i.val ≤ 0 := by simpa [i0] using hle
        have hval : i.val = 0 := by omega
        exact hi (Fin.ext (by simpa [i0] using hval))
      rw [hvne i hi, hvne j hj]
  -- `v` 在全集上的和与平方和
  have hsum_v : ∑ i : Fin n, v i = 0 := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) v
      (Finset.mem_univ i0)
    rw [← hsplit, hv0]
    have hconst : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase i0, v i =
        ((n - 1 : ℕ) : ℝ) * (-1) := by
      rw [show ∑ i ∈ (Finset.univ : Finset (Fin n)).erase i0, v i =
          ∑ _ ∈ (Finset.univ : Finset (Fin n)).erase i0, (-1 : ℝ) from
        Finset.sum_congr rfl (fun i hi => hvne i (Finset.ne_of_mem_erase hi))]
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ]
      simp
    rw [hconst, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hsum_v2 : ∑ i : Fin n, v i ^ 2 = ((n : ℝ) - 1) * (n : ℝ) := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i => v i ^ 2) (Finset.mem_univ i0)
    rw [← hsplit, hv0]
    have hconst : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase i0, v i ^ 2 =
        ((n - 1 : ℕ) : ℝ) := by
      rw [show ∑ i ∈ (Finset.univ : Finset (Fin n)).erase i0, v i ^ 2 =
          ∑ _ ∈ (Finset.univ : Finset (Fin n)).erase i0, (1 : ℝ) from
        Finset.sum_congr rfl (fun i hi => by
          rw [hvne i (Finset.ne_of_mem_erase hi)]
          norm_num)]
      rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ]
      simp
    rw [hconst, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  -- `x` 是好序列
  have hx_good : IsGoodFinSeq x := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      exact div_le_div_of_nonneg_right (hv_anti hij) (le_of_lt htpos)
    · simp only [SumOfFinSeq, id]
      rw [← Finset.sum_div, hsum_v, zero_div]
    · simp only [SumOfFinSeq]
      have hcongr : ∀ i : Fin n, (v i / t) ^ 2 = v i ^ 2 / t ^ 2 := fun i => by
        rw [div_pow]
      rw [Finset.sum_congr rfl (fun i _ => hcongr i), ← Finset.sum_div, hsum_v2, ht2]
      exact div_self (ne_of_gt ht2pos)
  -- 任意子集上 `v`、`x` 的和
  have hsumK_v : ∀ K : Finset (Fin n), i0 ∈ K → ∑ i ∈ K, v i =
      (n : ℝ) - (K.card : ℝ) := by
    intro K hK
    have hsplit := Finset.add_sum_erase K v hK
    rw [← hsplit, hv0]
    have hconst : ∑ i ∈ K.erase i0, v i = ((K.card - 1 : ℕ) : ℝ) * (-1) := by
      rw [show ∑ i ∈ K.erase i0, v i = ∑ _ ∈ K.erase i0, (-1 : ℝ) from
        Finset.sum_congr rfl (fun i hi => hvne i (Finset.ne_of_mem_erase hi))]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hK]
    rw [hconst]
    have hcard1 : 1 ≤ K.card := by
      have := Finset.card_pos.mpr ⟨i0, hK⟩
      omega
    rw [Nat.cast_sub hcard1, Nat.cast_one]
    ring
  have hsumK_v_not : ∀ K : Finset (Fin n), i0 ∉ K → ∑ i ∈ K, v i =
      -((K.card : ℝ)) := by
    intro K hK
    rw [show ∑ i ∈ K, v i = ∑ _ ∈ K, (-1 : ℝ) from
      Finset.sum_congr rfl (fun i hi => hvne i (fun h => hK (h ▸ hi)))]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hsumK_x : ∀ K : Finset (Fin n), i0 ∈ K →
      SumOfSubFinSeq x K = ((n : ℝ) - (K.card : ℝ)) / t := by
    intro K hK
    simp only [SumOfSubFinSeq]
    rw [← Finset.sum_div, hsumK_v K hK]
  have hsumK_x_not : ∀ K : Finset (Fin n), i0 ∉ K →
      SumOfSubFinSeq x K = -((K.card : ℝ)) / t := by
    intro K hK
    simp only [SumOfSubFinSeq]
    rw [← Finset.sum_div, hsumK_v_not K hK]
  -- 对可容许的 `m` 元子集，上确界为正
  have hKpos : ∀ K : Finset (Fin n), K.card = m → AdmissibleSubSet K →
      0 < SmallestUpperBoundOfSumOfSubFinSeq K := by
    intro K hKcard hKadm
    have hbdd := BddAboveSetOfSumOfSubFinSeq K
    have hmem : SumOfSubFinSeq x K ∈ SetOfSumOfSubFinSeq K := ⟨x, hx_good, rfl⟩
    have hle : SumOfSubFinSeq x K ≤ SmallestUpperBoundOfSumOfSubFinSeq K :=
      le_csSup hbdd hmem
    have hpos : 0 < SumOfSubFinSeq x K := by
      by_cases hi0 : i0 ∈ K
      · rw [hsumK_x K hi0, hKcard]
        apply div_pos
        · have hmn : (m : ℝ) < (n : ℝ) := by exact_mod_cast h2
          linarith
        · exact htpos
      · exfalso
        have hnonneg := hKadm x hx_good
        rw [hsumK_x_not K hi0] at hnonneg
        have hneg : -((K.card : ℝ)) / t < 0 := by
          apply div_neg_of_neg_of_pos
          · have : (0 : ℝ) < (K.card : ℝ) := by
              rw [hKcard]
              exact_mod_cast h1
            linarith
          · exact htpos
        linarith
    exact lt_of_lt_of_le hpos hle
  -- 目标：`F` 是这些上确界的最小值
  unfold F
  dsimp only
  rw [dite_eq_left ⟨h1, h2, F_candidates_nonempty h2⟩]
  rw [Finset.lt_min'_iff]
  intro b hb
  unfold SetOfSmallestUpperBoundOfAdmissibleSubSetWithCard at hb
  rw [Finset.mem_image] at hb
  obtain ⟨K, hKmem, rfl⟩ := hb
  rw [Finset.mem_filter] at hKmem
  obtain ⟨hKpw, hKadm⟩ := hKmem
  rw [Finset.mem_powersetCard] at hKpw
  obtain ⟨-, hKcard⟩ := hKpw
  exact hKpos K hKcard hKadm

lemma ImageOfFNonEmpty(n:ℕ)(hn:n≥2):(ImageOfF n).Nonempty:=by
  unfold ImageOfF
  rw[Finset.image_nonempty]
  use 1
  rw[Finset.mem_Ico]
  omega

end CMO2026
