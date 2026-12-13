module

public import Cmo2026.Problem1
public import Cmo2026.Problem2
public import Cmo2026.Problem3
public import Cmo2026.Problem4
public import Cmo2026.Problem5
public import Cmo2026.Problem6
public import Cmo2026.Problem7
public import Cmo2026.Problem8
public import Cmo2026.Problem9
public import Cmo2026.Problem10

set_option autoImplicit false

@[expose] public section

namespace CMO2026
/-- 正赛六题。 -/
theorem all_problems:
  prop_problem1∧prop_problem2∧prop_problem3∧prop_problem4∧prop_problem5∧prop_problem6:=⟨problem1,problem2,problem3,problem4,problem5,problem6⟩

/-- 加赛四题。 -/
theorem tiebreaker_problems :
    prop_problem7 ∧ prop_problem8 ∧ prop_problem9 ∧ prop_problem10 :=
  ⟨problem7, problem8, problem9, problem10⟩

end CMO2026
