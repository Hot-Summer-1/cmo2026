module

public import Cmo2026.Geometry.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Incenter.Basic

set_option autoImplicit false

@[expose] public section

namespace CMO2026

/-- 加赛第 4 题中满足条件的点集。对每个顶点 X，直线 XP 与原三角形
    的外接圆另交于 X'。三个第二交点构成的三角形与原三角形有同一内切圆。 -/
def problem10Points (t : PlaneTriangle) : Set Plane :=
  {P | P ∉ t.circumsphere ∧
    ∃ t' : PlaneTriangle, t'.insphere = t.insphere ∧
      ∀ i : Fin 3, t'.points i ≠ t.points i ∧
        t'.points i ∈ line[ℝ, t.points i, P] ∧
        t'.points i ∈ t.circumsphere}

end CMO2026
