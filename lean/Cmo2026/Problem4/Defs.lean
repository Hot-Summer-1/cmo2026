module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

@[expose] public section

namespace CMO2026

/-- 平面 `ℝ²`。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `A B C D` 是简单四边形：四个顶点互异，两组对边（所在线段）不相交。 -/
def IsSimpleQuadrilateral (A B C D : Plane) : Prop :=
  Function.Injective ![A, B, C, D] ∧ Disjoint (segment ℝ A B) (segment ℝ C D) ∧
    Disjoint (segment ℝ B C) (segment ℝ A D)

/-- `P` 是两条线段 `AB` 与 `CD` 的交点（`P` 同时落在两条线段上）。 -/
def IsSegmentIntersection (P : Plane) (A B C D : Plane) : Prop :=
  P ∈ segment ℝ A B ∩ segment ℝ C D

end CMO2026
