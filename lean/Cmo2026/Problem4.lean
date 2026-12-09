module

public import Cmo2026.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

set_option autoImplicit false

@[expose] public section

namespace CMO2026
open EuclideanGeometry

/-- 若两个对角线段在同一直线上相交，则至少有一组对边线段相交。 -/
private lemma problem4_not_on_one_line {A B C D E : Plane}
    (hab : A ≠ B)
    (hABCD : Disjoint (segment ℝ A B) (segment ℝ C D))
    (hBCAD : Disjoint (segment ℝ B C) (segment ℝ A D))
    (hE : IsSegmentIntersection E A C B D)
    (hc : C ∈ line[ℝ,A,B]) (hd : D ∈ line[ℝ,A,B])
    (he : E ∈ line[ℝ,A,B]) : False := by
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap A B
  have hf : Function.Injective f := AffineMap.lineMap_injective ℝ hab
  obtain ⟨c, hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hc
  obtain ⟨d, hd⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hd
  obtain ⟨e, he⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp he
  change f c = C at hc
  change f d = D at hd
  change f e = E at he
  have h0 : f 0 = A := by simp [f]
  have h1 : f 1 = B := by simp [f]
  have hseg (x y z : ℝ) :
      f z ∈ segment ℝ (f x) (f y) ↔ z ∈ Set.uIcc x y := by
    rw [← image_segment ℝ f, hf.mem_set_image, segment_eq_uIcc]
  have h02 : e ∈ Set.uIcc 0 c := (hseg 0 c e).mp (by
    rw [h0, hc, he]
    exact hE.1)
  have h13 : e ∈ Set.uIcc 1 d := (hseg 1 d e).mp (by
    rw [h1, hd, he]
    exact hE.2)
  have habcd : e ∈ Set.uIcc 0 1 → e ∈ Set.uIcc c d → False := by
    intro h₁ h₂
    exact (Set.disjoint_left.mp hABCD)
      (by simpa only [h0, h1, he] using (hseg 0 1 e).mpr h₁)
      (by simpa only [hc, hd, he] using (hseg c d e).mpr h₂)
  have hbcad : e ∈ Set.uIcc 1 c → e ∈ Set.uIcc 0 d → False := by
    intro h₁ h₂
    exact (Set.disjoint_left.mp hBCAD)
      (by simpa only [h1, hc, he] using (hseg 1 c e).mpr h₁)
      (by simpa only [h0, hd, he] using (hseg 0 d e).mpr h₂)
  rw [Set.mem_uIcc] at h02 h13
  rcases h02 with h02 | h02 <;> rcases h13 with h13 | h13
  · exact hbcad (Set.mem_uIcc_of_le h13.1 h02.2) (Set.mem_uIcc_of_le h02.1 h13.2)
  · exact habcd (Set.mem_uIcc_of_le h02.1 h13.2) (Set.mem_uIcc_of_ge h13.1 h02.2)
  · exact habcd (Set.mem_uIcc_of_ge h13.1 h02.2) (Set.mem_uIcc_of_le h02.1 h13.2)
  · exact hbcad (Set.mem_uIcc_of_ge h02.1 h13.2) (Set.mem_uIcc_of_ge h13.1 h02.2)

private lemma problem4_affineIndependent_left {A B C D E : Plane}
    (hab : A ≠ B) (had : A ≠ D) (hbc : B ≠ C)
    (hABCD : Disjoint (segment ℝ A B) (segment ℝ C D))
    (hBCAD : Disjoint (segment ℝ B C) (segment ℝ A D))
    (hE : IsSegmentIntersection E A C B D)
    (hpar : AffineSubspace.Parallel line[ℝ,A,D] line[ℝ,B,C]) :
    AffineIndependent ℝ ![A, B, E] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  have ha : A ∈ line[ℝ,A,B] := left_mem_affineSpan_pair ℝ A B
  have hb : B ∈ line[ℝ,A,B] := right_mem_affineSpan_pair ℝ A B
  have he : E ∈ line[ℝ,A,B] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
  have hAC := mem_segment_iff_wbtw.mp hE.1
  have hBD := mem_segment_iff_wbtw.mp hE.2
  have hparallel (hAD : line[ℝ,A,D] = line[ℝ,A,B]) : line[ℝ,B,C] = line[ℝ,A,B] := by
    exact (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ B C) hb).mpr
      (by simpa only [hAD] using hpar.direction_eq.symm)
  have hparallel' (hBC : line[ℝ,B,C] = line[ℝ,A,B]) : line[ℝ,A,D] = line[ℝ,A,B] := by
    exact (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ A D) ha).mpr
      (by simpa only [hBC] using hpar.direction_eq)
  have hthird {X Y Z : Plane} (hx : X ∈ line[ℝ,A,B]) (hy : Y ∈ line[ℝ,A,B])
      (hxy : X ≠ Y) (hz : Z ∈ line[ℝ,X,Y]) : Z ∈ line[ℝ,A,B] :=
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy) ▸ hz
  obtain ⟨hc, hd⟩ : C ∈ line[ℝ,A,B] ∧ D ∈ line[ℝ,A,B] := by
    by_cases hAE : A = E
    · have hd := hthird hb he (by rw [← hAE]; exact hab.symm)
          (hBD.right_mem_affineSpan_of_left_ne (by rw [← hAE]; exact hab.symm))
      have hc : C ∈ line[ℝ,B,C] := right_mem_affineSpan_pair ℝ B C
      rw [hparallel (affineSpan_pair_eq_of_mem_of_mem_of_ne ha hd had)] at hc
      exact ⟨hc, hd⟩
    · have hc := hthird ha he hAE (hAC.right_mem_affineSpan_of_left_ne hAE)
      by_cases hBE : B = E
      · have hd : D ∈ line[ℝ,A,D] := right_mem_affineSpan_pair ℝ A D
        rw [hparallel' (affineSpan_pair_eq_of_mem_of_mem_of_ne hb hc hbc)] at hd
        exact ⟨hc, hd⟩
      · exact ⟨hc, hthird hb he hBE (hBD.right_mem_affineSpan_of_left_ne hBE)⟩
  exact problem4_not_on_one_line hab hABCD hBCAD hE hc hd he

/-- 两组三点的不共线性由顶点顺序、对角线相交及对边平行推出。 -/
lemma problem4_affineIndependent {A B C D E : Plane}
    (hQ : IsSimpleQuadrilateral A B C D) (hE : IsSegmentIntersection E A C B D)
    (hpar : AffineSubspace.Parallel line[ℝ,A,D] line[ℝ,B,C]) :
    AffineIndependent ℝ ![A, B, E] ∧ AffineIndependent ℝ ![C, D, E] := by
  have hne {i j : Fin 4} (h : i ≠ j) : (![A, B, C, D] : Fin 4 → Plane) i ≠
      (![A, B, C, D] : Fin 4 → Plane) j := fun hij => h (hQ.1 hij)
  refine ⟨problem4_affineIndependent_left (hne (i := 0) (j := 1) (by decide))
    (hne (i := 0) (j := 3) (by decide)) (hne (i := 1) (j := 2) (by decide))
    hQ.2.1 hQ.2.2 hE hpar, ?_⟩
  apply problem4_affineIndependent_left (A := C) (B := D) (C := A) (D := B) (E := E)
    (hne (i := 2) (j := 3) (by decide))
    (hne (i := 2) (j := 1) (by decide)) (hne (i := 3) (j := 0) (by decide)) hQ.2.1.symm
  · simpa only [segment_symm ℝ D A, segment_symm ℝ C B] using hQ.2.2.symm
  · exact ⟨by simpa only [segment_symm ℝ C A] using hE.1,
      by simpa only [segment_symm ℝ D B] using hE.2⟩
  · rw [AffineSubspace.affineSpan_pair_comm (p₁ := C) (p₂ := B), AffineSubspace.affineSpan_pair_comm (p₁ := D) (p₂ := A)]
    exact hpar.symm

noncomputable def your_answer_to_problem4:Set ℝ :=sorry
def prop_problem4_part1(A B C D:Plane):Prop:=(dist A D)/(dist B C)∈your_answer_to_problem4
def prop_problem4_part2 : Prop :=
  ∀ x : ℝ, x ∈ your_answer_to_problem4 →
    ∃ (A B C D E F G : Plane) (hQ : IsSimpleQuadrilateral A B C D)
      (hE : IsSegmentIntersection E A C B D)
      (hpar : AffineSubspace.Parallel line[ℝ,A,D] line[ℝ,B,C]),
      dist A D = x * dist B C ∧
      F ∈ (Affine.Simplex.mk ![A,B,E] (problem4_affineIndependent hQ hE hpar).1).circumsphere ∧
      F ∈ (Affine.Simplex.mk ![C,D,E] (problem4_affineIndependent hQ hE hpar).2).circumsphere ∧
      F ≠ E ∧ G ∈ line[ℝ,E,F] ∧ AffineSubspace.Parallel line[ℝ,A,G] line[ℝ,B,D] ∧
      dist E F * dist E G = dist E A ^ 2

def prop_problem4 : Prop :=
  (∀ (A B C D E F G : Plane) (hQ : IsSimpleQuadrilateral A B C D)
      (hE : IsSegmentIntersection E A C B D)
      (hpar : AffineSubspace.Parallel line[ℝ,A,D] line[ℝ,B,C]),
      F ∈ (Affine.Simplex.mk ![A,B,E] (problem4_affineIndependent hQ hE hpar).1).circumsphere ∧
      F ∈ (Affine.Simplex.mk ![C,D,E] (problem4_affineIndependent hQ hE hpar).2).circumsphere ∧
      F ≠ E →
      G ∈ line[ℝ,E,F] ∧ AffineSubspace.Parallel line[ℝ,A,G] line[ℝ,B,D] →
      dist E F * dist E G = dist E A ^ 2 → prop_problem4_part1 A B C D) ∧
    prop_problem4_part2
theorem problem4:prop_problem4:=by sorry
end CMO2026
