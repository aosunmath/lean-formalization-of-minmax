import MinMax.FlatTorus.SquareDihedralMirrorQuotient
import MinMax.FlatTorus.TriangleDisk

/-!
# Disk and boundary circle of the square dihedral quotient
-/

namespace MinMax.FlatTorus

open Metric Set Topology

private noncomputable def squareTriangleBarycentric (p : SquareMirrorTriangle) : PeriodTriangle :=
  PeriodTriangle.ofCoords (2 * p.val.1.val) (2 * (p.val.2.val - p.val.1.val)) (1 - 2 * p.val.2.val)
    (by linarith [p.val.1.property.1]) (by linarith [p.property]) (by linarith [p.val.2.property.2])
    (by ring)

private noncomputable def squareTriangleFromBarycentric (p : PeriodTriangle) : SquareMirrorTriangle :=
  ⟨(⟨p.val 0 / 2, ⟨by linarith [p.nonneg 0], by linarith [(p.coord_mem_Icc 0).2]⟩⟩,
    ⟨(p.val 0 + p.val 1) / 2,
      ⟨by linarith [p.nonneg 0, p.nonneg 1], by linarith [p.sum_eq_one, p.nonneg 2]⟩⟩),
    by change p.val 0 / 2 ≤ (p.val 0 + p.val 1) / 2; linarith [p.nonneg 1]⟩

/-- The sorted square chamber is the standard closed barycentric triangle. -/
noncomputable def squareMirrorTriangleHomeomorphPeriodTriangle : SquareMirrorTriangle ≃ₜ PeriodTriangle := by
  let E : SquareMirrorTriangle ≃ PeriodTriangle := {
    toFun := squareTriangleBarycentric
    invFun := squareTriangleFromBarycentric
    left_inv := by
      intro p
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext
      · change 2 * p.val.1.val / 2 = p.val.1.val
        ring
      · change (2 * p.val.1.val + 2 * (p.val.2.val - p.val.1.val)) / 2 = p.val.2.val
        ring
    right_inv := by
      intro p
      apply Subtype.ext
      funext i
      fin_cases i
      · change 2 * (p.val 0 / 2) = p.val 0
        ring
      · change 2 * ((p.val 0 + p.val 1) / 2 - p.val 0 / 2) = p.val 1
        ring
      · change 1 - 2 * ((p.val 0 + p.val 1) / 2) = p.val 2
        linarith [p.sum_eq_one] }
  refine ⟨E, ?_, ?_⟩
  · change Continuous squareTriangleBarycentric
    have ha : Continuous (fun p : SquareMirrorTriangle => p.val.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hb : Continuous (fun p : SquareMirrorTriangle => p.val.2.val) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact ha.const_mul 2
    · exact (hb.sub ha).const_mul 2
    · exact continuous_const.sub (hb.const_mul 2)
  · change Continuous squareTriangleFromBarycentric
    have h (i : Fin 3) : Continuous (fun p : PeriodTriangle => p.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    apply Continuous.subtype_mk
    exact ((h 0).div_const 2).subtype_mk _ |>.prodMk
      ((((h 0).add (h 1)).div_const 2).subtype_mk _)

/-- The three mirror edges correspond to the vanishing barycentric coordinates. -/
theorem squareTriangleBarycentric_onBoundary_iff (p : SquareMirrorTriangle) :
    (squareMirrorTriangleHomeomorphPeriodTriangle p).OnBoundary ↔
      p.val.1.val = 0 ∨ p.val.2.val = 1 / 2 ∨ p.val.1.val = p.val.2.val := by
  change (∃ i : Fin 3, (squareTriangleBarycentric p).val i = 0) ↔ _
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · change 2 * p.val.1.val = 0 at hi
      exact Or.inl (by linarith)
    · change 2 * (p.val.2.val - p.val.1.val) = 0 at hi
      exact Or.inr (Or.inr (by linarith))
    · change 1 - 2 * p.val.2.val = 0 at hi
      exact Or.inr (Or.inl (by linarith))
  · rintro (h | h | h)
    · refine ⟨0, ?_⟩
      change 2 * p.val.1.val = 0
      linarith
    · refine ⟨2, ?_⟩
      change 1 - 2 * p.val.2.val = 0
      linarith
    · refine ⟨1, ?_⟩
      change 2 * (p.val.2.val - p.val.1.val) = 0
      linarith

/-- The square dihedral quotient of type `*442` is a closed disk. -/
noncomputable def squareDihedralQuotientHomeomorphDisk :
    MulAction.orbitRel.Quotient SquareDihedralGroup
      (UnitAddCircle × UnitAddCircle) ≃ₜ closedBall (0 : ℂ) 1 :=
  squareDihedralQuotientHomeomorph.trans
    (squareMirrorTriangleHomeomorphPeriodTriangle.trans periodTriangleHomeomorphDisk)

/-- The disk boundary is exactly the image of the three mirror edges. -/
theorem norm_squareDihedralTriangle_disk_eq_one_iff (p : SquareMirrorTriangle) :
    ‖(periodTriangleHomeomorphDisk (squareMirrorTriangleHomeomorphPeriodTriangle p)).val‖ = 1 ↔
      p.val.1.val = 0 ∨ p.val.2.val = 1 / 2 ∨ p.val.1.val = p.val.2.val :=
  (norm_periodTriangleHomeomorphDisk_eq_one_iff _).trans (squareTriangleBarycentric_onBoundary_iff p)

end MinMax.FlatTorus
