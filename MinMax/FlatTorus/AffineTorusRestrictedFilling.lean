import MinMax.FlatTorus.AffineTorusMassIsometries
import MinMax.FlatTorus.TorusMassPartition

/-!
# Transport of torus indicator restrictions
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open scoped Pointwise

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

theorem measurableSet_smul_torus {S : Set (Torus basis)} (hS : MeasurableSet S) (g : G) :
    letI := A.torusMulAction
    MeasurableSet (g • S) := by
  let _ := A.torusMulAction
  have hEq : g • S = A.smulHomeomorph g⁻¹ ⁻¹' S := by
    ext x
    exact mem_smul_set_iff_inv_smul_mem
  rw [hEq]
  exact (A.smulHomeomorph g⁻¹).continuous.measurable hS

theorem transportIndicatorFilling_restrict (g : G) (f : IndicatorFilling (latticeArea basis))
    (S : Set (Torus basis)) (hS : MeasurableSet S) :
    letI := A.torusMulAction
    A.transportIndicatorFilling g (torusRestrictedFilling f S hS) =
      torusRestrictedFilling (A.transportIndicatorFilling g f) (g • S) (A.measurableSet_smul_torus hS g) := by
  let _ := A.torusMulAction
  let w := torusRestrictedFilling f S hS
  let v := A.transportIndicatorFilling g f
  have hμ := (A.measurePreserving_flatArea_torusMulAction g⁻¹).quasiMeasurePreserving
  have hS' := hμ.ae (ae_densitySplice_zero_eq_indicator S hS f.val)
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [A.ae_transportDensity g 1 w.val, A.ae_transportDensity g 1 f.val, hS',
    ae_densitySplice_zero_eq_indicator (g • S) (A.measurableSet_smul_torus hS g) v.val]
      with x hx hV hW hRestrict
  change (A.transportDensity g 1 w.val) x = (densitySplice (g • S)
    (A.measurableSet_smul_torus hS g) 0 v.val) x
  change w.val (A.smulHomeomorph g⁻¹ x) = S.indicator f.val (A.smulHomeomorph g⁻¹ x) at hW
  rw [hx, one_mul, hW, hRestrict]
  have hMem : x ∈ g • S ↔ A.smulHomeomorph g⁻¹ x ∈ S :=
    mem_smul_set_iff_inv_smul_mem
  by_cases h : x ∈ g • S
  · rw [indicator_of_mem (hMem.mp h), indicator_of_mem h]
    exact (one_mul _).symm.trans hV.symm
  · rw [indicator_of_notMem (fun hx => h (hMem.mpr hx)), indicator_of_notMem h]

theorem norm_transportIndicatorFilling (g : G) (f : IndicatorFilling (latticeArea basis)) :
    ‖(A.transportIndicatorFilling g f).val‖ = ‖f.val‖ := by
  change ‖A.transportDensity g 1 f.val‖ = ‖f.val‖
  simp only [transportDensity, one_smul]
  exact Lp.norm_compMeasurePreserving (f := (A.smulHomeomorph g⁻¹ : Torus basis → Torus basis))
    f.val (A.measurePreserving_flatArea_torusMulAction g⁻¹)

/-- An affine-fixed class with a filling of norm below half the torus area
has that same oriented filling after affine transport. -/
theorem transportIndicatorFilling_eq_self_of_fixed_class_of_lt_half_area
    (g : G) (f : IndicatorFilling (latticeArea basis))
    (hSmall : ‖f.val‖ < (latticeArea basis).real univ / 2)
    (hFixed : A.transportIndicatorComplementClass g (IndicatorFilling.project (latticeArea basis) f) =
      IndicatorFilling.project (latticeArea basis) f) :
    A.transportIndicatorFilling g f = f := by
  rw [A.transportIndicatorComplementClass_project] at hFixed
  rcases (IndicatorFilling.project_eq_iff _).mp hFixed with h | h
  · exact h
  · let z := (emptyFinitePerimeterFilling basis).val
    have hd (v : IndicatorFilling (latticeArea basis)) : dist z v = ‖v.val‖ := by
      rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
      change ‖v.val - 0‖ = _
      rw [sub_zero]
    have hTriangle := dist_triangle f z (A.transportIndicatorFilling g f)
    rw [show dist f (A.transportIndicatorFilling g f) = (latticeArea basis).real univ by
      rw [h, IndicatorFilling.dist_complement], dist_comm f z, hd, hd, A.norm_transportIndicatorFilling] at hTriangle
    linarith

/-- A fixed restriction bound is unchanged by transporting its cut set
by an affine isometry of the torus. -/
theorem hasTorusIndicatorRestrictionBound_smul (g : G) {S : Set (Torus basis)} {hS : MeasurableSet S}
    (h : HasTorusIndicatorRestrictionBound S hS) :
    letI := A.torusMulAction
    HasTorusIndicatorRestrictionBound (g • S) (A.measurableSet_smul_torus hS g) := by
  let _ := A.torusMulAction
  obtain ⟨C, D, hC, hD, hCut⟩ := h
  refine ⟨C, D, hC, hD, fun u => ?_⟩
  let v : FinitePerimeterFilling basis :=
    ⟨A.transportIndicatorFilling g⁻¹ u.val,
      (A.transportIndicatorFilling_perimeter_ne_top_iff g⁻¹ u.val).mpr u.property⟩
  have hBack : A.transportIndicatorFilling g v.val = u.val := by
    change A.transportIndicatorFilling g (A.transportIndicatorFilling g⁻¹ u.val) = _
    rw [← A.transportIndicatorFilling_mul, mul_inv_cancel, A.transportIndicatorFilling_one]
  have hRestrict :
      torusRestrictedFilling u.val (g • S) (A.measurableSet_smul_torus hS g) =
        A.transportIndicatorFilling g (torusRestrictedFilling v.val S hS) := by
    rw [A.transportIndicatorFilling_restrict, hBack]
  rw [hRestrict, A.torusAreaDensityPerimeter_transportIndicatorFilling]
  simpa only [v, A.torusAreaDensityPerimeter_transportIndicatorFilling, A.norm_transportIndicatorFilling]
    using hCut v

end MinMax.FlatTorus.AffineTorusAction
