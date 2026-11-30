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

end MinMax.FlatTorus.AffineTorusAction
