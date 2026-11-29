import MinMax.FlatTorus.NodalSets
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Flat area in real lattice coordinates

Each open fundamental rectangle carries the product Lebesgue measure.
The lattice coordinate map takes this measure, scaled by the lattice area,
to flat area on the torus.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set Topology
open scoped ENNReal

/-- The quotient map written in the real coordinates of the lattice basis. -/
noncomputable def realLatticeCoordinates (basis : LatticeBasis) (t : ℝ × ℝ) : Torus basis :=
  latticeCoordinates basis ((t.1 : UnitAddCircle), (t.2 : UnitAddCircle))

theorem realLatticeCoordinates_eq (basis : LatticeBasis) (t : ℝ × ℝ) :
    realLatticeCoordinates basis t = ((t.1 • basis 0 + t.2 • basis 1 : Plane) : Torus basis) := by
  change latticeLine basis (latticeBasisVector basis 0) (t.1 : UnitAddCircle) +
    latticeLine basis (latticeBasisVector basis 1) (t.2 : UnitAddCircle) = _
  rw [latticeLine_coe, latticeLine_coe, ← QuotientAddGroup.mk_add]
  rfl

/-- A fundamental rectangle in the real lattice coordinates. -/
def openLatticeCell (a b : ℝ) : Set (ℝ × ℝ) := Ioo a (a + 1) ×ˢ Ioo b (b + 1)

theorem isOpenEmbedding_realLatticeCoordinates (basis : LatticeBasis) (a b : ℝ) :
    IsOpenEmbedding ((openLatticeCell a b).domRestrict (realLatticeCoordinates basis)) := by
  let e := AddCircle.openPartialHomeomorphCoe 1 a
  let f := AddCircle.openPartialHomeomorphCoe 1 b
  have h := (e.prod f).isOpenEmbedding_restrict
  exact (latticeCoordinateHomeomorph basis).isOpenEmbedding.comp h

private theorem measurePreserving_circleCoords (a : ℝ) :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ioo a (a + 1))) volume := by
  have h := AddCircle.measurePreserving_mk 1 a
  rwa [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))] at h

/-- Product Lebesgue measure on any open fundamental cell pushes forward to
normalized torus area. The omitted coordinate lines have zero area. -/
theorem measurePreserving_realLatticeCoordinates (basis : LatticeBasis) (a b : ℝ) :
    MeasurePreserving (realLatticeCoordinates basis)
      (volume.restrict (openLatticeCell a b)) (latticeProbability basis) := by
  have h := (measurePreserving_circleCoords a).prod (measurePreserving_circleCoords b)
  rw [Measure.prod_restrict] at h
  have hcoords : MeasurePreserving (latticeCoordinates basis)
      ((volume : Measure UnitAddCircle).prod volume) (latticeProbability basis) :=
    ⟨(continuous_latticeCoordinates basis).measurable, rfl⟩
  exact hcoords.comp h

/-- The absolute lattice determinant converts the cell's coordinate area to flat area. -/
theorem map_scaled_volume_restrict_openLatticeCell (basis : LatticeBasis) (a b : ℝ) :
    (ENNReal.ofReal |signedLatticeArea basis| • volume.restrict (openLatticeCell a b)).map
        (realLatticeCoordinates basis) = latticeArea basis := by
  have h := measurePreserving_realLatticeCoordinates basis a b
  rw [Measure.map_smul _ h.measurable.aemeasurable, h.map_eq, latticeArea]

end MinMax.FlatTorus
