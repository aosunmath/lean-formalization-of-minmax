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

/-- A local graph may use either ordering of the two real lattice coordinates. -/
def latticeAxisOrder : Bool → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  | false => Homeomorph.refl _
  | true => Homeomorph.prodComm _ _

theorem measurePreserving_latticeAxisOrder (swapAxes : Bool) :
    MeasurePreserving (latticeAxisOrder swapAxes) volume volume := by
  cases swapAxes
  · exact MeasurePreserving.id volume
  · exact Measure.measurePreserving_swap

/-- The quotient map written in the real coordinates of the lattice basis. -/
noncomputable def realLatticeCoordinates (basis : LatticeBasis) (t : ℝ × ℝ) : Torus basis :=
  latticeCoordinates basis ((t.1 : UnitAddCircle), (t.2 : UnitAddCircle))

theorem isOpenMap_realLatticeCoordinates (basis : LatticeBasis) :
    IsOpenMap (realLatticeCoordinates basis) := by
  let q : ℝ → UnitAddCircle := (↑)
  have hq : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  exact (latticeCoordinateHomeomorph basis).isOpenMap.comp (hq.prodMap hq)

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

theorem injOn_orderedRealLatticeCoordinates (basis : LatticeBasis) (swapAxes : Bool) (a b : ℝ) :
    InjOn (realLatticeCoordinates basis ∘ latticeAxisOrder swapAxes) (openLatticeCell a b) := by
  have hinj {c d : ℝ} {x y : ℝ × ℝ} (hx : x ∈ openLatticeCell c d) (hy : y ∈ openLatticeCell c d)
      (heq : realLatticeCoordinates basis x = realLatticeCoordinates basis y) : x = y :=
    congrArg Subtype.val ((isOpenEmbedding_realLatticeCoordinates basis c d).injective
      (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) heq)
  cases swapAxes with
  | false => exact fun _ hx _ hy heq => hinj hx hy heq
  | true =>
    intro x hx y hy hxy
    apply Prod.swap_injective
    exact hinj (c := b) (d := a) ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩ hxy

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

/-- Inside one fundamental cell, change of variables holds on each measurable subset. -/
theorem map_scaled_volume_restrict_subset_openLatticeCell (basis : LatticeBasis) {a b : ℝ}
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ openLatticeCell a b) :
    (ENNReal.ofReal |signedLatticeArea basis| • volume.restrict s).map
        (realLatticeCoordinates basis) = (latticeArea basis).restrict (realLatticeCoordinates basis '' s) := by
  let q := realLatticeCoordinates basis
  let cell := openLatticeCell a b
  let c := ENNReal.ofReal |signedLatticeArea basis|
  have hq : Measurable q := (measurePreserving_realLatticeCoordinates basis a b).measurable
  have hEmb := (isOpenEmbedding_realLatticeCoordinates basis a b).measurableEmbedding
  have hImage : MeasurableSet (q '' s) := by
    have heq : q '' s = cell.domRestrict q '' (Subtype.val ⁻¹' s) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hsub hy⟩, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
    rw [heq]
    exact hEmb.measurableSet_image.mpr (measurable_subtype_coe hs)
  have hLocal : q ⁻¹' (q '' s) ∩ cell = s := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, heq⟩, hy⟩
      have hzy : z = y :=
        congrArg Subtype.val (hEmb.injective (a₁ := ⟨z, hsub hz⟩) (a₂ := ⟨y, hy⟩) heq)
      exact hzy ▸ hz
    · intro hy
      exact ⟨mem_image_of_mem q hy, hsub hy⟩
  change (c • volume.restrict s).map q = (latticeArea basis).restrict (q '' s)
  ext t ht
  rw [Measure.map_apply hq ht, Measure.restrict_apply ht, ← map_scaled_volume_restrict_openLatticeCell basis a b,
    Measure.map_apply hq (ht.inter hImage), Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply (hq ht), Measure.restrict_apply (hq (ht.inter hImage))]
  change c • volume (q ⁻¹' t ∩ s) = c • volume (q ⁻¹' (t ∩ q '' s) ∩ cell)
  rw [preimage_inter, inter_assoc, hLocal]

/-- Inside one fundamental cell, normalized-area change of variables holds
on every measurable subset. -/
theorem map_volume_restrict_subset_openLatticeCell (basis : LatticeBasis) {a b : ℝ}
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ openLatticeCell a b) :
    (volume.restrict s).map (realLatticeCoordinates basis) =
      (latticeProbability basis).restrict (realLatticeCoordinates basis '' s) := by
  let q := realLatticeCoordinates basis
  let cell := openLatticeCell a b
  have hq : Measurable q := (measurePreserving_realLatticeCoordinates basis a b).measurable
  have hEmb := (isOpenEmbedding_realLatticeCoordinates basis a b).measurableEmbedding
  have hImage : MeasurableSet (q '' s) := by
    have heq : q '' s = cell.domRestrict q '' (Subtype.val ⁻¹' s) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hsub hy⟩, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
    rw [heq]
    exact hEmb.measurableSet_image.mpr (measurable_subtype_coe hs)
  have hLocal : q ⁻¹' (q '' s) ∩ cell = s := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, heq⟩, hy⟩
      have hzy : z = y :=
        congrArg Subtype.val (hEmb.injective (a₁ := ⟨z, hsub hz⟩) (a₂ := ⟨y, hy⟩) heq)
      exact hzy ▸ hz
    · intro hy
      exact ⟨mem_image_of_mem q hy, hsub hy⟩
  change (volume.restrict s).map q = (latticeProbability basis).restrict (q '' s)
  ext t ht
  rw [Measure.map_apply hq ht, Measure.restrict_apply ht,
    ← (measurePreserving_realLatticeCoordinates basis a b).map_eq,
    Measure.map_apply hq (ht.inter hImage), Measure.restrict_apply (hq ht),
    Measure.restrict_apply (hq (ht.inter hImage))]
  rw [preimage_inter, inter_assoc, hLocal]

/-- Local normalized-area change of variables in either ordering of the
lattice coordinates. -/
theorem map_volume_restrict_orderedLatticeCell (basis : LatticeBasis) (swapAxes : Bool)
    {a b : ℝ} {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ openLatticeCell a b) :
    (volume.restrict s).map
        (realLatticeCoordinates basis ∘ latticeAxisOrder swapAxes) =
      (latticeProbability basis).restrict
        ((realLatticeCoordinates basis ∘ latticeAxisOrder swapAxes) '' s) := by
  let e := latticeAxisOrder swapAxes
  let q := realLatticeCoordinates basis
  have hEq : MeasurePreserving e (volume.restrict s) (volume.restrict (e '' s)) :=
    (measurePreserving_latticeAxisOrder swapAxes).restrict_image_emb e.measurableEmbedding s
  have hq : Measurable q := (measurePreserving_realLatticeCoordinates basis a b).measurable
  have hImage : MeasurableSet (e '' s) := e.measurableEmbedding.measurableSet_image.mpr hs
  have hCell : ∃ a' b', e '' s ⊆ openLatticeCell a' b' := by
    cases swapAxes
    · exact ⟨a, b, by simpa [e, latticeAxisOrder] using hsub⟩
    · refine ⟨b, a, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨(hsub hz).2, (hsub hz).1⟩
  obtain ⟨a', b', hCell⟩ := hCell
  change (volume.restrict s).map (q ∘ e) = _
  rw [← Measure.map_map hq e.measurable, hEq.map_eq,
    map_volume_restrict_subset_openLatticeCell basis hImage hCell, image_image]
  rfl

/-- Local change of variables in either ordering of the lattice coordinates. -/
theorem map_scaled_volume_restrict_orderedLatticeCell (basis : LatticeBasis) (swapAxes : Bool)
    {a b : ℝ} {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ openLatticeCell a b) :
    (ENNReal.ofReal |signedLatticeArea basis| • volume.restrict s).map
        (realLatticeCoordinates basis ∘ latticeAxisOrder swapAxes) =
      (latticeArea basis).restrict ((realLatticeCoordinates basis ∘ latticeAxisOrder swapAxes) '' s) := by
  let e := latticeAxisOrder swapAxes
  let q := realLatticeCoordinates basis
  have hEq : MeasurePreserving e (volume.restrict s) (volume.restrict (e '' s)) :=
    (measurePreserving_latticeAxisOrder swapAxes).restrict_image_emb e.measurableEmbedding s
  have hq : Measurable q := (measurePreserving_realLatticeCoordinates basis a b).measurable
  have hImage : MeasurableSet (e '' s) := e.measurableEmbedding.measurableSet_image.mpr hs
  have hCell : ∃ a' b', e '' s ⊆ openLatticeCell a' b' := by
    cases swapAxes
    · exact ⟨a, b, by simpa [e, latticeAxisOrder] using hsub⟩
    · refine ⟨b, a, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨(hsub hz).2, (hsub hz).1⟩
  obtain ⟨a', b', hCell⟩ := hCell
  change (ENNReal.ofReal |signedLatticeArea basis| • volume.restrict s).map (q ∘ e) = _
  rw [← Measure.map_map hq e.measurable, Measure.map_smul _ e.measurable.aemeasurable, hEq.map_eq,
    map_scaled_volume_restrict_subset_openLatticeCell basis hImage hCell, image_image]
  rfl

end MinMax.FlatTorus
