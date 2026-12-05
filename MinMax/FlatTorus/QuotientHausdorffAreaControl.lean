import MinMax.FlatTorus.QuotientRegularSheetArea
import MinMax.FlatTorus.QuotientRegularPlanarIsometricCover
import MinMax.FlatTorus.TorusDensityProjection
import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # Hausdorff area on the regular affine quotient -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A set of zero quotient area has zero intrinsic Hausdorff area. The
plane-to-quotient projection covers the quotient from a fundamental cell
and contracts Hausdorff measure. -/
theorem hausdorffMeasure_two_absolutelyContinuous_orbitArea :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (μH[2] : Measure (TorusOrbit G basis)) ≪ torusOrbitArea G basis := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  let p (v : Plane) : Torus basis := v
  let F := ZSpan.fundamentalDomain basis
  let ψ := q ∘ p
  have hq : LipschitzWith 1 q := A.lipschitzWith_orbitProjection
  have hp : LipschitzWith 1 p := lipschitzWith_torusProjection basis
  have hψ : LipschitzWith 1 ψ := by simpa only [one_mul] using hq.comp hp
  have hPos : 0 < ((Nat.card G : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  have hPlane : (μHE[2] : Measure Plane) = volume := EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2
  intro S hS
  let B := toMeasurable (torusOrbitArea G basis) S
  have hB := measurableSet_toMeasurable (torusOrbitArea G basis) S
  have hArea : torusOrbitArea G basis B = 0 := (measure_toMeasurable S).trans hS
  have hPre : (volume : Measure Plane) (ψ ⁻¹' B ∩ F) = 0 := by
    rw [torusOrbitArea, Measure.smul_apply, Measure.map_apply hq.continuous.measurable hB,
      latticeArea_eq_map_fundamentalDomain basis, Measure.map_apply hp.continuous.measurable
        (hB.preimage hq.continuous.measurable), Measure.restrict_apply
        ((hB.preimage hq.continuous.measurable).preimage hp.continuous.measurable), smul_eq_mul] at hArea
    exact (mul_eq_zero.mp hArea).resolve_left (ENNReal.ofReal_pos.mpr hPos).ne'
  have hPreH : (μH[2] : Measure Plane) (ψ ⁻¹' B ∩ F) = 0 := by
    rw [← hPlane, Measure.euclideanHausdorffMeasure_def, Measure.smul_apply] at hPre
    change (↑(Measure.addHaarScalarFactor (volume : Measure Plane) (μH[(2 : ℕ)])) : ℝ≥0∞) *
      (μH[(2 : ℕ)] : Measure Plane) (ψ ⁻¹' B ∩ F) = 0 at hPre
    have hZero := (mul_eq_zero.mp hPre).resolve_left
      (by exact_mod_cast Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero 2)
    simpa only [Nat.cast_ofNat] using hZero
  have hCover : B ⊆ ψ '' (ψ ⁻¹' B ∩ F) := by
    intro y hy
    obtain ⟨x, rfl⟩ := (show Function.Surjective q from Quotient.mk''_surjective) y
    let v := torusFractionalLift basis x
    have hv : ψ v = q x := congrArg q (coe_torusFractionalLift basis x)
    have hvB : v ∈ ψ ⁻¹' B := by
      change ψ v ∈ B
      rwa [hv]
    exact ⟨v, ⟨hvB, torusFractionalLift_mem_fundamentalDomain basis x⟩, hv⟩
  have hImage := hψ.hausdorffMeasure_image_le (d := 2) (by positivity) (ψ ⁻¹' B ∩ F)
  change (μH[2] : Measure (TorusOrbit G basis)) (ψ '' (ψ ⁻¹' B ∩ F)) ≤ _ at hImage
  rw [hPreH, mul_zero] at hImage
  exact measure_mono_null ((subset_toMeasurable _ S).trans hCover) (le_antisymm hImage bot_le)

/-- A finite area control which is absolutely continuous with respect to
intrinsic Hausdorff area gives zero measure to all singular orbits. -/
theorem measure_regularOrbitLocus_compl_eq_zero_of_absolutelyContinuous_hausdorffArea
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ μ : Measure (TorusOrbit G basis), μ ≪ (μH[2] : Measure (TorusOrbit G basis)) →
      μ A.regularOrbitLocusᶜ = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro μ hμ
  apply hμ.trans A.hausdorffMeasure_two_absolutelyContinuous_orbitArea
  rw [torusOrbitArea, Measure.smul_apply, Measure.map_apply
    (continuous_torusOrbitProjection G basis).measurable A.isOpen_regularOrbitLocus.measurableSet.compl,
    preimage_compl, A.latticeArea_preimage_regularOrbitLocus_compl hEffective, smul_eq_mul, mul_zero]

/-- Plane area supported over regular orbits pushes forward to a measure
absolutely continuous with respect to intrinsic Hausdorff area. -/
theorem map_planarArea_restrict_regular_absolutelyContinuous_hausdorffArea (D : Set Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let p (x : Plane) := torusOrbitProjection G basis (x : Torus basis)
    p '' D ⊆ A.regularOrbitLocus →
    ((volume : Measure Plane).restrict D).map p ≪ (μH[2] : Measure (TorusOrbit G basis)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro p hRegular
  let R := p ⁻¹' A.regularOrbitLocus
  have hLocal (x : R) : ∃ r, 0 < r ∧ Isometry (fun z : ball x.val r => p z.val) := by
    obtain ⟨r, hr, e, he, _, _⟩ :=
      A.exists_isometryEquiv_lifted_projection_ball_subset_regularOrbit x.val x.property
    refine ⟨r, hr, Isometry.of_dist_eq fun a b => ?_⟩
    have he' (z : ball x.val r) : (e z).val = p z.val := he z
    rw [← he' a, ← he' b]
    exact e.isometry.dist_eq a b
  choose r hr hIso using hLocal
  let U (x : R) := ball x.val (r x)
  have hCover : R ⊆ ⋃ x : R, U x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨J, hJ, hJC⟩ := (HereditarilyLindelofSpace.isLindelof R).elim_countable_subcover
    U (fun _ => isOpen_ball) hCover
  let I := {x : R // x ∈ J}
  let _ : Countable I := hJ.to_subtype
  have hPlane : (μHE[2] : Measure Plane) = volume := EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2
  have hp : Measurable p := ((continuous_torusOrbitProjection G basis).comp QuotientAddGroup.continuous_mk).measurable
  intro S hS
  let B := toMeasurable (μH[2] : Measure (TorusOrbit G basis)) S
  have hB := measurableSet_toMeasurable (μH[2] : Measure (TorusOrbit G basis)) S
  have hBNull : (μH[2] : Measure (TorusOrbit G basis)) B = 0 := (measure_toMeasurable S).trans hS
  apply measure_mono_null (subset_toMeasurable _ S)
  rw [Measure.map_apply hp hB, Measure.restrict_apply (hB.preimage hp)]
  have hPiece (i : I) : (volume : Measure Plane) (p ⁻¹' B ∩ U i.val) = 0 := by
    let C : Set (ball i.val.val (r i.val)) := {z | p z.val ∈ B}
    have hSub : (fun z : ball i.val.val (r i.val) => p z.val) '' C ⊆ B := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    have hC : (μH[2] : Measure (ball i.val.val (r i.val))) C = 0 := by
      rw [← (hIso i.val).hausdorffMeasure_image (Or.inl (by norm_num : 0 ≤ (2 : ℝ))) C]
      exact measure_mono_null hSub hBNull
    have hImage : Subtype.val '' C = p ⁻¹' B ∩ U i.val := by
      ext z
      exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ ⟨hw, w.property⟩, fun ⟨hz, hzU⟩ => ⟨⟨z, hzU⟩, hz, rfl⟩⟩
    have hIncl : Isometry (Subtype.val : ball i.val.val (r i.val) → Plane) := isometry_subtype_coe
    have hC' : (μH[(2 : ℕ)] : Measure (ball i.val.val (r i.val))) C = 0 := by
      simpa only [Nat.cast_ofNat] using hC
    rw [← hPlane, Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ← hImage,
      hIncl.hausdorffMeasure_image (d := (2 : ℕ)) (Or.inl (by positivity)) C, hC', smul_zero]
  apply measure_mono_null _ (measure_iUnion_null hPiece)
  rintro z ⟨hzB, hzD⟩
  have hzR : z ∈ R := hRegular (mem_image_of_mem p hzD)
  obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp (hJC hzR)
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzB, hz⟩

end MinMax.FlatTorus.AffineTorusAction
