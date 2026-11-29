import MinMax.FlatTorus.LatticePolygonSupportingEdge
import MinMax.FlatTorus.Spectrum
import MinMax.FlatTorus.TorusDensityProjection
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Disk competitors for the leading polygon-width upper bound

Bound the diameter of a lattice cell. The lattice cells based at the
points in a slightly enlarged disk cover the original disk. The hull of
those lattice points is a competitor with half-perimeter at most π
times the enlarged radius.
-/

namespace MinMax.FlatTorus

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Pointwise

private theorem volume_latticeFundamentalDomain (basis : LatticeBasis) :
    (volume : Measure Plane) (ZSpan.fundamentalDomain basis) = ENNReal.ofReal |signedLatticeArea basis| := by
  have h := congrArg (fun m : Measure (Torus basis) => m univ) (latticeArea_eq_map_fundamentalDomain basis)
  rw [latticeArea_univ, Measure.map_apply QuotientAddGroup.continuous_mk.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] at h
  exact h.symm

private def diskLatticePoints (basis : LatticeBasis) (r : ℝ) : Set (lattice basis) :=
  {z | ‖(z : Plane)‖ ≤ r}

private theorem finite_diskLatticePoints (basis : LatticeBasis) (r : ℝ) : (diskLatticePoints basis r).Finite := by
  apply (finite_lattice_inter basis (s := closedBall 0 r) Metric.isBounded_closedBall).subset
  intro z hz
  change ‖(z : Plane)‖ ≤ r at hz
  change (z : Plane) ∈ closedBall 0 r
  simpa only [mem_closedBall, dist_zero_right] using hz

private theorem volume_closedBall_le_diskLatticePointCount (basis : LatticeBasis) {M r : ℝ}
    (hM : ∀ p ∈ ZSpan.fundamentalDomain basis, ‖p‖ ≤ M) :
    (volume : Measure Plane) (closedBall 0 r) ≤
      ((diskLatticePoints basis (r + M)).ncard : ℝ≥0∞) * ENNReal.ofReal |signedLatticeArea basis| := by
  let D := ZSpan.fundamentalDomain basis
  let S := (finite_diskLatticePoints basis (r + M)).toFinset
  let cell (z : lattice basis) := (fun p : Plane => (z : Plane) + p) '' D
  have hVol (z : lattice basis) : (volume : Measure Plane) (cell z) = ENNReal.ofReal |signedLatticeArea basis| := by
    rw [show cell z = (fun p : Plane => -(z : Plane) + p) ⁻¹' D from image_add_left,
      measure_preimage_add, volume_latticeFundamentalDomain]
  have hCover : closedBall (0 : Plane) r ⊆ ⋃ z ∈ S, cell z := by
    intro p hp
    let z : lattice basis := ZSpan.floor basis p
    have hFract : ZSpan.fract basis p ∈ D := ZSpan.fract_mem_fundamentalDomain basis p
    have he : (z : Plane) + ZSpan.fract basis p = p := by
      rw [ZSpan.fract_apply]
      change (z : Plane) + (p - (z : Plane)) = p
      abel
    have hNorm : ‖(z : Plane)‖ ≤ r + M := by
      have hp' : ‖p‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hp
      have hh : (z : Plane) = p - ZSpan.fract basis p := eq_sub_of_add_eq he
      rw [hh]
      exact (norm_sub_le _ _).trans (add_le_add hp' (hM _ hFract))
    have hz : z ∈ S := (Set.Finite.mem_toFinset _).mpr hNorm
    exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hz, ZSpan.fract basis p, hFract, he⟩⟩
  calc
    _ ≤ (volume : Measure Plane) (⋃ z ∈ S, cell z) := measure_mono hCover
    _ ≤ ∑ z ∈ S, (volume : Measure Plane) (cell z) := measure_biUnion_finset_le S cell
    _ = _ := by
      rw [Set.ncard_eq_toFinset_card _ (finite_diskLatticePoints basis (r + M))]
      simp [S, hVol, Finset.sum_const, nsmul_eq_mul]

private noncomputable def diskLatticePolygon (basis : LatticeBasis) (r : ℝ) (hr : 0 ≤ r) : LatticePolygon basis where
  generators := (finite_diskLatticePoints basis r).toFinset
  nonempty_generators := ⟨0, (Set.Finite.mem_toFinset _).mpr (by simpa [diskLatticePoints] using hr)⟩
  neg_mem_generators := by
    intro z hz
    have hz' : ‖(z : Plane)‖ ≤ r := (Set.Finite.mem_toFinset (finite_diskLatticePoints basis r)).mp hz
    apply (Set.Finite.mem_toFinset (finite_diskLatticePoints basis r)).mpr
    change ‖((-z : lattice basis) : Plane)‖ ≤ r
    simpa only [Submodule.coe_neg, norm_neg] using hz'

private theorem diskLatticePointCount_le_polygonCount (basis : LatticeBasis) (r : ℝ) (hr : 0 ≤ r) :
    (diskLatticePoints basis r).ncard ≤ (diskLatticePolygon basis r hr).latticePointCount := by
  rw [LatticePolygon.latticePointCount, Set.fintypeCard_eq_ncard]
  apply Set.ncard_le_ncard ?_ (diskLatticePolygon basis r hr).finite_latticePoints
  intro z hz
  exact (diskLatticePolygon basis r hr).mem_carrier_of_mem_generators
    ((Set.Finite.mem_toFinset (finite_diskLatticePoints basis r)).mpr hz)

private theorem halfPerimeter_diskLatticePolygon_le (basis : LatticeBasis) (r : ℝ) (hr : 0 ≤ r) :
    (diskLatticePolygon basis r hr).halfPerimeter ≤ ENNReal.ofReal (Real.pi * r) := by
  let P := diskLatticePolygon basis r hr
  have hSupport (θ : ℝ) : P.support (LatticePolygon.direction θ) ≤ r := by
    apply Finset.sup'_le
    intro z hz
    have hz' : ‖(z : Plane)‖ ≤ r := (Set.Finite.mem_toFinset (finite_diskLatticePoints basis r)).mp hz
    have h := real_inner_le_norm (LatticePolygon.direction θ) (z : Plane)
    rw [LatticePolygon.norm_direction_eq_one, one_mul] at h
    exact h.trans hz'
  apply ENNReal.ofReal_le_ofReal
  change (∫ θ in (0 : ℝ)..Real.pi, P.support (LatticePolygon.direction θ)) ≤ Real.pi * r
  have hInt := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) Real.pi_pos.le
    ((P.continuous_support.comp LatticePolygon.continuous_direction).intervalIntegrable 0 Real.pi)
    intervalIntegrable_const (fun θ _ => hSupport θ)
  simpa only [Function.comp_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hInt

/-- Disk competitors supply the upper bound with the leading Weyl constant
for the polygon side of the spectrum. -/
theorem exists_polygonWidth_le_diskRadius (basis : LatticeBasis) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℕ,
      polygonWidth basis p ≤ ENNReal.ofReal (Real.pi *
        (Real.sqrt (((p : ℝ) + 1) * |signedLatticeArea basis| / Real.pi) + M)) := by
  obtain ⟨M₀, hM₀⟩ := (ZSpan.fundamentalDomain_isBounded basis).exists_norm_le
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hCells : ∀ p ∈ ZSpan.fundamentalDomain basis, ‖p‖ ≤ M := fun p hp => (hM₀ p hp).trans (le_max_right _ _)
  let A := |signedLatticeArea basis|
  have hA : 0 < A := abs_pos.mpr (signedLatticeArea_ne_zero basis)
  refine ⟨M, hM, fun p => ?_⟩
  let r := Real.sqrt (((p : ℝ) + 1) * A / Real.pi)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrM : 0 ≤ r + M := add_nonneg hr hM
  have hSquare : r ^ 2 = ((p : ℝ) + 1) * A / Real.pi := Real.sq_sqrt (by positivity)
  have hVol : (volume : Measure Plane) (closedBall 0 r) = ((p + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal A := by
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r), hSquare,
      div_mul_cancel₀ _ Real.pi_ne_zero, ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
    norm_num
  have hCount := volume_closedBall_le_diskLatticePointCount basis (r := r) hCells
  rw [hVol] at hCount
  have hNat : p + 1 ≤ (diskLatticePoints basis (r + M)).ncard := by
    have hOrder := (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hA).ne'
      ENNReal.ofReal_ne_top).mp hCount
    exact_mod_cast hOrder
  let P := diskLatticePolygon basis (r + M) hrM
  have hP : p + 1 ≤ P.latticePointCount := hNat.trans (diskLatticePointCount_le_polygonCount basis (r + M) hrM)
  exact (iInf_le (fun Q : {Q : LatticePolygon basis // p + 1 ≤ Q.latticePointCount} => Q.val.halfPerimeter) ⟨P, hP⟩).trans
    (halfPerimeter_diskLatticePolygon_le basis (r + M) hrM)

end MinMax.FlatTorus
