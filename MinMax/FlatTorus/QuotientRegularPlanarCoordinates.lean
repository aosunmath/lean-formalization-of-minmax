import MinMax.FlatTorus.QuotientRegularPlanarIsometricCover
import MinMax.FlatTorus.RectifiableMetricCurrentLeastControl

/-! # Global real coordinates and Borel pieces of regular planar charts -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set
open MinMax.MetricCurrent
open scoped ENNReal NNReal RealInnerProductSpace

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The inverse of an isometric planar sheet extends to a globally
Lipschitz map. Each real coordinate has Lipschitz constant one. -/
theorem exists_planarCoordinateExtension_of_isometry {X : Type*} [MetricSpace X]
    (p : Plane → X) (D : Set Plane) (hIso : Isometry fun z : D => p z.val) :
    ∃ (β : Fin 2 → LipschitzTest X) (K : ℝ≥0),
      (∀ i, (β i).lipschitzConstant = 1) ∧
      LipschitzWith K (fun y => (WithLp.toLp 2 (fun i => β i y) : Plane)) ∧
      ∀ z ∈ D, (WithLp.toLp 2 (fun i => β i (p z)) : Plane) = z := by
  choose β hβ hEq using fun i : Fin 2 =>
    exists_planeInnerLipschitzTest_extension_along_isometry (coordinateVector i) p D hIso
  have h₁ (i : Fin 2) : (β i).lipschitzConstant = 1 := by
    rw [hβ]
    apply NNReal.eq
    simp [coordinateVector]
  have hLip : LipschitzWith 1 (fun y i => β i y) := by
    intro y z
    exact edist_pi_le_iff.mpr fun i => h₁ i ▸ (β i).lipschitzWith y z
  have hLift := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 2 => ℝ)).comp hLip
  refine ⟨β, _, h₁, hLift, ?_⟩
  intro z hz
  ext i
  change β i (p z) = z i
  simpa only [coordinateVector, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
    one_mul] using hEq i z hz

/-- A disjoint Borel partition of the regular orbit locus subordinate to
countably many isometric planar balls. Each piece retains its full open chart. -/
theorem exists_countable_borel_planar_chart_partition :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let p (z : Plane) := torusOrbitProjection G basis (z : Torus basis)
    ∃ (ι : Type) (_ : Countable ι) (x : ι → Plane) (y : ι → TorusOrbit G basis)
      (r : ι → ℝ) (e : ∀ i, ball (x i) (r i) ≃ᵢ ball (y i) (r i))
      (D : ι → Set (TorusOrbit G basis)),
      (∀ i, 0 < r i) ∧ (∀ i, p (x i) = y i) ∧
      (∀ i z, (e i z).val = p z.val) ∧
      (∀ i, Isometry (fun z : ball (x i : Torus basis) (r i) => torusOrbitProjection G basis z.val)) ∧
      (∀ i, D i ⊆ ball (y i) (r i) ∧ ball (y i) (r i) ⊆ A.regularOrbitLocus) ∧
      (∀ i, MeasurableSet (D i)) ∧ Pairwise (Disjoint on D) ∧
      (⋃ i, D i) = A.regularOrbitLocus := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨c, r, e, J, hJ, hChart, hCover⟩ := A.exists_countable_isometric_planar_regularOrbit_cover
  let ι := {y : A.regularOrbitLocus // y ∈ J}
  let _ : Countable ι := hJ.to_subtype
  let _ := Encodable.ofCountable ι
  let B (i : ι) := ball i.val.val (r i.val)
  let D (i : ι) := B i \ ⋃ j : {j : ι // Encodable.encode j < Encodable.encode i}, B j.val
  have hSub (i : ι) : D i ⊆ B i := sdiff_subset
  have hMeas (i : ι) : MeasurableSet (D i) := measurableSet_ball.diff
    (MeasurableSet.iUnion fun _ => measurableSet_ball)
  have hDisj : Pairwise (Disjoint on D) := by
    intro i j hij
    apply disjoint_left.mpr
    intro z hi hj
    rcases lt_or_gt_of_ne (Encodable.encode_injective.ne hij) with h | h
    · exact hj.2 (mem_iUnion.mpr ⟨⟨i, h⟩, hi.1⟩)
    · exact hi.2 (mem_iUnion.mpr ⟨⟨j, h⟩, hj.1⟩)
  have hD : (⋃ i, D i) = A.regularOrbitLocus := by
    refine subset_antisymm (iUnion_subset fun i => (hSub i).trans (hChart i.val).2.2.2.2) ?_
    intro z hz
    obtain ⟨y, hy, hzB⟩ := mem_iUnion₂.mp (hCover ▸ hz)
    let i₀ : ι := ⟨y, hy⟩
    have hIndex : ∃ n, ∃ i : ι, z ∈ B i ∧ Encodable.encode i = n :=
      ⟨Encodable.encode i₀, i₀, hzB, rfl⟩
    obtain ⟨i, hi, hCode⟩ := Nat.find_spec hIndex
    refine mem_iUnion.mpr ⟨i, hi, ?_⟩
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact (Nat.not_lt.mpr (Nat.find_min' hIndex ⟨j.val, hj, rfl⟩)) (hCode ▸ j.property)
  exact ⟨ι, inferInstance, fun i => c i.val, fun i => i.val.val, fun i => r i.val, fun i => e i.val, D,
    fun i => (hChart i.val).2.1, fun i => (hChart i.val).1,
    fun i => (hChart i.val).2.2.1, fun i => (hChart i.val).2.2.2.1,
    fun i => ⟨hSub i, (hChart i.val).2.2.2.2⟩, hMeas, hDisj, hD⟩

end MinMax.FlatTorus.AffineTorusAction
