import MinMax.FlatTorus.IndicatorBoundaryMultiplicityOne
import MinMax.FlatTorus.QuotientBoundaryConcentration
import MinMax.FlatTorus.TorusDensityMassDistance

/-!
# Uniform no concentration for mass-continuous indicator boundaries

A finite atomless measure on a compact metric space assigns uniformly
small mass to small balls. Local comparison with the boundary of the
symmetric difference makes this bound uniform over compact families.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

private theorem exists_pos_le_finset {I : Type*} (s : Finset I) (r : I → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨δ, hδ, hδle⟩ := ih (fun j hj => hr j (Finset.mem_insert_of_mem hj))
    refine ⟨min (r i) δ, lt_min (hr i (Finset.mem_insert_self i s)) hδ, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hδle j hj)

/-- A finite measure without atoms on a compact metric space assigns
uniformly small mass to sufficiently small balls. -/
theorem exists_radius_measure_ball_lt {Y : Type*}
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] [NullSingletonClass μ] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Y, μ (ball y δ) < ε := by
  let r (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hRlim : Tendsto r atTop (𝓝 (0 : ℝ)) := by
    have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add hOne)
  have hMono : Antitone r := fun n m h => by
    apply inv_anti₀ (by positivity : 0 < (n : ℝ) + 1)
    exact add_le_add (Nat.cast_le.mpr h) le_rfl
  have hLocal (y : Y) : ∃ δ : ℝ, 0 < δ ∧ μ (closedBall y (δ + δ)) < ε := by
    let C (n : ℕ) := closedBall y (r n)
    have hC : (⋂ n, C n) = {y} := by
      ext z
      constructor
      · intro hz
        by_contra h
        have hPos : 0 < dist z y := dist_pos.mpr h
        have hSmall : ∀ᶠ n in atTop, r n < dist z y :=
          (tendsto_order.mp hRlim).2 _ hPos
        obtain ⟨n, hn⟩ := hSmall.exists
        exact (not_le_of_gt hn) ((mem_iInter.mp hz n) : dist z y ≤ r n)
      · intro hz
        have he : z = y := hz
        subst z
        exact mem_iInter.mpr fun n => mem_closedBall_self (hr n).le
    have hlim : Tendsto (fun n => μ (C n)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ) (s := C)
        (fun n => isClosed_closedBall.measurableSet.nullMeasurableSet)
        (fun n m h => closedBall_subset_closedBall (hMono h))
        ⟨0, measure_ne_top _ _⟩
      simpa only [Function.comp_def, hC, measure_singleton] using h
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 _ hε).exists
    refine ⟨r n / 2, half_pos (hr n), ?_⟩
    rwa [add_halves]
  choose d hd hMass using hLocal
  have hCover : (univ : Set Y) ⊆ ⋃ y, ball y (d y) := fun y _ =>
    mem_iUnion.mpr ⟨y, mem_ball_self (hd y)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y : Y => ball y (d y))
    (fun _ => isOpen_ball) hCover
  obtain ⟨δ, hδ, hδLe⟩ := exists_pos_le_finset s d (fun y _ => hd y)
  refine ⟨δ, hδ, fun y => ?_⟩
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hs (mem_univ y))
  obtain ⟨hzs, hyz⟩ := mem_iUnion.mp hz
  refine (measure_mono (s := ball y δ) (t := closedBall z (d z + d z)) ?_).trans_lt (hMass z)
  intro p hp
  exact (dist_triangle p y z).trans (add_le_add (hp.le.trans (hδLe z hzs)) hyz.le)

/-- A finite indicator boundary gives zero mass to every point. -/
theorem nullSingletonClass_variation_of_areaIndicatorBoundary {basis : LatticeBasis}
    (f : IndicatorFilling (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) :
    NullSingletonClass U.variation := by
  obtain ⟨S, _, _, hS⟩ := exists_multiplicityOne_carrier_of_areaIndicatorBoundary f U hU
  rw [hS]
  let _ := Measure.nullSingletonClass_hausdorff (Torus basis) (d := 1) (by norm_num : 0 < (1 : ℝ))
  infer_instance

/-- Compact families continuous in symmetric-difference boundary mass have
uniformly small variation on small balls. -/
theorem exists_radius_variation_ball_lt_of_indicator_mass_continuity
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {basis : LatticeBasis}
    (f : X → IndicatorFilling (latticeArea basis))
    (U : X → VectorMeasure (Torus basis) Plane) (D : X → X → VectorMeasure (Torus basis) Plane)
    [∀ x, IsFiniteMeasure (U x).variation] [∀ x y, IsFiniteMeasure (D x y).variation]
    (hU : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (U x) ω.val)
    (hD : ∀ x y (ω : SmoothTorusOneForm basis),
      areaDensityBoundary ω.val ω.property (densityParity ((f x).val - (f y).val)) =
        vectorMeasureOneFormEval (D x y) ω.val)
    (hMass : ∀ x, Tendsto (fun y => (D y x).variation univ) (𝓝 x) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x q, (U x).variation (ball q δ) < ENNReal.ofReal ε := by
  let η := ENNReal.ofReal (ε / 2)
  have hη : 0 < η := ENNReal.ofReal_pos.mpr (half_pos hε)
  have hSmall (x : X) : ∀ᶠ y in 𝓝 x, (D y x).variation univ < η :=
    (tendsto_order.mp (hMass x)).2 _ hη
  have hLocal (x : X) : ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, (D y x).variation univ < η := by
    obtain ⟨O, hSub, hO, hx⟩ := _root_.mem_nhds_iff.mp (hSmall x)
    exact ⟨O, hO, hx, fun _ hy => hSub hy⟩
  choose O hO hxO hDiff using hLocal
  have hCover : (univ : Set X) ⊆ ⋃ x, O x := fun x _ => mem_iUnion.mpr ⟨x, hxO x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hO hCover
  have hPoint (x : X) : ∃ δ : ℝ, 0 < δ ∧ ∀ q, (U x).variation (ball q δ) < η := by
    let _ := nullSingletonClass_variation_of_areaIndicatorBoundary (f x) (U x) (hU x)
    exact exists_radius_measure_ball_lt (U x).variation hη
  choose r hr hBall using hPoint
  obtain ⟨δ, hδ, hδLe⟩ := exists_pos_le_finset s r (fun x _ => hr x)
  refine ⟨δ, hδ, fun x q => ?_⟩
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨hys, hxy⟩ := mem_iUnion.mp hy
  have h := variation_le_add_symmetricDifferenceBoundary (f x) (f y) (U x) (U y) (D x y)
    (hU x) (hU y) (hD x y)
  refine ((Measure.le_iff'.mp h (ball q δ)).trans_eq (Measure.add_apply _ _ _)).trans_lt ?_
  have h1 := (measure_mono (ball_subset_ball (hδLe y hys))).trans_lt (hBall y q)
  have h2 := (measure_mono (subset_univ (ball q δ))).trans_lt (hDiff y x hxy)
  have hTotal := ENNReal.add_lt_add h1 h2
  rwa [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves] at hTotal

namespace AffineTorusAction

/-- The normalized quotient variation inherits uniform no concentration
from a compact mass-continuous family upstairs. -/
theorem exists_radius_quotientBoundaryMeasure_ball_lt_of_indicator_mass_continuity
    {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : X → IndicatorFilling (latticeArea basis))
    (U : X → VectorMeasure (Torus basis) Plane) (D : X → X → VectorMeasure (Torus basis) Plane)
    [∀ x, IsFiniteMeasure (U x).variation] [∀ x y, IsFiniteMeasure (D x y).variation]
    (hU : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (U x) ω.val)
    (hD : ∀ x y (ω : SmoothTorusOneForm basis),
      areaDensityBoundary ω.val ω.property (densityParity ((f x).val - (f y).val)) =
        vectorMeasureOneFormEval (D x y) ω.val)
    (hMass : ∀ x, Tendsto (fun y => (D y x).variation univ) (𝓝 x) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ δ : ℝ, 0 < δ ∧ ∀ x q, A.quotientBoundaryMeasure (U x) (ball q δ) < ENNReal.ofReal ε := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨δ, hδ, h⟩ :=
    exists_radius_variation_ball_lt_of_indicator_mass_continuity f U D hU hD hMass (half_pos hε)
  refine ⟨δ, hδ, fun x q => ?_⟩
  refine (A.quotientBoundaryMeasure_ball_le_of_upstairs_ball_le (U x) δ _ (fun p => (h x p).le) q).trans_lt ?_
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)

end AffineTorusAction

end MinMax.FlatTorus
