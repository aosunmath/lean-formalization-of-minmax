import MinMax.FlatTorus.QuotientRelativeSegmentCurrents
import MinMax.FlatTorus.QuotientRegularSegmentSheetRigidity
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Intrinsic tests detecting a separated regular segment

A positive gap from a chosen carrier to all excluded carriers produces a
bounded Lipschitz coefficient which is one on the chosen carrier and zero on
the excluded set.  Paired with the global distance coordinate from the initial
point, it evaluates an oriented interval exactly by the endpoint distance.

The final specialization uses strong shortness and an isometric regular sheet
to identify this distance with the Euclidean length of a quotient subsegment.
It does not assert injectivity of the full relative mod-two comparison.
-/

namespace MinMax.MetricCurrent

open Filter MeasureTheory Metric Set
open scoped NNReal

/-- A bounded Lipschitz coefficient which vanishes on `E` and is one at every
point whose distance from `E` is at least `δ`. -/
noncomputable def separatedCarrierBump {X : Type*} [PseudoMetricSpace X]
    (E : Set X) (δ : ℝ) : LipschitzTest X where
  toFun := fun x => min 1 (δ⁻¹ * infDist x E)
  lipschitzConstant := ‖δ⁻¹‖₊
  lipschitzWith := by
    simpa only [Function.comp_apply, smul_eq_mul, mul_one] using
      (((lipschitzWith_smul (δ⁻¹ : ℝ)).comp (Metric.lipschitz_infDist_pt E)).const_min 1)

@[simp] theorem separatedCarrierBump_apply {X : Type*} [PseudoMetricSpace X]
    (E : Set X) (δ : ℝ) (x : X) :
    separatedCarrierBump E δ x = min 1 (δ⁻¹ * infDist x E) :=
  rfl

@[simp] theorem separatedCarrierBump_eq_zero_of_mem {X : Type*} [PseudoMetricSpace X]
    (E : Set X) (δ : ℝ) {x : X} (hx : x ∈ E) :
    separatedCarrierBump E δ x = 0 := by
  simp [separatedCarrierBump_apply, Metric.infDist_zero_of_mem hx]

theorem separatedCarrierBump_eq_one {X : Type*} [PseudoMetricSpace X]
    (E : Set X) {δ : ℝ} (hδ : 0 < δ) {x : X}
    (hx : δ ≤ infDist x E) : separatedCarrierBump E δ x = 1 := by
  rw [separatedCarrierBump_apply, min_eq_left]
  calc
    1 = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
    _ ≤ δ⁻¹ * infDist x E :=
      mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hδ.le)

theorem separatedCarrierBump_nonneg {X : Type*} [PseudoMetricSpace X]
    (E : Set X) {δ : ℝ} (hδ : 0 < δ) (x : X) :
    0 ≤ separatedCarrierBump E δ x := by
  rw [separatedCarrierBump_apply]
  exact le_min zero_le_one (mul_nonneg (inv_nonneg.mpr hδ.le) Metric.infDist_nonneg)

theorem separatedCarrierBump_le_one {X : Type*} [PseudoMetricSpace X]
    (E : Set X) (δ : ℝ) (x : X) : separatedCarrierBump E δ x ≤ 1 := by
  rw [separatedCarrierBump_apply]
  exact min_le_left _ _

/-- If the complement of a chart belongs to the excluded set, the coefficient
vanishes off that chart. -/
theorem separatedCarrierBump_eq_zero_of_not_mem {X : Type*} [PseudoMetricSpace X]
    {E U : Set X} (δ : ℝ) (hOutside : Uᶜ ⊆ E) {x : X} (hx : x ∉ U) :
    separatedCarrierBump E δ x = 0 :=
  separatedCarrierBump_eq_zero_of_mem E δ (hOutside hx)

/-- The global distance from a chosen initial point, bundled as a unit
Lipschitz coordinate test. -/
def distanceCoordinate {X : Type*} [PseudoMetricSpace X] (x₀ : X) : LipschitzTest X where
  toFun := fun x => dist x₀ x
  lipschitzConstant := 1
  lipschitzWith := LipschitzWith.dist_right x₀

@[simp] theorem distanceCoordinate_apply {X : Type*} [PseudoMetricSpace X]
    (x₀ x : X) : distanceCoordinate x₀ x = dist x₀ x :=
  rfl

/-- In an isometric unit-speed chart the global distance coordinate restricts
to the expected affine coordinate on the selected subsegment. -/
theorem distanceCoordinate_comp_eq_sub_on {X : Type*} [PseudoMetricSpace X]
    {K : ℝ≥0} {a b : ℝ} (γ : ℝ → X) (hγ : LipschitzWith K γ)
    (hUnit : ∀ t ∈ Icc a b, dist (γ a) (γ t) = t - a) :
    ∀ t ∈ Icc a b, (distanceCoordinate (γ a)).comp γ hγ t = t - a := by
  intro t ht
  exact hUnit t ht

/-- A separated carrier is detected exactly by endpoint distance.  The bump is
one along the selected interval, so the interval-current boundary formula
applies to the global distance coordinate. -/
theorem pushforwardIntervalCurrentAction_separatedCarrierBump
    {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0} {a b δ : ℝ}
    (hab : a ≤ b) (γ : ℝ → X) (hγ : LipschitzWith K γ) (E : Set X)
    (hδ : 0 < δ) (hSeparated : ∀ t ∈ Icc a b, δ ≤ infDist (γ t) E) :
    pushforwardIntervalCurrentAction a b γ hγ
        (separatedCarrierBump E δ) (distanceCoordinate (γ a)) =
      dist (γ a) (γ b) := by
  unfold pushforwardIntervalCurrentAction
  have hAction :
      intervalCurrentAction a b ((separatedCarrierBump E δ).comp γ hγ)
          ((distanceCoordinate (γ a)).comp γ hγ) =
        intervalCurrentAction a b (LipschitzTest.const 1)
          ((distanceCoordinate (γ a)).comp γ hγ) := by
    unfold intervalCurrentAction
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc a b := by
      simpa only [uIcc_of_le hab] using ht
    change separatedCarrierBump E δ (γ t) * _ = 1 * _
    rw [separatedCarrierBump_eq_one E hδ (hSeparated t ht')]
  rw [hAction, intervalCurrentAction_one]
  simp

/-- Every interval carried by the excluded set is invisible to the separated
coefficient, independently of the coordinate test. -/
theorem pushforwardIntervalCurrentAction_separatedCarrierBump_eq_zero
    {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0} {a b δ : ℝ}
    (hab : a ≤ b) (γ : ℝ → X) (hγ : LipschitzWith K γ) (E : Set X)
    (hExcluded : ∀ t ∈ Icc a b, γ t ∈ E) (π : LipschitzTest X) :
    pushforwardIntervalCurrentAction a b γ hγ (separatedCarrierBump E δ) π = 0 := by
  apply intervalCurrentAction_eq_zero_of_deriv_eq_zero hab
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  change separatedCarrierBump E δ (γ t) * _ = 0
  rw [separatedCarrierBump_eq_zero_of_mem E δ
    (hExcluded t (Ioc_subset_Icc_self ht)), zero_mul]

end MinMax.MetricCurrent

namespace MinMax.FlatTorus.AffineTorusAction

open AffineMap Metric Set unitInterval
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
variable (A : AffineTorusAction G basis)

/-- A quotient segment separated from `E` by a positive intrinsic gap is
detected by the bump and distance-coordinate tests. -/
theorem quotientSegmentCurrentAction_separatedCarrierBump (a b : Plane)
    (E : letI := A.torusMulAction; Set (TorusOrbit G basis)) {δ : ℝ} (hδ : 0 < δ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ t ∈ Icc (0 : ℝ) 1, δ ≤ infDist (A.quotientCurrentLine a b t) E) →
      A.quotientSegmentCurrentAction a b (separatedCarrierBump E δ)
          (distanceCoordinate (torusOrbitProjection G basis (a : Torus basis))) =
        dist (torusOrbitProjection G basis (a : Torus basis))
          (torusOrbitProjection G basis (b : Torus basis)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hSeparated
  simpa [quotientSegmentCurrentAction, quotientCurrentLine] using
    pushforwardIntervalCurrentAction_separatedCarrierBump zero_le_one
      (A.quotientCurrentLine a b) (A.lipschitzWith_quotientCurrentLine a b) E hδ hSeparated

/-- The same coefficient kills every excluded quotient segment. -/
theorem quotientSegmentCurrentAction_separatedCarrierBump_eq_zero (a b : Plane)
    (E : letI := A.torusMulAction; Set (TorusOrbit G basis)) (δ : ℝ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ t ∈ Icc (0 : ℝ) 1, A.quotientCurrentLine a b t ∈ E) →
      ∀ π : LipschitzTest (TorusOrbit G basis),
        A.quotientSegmentCurrentAction a b (separatedCarrierBump E δ) π = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hExcluded π
  exact pushforwardIntervalCurrentAction_separatedCarrierBump_eq_zero zero_le_one
    (A.quotientCurrentLine a b) (A.lipschitzWith_quotientCurrentLine a b) E hExcluded π

/-- On one isometric regular sheet, a strongly short subsegment has exactly
its Euclidean signed length under the intrinsic detector.  Requiring the
chart complement to lie in `E` also makes the coefficient vanish off the
chosen quotient chart. -/
theorem quotientSegmentCurrentAction_detects_stronglyShort_sheet
    (P : ShortTorusSegment basis) (hP : P.StronglyShort)
    (s t : unitInterval) (hst : s < t) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (x : Torus basis) {r : ℝ},
      torusSegmentPath basis P.start P.finish s ∈ ball x r →
      torusSegmentPath basis P.start P.finish t ∈ ball x r →
      Isometry (fun y : ball x r => torusOrbitProjection G basis y.val) →
      ∀ (E : Set (TorusOrbit G basis)) {δ : ℝ}, 0 < δ →
        (ball (torusOrbitProjection G basis x) r)ᶜ ⊆ E →
        (∀ u ∈ Icc (0 : ℝ) 1,
          δ ≤ infDist
            (A.quotientCurrentLine
              (lineMap P.start P.finish (s : ℝ))
              (lineMap P.start P.finish (t : ℝ)) u) E) →
        A.quotientSegmentCurrentAction
            (lineMap P.start P.finish (s : ℝ))
            (lineMap P.start P.finish (t : ℝ))
            (separatedCarrierBump E δ)
            (distanceCoordinate
              (torusOrbitProjection G basis
                ((lineMap P.start P.finish (s : ℝ) : Plane) : Torus basis))) =
          ((t : ℝ) - (s : ℝ)) * ‖P.finish - P.start‖ ∧
        0 < A.quotientSegmentCurrentAction
            (lineMap P.start P.finish (s : ℝ))
            (lineMap P.start P.finish (t : ℝ))
            (separatedCarrierBump E δ)
            (distanceCoordinate
              (torusOrbitProjection G basis
                ((lineMap P.start P.finish (s : ℝ) : Plane) : Torus basis))) ∧
          ∀ q ∉ ball (torusOrbitProjection G basis x) r,
            separatedCarrierBump E δ q = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro x r hs ht hIso E δ hδ hOutside hSeparated
  let a := lineMap P.start P.finish (s : ℝ)
  let b := lineMap P.start P.finish (t : ℝ)
  have hDetect := A.quotientSegmentCurrentAction_separatedCarrierBump a b E hδ hSeparated
  have ha : (a : Torus basis) = torusSegmentPath basis P.start P.finish s := by
    rfl
  have hb : (b : Torus basis) = torusSegmentPath basis P.start P.finish t := by
    rfl
  have hChartDist :
      dist (torusOrbitProjection G basis (a : Torus basis))
          (torusOrbitProjection G basis (b : Torus basis)) =
        dist (torusSegmentPath basis P.start P.finish s)
          (torusSegmentPath basis P.start P.finish t) := by
    rw [ha, hb]
    exact hIso.dist_eq
      (⟨torusSegmentPath basis P.start P.finish s, hs⟩ : ball x r)
      (⟨torusSegmentPath basis P.start P.finish t, ht⟩ : ball x r)
  have hParamDist : dist s t = (t : ℝ) - (s : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr hst.le
  have hExact :
      A.quotientSegmentCurrentAction a b (separatedCarrierBump E δ)
          (distanceCoordinate (torusOrbitProjection G basis (a : Torus basis))) =
        ((t : ℝ) - (s : ℝ)) * ‖P.finish - P.start‖ := by
    apply hDetect.trans
    rw [hChartDist, P.dist_torusSegmentPath_eq_of_stronglyShort hP, hParamDist]
  have hValuePos : 0 < ((t : ℝ) - (s : ℝ)) * ‖P.finish - P.start‖ := by
    have hstReal : (s : ℝ) < (t : ℝ) := hst
    apply mul_pos (sub_pos.mpr hstReal)
    exact norm_pos_iff.mpr (sub_ne_zero.mpr P.start_ne_finish.symm)
  refine ⟨hExact, hExact.symm ▸ hValuePos, fun q hq =>
    separatedCarrierBump_eq_zero_of_not_mem δ hOutside hq⟩

end MinMax.FlatTorus.AffineTorusAction
