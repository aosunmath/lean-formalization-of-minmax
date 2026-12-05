import MinMax.FlatTorus.QuotientAreaCurrentChartRecovery
import MinMax.FlatTorus.QuotientHausdorffAreaControl
import MinMax.FlatTorus.QuotientTopDegreeSheetAssembly

/-! # Local planar lifts of independent integer-rectifiable area currents -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Metric Set
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The restriction of an intrinsic two-current to a Borel piece of a
regular planar chart has a signed integer density with no greater area. -/
theorem exists_planarFilling_of_integerAreaCurrent_chart
    (x : Plane) (r : ℝ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let p (z : Plane) := torusOrbitProjection G basis (z : Torus basis)
    ∀ (y : TorusOrbit G basis) (e : ball x r ≃ᵢ ball y r),
      (∀ z, (e z).val = p z.val) → ball y r ⊆ A.regularOrbitLocus →
    ∀ (T : MetricTwoCurrent (TorusOrbit G basis)) [(T.control : Measure (TorusOrbit G basis)).WeaklyRegular],
      T.HasIntegerPlanarCoordinatePushforwards →
    ∀ (D : Set (TorusOrbit G basis)) (hD : MeasurableSet D), D ⊆ ball y r →
    ∃ U : PlanarIntegerSheetFilling, A.IsRegularPlanarFilling U ∧ p '' U.sheet = D ∧
      ‖U.density‖ ≤ (T.control : Measure (TorusOrbit G basis)).real D ∧
      ∀ f π ρ : LipschitzTest (TorusOrbit G basis),
        (T.restrictBorel D hD).action f π ρ = ∫ z, U.density z * f (p z) *
          planeWedge (fderiv ℝ (π ∘ p) z) (fderiv ℝ (ρ ∘ p) z) ∂(volume.restrict U.sheet) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro p y e hProjection hRegular T hWeak hT D hD hDO
  let _ := hWeak
  have hIso : Isometry (fun z : ball x r => p z.val) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [← hProjection a, ← hProjection b]
    exact e.isometry.dist_eq a b
  obtain ⟨β, K, hβ, hψ, hLeft⟩ := exists_planarCoordinateExtension_of_isometry p (ball x r) hIso
  let ψ (z : TorusOrbit G basis) : Plane := WithLp.toLp 2 (fun i => β i z)
  have hLeft' (z : Plane) (hz : z ∈ ball x r) : ψ (p z) = z := hLeft z hz
  have hInside (z : TorusOrbit G basis) (hz : z ∈ ball y r) : ψ z ∈ ball x r := by
    let w := e.symm ⟨z, hz⟩
    have he : p w.val = z := (hProjection w).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩))
    rw [← he, hLeft' w.val w.property]
    exact w.property
  have hRight (z : TorusOrbit G basis) (hz : z ∈ ball y r) : p (ψ z) = z := by
    let w := e.symm ⟨z, hz⟩
    have he : p w.val = z := (hProjection w).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩))
    rw [← he, hLeft' w.val w.property]
  let V := ball x r ∩ p ⁻¹' D
  have hV : MeasurableSet V := measurableSet_ball.inter (hD.preimage A.lipschitzWith_planarOrbitProjection.continuous.measurable)
  have hImage : ψ '' D = V := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hInside z (hDO hz), by change p (ψ z) ∈ D; rwa [hRight z (hDO hz)]⟩
    · rintro ⟨hw, hwD⟩
      exact ⟨p w, hwD, hLeft' w hw⟩
  have hImageP : p '' V = D := by
    rw [← hImage, ← image_comp]
    exact (show EqOn (p ∘ ψ) id D from fun z hz => hRight z (hDO hz)).image_eq.trans (image_id D)
  obtain ⟨u, _, hu, hOff, hInt, hDensity⟩ :=
    T.exists_planar_density_for_borel_chart hT p ψ hψ isOpen_ball hD hDO hV hImage hRight
  let μ := (T.control : Measure (TorusOrbit G basis))
  let ν := (μ.restrict D).map ψ
  have hBound := T.planarDensityVariation_le_map_restrict_of_planarDensityOn β
    (fun i => (hβ i).le) ψ (fun _ _ => rfl) hψ D hD u hu hDensity
  let a : Lp ℝ 1 ((volume : Measure Plane).restrict V) := hu.restrict.toL1 u
  have ha : (a : Plane → ℝ) =ᵐ[(volume : Measure Plane).restrict V] u := hu.restrict.coeFn_toL1
  have haInt : ∀ᵐ q ∂(volume : Measure Plane).restrict V, ∃ k : ℤ, a q = k := by
    filter_upwards [ha, ae_restrict_of_ae hInt] with z hz hi
    exact hz.symm ▸ hi
  have hVfin : (volume : Measure Plane) V ≠ ∞ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)
  have hInj : InjOn p V := fun a ha b hb he =>
    congrArg Subtype.val (hIso.injective (a₁ := ⟨a, ha.1⟩) (a₂ := ⟨b, hb.1⟩) he)
  refine ⟨⟨V, hV, hVfin, a, haInt⟩, ⟨hInj, hImageP.symm ▸ hDO.trans hRegular⟩, hImageP, ?_, ?_⟩
  · have hNorm : ‖a‖ = ∫ z, |u z| := by
      rw [L1.norm_eq_integral_norm]
      calc
        _ = ∫ z in V, |u z| := integral_congr_ae (ha.mono fun _ h => by rw [h, Real.norm_eq_abs])
        _ = _ := setIntegral_eq_integral_of_ae_compl_eq_zero
          (Eventually.of_forall fun z hz => by rw [hOff z hz, abs_zero])
    have hCost := ENNReal.toReal_mono (measure_ne_top ν univ) (hBound univ)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← integral_norm_eq_lintegral_enorm hu.aestronglyMeasurable] at hCost
    change (∫ z, ‖u z‖) ≤ ν.real univ at hCost
    rw [measureReal_def, Measure.map_apply hψ.continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, ← measureReal_def] at hCost
    rw [hNorm]
    simpa only [Real.norm_eq_abs] using hCost
  · intro f π ρ
    rw [T.restrictBorel_action_eq_planar_of_hasPlanarDensityOn p A.lipschitzWith_planarOrbitProjection ψ hψ D hD
      (fun z hz => hRight z (hDO hz)) u hDensity]
    have hRest : (∫ z in V, u z * f (p z) * planeWedge (fderiv ℝ (π ∘ p) z) (fderiv ℝ (ρ ∘ p) z)) =
        ∫ z, u z * f (p z) * planeWedge (fderiv ℝ (π ∘ p) z) (fderiv ℝ (ρ ∘ p) z) :=
      setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall fun z hz => by simp [hOff z hz])
    rw [← hRest]
    apply integral_congr_ae
    filter_upwards [ha] with z hz
    exact congrArg (fun b => b * f (p z) * planeWedge (fderiv ℝ (π ∘ p) z) (fderiv ℝ (ρ ∘ p) z)) hz.symm

/-- Every independently integer-rectifiable relative quotient area current
admits a regular planar integer filling with the same action and
no larger mass. -/
theorem exists_regularPlanarFilling_of_integerRectifiable_areaCurrent
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : MetricTwoCurrent (TorusOrbit G basis)) [(T.control : Measure (TorusOrbit G basis)).WeaklyRegular],
      T.IsIntegerRectifiable →
    ∃ U : PlanarIntegerSheetFilling, A.IsRegularPlanarFilling U ∧
      ‖U.density‖ ≤ (T.control : Measure (TorusOrbit G basis)).real univ ∧
      ∀ f π ρ : LipschitzTest (TorusOrbit G basis),
        T.action f π ρ = A.quotientPlanarDensityAction U.sheet U.density f π ρ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T hWeak hT
  let _ := hWeak
  let μ := (T.control : Measure (TorusOrbit G basis))
  let p (z : Plane) := torusOrbitProjection G basis (z : Torus basis)
  obtain ⟨ι, hι, x, y, r, e, D, _, _, he, _, hIn, hD, hDis, hUnion⟩ :=
    A.exists_countable_borel_planar_chart_partition
  let _ : Countable ι := hι
  choose U hReg hImg hMass hActions using fun i =>
    A.exists_planarFilling_of_integerAreaCurrent_chart (x i) (r i) (y i) (e i) (he i)
      (hIn i).2 T hT.2.2 (D i) (hD i) (hIn i).1
  have hBound (i : ι) : ‖(U i).density‖ₑ ≤ μ (D i) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal (measure_ne_top μ (D i))]
    exact ENNReal.ofReal_le_ofReal (hMass i)
  have hNorm : (∑' i, ‖(U i).density‖ₑ) ≤ μ univ := by
    refine (ENNReal.tsum_le_tsum hBound).trans ?_
    rw [← measure_iUnion hDis hD]
    exact measure_mono (subset_univ _)
  have hDisU : Pairwise (Disjoint on fun i => p '' (U i).sheet) := by
    intro i j hij
    change Disjoint (p '' (U i).sheet) (p '' (U j).sheet)
    rw [hImg i, hImg j]
    exact hDis hij
  have hNull : μ A.regularOrbitLocusᶜ = 0 :=
    A.measure_regularOrbitLocus_compl_eq_zero_of_absolutelyContinuous_hausdorffArea hEffective μ hT.1
  apply A.exists_regularPlanarFilling_of_chart_actions hEffective T U hReg hDisU hNorm
  intro f π ρ
  let C := ⋃ i, D i
  have hC : MeasurableSet C := MeasurableSet.iUnion hD
  have hAE : ∀ᵐ z ∂μ, z ∈ C := by
    apply ae_iff.mpr
    change μ Cᶜ = 0
    rwa [show C = A.regularOrbitLocus from hUnion]
  have hEval : (T.restrictBorel C hC).action f π ρ = T.action f π ρ := by
    rw [T.restrictBorel_action, MetricTwoCurrent.restrictedCoefficientAction, ← T.l1CoefficientAction_lipschitz π ρ f]
    congr 1
    apply Lp.ext
    filter_upwards [MetricOneCurrent.l1Restriction_coeFn μ C hC
      (MetricOneCurrent.lipschitzToL1 T.control f), hAE] with z hz hZ
    exact hz.trans (indicator_of_mem hZ _)
  rw [← hEval]
  exact (T.hasSum_restrictBorel_action_iUnion π ρ f D hD hDis).congr_fun
    (fun i => (hActions i f π ρ).symm)

end MinMax.FlatTorus.AffineTorusAction
