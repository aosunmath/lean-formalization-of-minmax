import MinMax.FlatTorus.TorusInessentialAdditiveLoopFilling
import MinMax.FlatTorus.TorusRectifiableCycleGroup

/-! # Canonical additive integer filling of oriented rectifiable cycles -/

namespace MinMax.FlatTorus

open MeasureTheory Set unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- The canonical integer filling is additive on the rectifiable cycles
whose measures are concentrated on a common measurable inessential carrier. -/
noncomputable def torusRectifiableInessentialFilling {S : Set (Torus basis)}
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S) : torusRectifiableCyclesOn basis S →+ torusIntegerAreaDensities basis := by
  let K := torusRectifiableCyclesOn basis S
  let F := canonicalInessentialAdditiveLoopFilling K S hS hSL hSI (fun _ => inferInstance)
    (fun U => U.property.2.2) exists_mass_additive_simpleLoopFamily_of_rectifiableCycleOn
  refine ⟨⟨fun U => ⟨F U, ?_⟩, Subtype.ext F.map_zero⟩, fun U V => Subtype.ext (F.map_add U V)⟩
  exact canonicalInessentialAdditiveLoopFilling_ae_integer K S hS hSL hSI (fun _ => inferInstance)
    (fun U => U.property.2.2) exists_mass_additive_simpleLoopFamily_of_rectifiableCycleOn U

/-- The filling of a rectifiable cycle agrees with any representing
loop family's filling on a measurable inessential carrier. -/
theorem torusRectifiableInessentialFilling_eq_family {S T : Set (Torus basis)}
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : MeasuredArcInessential S)
    (U : torusRectifiableCyclesOn basis S) (hT : MeasurableSet T) (hTL : (μH[1] : Measure (Torus basis)) T < ∞)
    (hTI : MeasuredArcInessential T) {D : SupportedLoopFamily T} (hD : D.Represents U.val) :
    (torusRectifiableInessentialFilling hS hSL hSI U).val = D.filling hTL hTI.arcInessential :=
  canonicalInessentialLoopFilling_eq_family (torusRectifiableCyclesOn basis S) S hS hSL hSI
    (fun _ => inferInstance) (fun U => U.property.2.2) exists_mass_additive_simpleLoopFamily_of_rectifiableCycleOn
    U hT hTL hTI hD

/-- For one simple Lipschitz loop, the additive filling is the projection
of the canonical filling of any closed plane lift. -/
theorem torusRectifiableInessentialFilling_eq_projectedLoopFilling {S : Set (Torus basis)}
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : MeasuredArcInessential S)
    (U : torusRectifiableCyclesOn basis S) (x : Plane) {a : Torus basis} (γ : Path a a)
    (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hSimple : InjOn γ {t : I | 0 < t.val ∧ t.val < 1}) (hSupport : range γ ⊆ S)
    (hU : U.val = torusPathVectorMeasure x γ hx)
    (hC : liftTorusPath basis x γ hx 0 = liftTorusPath basis x γ hx 1) :
    (torusRectifiableInessentialFilling hS hSL hSI U).val = projectedLoopFilling x γ hx hγ hC := by
  let D : SupportedLoopFamily S :=
    { Index := Unit
      countable := inferInstance
      base := fun _ => a
      loop := fun _ => γ
      lipschitzBound := fun _ => K
      lipschitz := fun _ => hγ
      simple := fun _ => hSimple
      supported := fun _ => hSupport
      summableLength := (hasSum_fintype _).summable }
  have hMeasure : D.loopMeasure () = U.val := by
    rw [hU]
    exact torusPathVectorMeasure_eq_of_same_source (D.initialLift ()) x γ (D.initialLift_coe ()) hx
  have hRep : D.Represents U.val := by
    intro s _
    let f : Unit → Plane := fun j => D.loopMeasure j s
    have h : (∑ j, f j) = U.val s := by simp [f, hMeasure]
    show HasSum f (U.val s)
    rw [← h]
    exact hasSum_fintype f
  rw [torusRectifiableInessentialFilling_eq_family hS hSL hSI U hS hSL hSI hRep]
  have hFill : D.filling hSL hSI.arcInessential = D.fillingTerm hSL hSI.arcInessential () := by
    change (∑' j : Unit, D.fillingTerm hSL hSI.arcInessential j) = _
    rw [tsum_fintype]
    simp
  rw [hFill]
  exact projectedLoopFilling_eq_of_same_source (D.initialLift ()) x γ (D.initialLift_coe ()) hx
    hγ hγ (D.closedLift hSL hSI.arcInessential ()) hC

/-- The sharp area bound for the canonical filling of a rectifiable cycle. -/
theorem torusRectifiableInessentialFilling_norm_le {S : Set (Torus basis)}
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : MeasuredArcInessential S)
    (U : torusRectifiableCyclesOn basis S) :
    ‖(torusRectifiableInessentialFilling hS hSL hSI U).val‖ ≤ (U.val.variation.real univ)^2 / (4 * Real.pi) :=
  canonicalInessentialAdditiveLoopFilling_norm_le (torusRectifiableCyclesOn basis S) S hS hSL hSI
    (fun _ => inferInstance) (fun U => U.property.2.2) exists_mass_additive_simpleLoopFamily_of_rectifiableCycleOn U

/-- The distributional boundary of the canonical filling is the original cycle. -/
theorem torusRectifiableInessentialFilling_boundary {S : Set (Torus basis)}
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : MeasuredArcInessential S)
    (U : torusRectifiableCyclesOn basis S) (ω : SmoothTorusOneForm basis) :
    areaDensityBoundary ω.val ω.property (torusRectifiableInessentialFilling hS hSL hSI U).val =
      vectorMeasureOneFormEval U.val ω.val :=
  canonicalInessentialAdditiveLoopFilling_boundary (torusRectifiableCyclesOn basis S) S hS hSL hSI
    (fun _ => inferInstance) (fun U => U.property.2.2) exists_mass_additive_simpleLoopFamily_of_rectifiableCycleOn
    U ω.val ω.property

/-- The normalized signed area of the canonical filling is additive on
rectifiable cycles carried by a common inessential set. -/
noncomputable def torusRectifiableInessentialArea {S : Set (Torus basis)}
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S) : torusRectifiableCyclesOn basis S →+ ℝ where
  toFun U := (∫ q, (torusRectifiableInessentialFilling hS hSL hSI U).val q ∂latticeArea basis) /
    |signedLatticeArea basis|
  map_zero' := by
    rw [map_zero]
    change (∫ q, (0 : Lp ℝ 1 (latticeArea basis)) q ∂latticeArea basis) / |signedLatticeArea basis| = 0
    rw [integral_congr_ae (Lp.coeFn_zero ℝ 1 (latticeArea basis))]
    simp only [Pi.zero_apply, integral_zero, zero_div]
  map_add' U V := by
    let F := torusRectifiableInessentialFilling hS hSL hSI
    let u := (F U).val
    let v := (F V).val
    change (∫ q, (F (U + V)).val q ∂latticeArea basis) / |signedLatticeArea basis| = _
    rw [map_add]
    change (∫ q, (u + v) q ∂latticeArea basis) / |signedLatticeArea basis| =
      (∫ q, u q ∂latticeArea basis) / |signedLatticeArea basis| +
        (∫ q, v q ∂latticeArea basis) / |signedLatticeArea basis|
    rw [← add_div, ← integral_add (L1.integrable_coeFn u) (L1.integrable_coeFn v)]
    exact congrArg (· / |signedLatticeArea basis|) (integral_congr_ae (Lp.coeFn_add u v))

/-- The canonical normalized signed area has the isoperimetric bound
scaled by the torus area. -/
theorem abs_torusRectifiableInessentialArea_le {S : Set (Torus basis)}
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : MeasuredArcInessential S)
    (U : torusRectifiableCyclesOn basis S) :
    |torusRectifiableInessentialArea hS hSL hSI U| ≤
      (U.val.variation.real univ)^2 / (4 * Real.pi * |signedLatticeArea basis|) := by
  let u := (torusRectifiableInessentialFilling hS hSL hSI U).val
  have hInt : |∫ q, u q ∂latticeArea basis| ≤ ‖u‖ := by
    rw [L1.norm_eq_integral_norm, ← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  change |(∫ q, u q ∂latticeArea basis) / (abs (signedLatticeArea basis))| ≤ _
  rw [abs_div, abs_abs, ← div_div]
  exact div_le_div_of_nonneg_right (hInt.trans (torusRectifiableInessentialFilling_norm_le hS hSL hSI U)) (abs_nonneg _)

end MinMax.FlatTorus
