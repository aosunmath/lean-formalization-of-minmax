import MinMax.FlatTorus.TorusCanonicalCarrierIndependence

/-!
# Additive fillings on a measurable inessential carrier

A subgroup of torus vector measures admits a canonical additive `L¹` filling when every
measure is concentrated on one finite measured-inessential carrier and has a mass-additive
simple-loop representation.  The representing loops need only lie in null enlargements of the
given carrier.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private structure InessentialLoopFillingDatum (S : Set (Torus basis))
    (U : VectorMeasure (Torus basis) Plane) where
  carrier : Set (Torus basis)
  measurable_carrier : MeasurableSet carrier
  contains : S ⊆ carrier
  ae_eq_carrier : carrier =ᵐ[(μH[1] : Measure (Torus basis))] S
  finite_carrier : (μH[1] : Measure (Torus basis)) carrier < ∞
  inessential_carrier : MeasuredArcInessential carrier
  family : SupportedLoopFamily carrier
  represents : family.Represents U
  mass_additive : family.totalLength = U.variation.real univ

private theorem nonempty_inessentialLoopFillingDatum
    (K : AddSubgroup (VectorMeasure (Torus basis) Plane)) (S : Set (Torus basis))
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S)
    (hFinite : ∀ U : K, IsFiniteMeasure (U : VectorMeasure (Torus basis) Plane).variation)
    (hAC : ∀ U : K,
      (U : VectorMeasure (Torus basis) Plane).variation ≪
        (μH[1] : Measure (Torus basis)).restrict S)
    (hLoops : ∀ U : K, ∃ D : SupportedLoopFamily (univ : Set (Torus basis)),
      D.Represents (U : VectorMeasure (Torus basis) Plane) ∧
        D.totalLength = (U : VectorMeasure (Torus basis) Plane).variation.real univ)
    (U : K) : Nonempty (InessentialLoopFillingDatum S
      (U : VectorMeasure (Torus basis) Plane)) := by
  classical
  obtain ⟨D, hD, hMass⟩ := hLoops U
  let H : Unit → Set (Torus basis) := fun _ => univ
  let F : ∀ i, SupportedLoopFamily (H i) := fun _ => D
  let V : Unit → VectorMeasure (Torus basis) Plane := fun _ => U
  let _ (i : Unit) : IsFiniteMeasure (V i).variation := hFinite U
  obtain ⟨T, hT, hST, hTeq, hTL, hTI, hFamily⟩ :=
    exists_common_inessentialCarrier_of_mass_additive_families hS hSL hSI F V
      (fun _ => hD) (fun _ => hMass) (fun _ => hAC U)
  obtain ⟨E, hE, hEMass⟩ := hFamily ()
  exact ⟨⟨T, hT, hST, hTeq, hTL, hTI, E, hE, hEMass⟩⟩

private noncomputable def inessentialLoopFillingDatum
    (K : AddSubgroup (VectorMeasure (Torus basis) Plane)) (S : Set (Torus basis))
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S)
    (hFinite : ∀ U : K, IsFiniteMeasure (U : VectorMeasure (Torus basis) Plane).variation)
    (hAC : ∀ U : K,
      (U : VectorMeasure (Torus basis) Plane).variation ≪
        (μH[1] : Measure (Torus basis)).restrict S)
    (hLoops : ∀ U : K, ∃ D : SupportedLoopFamily (univ : Set (Torus basis)),
      D.Represents (U : VectorMeasure (Torus basis) Plane) ∧
        D.totalLength = (U : VectorMeasure (Torus basis) Plane).variation.real univ)
    (U : K) : InessentialLoopFillingDatum S (U : VectorMeasure (Torus basis) Plane) :=
  Classical.choice (nonempty_inessentialLoopFillingDatum K S hS hSL hSI hFinite hAC hLoops U)

/-- The canonical integer filling selected for a measure concentrated on the common carrier.
Although its construction chooses a null enlargement and a loop family, the result is independent
of both choices; see `canonicalInessentialLoopFilling_eq_family`. -/
noncomputable def canonicalInessentialLoopFilling
    (K : AddSubgroup (VectorMeasure (Torus basis) Plane)) (S : Set (Torus basis))
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S)
    (hFinite : ∀ U : K, IsFiniteMeasure (U : VectorMeasure (Torus basis) Plane).variation)
    (hAC : ∀ U : K,
      (U : VectorMeasure (Torus basis) Plane).variation ≪
        (μH[1] : Measure (Torus basis)).restrict S)
    (hLoops : ∀ U : K, ∃ D : SupportedLoopFamily (univ : Set (Torus basis)),
      D.Represents (U : VectorMeasure (Torus basis) Plane) ∧
        D.totalLength = (U : VectorMeasure (Torus basis) Plane).variation.real univ)
    (U : K) : Lp ℝ 1 (latticeArea basis) := by
  let d := inessentialLoopFillingDatum K S hS hSL hSI hFinite hAC hLoops U
  exact canonicalLoopFamilyFilling d.finite_carrier d.inessential_carrier.arcInessential
    ⟨d.family, d.represents⟩

/-- The selected filling agrees with every loop-family filling on every admissible measurable
inessential enlargement.  This is the choice-independence statement behind the construction. -/
theorem canonicalInessentialLoopFilling_eq_family
    (K : AddSubgroup (VectorMeasure (Torus basis) Plane)) (S : Set (Torus basis))
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S)
    (hFinite : ∀ U : K, IsFiniteMeasure (U : VectorMeasure (Torus basis) Plane).variation)
    (hAC : ∀ U : K,
      (U : VectorMeasure (Torus basis) Plane).variation ≪
        (μH[1] : Measure (Torus basis)).restrict S)
    (hLoops : ∀ U : K, ∃ D : SupportedLoopFamily (univ : Set (Torus basis)),
      D.Represents (U : VectorMeasure (Torus basis) Plane) ∧
        D.totalLength = (U : VectorMeasure (Torus basis) Plane).variation.real univ)
    (U : K) {T : Set (Torus basis)} (hT : MeasurableSet T)
    (hTL : (μH[1] : Measure (Torus basis)) T < ∞) (hTI : MeasuredArcInessential T)
    {D : SupportedLoopFamily T} (hD : D.Represents (U : VectorMeasure (Torus basis) Plane)) :
    canonicalInessentialLoopFilling K S hS hSL hSI hFinite hAC hLoops U =
      D.filling hTL hTI.arcInessential := by
  let _ : IsFiniteMeasure (U : VectorMeasure (Torus basis) Plane).variation := hFinite U
  let d := inessentialLoopFillingDatum K S hS hSL hSI hFinite hAC hLoops U
  change canonicalLoopFamilyFilling d.finite_carrier d.inessential_carrier.arcInessential
      ⟨d.family, d.represents⟩ = D.filling hTL hTI.arcInessential
  exact (canonicalLoopFamilyFilling_eq_of_measuredInessentialCarriers
    d.measurable_carrier hT d.finite_carrier hTL d.inessential_carrier hTI
    ⟨d.family, d.represents⟩ ⟨D, hD⟩).trans
      (canonicalLoopFamilyFilling_eq hTL hTI.arcInessential ⟨D, hD⟩ hD)

/-- Canonical fillings add, even though the chosen loop families may use different null
enlargements of the original carrier. -/
theorem canonicalInessentialLoopFilling_add
    (K : AddSubgroup (VectorMeasure (Torus basis) Plane)) (S : Set (Torus basis))
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S)
    (hFinite : ∀ U : K, IsFiniteMeasure (U : VectorMeasure (Torus basis) Plane).variation)
    (hAC : ∀ U : K,
      (U : VectorMeasure (Torus basis) Plane).variation ≪
        (μH[1] : Measure (Torus basis)).restrict S)
    (hLoops : ∀ U : K, ∃ D : SupportedLoopFamily (univ : Set (Torus basis)),
      D.Represents (U : VectorMeasure (Torus basis) Plane) ∧
        D.totalLength = (U : VectorMeasure (Torus basis) Plane).variation.real univ)
    (U V : K) :
    canonicalInessentialLoopFilling K S hS hSL hSI hFinite hAC hLoops (U + V) =
      canonicalInessentialLoopFilling K S hS hSL hSI hFinite hAC hLoops U +
        canonicalInessentialLoopFilling K S hS hSL hSI hFinite hAC hLoops V := by
  let dU := inessentialLoopFillingDatum K S hS hSL hSI hFinite hAC hLoops U
  let dV := inessentialLoopFillingDatum K S hS hSL hSI hFinite hAC hLoops V
  let T := dU.carrier ∪ dV.carrier
  have hT : MeasurableSet T := dU.measurable_carrier.union dV.measurable_carrier
  have hTeq : T =ᵐ[(μH[1] : Measure (Torus basis))] S := by
    filter_upwards [dU.ae_eq_carrier, dV.ae_eq_carrier] with q hqU hqV
    simp only [T, Set.mem_union]
    rw [hqU, hqV, or_self]
  have hTL : (μH[1] : Measure (Torus basis)) T < ∞ := by
    rwa [measure_congr hTeq]
  have hTI : MeasuredArcInessential T := hSI.congr_ae hTeq
  let DU := dU.family.withCarrier
    (fun j => (dU.family.supported j).trans (subset_union_left : dU.carrier ⊆ T))
  let DV := dV.family.withCarrier
    (fun j => (dV.family.supported j).trans (subset_union_right : dV.carrier ⊆ T))
  have hDU : DU.Represents (U : VectorMeasure (Torus basis) Plane) := dU.represents
  have hDV : DV.Represents (V : VectorMeasure (Torus basis) Plane) := dV.represents
  have hDAdd : (DU.concat DV).Represents
      ((U + V : K) : VectorMeasure (Torus basis) Plane) := by
    simpa using SupportedLoopFamily.represents_concat hDU hDV
  rw [canonicalInessentialLoopFilling_eq_family K S hS hSL hSI hFinite hAC hLoops
      (U + V) hT hTL hTI hDAdd,
    canonicalInessentialLoopFilling_eq_family K S hS hSL hSI hFinite hAC hLoops
      U hT hTL hTI hDU,
    canonicalInessentialLoopFilling_eq_family K S hS hSL hSI hFinite hAC hLoops
      V hT hTL hTI hDV,
    SupportedLoopFamily.filling_concat]

/-- The canonical filling as an additive homomorphism on the subgroup of represented measures. -/
noncomputable def canonicalInessentialAdditiveLoopFilling
    (K : AddSubgroup (VectorMeasure (Torus basis) Plane)) (S : Set (Torus basis))
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S)
    (hFinite : ∀ U : K, IsFiniteMeasure (U : VectorMeasure (Torus basis) Plane).variation)
    (hAC : ∀ U : K,
      (U : VectorMeasure (Torus basis) Plane).variation ≪
        (μH[1] : Measure (Torus basis)).restrict S)
    (hLoops : ∀ U : K, ∃ D : SupportedLoopFamily (univ : Set (Torus basis)),
      D.Represents (U : VectorMeasure (Torus basis) Plane) ∧
        D.totalLength = (U : VectorMeasure (Torus basis) Plane).variation.real univ) :
    K →+ Lp ℝ 1 (latticeArea basis) where
  toFun := canonicalInessentialLoopFilling K S hS hSL hSI hFinite hAC hLoops
  map_zero' := by
    have h := canonicalInessentialLoopFilling_add K S hS hSL hSI hFinite hAC hLoops (0 : K) 0
    apply add_right_cancel (b := canonicalInessentialLoopFilling K S hS hSL hSI hFinite hAC hLoops 0)
    simpa only [zero_add] using h.symm
  map_add' := canonicalInessentialLoopFilling_add K S hS hSL hSI hFinite hAC hLoops

@[simp] theorem canonicalInessentialAdditiveLoopFilling_apply
    (K : AddSubgroup (VectorMeasure (Torus basis) Plane)) (S : Set (Torus basis))
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S)
    (hFinite : ∀ U : K, IsFiniteMeasure (U : VectorMeasure (Torus basis) Plane).variation)
    (hAC : ∀ U : K,
      (U : VectorMeasure (Torus basis) Plane).variation ≪
        (μH[1] : Measure (Torus basis)).restrict S)
    (hLoops : ∀ U : K, ∃ D : SupportedLoopFamily (univ : Set (Torus basis)),
      D.Represents (U : VectorMeasure (Torus basis) Plane) ∧
        D.totalLength = (U : VectorMeasure (Torus basis) Plane).variation.real univ)
    (U : K) :
    canonicalInessentialAdditiveLoopFilling K S hS hSL hSI hFinite hAC hLoops U =
      canonicalInessentialLoopFilling K S hS hSL hSI hFinite hAC hLoops U := rfl

/-- Sharp isoperimetric norm bound for the additive filling. -/
theorem canonicalInessentialAdditiveLoopFilling_norm_le
    (K : AddSubgroup (VectorMeasure (Torus basis) Plane)) (S : Set (Torus basis))
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S)
    (hFinite : ∀ U : K, IsFiniteMeasure (U : VectorMeasure (Torus basis) Plane).variation)
    (hAC : ∀ U : K,
      (U : VectorMeasure (Torus basis) Plane).variation ≪
        (μH[1] : Measure (Torus basis)).restrict S)
    (hLoops : ∀ U : K, ∃ D : SupportedLoopFamily (univ : Set (Torus basis)),
      D.Represents (U : VectorMeasure (Torus basis) Plane) ∧
        D.totalLength = (U : VectorMeasure (Torus basis) Plane).variation.real univ)
    (U : K) :
    ‖canonicalInessentialAdditiveLoopFilling K S hS hSL hSI hFinite hAC hLoops U‖ ≤
      ((U : VectorMeasure (Torus basis) Plane).variation.real univ) ^ 2 / (4 * Real.pi) := by
  let d := inessentialLoopFillingDatum K S hS hSL hSI hFinite hAC hLoops U
  exact canonicalLoopFamilyFilling_norm_le_of_mass_additive d.finite_carrier
    d.inessential_carrier.arcInessential ⟨d.family, d.represents⟩ d.represents d.mass_additive

/-- The additive filling has an integer representative almost everywhere. -/
theorem canonicalInessentialAdditiveLoopFilling_ae_integer
    (K : AddSubgroup (VectorMeasure (Torus basis) Plane)) (S : Set (Torus basis))
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S)
    (hFinite : ∀ U : K, IsFiniteMeasure (U : VectorMeasure (Torus basis) Plane).variation)
    (hAC : ∀ U : K,
      (U : VectorMeasure (Torus basis) Plane).variation ≪
        (μH[1] : Measure (Torus basis)).restrict S)
    (hLoops : ∀ U : K, ∃ D : SupportedLoopFamily (univ : Set (Torus basis)),
      D.Represents (U : VectorMeasure (Torus basis) Plane) ∧
        D.totalLength = (U : VectorMeasure (Torus basis) Plane).variation.real univ)
    (U : K) : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ,
      canonicalInessentialAdditiveLoopFilling K S hS hSL hSI hFinite hAC hLoops U q = k := by
  let d := inessentialLoopFillingDatum K S hS hSL hSI hFinite hAC hLoops U
  exact canonicalLoopFamilyFilling_ae_integer d.finite_carrier
    d.inessential_carrier.arcInessential ⟨d.family, d.represents⟩

/-- Distributional boundary evaluation of the additive filling. -/
theorem canonicalInessentialAdditiveLoopFilling_boundary
    (K : AddSubgroup (VectorMeasure (Torus basis) Plane)) (S : Set (Torus basis))
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S)
    (hFinite : ∀ U : K, IsFiniteMeasure (U : VectorMeasure (Torus basis) Plane).variation)
    (hAC : ∀ U : K,
      (U : VectorMeasure (Torus basis) Plane).variation ≪
        (μH[1] : Measure (Torus basis)).restrict S)
    (hLoops : ∀ U : K, ∃ D : SupportedLoopFamily (univ : Set (Torus basis)),
      D.Represents (U : VectorMeasure (Torus basis) Plane) ∧
        D.totalLength = (U : VectorMeasure (Torus basis) Plane).variation.real univ)
    (U : K) (omega : ContinuousOneForm basis)
    (homega : ContDiff ℝ 1 (fun p : Plane => omega (p : Torus basis))) :
    (∫ q, canonicalInessentialAdditiveLoopFilling K S hS hSL hSI hFinite hAC hLoops U q *
        exteriorDerivativeCoefficient omega q ∂latticeArea basis) =
      vectorMeasureOneFormEval (U : VectorMeasure (Torus basis) Plane) omega := by
  let d := inessentialLoopFillingDatum K S hS hSL hSI hFinite hAC hLoops U
  exact canonicalLoopFamilyFilling_boundary d.finite_carrier
    d.inessential_carrier.arcInessential ⟨d.family, d.represents⟩ omega homega

end MinMax.FlatTorus
