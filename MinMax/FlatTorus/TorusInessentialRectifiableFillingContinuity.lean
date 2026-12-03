import MinMax.FlatTorus.CanonicalFillingContinuity
import MinMax.FlatTorus.TorusCanonicalCarrierIndependence
import MinMax.FlatTorus.TorusFlatConvergence
import MinMax.FlatTorus.TorusOrientedRectifiableFlatNorm
import MinMax.FlatTorus.TorusRectifiableInessentialFilling

/-!
# Continuity of fillings carried in measure

Canonical loop-family fillings vary continuously for finite vector measures whose variation is
concentrated on varying finite measured-inessential carriers.  The representing loops themselves
need only lie in Hausdorff-length-null enlargements of those carriers.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

private structure MeasuredInessentialLoopFillingDatum (S : Set (Torus basis))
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

private theorem exists_measuredInessentialLoopFillingDatum
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (S : Set (Torus basis)) (hS : MeasurableSet S)
    (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : MeasuredArcInessential S)
    (D : SupportedLoopFamily (univ : Set (Torus basis))) (hD : D.Represents U)
    (hMass : D.totalLength = U.variation.real univ)
    (hAC : U.variation ≪ (μH[1] : Measure (Torus basis)).restrict S) :
    Nonempty (MeasuredInessentialLoopFillingDatum S U) := by
  classical
  let H : Unit → Set (Torus basis) := fun _ => univ
  let F : ∀ i, SupportedLoopFamily (H i) := fun _ => D
  let V : Unit → VectorMeasure (Torus basis) Plane := fun _ => U
  let _ (i : Unit) : IsFiniteMeasure (V i).variation := inferInstance
  obtain ⟨T, hTM, hST, hTeq, hTL, hTI, hFamily⟩ :=
    exists_common_inessentialCarrier_of_mass_additive_families (ι := Unit)
      hS hSL hSI F V (fun _ => hD) (fun _ => hMass) (fun _ => hAC)
  obtain ⟨E, hE, hEMass⟩ := hFamily ()
  exact ⟨⟨T, hTM, hST, hTeq, hTL, hTI, E, hE, hEMass⟩⟩

private noncomputable def measuredInessentialLoopFillingDatum
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (S : Set (Torus basis)) (hS : MeasurableSet S)
    (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : MeasuredArcInessential S)
    (D : SupportedLoopFamily (univ : Set (Torus basis))) (hD : D.Represents U)
    (hMass : D.totalLength = U.variation.real univ)
    (hAC : U.variation ≪ (μH[1] : Measure (Torus basis)).restrict S) :
    MeasuredInessentialLoopFillingDatum S U :=
  Classical.choice (exists_measuredInessentialLoopFillingDatum U S hS hSL hSI D hD hMass hAC)

/-- The canonical filling of a mass-additive loop representation whose variation is concentrated
on a finite measured-inessential set.  The construction enlarges the carrier only by a
Hausdorff-length-null set. -/
noncomputable def canonicalMeasuredInessentialLoopFilling
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (S : Set (Torus basis)) (hS : MeasurableSet S)
    (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : MeasuredArcInessential S)
    (D : SupportedLoopFamily (univ : Set (Torus basis))) (hD : D.Represents U)
    (hMass : D.totalLength = U.variation.real univ)
    (hAC : U.variation ≪ (μH[1] : Measure (Torus basis)).restrict S) :
    Lp ℝ 1 (latticeArea basis) := by
  let d := measuredInessentialLoopFillingDatum U S hS hSL hSI D hD hMass hAC
  exact d.family.filling d.finite_carrier d.inessential_carrier.arcInessential

/-- The selected filling agrees with every represented loop-family filling on every admissible
measured-inessential carrier; in particular, it is independent of all choices in its definition. -/
theorem canonicalMeasuredInessentialLoopFilling_eq_family
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (S : Set (Torus basis)) (hS : MeasurableSet S)
    (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : MeasuredArcInessential S)
    (D : SupportedLoopFamily (univ : Set (Torus basis))) (hD : D.Represents U)
    (hMass : D.totalLength = U.variation.real univ)
    (hAC : U.variation ≪ (μH[1] : Measure (Torus basis)).restrict S)
    {T : Set (Torus basis)} (hT : MeasurableSet T)
    (hTL : (μH[1] : Measure (Torus basis)) T < ∞) (hTI : MeasuredArcInessential T)
    {E : SupportedLoopFamily T} (hE : E.Represents U) :
    canonicalMeasuredInessentialLoopFilling U S hS hSL hSI D hD hMass hAC =
      E.filling hTL hTI.arcInessential := by
  let d := measuredInessentialLoopFillingDatum U S hS hSL hSI D hD hMass hAC
  change d.family.filling d.finite_carrier d.inessential_carrier.arcInessential =
    E.filling hTL hTI.arcInessential
  exact (canonicalLoopFamilyFilling_eq d.finite_carrier
      d.inessential_carrier.arcInessential ⟨d.family, d.represents⟩ d.represents).symm.trans
    ((canonicalLoopFamilyFilling_eq_of_measuredInessentialCarriers
      d.measurable_carrier hT d.finite_carrier hTL d.inessential_carrier hTI
      ⟨d.family, d.represents⟩ ⟨E, hE⟩).trans
        (canonicalLoopFamilyFilling_eq hTL hTI.arcInessential ⟨E, hE⟩ hE))

/-- Canonical fillings converge in `L¹` when finite vector measures converge weakly on smooth
one-forms and in total mass, even when their measured-inessential carriers vary with the index. -/
theorem tendsto_canonicalMeasuredInessentialLoopFilling_of_weak_tendsto
    (U : ℕ → VectorMeasure (Torus basis) Plane) [∀ _n, IsFiniteMeasure (U _n).variation]
    (S : ℕ → Set (Torus basis)) (hS : ∀ n, MeasurableSet (S n))
    (hSL : ∀ n, (μH[1] : Measure (Torus basis)) (S n) < ∞)
    (hSI : ∀ n, MeasuredArcInessential (S n))
    (D : ℕ → SupportedLoopFamily (univ : Set (Torus basis)))
    (hD : ∀ n, (D n).Represents (U n))
    (hDMass : ∀ n, (D n).totalLength = (U n).variation.real univ)
    (hAC : ∀ n, (U n).variation ≪ (μH[1] : Measure (Torus basis)).restrict (S n))
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    (S₀ : Set (Torus basis)) (hS₀ : MeasurableSet S₀)
    (hS₀L : (μH[1] : Measure (Torus basis)) S₀ < ∞) (hS₀I : MeasuredArcInessential S₀)
    (D₀ : SupportedLoopFamily (univ : Set (Torus basis))) (hD₀ : D₀.Represents V)
    (hD₀Mass : D₀.totalLength = V.variation.real univ)
    (hAC₀ : V.variation ≪ (μH[1] : Measure (Torus basis)).restrict S₀)
    (hMass : Tendsto (fun n => (U n).variation.real univ) atTop (𝓝 (V.variation.real univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop
        (𝓝 (vectorMeasureOneFormEval V ω))) :
    Tendsto (fun n => canonicalMeasuredInessentialLoopFilling
      (U n) (S n) (hS n) (hSL n) (hSI n) (D n) (hD n) (hDMass n) (hAC n)) atTop
      (𝓝 (canonicalMeasuredInessentialLoopFilling
        V S₀ hS₀ hS₀L hS₀I D₀ hD₀ hD₀Mass hAC₀)) := by
  let d (n : ℕ) := measuredInessentialLoopFillingDatum
    (U n) (S n) (hS n) (hSL n) (hSI n) (D n) (hD n) (hDMass n) (hAC n)
  let d₀ := measuredInessentialLoopFillingDatum V S₀ hS₀ hS₀L hS₀I D₀ hD₀ hD₀Mass hAC₀
  have hLength : Tendsto (fun n => (d n).family.totalLength) atTop
      (𝓝 (V.variation.real univ)) := by
    have hEq : (fun n => (d n).family.totalLength) =
        fun n => (U n).variation.real univ := by
      funext n
      exact (d n).mass_additive
    rw [hEq]
    exact hMass
  have hTendsto := tendsto_familyFilling_of_weak_tendsto_measuredCarrier
    (fun n => (d n).family) U (fun n => (d n).represents)
    (fun n => (d n).finite_carrier) (fun n => (d n).inessential_carrier.arcInessential)
    d₀.measurable_carrier d₀.family V d₀.represents d₀.finite_carrier
    d₀.inessential_carrier hLength hWeak
  simpa only [canonicalMeasuredInessentialLoopFilling, d, d₀] using hTendsto

/-- Flat decompositions imply the weak convergence required for continuity of the canonical
fillings on varying measure carriers. -/
theorem tendsto_canonicalMeasuredInessentialLoopFilling_of_flat_decompositions
    (U : ℕ → VectorMeasure (Torus basis) Plane) [∀ _n, IsFiniteMeasure (U _n).variation]
    (S : ℕ → Set (Torus basis)) (hS : ∀ n, MeasurableSet (S n))
    (hSL : ∀ n, (μH[1] : Measure (Torus basis)) (S n) < ∞)
    (hSI : ∀ n, MeasuredArcInessential (S n))
    (D : ℕ → SupportedLoopFamily (univ : Set (Torus basis)))
    (hD : ∀ n, (D n).Represents (U n))
    (hDMass : ∀ n, (D n).totalLength = (U n).variation.real univ)
    (hAC : ∀ n, (U n).variation ≪ (μH[1] : Measure (Torus basis)).restrict (S n))
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    (S₀ : Set (Torus basis)) (hS₀ : MeasurableSet S₀)
    (hS₀L : (μH[1] : Measure (Torus basis)) S₀ < ∞) (hS₀I : MeasuredArcInessential S₀)
    (D₀ : SupportedLoopFamily (univ : Set (Torus basis))) (hD₀ : D₀.Represents V)
    (hD₀Mass : D₀.totalLength = V.variation.real univ)
    (hAC₀ : V.variation ≪ (μH[1] : Measure (Torus basis)).restrict S₀)
    (hMass : Tendsto (fun n => (U n).variation.real univ) atTop (𝓝 (V.variation.real univ)))
    (R : ℕ → VectorMeasure (Torus basis) Plane) [∀ _n, IsFiniteMeasure (R _n).variation]
    (u : ℕ → Lp ℝ 1 (latticeArea basis))
    (hR : Tendsto (fun n => (R n).variation.real univ) atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 0))
    (hDecomp : ∀ (n : ℕ) (ω : ContinuousOneForm basis),
      ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
        vectorMeasureOneFormEval (U n) ω - vectorMeasureOneFormEval V ω =
          vectorMeasureOneFormEval (R n) ω +
            ∫ q, u n q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) :
    Tendsto (fun n => canonicalMeasuredInessentialLoopFilling
      (U n) (S n) (hS n) (hSL n) (hSI n) (D n) (hD n) (hDMass n) (hAC n)) atTop
      (𝓝 (canonicalMeasuredInessentialLoopFilling
        V S₀ hS₀ hS₀L hS₀I D₀ hD₀ hD₀Mass hAC₀)) :=
  tendsto_canonicalMeasuredInessentialLoopFilling_of_weak_tendsto
    U S hS hSL hSI D hD hDMass hAC V S₀ hS₀ hS₀L hS₀I D₀ hD₀ hD₀Mass hAC₀ hMass
      (tendsto_oneFormEval_of_flat_decompositions R u hR hu hDecomp)

private theorem torusRectifiableInessentialFilling_eq_measured {S : Set (Torus basis)}
    (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    (hSI : MeasuredArcInessential S) (U : torusRectifiableCyclesOn basis S)
    (D : SupportedLoopFamily (univ : Set (Torus basis))) (hD : D.Represents U.val)
    (hMass : D.totalLength = U.val.variation.real univ) :
    (torusRectifiableInessentialFilling hS hSL hSI U).val =
      canonicalMeasuredInessentialLoopFilling U.val S hS hSL hSI D hD hMass U.property.2.2 := by
  let d := measuredInessentialLoopFillingDatum U.val S hS hSL hSI D hD hMass U.property.2.2
  exact torusRectifiableInessentialFilling_eq_family hS hSL hSI U d.measurable_carrier
    d.finite_carrier d.inessential_carrier d.represents

/-- The canonical additive filling of an oriented rectifiable cycle is continuous in `L¹`
under convergence on smooth forms and convergence of the masses. -/
theorem tendsto_torusRectifiableInessentialFilling_of_weak_tendsto
    (S : ℕ → Set (Torus basis)) (hS : ∀ n, MeasurableSet (S n))
    (hSL : ∀ n, (μH[1] : Measure (Torus basis)) (S n) < ∞)
    (hSI : ∀ n, MeasuredArcInessential (S n)) (U : ∀ n, torusRectifiableCyclesOn basis (S n))
    {T : Set (Torus basis)} (hT : MeasurableSet T)
    (hTL : (μH[1] : Measure (Torus basis)) T < ∞) (hTI : MeasuredArcInessential T)
    (V : torusRectifiableCyclesOn basis T)
    (hMass : Tendsto (fun n => (U n).val.variation.real univ) atTop (𝓝 (V.val.variation.real univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n).val ω) atTop
        (𝓝 (vectorMeasureOneFormEval V.val ω))) :
    Tendsto (fun n => (torusRectifiableInessentialFilling (hS n) (hSL n) (hSI n) (U n)).val)
      atTop (𝓝 (torusRectifiableInessentialFilling hT hTL hTI V).val) := by
  choose D hD hDM using fun n => exists_mass_additive_simpleLoopFamily_of_rectifiableCycleOn (U n)
  obtain ⟨E, hE, hEM⟩ := exists_mass_additive_simpleLoopFamily_of_rectifiableCycleOn V
  have h := tendsto_canonicalMeasuredInessentialLoopFilling_of_weak_tendsto
    (fun n => (U n).val) S hS hSL hSI D hD hDM (fun n => (U n).property.2.2)
    V.val T hT hTL hTI E hE hEM V.property.2.2 hMass hWeak
  simpa only [← torusRectifiableInessentialFilling_eq_measured] using h

/-- Flat decompositions and convergence of masses imply `L¹` convergence of canonical
rectifiable cycle fillings on varying measured-inessential carriers. -/
theorem tendsto_torusRectifiableInessentialFilling_of_flat_decompositions
    (S : ℕ → Set (Torus basis)) (hS : ∀ n, MeasurableSet (S n))
    (hSL : ∀ n, (μH[1] : Measure (Torus basis)) (S n) < ∞)
    (hSI : ∀ n, MeasuredArcInessential (S n)) (U : ∀ n, torusRectifiableCyclesOn basis (S n))
    {T : Set (Torus basis)} (hT : MeasurableSet T)
    (hTL : (μH[1] : Measure (Torus basis)) T < ∞) (hTI : MeasuredArcInessential T)
    (V : torusRectifiableCyclesOn basis T)
    (hMass : Tendsto (fun n => (U n).val.variation.real univ) atTop (𝓝 (V.val.variation.real univ)))
    (R : ℕ → VectorMeasure (Torus basis) Plane) [∀ n, IsFiniteMeasure (R n).variation]
    (u : ℕ → Lp ℝ 1 (latticeArea basis))
    (hR : Tendsto (fun n => (R n).variation.real univ) atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 0))
    (hDecomp : ∀ (n : ℕ) (ω : ContinuousOneForm basis),
      ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
        vectorMeasureOneFormEval (U n).val ω - vectorMeasureOneFormEval V.val ω =
          vectorMeasureOneFormEval (R n) ω +
            ∫ q, u n q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) :
    Tendsto (fun n => (torusRectifiableInessentialFilling (hS n) (hSL n) (hSI n) (U n)).val)
      atTop (𝓝 (torusRectifiableInessentialFilling hT hTL hTI V).val) :=
  tendsto_torusRectifiableInessentialFilling_of_weak_tendsto S hS hSL hSI U hT hTL hTI V hMass
    (tendsto_oneFormEval_of_flat_decompositions R u hR hu hDecomp)

/-- The canonical fillings are continuous under oriented integral flat convergence
and convergence of masses, even when their measured-inessential carriers vary. -/
theorem tendsto_torusRectifiableInessentialFilling_of_orientedFlatNorm
    (S : ℕ → Set (Torus basis)) (hS : ∀ n, MeasurableSet (S n))
    (hSL : ∀ n, (μH[1] : Measure (Torus basis)) (S n) < ∞)
    (hSI : ∀ n, MeasuredArcInessential (S n)) (U : ∀ n, torusRectifiableCyclesOn basis (S n))
    {T : Set (Torus basis)} (hT : MeasurableSet T)
    (hTL : (μH[1] : Measure (Torus basis)) T < ∞) (hTI : MeasuredArcInessential T)
    (V : torusRectifiableCyclesOn basis T)
    (hMass : Tendsto (fun n => (U n).val.variation.real univ) atTop (𝓝 (V.val.variation.real univ)))
    (hFlat : Tendsto (fun n => torusOrientedRectifiableFlatNorm
      ((⟨(U n).val, (U n).property.1⟩ : torusIntegerRectifiableOneMeasures basis) - ⟨V.val, V.property.1⟩))
      atTop (𝓝 0)) :
    Tendsto (fun n => (torusRectifiableInessentialFilling (hS n) (hSL n) (hSI n) (U n)).val)
      atTop (𝓝 (torusRectifiableInessentialFilling hT hTL hTI V).val) :=
  tendsto_torusRectifiableInessentialFilling_of_weak_tendsto S hS hSL hSI U hT hTL hTI V hMass
    (tendsto_oneFormEval_of_orientedRectifiableFlatNorm
      (fun n => ⟨(U n).val, (U n).property.1⟩) ⟨V.val, V.property.1⟩ hFlat)

end MinMax.FlatTorus
