import MinMax.FlatTorus.TorusVarifoldObstruction
import MinMax.FlatTorus.TorusRectifiablePolygonStrata
import MinMax.FlatTorus.TorusDensityCircleMap
import MinMax.FlatTorus.TorusInessentialFillingContinuity
import MinMax.FlatTorus.TorusDensityPolygonPerimeter

/-!
# Local equivariant maps for geometric torus families

The local maps of the density model apply directly to compact families of
finite-mass completed cycles in the zero component.  The flat coordinate
determines a continuous complement class, while the canonical varifold mass
is the mass of any oriented boundary of a filling in that class.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The nonzero half-windings realized by closed oriented rectifiable
representatives which attain the relaxed ambient mass of a completed cycle. -/
def torusRealizedNonzeroHalfWindings (x : TorusFiniteMassAmbientCycle basis) :
    Set (lattice basis) :=
  {z | z ≠ 0 ∧ ∃ R : TorusIntegerRectifiableOne basis,
    HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
    R.modTwoClass = x.val ∧
    R.toVectorMeasure.variation.real univ =
      sInf {b | HasTorusAmbientMassBound x.val b} ∧
    R.toVectorMeasure univ = (2 : ℝ) • (z : Plane)}

private theorem exists_densityPresentation_of_zeroComponent_flatVarifold
    {X : Type*} [TopologicalSpace X]
    (c : X → TorusFiniteMassAmbientCycle basis)
    (hZero : ∀ x, (c x).val ∈ connectedComponentIn
      {y : TorusAmbientFlatChains basis | torusAmbientEndpoint basis y = 0} 0)
    (hFlatVarifold : Continuous fun x => ((c x).val, (c x).varifold)) :
    ∃ (sigma : C(X, IndicatorFilling.ComplementQuotient (latticeArea basis)))
      (f : X → IndicatorFilling (latticeArea basis))
      (W : X → VectorMeasure (Torus basis) Plane)
      (carrier : X → Set (Torus basis)) (P : X → LatticePolygon basis),
      (∀ x, IsFiniteMeasure (W x).variation) ∧
      (∀ x, IndicatorFilling.project (latticeArea basis) (f x) = sigma x) ∧
      (∀ x, torusIndicatorBoundaryInAmbientCompletion basis (sigma x) = (c x).val) ∧
      (∀ x (omega : SmoothTorusOneForm basis),
        areaDensityBoundary omega.val omega.property (f x).val =
          vectorMeasureOneFormEval (W x) omega.val) ∧
      (∀ x, (W x).variation.real univ =
        sInf {b | HasTorusAmbientMassBound (c x).val b}) ∧
      Continuous (fun x => (W x).variation.real univ) ∧
      (∀ x, MeasurableSet (carrier x)) ∧
      (∀ x, (W x).variation =
        (μH[1] : Measure (Torus basis)).restrict (carrier x)) ∧
      ∀ x z, z ∈ (P x).generators ↔ ∃ V : VectorMeasure (Torus basis) Plane,
        IsTorusDensityRepresentative V
          (IndicatorFilling.project (latticeArea basis) (f x))
          ((W x).variation.real univ) ∧
        V univ = (2 : ℝ) • (z : Plane) := by
  classical
  let _ := torusIndicatorFlatMetric (basis := basis)
  have hRange (x : X) : (c x).val ∈
      range (torusIndicatorBoundaryInAmbientCompletion basis) := by
    rw [← connectedComponentIn_torusAmbientCycles_zero]
    exact hZero x
  choose sigma hSigma using hRange
  have hSigmaContinuous : Continuous sigma := by
    apply (isometry_torusIndicatorBoundaryInAmbientCompletion
      (basis := basis)).isEmbedding.isInducing.continuous_iff.mpr
    have hFirst : Continuous fun x => (c x).val := continuous_fst.comp hFlatVarifold
    change Continuous fun x => torusIndicatorBoundaryInAmbientCompletion basis (sigma x)
    convert hFirst using 1
    exact funext hSigma
  let sigmaMap : C(X, IndicatorFilling.ComplementQuotient (latticeArea basis)) :=
    ⟨sigma, hSigmaContinuous⟩
  have hLift (x : X) : ∃ u : IndicatorFilling (latticeArea basis),
      IndicatorFilling.project (latticeArea basis) u = sigmaMap x := by
    simpa only [IndicatorFilling.project] using
      (Quotient.exists_rep (sigmaMap x))
  choose f hf using hLift
  choose B hB using fun x => (c x).property.2
  have hBNonneg (x : X) : 0 ≤ B x :=
    (norm_nonneg (c x).val).trans (norm_le_of_hasTorusAmbientMassBound (c x).val (hB x))
  have hPerimeterFinite (x : X) : torusAreaDensityPerimeter (f x).val ≠ ∞ := by
    have hClassBound : torusIndicatorClassPerimeter (sigmaMap x) ≤ ENNReal.ofReal (B x) :=
      (hasTorusAmbientMassBound_iff_indicatorPerimeter_le
        (sigmaMap x) (hBNonneg x)).mp (by
          change HasTorusAmbientMassBound
            (torusIndicatorBoundaryInAmbientCompletion basis (sigma x)) (B x)
          rw [hSigma x]
          exact hB x)
    have hClassFinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hClassBound
    rw [← torusIndicatorClassPerimeter_project, hf x]
    exact hClassFinite
  have hBoundary (x : X) :=
    (torusAreaDensityPerimeter_ne_top_iff (f x).val).mp (hPerimeterFinite x)
  choose W hFinite hW using hBoundary
  let _ : ∀ x, IsFiniteMeasure (W x).variation := hFinite
  have hMass (x : X) : (W x).variation.real univ =
      sInf {b | HasTorusAmbientMassBound (c x).val b} := by
    rw [← sInf_torusAmbientMassBounds_indicatorBoundary (f x) (W x) (hW x), hf x]
    change sInf {b | HasTorusAmbientMassBound
      (torusIndicatorBoundaryInAmbientCompletion basis (sigma x)) b} = _
    rw [hSigma x]
  have hMassContinuous : Continuous fun x => (W x).variation.real univ := by
    have hVarifold : Continuous fun x => (c x).varifold :=
      continuous_snd.comp hFlatVarifold
    have hVarifoldMass : Continuous fun x => ((c x).varifold.mass : ℝ) :=
      NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp hVarifold)
    have hEq : (fun x => (W x).variation.real univ) =
        fun x => ((c x).varifold.mass : ℝ) := by
      funext x
      rw [hMass x, TorusFiniteMassAmbientCycle.real_mass_varifold]
    rw [hEq]
    exact hVarifoldMass
  have hCarrier (x : X) :=
    exists_rectifiableCarrierClass_of_areaIndicatorBoundary (f x) (W x) (hW x)
  choose carrier hCarrierMeasurable _ hCarrierVariation _ using hCarrier
  choose P _ hP using fun x => exists_torusDensity_associatedPolygon (f x) (W x) (hW x)
  exact ⟨sigmaMap, f, W, carrier, P, hFinite, hf, hSigma, hW, hMass,
    hMassContinuous, hCarrierMeasurable, hCarrierVariation, hP⟩

private theorem associatedPolygon_generators_iff_realized
    (x : TorusFiniteMassAmbientCycle basis)
    (sigma : IndicatorFilling.ComplementQuotient (latticeArea basis))
    (f : IndicatorFilling (latticeArea basis))
    (W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure W.variation]
    (P : LatticePolygon basis)
    (hf : IndicatorFilling.project (latticeArea basis) f = sigma)
    (hSigma : torusIndicatorBoundaryInAmbientCompletion basis sigma = x.val)
    (hW : ∀ omega : SmoothTorusOneForm basis,
      areaDensityBoundary omega.val omega.property f.val =
        vectorMeasureOneFormEval W omega.val)
    (hMass : W.variation.real univ =
      sInf {b | HasTorusAmbientMassBound x.val b})
    (hP : ∀ z, z ∈ P.generators ↔ ∃ V : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative V
        (IndicatorFilling.project (latticeArea basis) f)
        (W.variation.real univ) ∧ V univ = (2 : ℝ) • (z : Plane))
    (z : lattice basis) :
    z ∈ P.generators ↔ z = 0 ∨ z ∈ torusRealizedNonzeroHalfWindings x := by
  constructor
  · intro hz
    have hRect := (density_halfLabel_iff_rectifiable_halfLabel
      (IndicatorFilling.project (latticeArea basis) f) (W.variation.real univ) z).mp
      ((hP z).mp hz)
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · refine Or.inr ⟨hz0, ?_⟩
      simpa only [hf, hSigma, hMass] using hRect
  · rintro (rfl | hz)
    · obtain ⟨hRep, hLabel⟩ := isTorusDensityRepresentative_of_indicatorBoundary f W hW
      apply (hP 0).mpr
      exact ⟨W, hRep, by simpa only [Submodule.coe_zero, smul_zero] using hLabel⟩
    · apply (hP z).mpr
      apply (density_halfLabel_iff_rectifiable_halfLabel
        (IndicatorFilling.project (latticeArea basis) f) (W.variation.real univ) z).mpr
      rcases hz with ⟨_, R, hClosed, hClass, hRMass, hLabel⟩
      exact ⟨R, hClosed, by simpa only [hf, hSigma] using hClass,
        by simpa only [hMass] using hRMass, hLabel⟩

/-- On a compact flat-and-varifold family in the zero component whose
nonzero mass-minimizing half-winding set is empty, one can continuously
choose one of the two complementary indicator fillings. -/
theorem exists_continuous_torusFilling_of_empty_realizedHalfWindings
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PseudoMetrizableSpace X]
    (c : X → TorusFiniteMassAmbientCycle basis)
    (hZero : ∀ x, (c x).val ∈ connectedComponentIn
      {y : TorusAmbientFlatChains basis | torusAmbientEndpoint basis y = 0} 0)
    (hFlatVarifold : Continuous fun x => ((c x).val, (c x).varifold))
    (hEmpty : ∀ x, torusRealizedNonzeroHalfWindings (c x) = ∅) :
    ∃ b : C(X, IndicatorFilling (latticeArea basis)), ∀ x,
      torusIndicatorBoundaryInAmbientCompletion basis
        (IndicatorFilling.project (latticeArea basis) (b x)) = (c x).val := by
  classical
  obtain ⟨sigma, f, W, carrier, P, hFinite, hf, hSigma, hW, hMass, hm,
    hCarrierMeasurable, hCarrier, hP⟩ :=
    exists_densityPresentation_of_zeroComponent_flatVarifold c hZero hFlatVarifold
  let _ : ∀ x, IsFiniteMeasure (W x).variation := hFinite
  have hGenerators (x : X) (z : lattice basis) :
      z ∈ (P x).generators ↔ z = 0 ∨ z ∈ torusRealizedNonzeroHalfWindings (c x) :=
    associatedPolygon_generators_iff_realized (c x) (sigma x) (f x) (W x) (P x)
      (hf x) (hSigma x) (hW x) (hMass x) (hP x) z
  have hPolygonZero (x : X) : (P x).carrier = {0} := by
    have hGen : (P x).generators = {0} := by
      ext z
      rw [hGenerators x z, hEmpty x]
      simp
    simp only [LatticePolygon.carrier, hGen, Finset.coe_singleton,
      image_singleton, Submodule.coe_zero, convexHull_singleton]
  obtain ⟨b, hb⟩ := exists_continuous_fillingSection_of_zero_polygons sigma f hf W hW hm
    carrier hCarrierMeasurable hCarrier P hP hPolygonZero
  exact ⟨b, fun x => by rw [hb x, hSigma x]⟩

/-- On a compact zero-component stratum with a fixed nonempty set of
nonzero mass-minimizing half-windings, every compact complementary filling
cover carries a continuous odd map to the unit circle in the plane. -/
theorem exists_odd_plane_map_of_fixed_realizedHalfWindings
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PseudoMetrizableSpace X] [Nonempty X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (c : X → TorusFiniteMassAmbientCycle basis)
    (hZero : ∀ x, (c x).val ∈ connectedComponentIn
      {y : TorusAmbientFlatChains basis | torusAmbientEndpoint basis y = 0} 0)
    (hFlatVarifold : Continuous fun x => ((c x).val, (c x).varifold))
    (fixed : Set (lattice basis))
    (hFixed : ∀ x, torusRealizedNonzeroHalfWindings (c x) = fixed)
    (hFixedNonempty : fixed.Nonempty)
    (pi : C(Z, X)) (hSurj : Surjective pi) (tau : Z → Z) (_hTau : Continuous tau)
    (_hInvolution : Involutive tau) (hProj : ∀ z, pi (tau z) = pi z)
    (E : C(Z, IndicatorFilling (latticeArea basis)))
    (hE : ∀ z, torusIndicatorBoundaryInAmbientCompletion basis
      (IndicatorFilling.project (latticeArea basis) (E z)) = (c (pi z)).val)
    (hComplement : ∀ z, E (tau z) =
      IndicatorFilling.complement (latticeArea basis) (E z)) :
    ∃ psi : C(Z, Plane), (∀ z, ‖psi z‖ = 1) ∧ ∀ z, psi (tau z) = -psi z := by
  classical
  let _ := torusIndicatorFlatMetric (basis := basis)
  obtain ⟨sigma, f, W, carrier, P, hFinite, hf, hSigma, hW, hMass, hm,
    hCarrierMeasurable, hCarrier, hP⟩ :=
    exists_densityPresentation_of_zeroComponent_flatVarifold c hZero hFlatVarifold
  let _ : ∀ x, IsFiniteMeasure (W x).variation := hFinite
  have hGenerators (x : X) (z : lattice basis) :
      z ∈ (P x).generators ↔ z = 0 ∨ z ∈ fixed := by
    rw [associatedPolygon_generators_iff_realized (c x) (sigma x) (f x) (W x) (P x)
      (hf x) (hSigma x) (hW x) (hMass x) (hP x) z, hFixed x]
  let xBase : X := Classical.choice inferInstance
  let z0 : Z := (hSurj xBase).choose
  let x0 : X := pi z0
  let P0 := P x0
  obtain ⟨s, hs⟩ := hFixedNonempty
  have hsGenerator : s ∈ P0.generators := (hGenerators x0 s).mpr (Or.inr hs)
  have hCarrierNonempty : P0.carrier.Nonempty :=
    ⟨(s : Plane), P0.mem_carrier_of_mem_generators hsGenerator⟩
  obtain ⟨a, ha⟩ := P0.isCompact_carrier.extremePoints_nonempty hCarrierNonempty
  obtain ⟨k, _, rfl⟩ := P0.exists_generator_of_mem_extremePoints ha
  have hPolygon (x : X) : (P x).carrier = P0.carrier := by
    have hGen : (P x).generators = P0.generators := by
      ext z
      rw [hGenerators x z, hGenerators x0 z]
    simp only [LatticePolygon.carrier, hGen]
  have hCover (z : Z) : IndicatorFilling.project (latticeArea basis) (E z) = sigma (pi z) := by
    exact (isometry_torusIndicatorBoundaryInAmbientCompletion
      (basis := basis)).injective ((hE z).trans (hSigma (pi z)).symm)
  exact exists_odd_plane_map_of_torusDensity_extreme_label pi tau hProj sigma f hf E hCover
    hComplement W hW hm carrier hCarrierMeasurable hCarrier P hP k
    (fun x => hPolygon x ▸ ha)

/-- The complementary filling double cover itself has the odd circle map
on a compact stratum with a fixed nonempty half-winding set. -/
theorem exists_odd_plane_map_on_torusFillingCover
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PseudoMetrizableSpace X] [Nonempty X]
    (c : X → TorusFiniteMassAmbientCycle basis)
    (hZero : ∀ x, (c x).val ∈ connectedComponentIn
      {y : TorusAmbientFlatChains basis | torusAmbientEndpoint basis y = 0} 0)
    (hF : Continuous fun x => ((c x).val, (c x).varifold))
    (S : Set (lattice basis)) (hS : ∀ x, torusRealizedNonzeroHalfWindings (c x) = S)
    (hSN : S.Nonempty) :
    let μ := latticeArea basis
    let hμ : μ univ ≠ 0 := by
      rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
      exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
    let q := IndicatorFilling.isAddQuotientCoveringMap_project μ hμ
    ∃ σ : C(X, IndicatorFilling.ComplementQuotient μ),
      (∀ x, torusIndicatorBoundaryInAmbientCompletion basis (σ x) = (c x).val) ∧
      ∃ ψ : C(CoverPullback.Pullback q σ, Plane), (∀ z, ‖ψ z‖ = 1) ∧
        ∀ z, ψ ((1 : ZMod 2) +ᵥ z) = -ψ z := by
  intro μ hμ q
  obtain ⟨σ, _, _, _, _, _, _, hσ, _⟩ :=
    exists_densityPresentation_of_zeroComponent_flatVarifold c hZero hF
  let _ := CoverPullback.compactSpace σ q
  let π := CoverPullback.project σ q
  let τ := fun z : CoverPullback.Pullback q σ => (1 : ZMod 2) +ᵥ z
  let E := CoverPullback.lift σ q
  have hp := CoverPullback.isAddQuotientCoveringMap_project σ q
  have hτ : Function.Involutive τ := by
    intro z
    change (1 : ZMod 2) +ᵥ ((1 : ZMod 2) +ᵥ z) = z
    rw [← add_vadd, show (1 : ZMod 2) + 1 = 0 from by decide, zero_vadd]
  have hE (z : CoverPullback.Pullback q σ) :
      torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project μ (E z)) = (c (π z)).val := by
    rw [show IndicatorFilling.project μ (E z) = σ (π z) from CoverPullback.lift_spec σ q z, hσ]
  have hComp (z : CoverPullback.Pullback q σ) : E (τ z) = IndicatorFilling.complement μ (E z) :=
    (CoverPullback.lift_vadd σ q 1 z).trans (IndicatorFilling.vadd_eq_complement_of_ne_zero μ (by decide) _)
  exact ⟨σ, hσ, exists_odd_plane_map_of_fixed_realizedHalfWindings c hZero hF S hS hSN
    π hp.surjective τ (hp.continuous_const_vadd 1) hτ (CoverPullback.project_vadd σ q 1) E hE hComp⟩

end MinMax.FlatTorus
