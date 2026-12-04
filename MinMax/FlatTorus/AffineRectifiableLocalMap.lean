import MinMax.FlatTorus.AffineDensityLocalMap
import MinMax.FlatTorus.TorusRectifiablePolygonStrata
import MinMax.FlatTorus.TorusVarifoldObstruction

/-! # Fixed and reversed extreme frequencies for rectifiable torus families -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup torusIndicatorFlatMetric

/-- On a flat-and-varifold-continuous family with invariant fillings, a fixed
extreme frequency has trivial translation phase. A reversed one gives an odd
sign on the invariant complementary filling cover. -/
theorem fixed_translation_and_reversing_sign_of_rectifiable_extreme_label
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Nonempty Z]
    (π : C(Z, X)) (τ : Z → Z) (hτ : ∀ z, π (τ z) = π z)
    (f : X → IndicatorFilling (latticeArea basis))
    (hFinite : ∀ x, torusAreaDensityPerimeter (f x).val ≠ ∞)
    (hF : Continuous fun x => ((torusFiniteMassCycleOfIndicator (f x) (hFinite x)).val,
      (torusFiniteMassCycleOfIndicator (f x) (hFinite x)).varifold))
    (E : C(Z, IndicatorFilling (latticeArea basis)))
    (hE : ∀ z, IndicatorFilling.project (latticeArea basis) (E z) =
      IndicatorFilling.project (latticeArea basis) (f (π z)))
    (hComp : ∀ z, E (τ z) = IndicatorFilling.complement (latticeArea basis) (E z))
    (P : X → LatticePolygon basis)
    (hP : ∀ x z, z ∈ (P x).generators ↔ ∃ R : TorusIntegerRectifiableOne basis,
      HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
      R.modTwoClass = (torusFiniteMassCycleOfIndicator (f x) (hFinite x)).val ∧
      R.toVectorMeasure.variation.real univ = (torusAreaDensityPerimeter (f x).val).toReal ∧
      R.toVectorMeasure univ = (2 : ℝ) • (z : Plane))
    (k : lattice basis) (hk : ∀ x, (k : Plane) ∈ (P x).carrier.extremePoints ℝ)
    (g : G) {t : Plane} (ht : (t : Torus basis) = A.translation g)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hEig : A.linear g (frequencyDirection basis (k : Plane)) = s • frequencyDirection basis (k : Plane))
    (hfInv : ∀ x, ∀ᵐ q ∂latticeArea basis, (f x).val (A.smulHomeomorph g⁻¹ q) = (f x).val q)
    (hEInv : ∀ z, ∀ᵐ q ∂latticeArea basis, (E z).val (A.smulHomeomorph g⁻¹ q) = (E z).val q) :
    let a := signedLatticeArea basis * detInBasis basis (k : Plane) t / |signedLatticeArea basis|
    (s = 1 → (a : AddCircle (1 : ℝ)) = 0) ∧
    (s = -1 → ∃ ψ : C(Z, ℝ), (∀ z, ‖ψ z‖ = 1) ∧ ∀ z, ψ (τ z) = -ψ z) := by
  let C := fun x => torusFiniteMassCycleOfIndicator (f x) (hFinite x)
  let J := torusIndicatorBoundaryInAmbientCompletion basis
  let σ₀ := fun x => IndicatorFilling.project (latticeArea basis) (f x)
  have hClass : Continuous σ₀ :=
    isometry_torusIndicatorBoundaryInAmbientCompletion.isEmbedding.isInducing.continuous_iff.mpr
      (show Continuous (J ∘ σ₀) from continuous_fst.comp hF)
  let σ : C(X, IndicatorFilling.ComplementQuotient (latticeArea basis)) := ⟨σ₀, hClass⟩
  choose W hFin hW using fun x => (torusAreaDensityPerimeter_ne_top_iff (f x).val).mp (hFinite x)
  let _ : ∀ x, IsFiniteMeasure (W x).variation := hFin
  have hMass (x : X) : (W x).variation.real univ = (torusAreaDensityPerimeter (f x).val).toReal := by
    rw [torusAreaDensityPerimeter_eq_variation_univ _ _ (hW x)]
    rfl
  have hM : Continuous fun x => (W x).variation.real univ := by
    have hVar : Continuous fun x => (C x).varifold := continuous_snd.comp hF
    have hC := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp hVar)
    have hEq (x : X) : ((C x).varifold.mass : ℝ) = (W x).variation.real univ :=
      (real_mass_varifold_torusFiniteMassCycleOfIndicator (f x) (hFinite x)).trans (hMass x).symm
    change Continuous (fun x => ((C x).varifold.mass : ℝ)) at hC
    simpa only [hEq] using hC
  choose S hS _ hCarrier _ using fun x => exists_rectifiableCarrierClass_of_areaIndicatorBoundary (f x) (W x) (hW x)
  have hPD (x : X) (z : lattice basis) : z ∈ (P x).generators ↔ ∃ V : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative V (σ₀ x) ((W x).variation.real univ) ∧
        V univ = (2 : ℝ) • (z : Plane) := by
    rw [hMass x, hP x]
    exact (density_halfLabel_iff_rectifiable_halfLabel _ _ _).symm
  exact A.fixed_translation_and_reversing_sign_of_density_extreme_label π τ hτ σ f (fun _ => rfl) E hE hComp
    W hW hM S hS hCarrier P hPD k hk g ht s hs hEig hfInv hEInv

end MinMax.FlatTorus.AffineTorusAction
