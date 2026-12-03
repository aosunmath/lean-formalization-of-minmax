import MinMax.FlatTorus.TorusRectifiableCycleCompactness
import MinMax.FlatTorus.TorusRectifiableCycleWindingParity

/-! # Closed graph of mass-attaining rectifiable torus representatives -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- For closed rectifiable cycles, the winding and relative density
conditions for an indicator representative agree with its ambient mod-two
boundary class and exact mass. -/
theorem TorusIntegerRectifiableOne.isTorusDensityRepresentative_iff_ambientBoundary
    (R : TorusIntegerRectifiableOne basis) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0)
    (f : IndicatorFilling.ComplementQuotient (latticeArea basis)) (m : ℝ) :
    IsTorusDensityRepresentative R.toVectorMeasure f m ↔
      R.modTwoClass = torusIndicatorBoundaryInAmbientCompletion basis f ∧
        R.toVectorMeasure.variation.real univ = m := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h.evenLabel
    obtain ⟨u, hu, hParity⟩ := h.parity
    have hEq : R.modTwoClass = torusIntegerDensityAmbientBoundary basis ⟨u, hu.1⟩ :=
      R.modTwoClass_eq_boundary_of_even_winding w (by simpa only [two_smul] using hw) ⟨u, hu.1⟩ hu
    exact ⟨hEq.trans (congrArg (torusIndicatorBoundaryInAmbientCompletion basis) hParity), h.mass⟩
  · rintro ⟨hEq, hMass⟩
    obtain ⟨w, hw⟩ := (R.modTwoClass_mem_ambientBoundary_iff_even_winding hR).mp ⟨f, hEq.symm⟩
    obtain ⟨_, u, hu⟩ := R.exists_relativeDensity_of_cycle hR
    let _ := torusIndicatorFlatMetric (basis := basis)
    have hParity : IndicatorFilling.project (latticeArea basis) (densityParityFilling u hu.1) = f := by
      apply (isometry_torusIndicatorBoundaryInAmbientCompletion (basis := basis)).injective
      exact (R.modTwoClass_eq_boundary_of_even_winding w hw ⟨u, hu.1⟩ hu).symm.trans hEq
    exact ⟨inferInstance, ⟨w, by simpa only [two_smul] using hw⟩, ⟨u, hu, hParity⟩, hMass⟩

/-- A weak limit of oriented rectifiable cycles whose ambient classes
converge to an indicator boundary and whose masses converge to that
boundary's perimeter is a mass-attaining rectifiable representative.
The whole sequence of oriented windings eventually agrees with the limit. -/
theorem exists_rectifiable_massAttainingRepresentative_of_weak_flat_and_mass
    (R : ℕ → TorusIntegerRectifiableOne basis)
    (hR : ∀ n, HasTorusFiniteOrientedBoundary (R n).toVectorMeasure 0)
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    (f : IndicatorFilling.ComplementQuotient (latticeArea basis))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (R n).toVectorMeasure ω) atTop (𝓝 (vectorMeasureOneFormEval V ω)))
    (hFlat : Tendsto (fun n => (R n).modTwoClass) atTop (𝓝 (torusIndicatorBoundaryInAmbientCompletion basis f)))
    (hMass : Tendsto (fun n => (R n).toVectorMeasure.variation.real univ) atTop
      (𝓝 (torusIndicatorClassPerimeter f).toReal)) :
    ∃ S : TorusIntegerRectifiableOne basis, S.toVectorMeasure = V ∧
      HasTorusFiniteOrientedBoundary S.toVectorMeasure 0 ∧
      IsTorusDensityRepresentative S.toVectorMeasure f (torusIndicatorClassPerimeter f).toReal ∧
      ∀ᶠ n in atTop, (R n).toVectorMeasure univ = S.toVectorMeasure univ := by
  obtain ⟨B, hB⟩ := hMass.bddAbove_range
  obtain ⟨S, k, _, hk, hClosed, _, _, hSubWeak, _, _, hSubFlat⟩ :=
    exists_subseq_rectifiableCycles_with_integral_flatFillings R hR (fun n => hB (mem_range_self n))
  have hSV : S.toVectorMeasure = V := by
    apply torusVectorMeasure_ext_of_smooth_tests
    intro ω hω
    exact tendsto_nhds_unique (hSubWeak ω) ((hWeak ω hω).comp hk.tendsto_atTop)
  have hClass : S.modTwoClass = torusIndicatorBoundaryInAmbientCompletion basis f :=
    tendsto_nhds_unique hSubFlat (hFlat.comp hk.tendsto_atTop)
  have hUpper : S.toVectorMeasure.variation.real univ ≤ (torusIndicatorClassPerimeter f).toReal := by
    rw [hSV]
    exact torusVectorMeasure_variation_le_of_weak_convergence (fun n => (R n).toVectorMeasure) V
      (fun _ => le_rfl) hMass hWeak
  have hLower : (torusIndicatorClassPerimeter f).toReal ≤ S.toVectorMeasure.variation.real univ := by
    have hAmbient := S.hasAmbientMassBound_modTwoClass
    rw [hClass] at hAmbient
    have hP := (hasTorusAmbientMassBound_iff_indicatorPerimeter_le f measureReal_nonneg).mp hAmbient
    simpa only [ENNReal.toReal_ofReal measureReal_nonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
  refine ⟨S, hSV, hClosed, (S.isTorusDensityRepresentative_iff_ambientBoundary hClosed f _).mpr
    ⟨hClass, le_antisymm hUpper hLower⟩, ?_⟩
  apply eventually_eq_of_tendsto_lattice (fun n => ((R n).exists_relativeDensity_of_cycle (hR n)).1)
    (S.exists_relativeDensity_of_cycle hClosed).1
  rw [hSV]
  exact tendsto_torusVectorMeasure_total_of_weak hWeak

/-- The representative graph is closed under oriented flat decompositions
with vanishing remainder and filling, and ambient flat and perimeter convergence. -/
theorem exists_rectifiable_massAttainingRepresentative_of_flat_decompositions
    (R : ℕ → TorusIntegerRectifiableOne basis)
    (hR : ∀ n, HasTorusFiniteOrientedBoundary (R n).toVectorMeasure 0)
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    (f : IndicatorFilling.ComplementQuotient (latticeArea basis))
    (E : ℕ → VectorMeasure (Torus basis) Plane) [∀ n, IsFiniteMeasure (E n).variation]
    (u : ℕ → Lp ℝ 1 (latticeArea basis))
    (hE : Tendsto (fun n => (E n).variation.real univ) atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 0))
    (hTrace : ∀ n (ω : SmoothTorusOneForm basis),
      vectorMeasureOneFormEval (R n).toVectorMeasure ω.val - vectorMeasureOneFormEval V ω.val =
        vectorMeasureOneFormEval (E n) ω.val + areaDensityBoundary ω.val ω.property (u n))
    (hFlat : Tendsto (fun n => (R n).modTwoClass) atTop (𝓝 (torusIndicatorBoundaryInAmbientCompletion basis f)))
    (hMass : Tendsto (fun n => (R n).toVectorMeasure.variation.real univ) atTop
      (𝓝 (torusIndicatorClassPerimeter f).toReal)) :
    ∃ S : TorusIntegerRectifiableOne basis, S.toVectorMeasure = V ∧
      HasTorusFiniteOrientedBoundary S.toVectorMeasure 0 ∧
      IsTorusDensityRepresentative S.toVectorMeasure f (torusIndicatorClassPerimeter f).toReal ∧
      ∀ᶠ n in atTop, (R n).toVectorMeasure univ = S.toVectorMeasure univ :=
  exists_rectifiable_massAttainingRepresentative_of_weak_flat_and_mass R hR V f
    (tendsto_oneFormEval_of_flat_decompositions E u hE hu (fun n ω hω => hTrace n ⟨ω, hω⟩)) hFlat hMass

end MinMax.FlatTorus
