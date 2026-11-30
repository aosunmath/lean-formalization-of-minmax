import MinMax.FlatTorus.IndicatorMassMetric
import MinMax.FlatTorus.TorusLoopFlatCost

/-!
# Even-winding loop cycles and finite-perimeter fillings

The loop model identifies two representatives when their referenced
boundary difference is twice an integer-density boundary.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set
open scoped ENNReal

/-- A finite torus measure represented by summable simple loops of even
total winding. -/
structure TorusEvenLoopMeasure (basis : LatticeBasis) where
  val : VectorMeasure (Torus basis) Plane
  finiteVariation : IsFiniteMeasure val.variation
  evenWinding : ∃ z : lattice basis, val univ = (2 : ℝ) • (z : Plane)
  represented : ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents val

namespace TorusEvenLoopMeasure

variable {basis : LatticeBasis}

private theorem exists_parityClass (U : TorusEvenLoopMeasure basis) :
    ∃ σ, HasTorusDensityParity U.val σ := by
  obtain ⟨D, hD⟩ := U.represented
  obtain ⟨u, hu⟩ := exists_hasTorusRelativeDensity_of_represents hD
  exact ⟨IndicatorFilling.project (latticeArea basis) (densityParityFilling u hu.1), u, hu, rfl⟩

/-- The parity class of a finite even-winding loop measure. -/
noncomputable def parityClass (U : TorusEvenLoopMeasure basis) :
    IndicatorFilling.ComplementQuotient (latticeArea basis) :=
  Classical.choose U.exists_parityClass

theorem parityClass_spec (U : TorusEvenLoopMeasure basis) :
    HasTorusDensityParity U.val U.parityClass :=
  Classical.choose_spec U.exists_parityClass

theorem parityClass_eq_iff (U V : TorusEvenLoopMeasure basis) :
    U.parityClass = V.parityClass ↔ IsEvenReferencedBoundary U.val V.val :=
  hasTorusDensityParity_eq_iff_evenReferencedBoundary U.parityClass_spec V.parityClass_spec

instance : Setoid (TorusEvenLoopMeasure basis) where
  r U V := IsEvenReferencedBoundary U.val V.val
  iseqv := by
    refine ⟨fun U => (U.parityClass_eq_iff U).mp rfl, ?_, ?_⟩
    · intro U V h
      exact (V.parityClass_eq_iff U).mp ((U.parityClass_eq_iff V).mpr h).symm
    · intro U V W hUV hVW
      exact (U.parityClass_eq_iff W).mp
        (((U.parityClass_eq_iff V).mpr hUV).trans ((V.parityClass_eq_iff W).mpr hVW))

/-- The indicator class associated to the loop measure has finite perimeter. -/
noncomputable def toIndicatorClass (U : TorusEvenLoopMeasure basis) :
    FinitePerimeterIndicatorClass basis := by
  refine ⟨U.parityClass, (torusIndicatorClassPerimeter_ne_top_iff_loopLengths_nonempty _).mpr ?_⟩
  obtain ⟨D, hD⟩ := U.represented
  exact ⟨D.totalLength, U.val, U.finiteVariation, U.evenWinding, U.parityClass_spec, D, hD, rfl⟩

end TorusEvenLoopMeasure

/-- Finite-perimeter indicator classes are precisely the referenced
mod-two classes of even-winding torus loop measures. -/
noncomputable def torusEvenLoopCyclesEquiv :
    Quotient (inferInstance : Setoid (TorusEvenLoopMeasure basis)) ≃
      FinitePerimeterIndicatorClass basis := by
  let q : Quotient (inferInstance : Setoid (TorusEvenLoopMeasure basis)) →
      FinitePerimeterIndicatorClass basis :=
    Quotient.lift TorusEvenLoopMeasure.toIndicatorClass fun U V h =>
      FinitePerimeterIndicatorClass.ext ((U.parityClass_eq_iff V).mpr h)
  refine Equiv.ofBijective q ⟨?_, ?_⟩
  · intro A B h
    obtain ⟨U, rfl⟩ := Quotient.mk''_surjective A
    obtain ⟨V, rfl⟩ := Quotient.mk''_surjective B
    apply Quotient.sound'
    exact (U.parityClass_eq_iff V).mp (congrArg FinitePerimeterIndicatorClass.val h)
  · intro c
    obtain ⟨f, hf⟩ := Quotient.mk''_surjective c.val
    change IndicatorFilling.project (latticeArea basis) f = c.val at hf
    have hFin := c.property
    rw [← hf, torusIndicatorClassPerimeter_project] at hFin
    obtain ⟨U, hUf, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff f.val).mp hFin
    let _ := hUf
    have hRep := (isTorusDensityRepresentative_of_indicatorBoundary f U hU).1
    obtain ⟨D, hD, _⟩ := exists_mass_additive_simpleLoopFamily_of_areaIndicatorBoundary f U hU
    let V : TorusEvenLoopMeasure basis := ⟨U, hUf, hRep.evenLabel, D, hD⟩
    refine ⟨Quotient.mk'' V, FinitePerimeterIndicatorClass.ext ?_⟩
    change V.parityClass = c.val
    exact (hasTorusDensityParity_unique V.parityClass_spec hRep.parity).trans hf

end MinMax.FlatTorus
