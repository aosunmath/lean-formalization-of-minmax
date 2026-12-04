import MinMax.FlatTorus.PlanarSignedBoxLocalization
import MinMax.FlatTorus.TorusIntegralFlatBoundaryCarrier
import MinMax.FlatTorus.TorusIntegerRectifiableRestrictions

/-!
# Local compatibility of density parity and odd rectifiable carriers

The global boundary of the parity of an integer density has variation exactly
equal to Hausdorff length on the odd carrier of any rectifiable presentation
of the original oriented boundary.  Restriction of rectifiable presentations
then makes this equality local whenever the oriented boundaries agree locally.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem ae_integer_densityParity_local
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) :
    ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, densityParity u q = k :=
  (ae_densityParity_eq_zero_or_one u hu).mono fun _ h =>
    h.elim (fun h0 => ⟨0, by simpa only [Int.cast_zero] using h0⟩)
      (fun h1 => ⟨1, by simpa only [Int.cast_one] using h1⟩)

/-- The parity boundary of a globally finite integer-density boundary has
variation exactly equal to length on the odd carrier of every rectifiable
presentation of the oriented boundary. -/
theorem torusDensityParityBoundary_variation_eq_restrict_oddCarrier
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (R : TorusIntegerRectifiableOne basis)
    (hR : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u =
        vectorMeasureOneFormEval R.toVectorMeasure ω.val)
    (B : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure B.variation]
    (hB : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property (densityParity u) =
        vectorMeasureOneFormEval B ω.val) :
    B.variation =
      (μH[1] : Measure (Torus basis)).restrict R.oddCarrier := by
  let f := densityParityFilling u hu
  let U : torusIntegerAreaDensities basis := ⟨u, hu⟩
  let P : torusIntegerAreaDensities basis :=
    ⟨densityParity u, ae_integer_densityParity_local u hu⟩
  let c := torusIntegerDensityIntegralFlatBoundary basis P
  have hf : f.val = densityParity u := rfl
  have hBf : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property f.val =
        vectorMeasureOneFormEval B ω.val := by
    simpa only [hf] using hB
  have hRclass :
      (QuotientAddGroup.mk (R.toRectifiableMeasure, 0) :
        TorusIntegralFlatOneModTwo basis) =
        torusIntegerDensityIntegralFlatBoundary basis U := by
    apply torusIntegralFlatOne_mk_eq_of_eval_eq
    funext ω
    change vectorMeasureOneFormEval R.toVectorMeasure ω.val +
        areaDensityBoundary ω.val ω.property 0 =
      vectorMeasureOneFormEval 0 ω.val +
        areaDensityBoundary ω.val ω.property u
    rw [map_zero, add_zero, vectorMeasureOneFormEval_zero, zero_add, hR]
  have hParity : torusIntegerDensityIntegralFlatBoundary basis U = c := by
    exact torusIntegerDensityIntegralFlatBoundary_parity U
  obtain ⟨_, hExact⟩ :=
    exists_integralFlatBoundary_with_oddCarrier_measure f B hBf
  exact (hExact R (hRclass.trans hParity)).symm

private theorem oddCarrier_restrict
    (R : TorusIntegerRectifiableOne basis) (O : Set (Torus basis))
    (hO : MeasurableSet O) :
    (R.restrict O hO).oddCarrier = R.oddCarrier ∩ O := by
  ext q
  simp only [TorusIntegerRectifiableOne.oddCarrier, oddMultiplicityCarrier,
    TorusIntegerRectifiableOne.restrict, mem_ofPred_eq, mem_inter_iff]
  tauto

/-- Exact parity--carrier compatibility is local: if a globally finite
integer-density boundary has rectifiable presentation `Q`, and `Q` agrees
with another rectifiable presentation `R` on an open set, then the parity
boundary variation there is length on the odd carrier of `R`. -/
theorem torusDensityParityBoundary_variation_restrict_eq_of_local_boundary
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (Q R : TorusIntegerRectifiableOne basis)
    (hQ : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u =
        vectorMeasureOneFormEval Q.toVectorMeasure ω.val)
    (B : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure B.variation]
    (hB : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property (densityParity u) =
        vectorMeasureOneFormEval B ω.val)
    (O : Set (Torus basis)) (hO : IsOpen O)
    (hLocal : Q.toVectorMeasure.restrict O =
      R.toVectorMeasure.restrict O) :
    B.variation.restrict O =
      ((μH[1] : Measure (Torus basis)).restrict R.oddCarrier).restrict O := by
  let μ := (μH[1] : Measure (Torus basis))
  let QO := Q.restrict O hO.measurableSet
  let RO := R.restrict O hO.measurableSet
  have hVector : QO.toVectorMeasure = RO.toVectorMeasure := by
    simpa only [QO, RO, TorusIntegerRectifiableOne.toVectorMeasure_restrict] using hLocal
  have hCarrier : QO.oddCarrier =ᵐ[μ] RO.oddCarrier :=
    QO.oddCarrier_ae_eq_of_variation_eq RO (congrArg VectorMeasure.variation hVector)
  have hGlobal :=
    torusDensityParityBoundary_variation_eq_restrict_oddCarrier u hu Q hQ B hB
  calc
    B.variation.restrict O = (μ.restrict Q.oddCarrier).restrict O := by rw [hGlobal]
    _ = μ.restrict (Q.oddCarrier ∩ O) := by
      rw [Measure.restrict_restrict hO.measurableSet, inter_comm]
    _ = μ.restrict QO.oddCarrier := by rw [oddCarrier_restrict Q O hO.measurableSet]
    _ = μ.restrict RO.oddCarrier := Measure.restrict_congr_set hCarrier
    _ = μ.restrict (R.oddCarrier ∩ O) := by rw [oddCarrier_restrict R O hO.measurableSet]
    _ = (μ.restrict R.oddCarrier).restrict O := by
      rw [Measure.restrict_restrict hO.measurableSet, inter_comm]

end MinMax.FlatTorus
