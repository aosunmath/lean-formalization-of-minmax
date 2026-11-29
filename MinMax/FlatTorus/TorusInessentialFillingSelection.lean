import MinMax.FlatTorus.TorusCanonicalCarrierIndependence
import MinMax.FlatTorus.TorusDensityInessentiality

/-!
# Canonical parity filling on an inessential carrier

The integer filling of a twice-represented half-difference changes the
canonical density by an even density. Its parity therefore gives the
same filling for the two representatives.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- When a pair and its half-difference are represented on one
inessential carrier, the two canonical densities have the same parity. -/
theorem densityParity_canonicalLoopFamilyFilling_eq_of_halfDifference
    {H : Set (Torus basis)} (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    {U V : VectorMeasure (Torus basis) Plane}
    (hU : ∃ D : SupportedLoopFamily H, D.Represents U)
    (hV : ∃ D : SupportedLoopFamily H, D.Represents V)
    (hT : ∃ D : SupportedLoopFamily H, D.Represents ((1 / 2 : ℝ) • (U - V))) :
    densityParity (canonicalLoopFamilyFilling hH hI hU) =
      densityParity (canonicalLoopFamilyFilling hH hI hV) := by
  let T := (1 / 2 : ℝ) • (U - V)
  let F := (hV.choose.concat hT.choose).concat hT.choose
  have hF : F.Represents ((V + T) + T) := SupportedLoopFamily.represents_concat
    (SupportedLoopFamily.represents_concat hV.choose_spec hT.choose_spec) hT.choose_spec
  have hSum : (V + T) + T = U := by
    have hTwo : (2 : ℝ) • T = U - V := by
      change (2 : ℝ) • ((1 / 2 : ℝ) • (U - V)) = _
      rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    calc
      (V + T) + T = V + (2 : ℝ) • T := by rw [two_smul ℝ T, add_assoc]
      _ = U := by rw [hTwo]; abel
  rw [hSum] at hF
  let wU := canonicalLoopFamilyFilling hH hI hU
  let wV := canonicalLoopFamilyFilling hH hI hV
  let wT := canonicalLoopFamilyFilling hH hI hT
  have hDensity : wU - (2 : ℝ) • wT = wV := by
    change canonicalLoopFamilyFilling hH hI hU - (2 : ℝ) • hT.choose.filling hH hI =
      hV.choose.filling hH hI
    rw [canonicalLoopFamilyFilling_eq hH hI hU hF]
    change ((hV.choose.concat hT.choose).concat hT.choose).filling hH hI -
      (2 : ℝ) • hT.choose.filling hH hI = hV.choose.filling hH hI
    rw [SupportedLoopFamily.filling_concat, SupportedLoopFamily.filling_concat, two_smul ℝ]
    abel
  have hEven := (densityParity_sub_two_smul wU wT
    (canonicalLoopFamilyFilling_ae_integer hH hI hU) (canonicalLoopFamilyFilling_ae_integer hH hI hT)).2
  rw [hDensity] at hEven
  exact hEven.symm

/-- The parity of the canonical density of a zero-label representative
is one of the two fillings in its parity class. -/
theorem project_densityParity_canonicalLoopFamilyFilling_eq
    {H : Set (Torus basis)} (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    {U : VectorMeasure (Torus basis) Plane} (hU : ∃ D : SupportedLoopFamily H, D.Represents U)
    (hz : U univ = 0) {σ : IndicatorFilling.ComplementQuotient (latticeArea basis)}
    (hσ : HasTorusDensityParity U σ) :
    IndicatorFilling.project (latticeArea basis)
      (densityParityFilling (canonicalLoopFamilyFilling hH hI hU)
        (canonicalLoopFamilyFilling_ae_integer hH hI hU)) = σ := by
  apply hasTorusDensityParity_unique _ hσ
  refine ⟨canonicalLoopFamilyFilling hH hI hU, ⟨canonicalLoopFamilyFilling_ae_integer hH hI hU, ?_⟩, rfl⟩
  intro ω hω
  rw [hz]
  simpa [areaDensityBoundary_apply, latticeReferenceEval] using canonicalLoopFamilyFilling_boundary hH hI hU ω hω

set_option maxHeartbeats 550000 in
/-- For a zero associated polygon, the canonical parity filling can be
computed from either mass-attaining representative on a common carrier. -/
theorem exists_common_canonicalParityFilling_of_zero_polygon
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hCarrier : W.variation = (μH[1] : Measure (Torus basis)).restrict S)
    (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) f)
        (W.variation.real univ) ∧ U univ = (2 : ℝ) • (z : Plane))
    (hZero : P.carrier = {0})
    (U V : VectorMeasure (Torus basis) Plane)
    (hU : IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) f) (W.variation.real univ))
    (hV : IsTorusDensityRepresentative V (IndicatorFilling.project (latticeArea basis) f) (W.variation.real univ)) :
    ∃ H : Set (Torus basis), MeasurableSet H ∧
      ∃ (hHL : (μH[1] : Measure (Torus basis)) H < ∞) (hHI : MeasuredArcInessential H)
        (D E : SupportedLoopFamily H), D.Represents U ∧ E.Represents V ∧
        D.totalLength = U.variation.real univ ∧ E.totalLength = V.variation.real univ ∧
        densityParity (D.filling hHL hHI.arcInessential) = densityParity (E.filling hHL hHI.arcInessential) ∧
        IndicatorFilling.project (latticeArea basis) (densityParityFilling (D.filling hHL hHI.arcInessential)
          (D.ae_integer_filling hHL hHI.arcInessential)) = IndicatorFilling.project (latticeArea basis) f := by
  let _ := hU.finiteVariation
  let _ := hV.finiteVariation
  have hI := measuredArcInessential_of_zero_torusDensity_polygon f W hW hS hCarrier P hP hZero
  have hL {Q : VectorMeasure (Torus basis) Plane}
      (hQ : IsTorusDensityRepresentative Q (IndicatorFilling.project (latticeArea basis) f)
        (W.variation.real univ)) : Q univ = (2 : ℝ) • ((0 : lattice basis) : Plane) := by
    obtain ⟨z, hz⟩ := hQ.evenLabel
    have hMem : (z : Plane) ∈ P.carrier :=
      subset_convexHull ℝ _ ⟨z, (hP z).mpr ⟨Q, hQ, hz⟩, rfl⟩
    rw [hZero, mem_singleton_iff] at hMem
    simpa only [hMem, Submodule.coe_zero] using hz
  have hUvar := parityRepresentative_variation_eq U W 0 (hL hU) f hU.parity hW hU.mass
  have hVvar := parityRepresentative_variation_eq V W 0 (hL hV) f hV.parity hW hV.mass
  obtain ⟨u, hu, _⟩ := hU.parity
  obtain ⟨v, hv, _⟩ := hV.parity
  have hUZ : U univ = 0 := by simpa only [Submodule.coe_zero, smul_zero] using hL hU
  have hVZ : V univ = 0 := by simpa only [Submodule.coe_zero, smul_zero] using hL hV
  obtain ⟨DU, hDU, hMU⟩ := hu.exists_mass_additive_simpleLoopFamily 0 (by simpa using hUZ)
  obtain ⟨DV, hDV, hMV⟩ := hv.exists_mass_additive_simpleLoopFamily 0 (by simpa using hVZ)
  let T := (1 / 2 : ℝ) • (U - V)
  obtain ⟨_, hTV, t, ht, hTest⟩ := exists_integerDensity_halfDifference_of_parityRepresentatives U V W 0
    (hL hU) (hL hV) f hU.parity hV.parity hW hU.mass hV.mass
  let : IsFiniteMeasure T.variation := isFiniteMeasure_of_le _ hTV
  obtain ⟨DT, hDT, hMT⟩ : ∃ D : SupportedLoopFamily (univ : Set (Torus basis)),
      D.Represents T ∧ D.totalLength = T.variation.real univ := by
    apply exists_mass_additive_simpleLoopFamily_of_windingDensityBoundary 0 t ht T
    intro ω
    have he : areaDensityBoundary ω.val ω.property t = vectorMeasureOneFormEval T ω.val := hTest ω
    rw [he]
    simp only [Submodule.coe_zero, latticeReferenceEval, map_zero, Finsupp.zero_apply, zero_mul, add_zero]
  let A : Fin 3 → VectorMeasure (Torus basis) Plane := ![U, V, T]
  let F : Fin 3 → SupportedLoopFamily (univ : Set (Torus basis)) := ![DU, DV, DT]
  let : ∀ i, IsFiniteMeasure (A i).variation := by
    intro i
    fin_cases i <;> simp [A] <;> infer_instance
  have hF : ∀ i, (F i).Represents (A i) := by
    intro i
    fin_cases i
    · exact hDU
    · exact hDV
    · exact hDT
  have hMass : ∀ i, (F i).totalLength = (A i).variation.real univ := by
    intro i
    fin_cases i
    · exact hMU
    · exact hMV
    · exact hMT
  have hAC : ∀ i, (A i).variation ≪ (μH[1] : Measure (Torus basis)).restrict S := by
    intro i
    fin_cases i
    · change U.variation ≪ (μH[1] : Measure (Torus basis)).restrict S
      rw [hUvar, ← hCarrier]
    · change V.variation ≪ (μH[1] : Measure (Torus basis)).restrict S
      rw [hVvar, ← hCarrier]
    · change T.variation ≪ (μH[1] : Measure (Torus basis)).restrict S
      rw [← hCarrier]
      exact hTV.absolutelyContinuous
  have hLengthS : (μH[1] : Measure (Torus basis)) S < ∞ := by
    rw [← Measure.restrict_apply_univ, ← hCarrier]
    exact measure_lt_top _ _
  obtain ⟨H, hHM, _, _, hHL, hHI, hFam⟩ :=
    exists_common_inessentialCarrier_of_mass_additive_families hS hLengthS hI F A hF hMass hAC
  obtain ⟨D, hD, hMD⟩ := hFam (0 : Fin 3)
  obtain ⟨E, hE, hME⟩ := hFam (1 : Fin 3)
  obtain ⟨B, hB, _⟩ := hFam (2 : Fin 3)
  have hDR : ∃ D : SupportedLoopFamily H, D.Represents U := ⟨D, hD⟩
  have hER : ∃ E : SupportedLoopFamily H, E.Represents V := ⟨E, hE⟩
  have hBR : ∃ B : SupportedLoopFamily H, B.Represents T := ⟨B, hB⟩
  have hDfill := canonicalLoopFamilyFilling_eq hHL hHI.arcInessential hDR hD
  have hEfill := canonicalLoopFamilyFilling_eq hHL hHI.arcInessential hER hE
  have hParity := densityParity_canonicalLoopFamilyFilling_eq_of_halfDifference hHL hHI.arcInessential hDR hER hBR
  rw [hDfill, hEfill] at hParity
  refine ⟨H, hHM, hHL, hHI, D, E, hD, hE, hMD, hME, hParity, ?_⟩
  have hProject := project_densityParity_canonicalLoopFamilyFilling_eq hHL hHI.arcInessential hDR hUZ hU.parity
  have hFill : densityParityFilling (canonicalLoopFamilyFilling hHL hHI.arcInessential hDR)
      (canonicalLoopFamilyFilling_ae_integer hHL hHI.arcInessential hDR) =
      densityParityFilling (D.filling hHL hHI.arcInessential) (D.ae_integer_filling hHL hHI.arcInessential) :=
    Subtype.ext (congrArg densityParity hDfill)
  simpa only [hFill] using hProject

end MinMax.FlatTorus
