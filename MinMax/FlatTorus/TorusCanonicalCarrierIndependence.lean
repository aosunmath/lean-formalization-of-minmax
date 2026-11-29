import MinMax.FlatTorus.TorusDensityRelaxation
import MinMax.FlatTorus.TorusInessentialCarriers

/-!
# Independence of the measured inessential carrier

A mass-additive representation of the common measure can be used to
compare fillings computed on different inessential carriers.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem SupportedLoopFamily.variation_absolutelyContinuous_length_restrict
    {H : Set (Torus basis)} {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane}
    (hD : D.Represents U) : U.variation ≪ (μH[1] : Measure (Torus basis)).restrict H := by
  apply (D.variation_le_sum_of_represents hD).absolutelyContinuous.trans
  apply Measure.absolutelyContinuous_sum_left
  intro j
  have hVar : (D.loopMeasure j).variation = (μH[1] : Measure (Torus basis)).restrict (range (D.loop j)) :=
    variation_torusPathVectorMeasure_eq_hausdorffMeasure _ _ _ (D.lipschitz j) (D.simple j)
  rw [hVar]
  exact (Measure.restrict_mono (D.supported j) le_rfl).absolutelyContinuous

/-- The canonical filling of a finite represented measure agrees on
any two measurable inessential carriers of finite length. -/
theorem canonicalLoopFamilyFilling_eq_of_measuredInessentialCarriers
    {S T : Set (Torus basis)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hTL : (μH[1] : Measure (Torus basis)) T < ∞)
    (hSI : MeasuredArcInessential S) (hTI : MeasuredArcInessential T)
    {U : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation]
    (hUS : ∃ D : SupportedLoopFamily S, D.Represents U) (hUT : ∃ D : SupportedLoopFamily T, D.Represents U) :
    canonicalLoopFamilyFilling hSL hSI.arcInessential hUS =
      canonicalLoopFamilyFilling hTL hTI.arcInessential hUT := by
  obtain ⟨u, hu⟩ := exists_hasTorusRelativeDensity_of_represents hUS.choose_spec
  let z : lattice basis := ⟨U univ, SupportedLoopFamily.totalVector_mem_lattice hUS.choose_spec⟩
  obtain ⟨F, hF, hMass⟩ := hu.exists_mass_additive_simpleLoopFamily z rfl
  let R := ⋃ j, range (F.loop j)
  let μ := (μH[1] : Measure (Torus basis))
  have hRange (j : F.Index) : range (F.loop j) ⊆ R := subset_iUnion (fun k : F.Index => range (F.loop k)) j
  have hExpand {H : Set (Torus basis)} (hH : MeasurableSet H) (hHL : μ H < ∞)
      (hHI : MeasuredArcInessential H) (hAC : U.variation ≪ μ.restrict H) :
      μ (H ∪ R) < ∞ ∧ ArcInessential (H ∪ R) := by
    have hN (j : F.Index) : μ (range (F.loop j) \ H) = 0 :=
      F.loopRange_sdiff_length_eq_zero hF hMass hH hAC j
    have hEq : H ∪ R =ᵐ[μ] H := by
      apply ae_eq_set.mpr
      refine ⟨?_, by simp [sdiff_eq_empty.mpr (subset_union_left : H ⊆ H ∪ R)]⟩
      apply measure_mono_null (t := ⋃ j, range (F.loop j) \ H) _ (measure_iUnion_null hN)
      rintro q ⟨hq | hq, hOff⟩
      · exact (hOff hq).elim
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hq
        exact mem_iUnion.mpr ⟨j, hj, hOff⟩
    exact ⟨by rwa [measure_congr hEq], hHI.arcInessential_of_ae_eq hEq⟩
  obtain ⟨hSLength, hSIness⟩ := hExpand hS hSL hSI
    (SupportedLoopFamily.variation_absolutelyContinuous_length_restrict hUS.choose_spec)
  obtain ⟨hTLength, hTIness⟩ := hExpand hT hTL hTI
    (SupportedLoopFamily.variation_absolutelyContinuous_length_restrict hUT.choose_spec)
  let FS := F.withCarrier (fun j => (hRange j).trans (subset_union_right : R ⊆ S ∪ R))
  let FT := F.withCarrier (fun j => (hRange j).trans (subset_union_right : R ⊆ T ∪ R))
  have hFS : FS.Represents U := hF
  have hFT : FT.Represents U := hF
  have hCompareS : hUS.choose.filling hSL hSI.arcInessential = FS.filling hSLength hSIness := by
    rw [← hUS.choose.filling_of_subset (subset_union_left : S ⊆ S ∪ R)
      hSL hSLength hSI.arcInessential hSIness]
    exact SupportedLoopFamily.filling_eq_of_represents
      (SupportedLoopFamily.represents_of_subset hUS.choose_spec subset_union_left) hFS _ _
  have hCompareT : hUT.choose.filling hTL hTI.arcInessential = FT.filling hTLength hTIness := by
    rw [← hUT.choose.filling_of_subset (subset_union_left : T ⊆ T ∪ R)
      hTL hTLength hTI.arcInessential hTIness]
    exact SupportedLoopFamily.filling_eq_of_represents
      (SupportedLoopFamily.represents_of_subset hUT.choose_spec subset_union_left) hFT _ _
  exact hCompareS.trans ((show FS.filling hSLength hSIness = FT.filling hTLength hTIness from rfl).trans hCompareT.symm)

end MinMax.FlatTorus
