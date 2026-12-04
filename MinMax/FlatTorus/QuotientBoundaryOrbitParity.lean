import MinMax.FlatTorus.AffineRectifiableCycleTransfer
import MinMax.FlatTorus.AffineTorusMassIsometries
import MinMax.FlatTorus.FiniteCarrierParity
import MinMax.FlatTorus.QuotientRectifiableBoundaryMeasure

/-! # Odd carriers of finite sums of affine indicator boundaries -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open scoped BigOperators ENNReal symmDiff

variable {G : Type*} [Group G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Measurable sets with the same restricted measure agree almost everywhere. -/
theorem ae_eq_of_restrict_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {S T : Set α} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : μ.restrict S = μ.restrict T) : S =ᵐ[μ] T := by
  rw [ae_eq_set]
  constructor
  · let D := S \ T
    have hD : MeasurableSet D := hS.diff hT
    have hEq := congrArg (fun ν : Measure α => ν D) h
    rw [Measure.restrict_apply hD, Measure.restrict_apply hD] at hEq
    simpa only [D, sdiff_inter_self, measure_empty,
      inter_eq_left.mpr sdiff_subset] using hEq
  · let D := T \ S
    have hD : MeasurableSet D := hT.diff hS
    have hEq := congrArg (fun ν : Measure α => ν D) h
    rw [Measure.restrict_apply hD, Measure.restrict_apply hD] at hEq
    simpa only [D, sdiff_inter_self, measure_empty,
      inter_eq_left.mpr sdiff_subset] using hEq.symm

private theorem finiteVariation_finsetSum {ι : Type*} (s : Finset ι)
    (U : ι → VectorMeasure (Torus basis) Plane)
    (hU : ∀ i ∈ s, IsFiniteMeasure (U i).variation) :
    IsFiniteMeasure (∑ i ∈ s, U i).variation := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, VectorMeasure.variation_zero]
      infer_instance
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      let _ := hU i (Finset.mem_insert_self i s)
      let _ := ih fun j hj => hU j (Finset.mem_insert_of_mem hj)
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le

private theorem vectorMeasureOneFormEval_finsetSum {ι : Type*} (s : Finset ι)
    (U : ι → VectorMeasure (Torus basis) Plane)
    (hU : ∀ i ∈ s, IsFiniteMeasure (U i).variation)
    (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (∑ i ∈ s, U i) ω =
      ∑ i ∈ s, vectorMeasureOneFormEval (U i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, vectorMeasureOneFormEval_zero]
  | insert i s hi ih =>
      let _ := hU i (Finset.mem_insert_self i s)
      have hTail (j : ι) (hj : j ∈ s) : IsFiniteMeasure (U j).variation :=
        hU j (Finset.mem_insert_of_mem hj)
      let _ := finiteVariation_finsetSum s U hTail
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        vectorMeasureOneFormEval_add _ _ ω.continuous.measurable
          ω.norm_coe_le_norm, ih hTail]

/-- A finite-perimeter indicator admits a closed rectifiable presentation of
its distributional boundary whose variation is length on its odd carrier. -/
theorem exists_rectifiableBoundary_with_oddCarrier
    (f : FinitePerimeterFilling basis) :
    ∃ R : TorusIntegerRectifiableOne basis,
      HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
      (∀ ω : SmoothTorusOneForm basis,
        areaDensityBoundary ω.val ω.property f.val.val =
          vectorMeasureOneFormEval R.toVectorMeasure ω.val) ∧
      R.toVectorMeasure.variation =
        (μH[1] : Measure (Torus basis)).restrict R.oddCarrier := by
  obtain ⟨U, hUfinite, hU⟩ :=
    (torusAreaDensityPerimeter_ne_top_iff f.val.val).mp f.property
  let _ := hUfinite
  obtain ⟨hRepresentative, _⟩ :=
    isTorusDensityRepresentative_of_indicatorBoundary f.val U hU
  obtain ⟨R, hRU, hRclosed, hRclass, _⟩ :=
    (isTorusDensityRepresentative_iff_exists_rectifiable U
      (IndicatorFilling.project (latticeArea basis) f.val)
      (U.variation.real univ)).mp hRepresentative
  have hMinimal : R.toVectorMeasure.variation.real univ ≤
      sInf {b | HasTorusAmbientMassBound R.modTwoClass b} := by
    rw [hRU, hRclass,
      sInf_torusAmbientMassBounds_indicatorBoundary f.val U hU]
  exact ⟨R, hRclosed, fun ω => (hU ω).trans (congrArg
    (fun V => vectorMeasureOneFormEval V ω.val) hRU.symm),
    R.variation_eq_restrict_oddCarrier_of_ambientMass_minimal hMinimal⟩

/-- Transporting an indicator boundary produces a rectifiable presentation
whose odd carrier is the affine image of the original odd carrier. -/
theorem exists_transport_rectifiableBoundary_with_oddCarrier
    (g : G) (f : FinitePerimeterFilling basis)
    (R : TorusIntegerRectifiableOne basis)
    (hRboundary : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property f.val.val =
        vectorMeasureOneFormEval R.toVectorMeasure ω.val)
    (hRcarrier : R.toVectorMeasure.variation =
      (μH[1] : Measure (Torus basis)).restrict R.oddCarrier) :
    ∃ S : TorusIntegerRectifiableOne basis,
      HasTorusFiniteOrientedBoundary S.toVectorMeasure 0 ∧
      (∀ ω : SmoothTorusOneForm basis,
        areaDensityBoundary ω.val ω.property
            (A.transportIndicatorFilling g f.val).val =
          vectorMeasureOneFormEval S.toVectorMeasure ω.val) ∧
      S.toVectorMeasure = LinearMap.det (A.linear g).toLinearMap •
        A.pushVectorMeasure g R.toVectorMeasure ∧
      S.oddCarrier =ᵐ[(μH[1] : Measure (Torus basis))]
        A.smulHomeomorph g '' R.oddCarrier := by
  let F : FinitePerimeterFilling basis :=
    ⟨A.transportIndicatorFilling g f.val, by
      rw [A.torusAreaDensityPerimeter_transportIndicatorFilling]
      exact f.property⟩
  obtain ⟨S, hSclosed, hSboundary, hScarrier⟩ :=
    exists_rectifiableBoundary_with_oddCarrier F
  let δ := LinearMap.det (A.linear g).toLinearMap
  have hSmeasure : S.toVectorMeasure = δ • A.pushVectorMeasure g R.toVectorMeasure := by
    apply torusVectorMeasure_ext_of_smooth_tests
    intro ω hω
    let a : SmoothTorusOneForm basis := ⟨ω, hω⟩
    calc
      vectorMeasureOneFormEval S.toVectorMeasure ω =
          areaDensityBoundary a.val a.property (A.transportIndicatorFilling g f.val).val :=
        (hSboundary a).symm
      _ = δ * areaDensityBoundary (A.pullbackSmoothOneForm g a).val
          (A.pullbackSmoothOneForm g a).property f.val.val := by
        change areaDensityBoundary a.val a.property (A.transportDensity g 1 f.val.val) = _
        rw [A.transportDensity_boundary, one_mul]
      _ = δ * vectorMeasureOneFormEval R.toVectorMeasure
          (A.pullbackSmoothOneForm g a).val := by rw [hRboundary]
      _ = vectorMeasureOneFormEval
          (δ • A.pushVectorMeasure g R.toVectorMeasure) ω := by
        rw [vectorMeasureOneFormEval_smul,
          A.vectorMeasureOneFormEval_pushVectorMeasure]
        rfl
  have hSvariation : S.toVectorMeasure.variation =
      (μH[1] : Measure (Torus basis)).restrict
        (A.smulHomeomorph g '' R.oddCarrier) := by
    rw [hSmeasure, VectorMeasure.variation_smul,
      A.variation_pushVectorMeasure, hRcarrier]
    rcases det_isometry_eq_one_or_neg_one (A.linear g) with hδ | hδ
    · simpa [δ, hδ] using
        ((A.measurePreserving_hausdorff_affine g 1).restrict_image_emb
          (A.smulHomeomorph g).measurableEmbedding R.oddCarrier).map_eq
    · simpa [δ, hδ] using
        ((A.measurePreserving_hausdorff_affine g 1).restrict_image_emb
          (A.smulHomeomorph g).measurableEmbedding R.oddCarrier).map_eq
  have hImage : MeasurableSet (A.smulHomeomorph g '' R.oddCarrier) :=
    (A.smulHomeomorph g).measurableEmbedding.measurableSet_image.mpr
      R.measurableSet_oddCarrier
  refine ⟨S, hSclosed, hSboundary, hSmeasure, ?_⟩
  exact ae_eq_of_restrict_eq (μH[1] : Measure (Torus basis))
    S.measurableSet_oddCarrier hImage (hScarrier.symm.trans hSvariation)

/-- A finite sum of rectifiable presentations has odd carrier equal almost
everywhere to the points covered by an odd number of the input carriers. -/
theorem exists_sum_rectifiableBoundary_with_parity {ι : Type*}
    (s : Finset ι) (R : ι → TorusIntegerRectifiableOne basis)
    (C : ι → Set (Torus basis))
    (hRcarrier : ∀ i, (R i).oddCarrier =ᵐ[(μH[1] : Measure (Torus basis))] C i) :
    ∃ W : TorusIntegerRectifiableOne basis,
      W.toVectorMeasure = ∑ i ∈ s, (R i).toVectorMeasure ∧
      W.oddCarrier =ᵐ[(μH[1] : Measure (Torus basis))]
        finiteParityCarrier s C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨W, hW⟩ :=
        (show (0 : VectorMeasure (Torus basis) Plane) ∈
          torusIntegerRectifiableOneMeasures basis from zero_mem _)
      have hNull : (μH[1] : Measure (Torus basis)) W.oddCarrier = 0 := by
        have hLe := W.restrict_oddCarrier_le_variation univ
        rw [Measure.restrict_apply_univ, hW, VectorMeasure.variation_zero] at hLe
        exact nonpos_iff_eq_zero.mp hLe
      exact ⟨W, by simpa using hW,
        by simpa using (ae_eq_empty.mpr hNull)⟩
  | @insert i s hi ih =>
      obtain ⟨W, hWmeasure, hWcarrier⟩ := ih
      obtain ⟨U, hUmeasure, hUcarrier, _⟩ := (R i).exists_add W
      refine ⟨U, ?_, ?_⟩
      · rw [hUmeasure, hWmeasure, Finset.sum_insert hi]
      · rw [hUcarrier, finiteParityCarrier_insert s C hi]
        exact ae_eq_set_symmDiff (hRcarrier i) hWcarrier

/-- If a finite sum of affine transports of one finite-perimeter indicator is
another indicator, then the odd carrier of the latter boundary is exactly the
odd-coverage carrier of the transported original boundary. -/
theorem exists_rectifiableBoundaries_oddCarrier_eq_finiteParity [Fintype G]
    (u f : FinitePerimeterFilling basis)
    (hSum : (∑ g : G, (A.transportIndicatorFilling g u.val).val) = f.val.val) :
    ∃ (R W : TorusIntegerRectifiableOne basis),
      HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
      HasTorusFiniteOrientedBoundary W.toVectorMeasure 0 ∧
      (∀ ω : SmoothTorusOneForm basis,
        areaDensityBoundary ω.val ω.property u.val.val =
          vectorMeasureOneFormEval R.toVectorMeasure ω.val) ∧
      (∀ ω : SmoothTorusOneForm basis,
        areaDensityBoundary ω.val ω.property f.val.val =
          vectorMeasureOneFormEval W.toVectorMeasure ω.val) ∧
      W.toVectorMeasure.variation = (μH[1] : Measure (Torus basis)).restrict W.oddCarrier ∧
      W.oddCarrier =ᵐ[(μH[1] : Measure (Torus basis))]
        finiteParityCarrier Finset.univ
          (fun g : G => A.smulHomeomorph g '' R.oddCarrier) := by
  classical
  obtain ⟨R, hRclosed, hRboundary, hRcarrier⟩ :=
    exists_rectifiableBoundary_with_oddCarrier u
  choose S hSclosed hSboundary hSmeasure hScarrier using fun g : G =>
    A.exists_transport_rectifiableBoundary_with_oddCarrier g u R
      hRboundary hRcarrier
  obtain ⟨P, hPmeasure, hPcarrier⟩ :=
    exists_sum_rectifiableBoundary_with_parity Finset.univ S
      (fun g : G => A.smulHomeomorph g '' R.oddCarrier) hScarrier
  have hPmeasure' : P.toVectorMeasure = ∑ g : G, (S g).toVectorMeasure := by
    simpa using hPmeasure
  obtain ⟨W, hWclosed, hWboundary, hWvariation⟩ :=
    exists_rectifiableBoundary_with_oddCarrier f
  have hWP : W.toVectorMeasure = P.toVectorMeasure := by
    apply torusVectorMeasure_ext_of_smooth_tests
    intro ω hω
    let a : SmoothTorusOneForm basis := ⟨ω, hω⟩
    calc
      vectorMeasureOneFormEval W.toVectorMeasure ω =
          areaDensityBoundary a.val a.property f.val.val :=
        (hWboundary a).symm
      _ = areaDensityBoundary a.val a.property
          (∑ g : G, (A.transportIndicatorFilling g u.val).val) := by rw [hSum]
      _ = ∑ g : G, areaDensityBoundary a.val a.property
          (A.transportIndicatorFilling g u.val).val := by rw [map_sum]
      _ = ∑ g : G, vectorMeasureOneFormEval (S g).toVectorMeasure ω := by
        apply Finset.sum_congr rfl
        intro g _
        exact hSboundary g a
      _ = vectorMeasureOneFormEval (∑ g : G, (S g).toVectorMeasure) ω := by
        symm
        exact vectorMeasureOneFormEval_finsetSum Finset.univ
          (fun g : G => (S g).toVectorMeasure) (fun _ _ => inferInstance) ω
      _ = vectorMeasureOneFormEval P.toVectorMeasure ω :=
        congrArg (fun V => vectorMeasureOneFormEval V ω) hPmeasure'.symm
  refine ⟨R, W, hRclosed, hWclosed, hRboundary, hWboundary, hWvariation, ?_⟩
  exact (W.oddCarrier_ae_eq_of_variation_eq P
    (congrArg VectorMeasure.variation hWP)).trans hPcarrier

end MinMax.FlatTorus.AffineTorusAction
