import MinMax.FlatTorus.AffineInvariantFlatAttainment
import MinMax.FlatTorus.QuotientRelativeIntrinsicBoundaryMeasure

/-! # Exact intrinsic flat decompositions of relative quotient boundaries -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
variable (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem norm_transfer_completedRelativeBoundary
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.completedRelativePolyhedralBoundaries) :
    ‖A.relativePolyhedralTransferOneCompletion x.val‖ = (Fintype.card G : ℝ) * ‖x.val‖ := by
  have h := A.dist_relativePolyhedralTransferOneCompletion_eq_card_mul hEffective x.property
    A.completedRelativeBoundarySubgroup.zero_mem
  simpa only [map_zero, dist_zero_right] using h

private theorem exists_lift_eq_of_invariant_finitePerimeterFilling (v : FinitePerimeterFilling basis)
    (hv : ∀ g : G, A.transportIndicatorFilling g v.val = v.val) :
    letI := A.torusMulAction
    ∃ u : A.QuotientFinitePerimeterFilling, liftTorusOrbitFilling u.val = v.val := by
  let _ := A.torusMulAction
  have hInv (g : G) : ∀ᵐ x ∂latticeArea basis, v.val.val (A.smulHomeomorph g⁻¹ x) = v.val.val x := by
    have h := A.ae_transportDensity g 1 v.val.val
    rw [show A.transportDensity g 1 v.val.val = v.val.val from congrArg Subtype.val (hv g)] at h
    exact h.mono fun _ hx => by simpa only [one_mul] using hx.symm
  obtain ⟨u, hu, _⟩ := A.existsUnique_quotientFilling_of_ae_affineInvariant v.val hInv
  exact ⟨⟨u, by rw [hu]; exact v.property⟩, hu⟩

/-- Lifting a quotient filling multiplies its area by the group order. -/
theorem norm_lift_finitePerimeterFilling : letI := A.torusMulAction
    ∀ v : A.QuotientFinitePerimeterFilling, ‖(liftTorusOrbitFilling v.val).val‖ =
      (Fintype.card G : ℝ) * ‖v.val.val‖ := by
  let _ := A.torusMulAction
  intro v
  have hm := (Lp.aestronglyMeasurable v.val.val).smul_measure (Nat.card G : ℝ≥0∞)
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (liftTorusOrbitFilling_ae v.val),
    eLpNorm_comp_measurePreserving hm measurePreserving_torusOrbitProjection_scaled,
    eLpNorm_one_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.card_eq_fintype_card]

/-- The transfer of a relative filling boundary is the boundary of its torus lift. -/
theorem transfer_quotientRelativeFillingProjection : letI := A.torusMulAction
    ∀ v : IndicatorFilling (torusOrbitArea G basis),
      A.relativePolyhedralTransferOneCompletion (A.quotientRelativeFillingProjection hEffective v).val =
        torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ (liftTorusOrbitFilling v)) := by
  let _ := A.torusMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro v
  let e := A.relativePolyhedralBoundaryCompletionIsometry hEffective
  let x := A.quotientRelativeFillingProjection hEffective v
  have hx : e x = IndicatorFilling.project (torusOrbitArea G basis) v := e.apply_symm_apply _
  rw [← A.quotientAmbientBoundary_relativePolyhedralBoundaryCompletionIsometry hEffective x, hx]
  change torusIndicatorBoundaryInAmbientCompletion basis (liftTorusOrbitFillingClass (IndicatorFilling.project _ v)) = _
  rw [liftTorusOrbitFillingClass_project]

/-- The quotient area of a finite-perimeter filling bounds the relative
flat norm of its boundary. -/
theorem norm_quotientRelativeFillingProjection_le_area : letI := A.torusMulAction
    ∀ v : A.QuotientFinitePerimeterFilling,
      ‖(A.quotientRelativeFillingProjection hEffective v.val).val‖ ≤ ‖v.val.val‖ := by
  let _ := A.torusMulAction
  intro v
  have h := norm_torusIndicatorBoundaryInAmbientCompletion_le_area (liftTorusOrbitFilling v.val)
  rw [← A.transfer_quotientRelativeFillingProjection hEffective, A.norm_transfer_completedRelativeBoundary hEffective,
    A.norm_lift_finitePerimeterFilling v] at h
  exact (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (Fintype.card_pos (α := G)) : (0 : ℝ) < Fintype.card G)).mp h

/-- Intrinsic costs of decomposing a relative boundary into a regular carrier and
the boundary of a quotient filling, with equality imposed in the relative chain group. -/
noncomputable def quotientIntrinsicRelativeFlatCosts (x : A.completedRelativePolyhedralBoundaries) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Set ℝ :=
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  {r | ∃ (T : Set (TorusOrbit G basis)) (y : A.completedRelativePolyhedralBoundaries)
      (v : A.QuotientFinitePerimeterFilling), MeasurableSet T ∧ A.HasQuotientRegularCarrierClass T y.val ∧
      x.val = y.val + (A.quotientRelativeFillingProjection hEffective v.val).val ∧
      r = (μH[1] : Measure (TorusOrbit G basis)).real T + ‖v.val.val‖}

theorem norm_le_of_mem_quotientIntrinsicRelativeFlatCosts
    {x : A.completedRelativePolyhedralBoundaries} {r : ℝ}
    (hr : r ∈ A.quotientIntrinsicRelativeFlatCosts hEffective x) : ‖x.val‖ ≤ r := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨T, y, v, hT, hTC, he, rfl⟩ := hr
  let N : ℝ := Fintype.card G
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hY := norm_le_of_hasTorusAmbientMassBound _ ((hTC.massBound A hT).transfer A)
  have hV := norm_torusIndicatorBoundaryInAmbientCompletion_le_area (liftTorusOrbitFilling v.val)
  rw [← A.transfer_quotientRelativeFillingProjection hEffective, A.norm_lift_finitePerimeterFilling v] at hV
  apply (mul_le_mul_iff_of_pos_left hN).mp
  rw [← A.norm_transfer_completedRelativeBoundary hEffective x, he, map_add, mul_add]
  exact (norm_add_le _ _).trans (add_le_add hY hV)

/-- The intrinsic flat decomposition cost on the finite-perimeter relative
zero component attains the relative flat norm. -/
theorem norm_mem_quotientIntrinsicRelativeFlatCosts : letI := A.torusMulAction
    ∀ x : A.FinitePerimeterQuotientRelativeBoundary hEffective,
      ‖x.val.val‖ ∈ A.quotientIntrinsicRelativeFlatCosts hEffective x.val := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro x
  let J (u : IndicatorFilling (latticeArea basis)) :=
    torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ u)
  let E := A.relativePolyhedralBoundaryCompletionIsometry hEffective
  obtain ⟨f, hf⟩ := A.quotientMassClass_surjective (⟨E x.val, x.property⟩ : FinitePerimeterQuotientIndicatorClass G basis)
  let a : FinitePerimeterFilling basis := ⟨liftTorusOrbitFilling f.val, f.property⟩
  have hInv (g : G) : A.transportIndicatorFilling g a.val = a.val := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [A.ae_transportDensity g 1 a.val.val, A.ae_affineInvariant_liftTorusOrbitFilling g f.val]
      with q hT hF
    change A.transportDensity g 1 a.val.val q = a.val.val q
    rw [hT, one_mul]
    exact hF
  have hC : IndicatorFilling.project (torusOrbitArea G basis) f.val = E x.val :=
    congrArg FinitePerimeterQuotientIndicatorClass.val hf
  have hTr : A.relativePolyhedralTransferOneCompletion x.val.val = J a.val := by
    rw [← A.quotientAmbientBoundary_relativePolyhedralBoundaryCompletionIsometry hEffective, ← hC]
    change torusIndicatorBoundaryInAmbientCompletion basis
      (liftTorusOrbitFillingClass (IndicatorFilling.project _ f.val)) = _
    rw [liftTorusOrbitFillingClass_project]
  obtain ⟨e, v, he, hv, hEq, hCost⟩ := A.exists_invariantIndicatorDecomposition_eq_flatNorm a hInv
  obtain ⟨d, hd⟩ := A.exists_lift_eq_of_invariant_finitePerimeterFilling e he
  obtain ⟨u, hu⟩ := A.exists_lift_eq_of_invariant_finitePerimeterFilling v hv
  let y := A.quotientRelativeFillingProjection hEffective d.val
  let z := A.quotientRelativeFillingProjection hEffective u.val
  have hy : E y = IndicatorFilling.project (torusOrbitArea G basis) d.val := E.apply_symm_apply _
  have hyFin : torusIndicatorClassPerimeter (liftTorusOrbitFillingClass (E y)) ≠ ∞ := by
    rw [hy, liftTorusOrbitFillingClass_project, torusIndicatorClassPerimeter_project, hd]
    exact e.property
  have hY : A.relativePolyhedralTransferOneCompletion y.val = J e.val := by
    rw [A.transfer_quotientRelativeFillingProjection hEffective, hd]
  have hZ : A.relativePolyhedralTransferOneCompletion z.val = J v.val := by
    rw [A.transfer_quotientRelativeFillingProjection hEffective, hu]
  let w : A.completedRelativePolyhedralBoundaries := ⟨y.val + z.val,
    A.completedRelativeBoundarySubgroup.add_mem y.property z.property⟩
  have hW : x.val = w := by
    apply (A.isClosedEmbedding_relativePolyhedralBoundaryTransfer hEffective).injective
    change A.relativePolyhedralTransferOneCompletion x.val.val = A.relativePolyhedralTransferOneCompletion (y.val + z.val)
    rw [hTr, map_add, hY, hZ]
    exact hEq
  let r : A.FinitePerimeterQuotientRelativeBoundary hEffective := ⟨y, hyFin⟩
  obtain ⟨T, hT, hTC, hMeasure, _⟩ := A.exists_intrinsic_quotientRelativeBoundaryCarrier hEffective r
  let N : ℝ := Fintype.card G
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hLen : (μH[1] : Measure (TorusOrbit G basis)).real T = (torusAreaDensityPerimeter e.val.val).toReal / N := by
    have h := congrArg (fun μ : Measure (TorusOrbit G basis) => μ univ) hMeasure
    change A.quotientClassBoundaryMeasure (⟨E y, hyFin⟩ : FinitePerimeterQuotientIndicatorClass G basis) univ =
      ((μH[1] : Measure (TorusOrbit G basis)).restrict T) univ at h
    rw [A.quotientClassBoundaryMeasure_univ, Measure.restrict_apply_univ] at h
    change torusIndicatorClassPerimeter (liftTorusOrbitFillingClass (E y)) / (Nat.card G : ℝ≥0∞) =
      (μH[1] : Measure (TorusOrbit G basis)) T at h
    rw [hy, liftTorusOrbitFillingClass_project, torusIndicatorClassPerimeter_project, hd] at h
    rw [measureReal_def, ← h, ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.card_eq_fintype_card]
  have hArea : ‖v.val.val‖ = N * ‖u.val.val‖ := by
    rw [← hu]
    exact A.norm_lift_finitePerimeterFilling u
  have hNorm : ‖J a.val‖ = N * ‖x.val.val‖ := by
    rw [← hTr]
    exact A.norm_transfer_completedRelativeBoundary hEffective x.val
  refine ⟨T, y, u, hT, hTC, congrArg Subtype.val hW, ?_⟩
  apply (mul_left_inj' hN.ne').mp
  change ‖x.val.val‖ * N = ((μH[1] : Measure (TorusOrbit G basis)).real T + ‖u.val.val‖) * N
  rw [hLen, add_mul, div_mul_cancel₀ _ hN.ne', mul_comm ‖u.val.val‖ N, ← hArea, mul_comm ‖x.val.val‖ N, ← hNorm]
  exact hCost.symm

end MinMax.FlatTorus.AffineTorusAction
