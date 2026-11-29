import MinMax.FlatTorus.FourierGraphMeasure
import Mathlib.Topology.Compactness.Lindelof

/-!
# Countable graph decomposition of the Fourier boundary measure

A countable subcover of the regular nodal set gives a disjoint measurable
partition. On each piece the vector measure is an oriented graph measure.
The exceptional points and the complement of the nodal set have zero
variation, so the local measures sum globally without loss of mass.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

set_option maxHeartbeats 500000 in
/-- The real Fourier boundary vector measure is a countable sum of
integer-weighted graph measures on disjoint pieces, with additive mass. -/
theorem LatticePolygon.fourierBoundaryVectorMeasure_hasSum_graphMeasures
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) (hf : f ≠ 0) :
    ∃ (J : Type) (_ : Countable J) (patch : J → LatticeGraphPatch basis)
        (piece : J → Set (Torus basis)),
      (∀ j, MeasurableSet (piece j) ∧ piece j ⊆ (patch j).neighborhood) ∧
      Pairwise (Disjoint on piece) ∧
      (∀ j a, a ∈ Icc (patch j).left (patch j).right → f.val ((patch j).curve a) = 0) ∧
      (∀ j, (P.fourierBoundaryVectorMeasure f).restrict (piece j) = (patch j).vectorMeasure.restrict (piece j)) ∧
      (∀ s, MeasurableSet s →
        HasSum (fun j => (patch j).vectorMeasure (s ∩ piece j)) (P.fourierBoundaryVectorMeasure f s)) ∧
      (∑' j, (patch j).vectorMeasure.variation (piece j)) = P.fourierPerimeterMeasure f univ := by
  classical
  obtain ⟨bad, hbad, hbadNull, hlocal⟩ := P.fourierBoundaryVectorMeasure_locally_graphMeasure_off_finite f hf
  let N : Set (Torus basis) := {x | f.val x = 0}
  let S := N \ bad
  let T := P.fourierBoundaryVectorMeasure f
  have hVar : T.variation = P.fourierPerimeterMeasure f := P.variation_fourierBoundaryVectorMeasure f
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun f.val.continuous.measurable measurable_const).diff hbad.measurableSet
  have hNull : T.variation Sᶜ = 0 := by
    rw [hVar]
    change P.fourierPerimeterMeasure f (N \ bad)ᶜ = 0
    rw [compl_sdiff]
    exact measure_union_null hbadNull (P.fourierPerimeterMeasure_nodal_compl f)
  have hMass : T.variation S = P.fourierPerimeterMeasure f univ := calc
    T.variation S = T.variation univ := by
      simpa only [hNull, add_zero] using (measure_add_measure_compl (μ := T.variation) hS)
    _ = P.fourierPerimeterMeasure f univ := congrArg (fun μ : Measure (Torus basis) => μ univ) hVar
  have hT (s : Set (Torus basis)) (hs : MeasurableSet s) : T (s ∩ S) = T s := by
    have hzero : T (s \ S) = 0 := by
      have hc : T.variation (s \ S) = 0 := measure_mono_null (sdiff_subset_compl _ _) hNull
      simpa [hc] using T.enorm_measure_le_variation (s \ S)
    have hd : Disjoint (s ∩ S) (s \ S) := (disjoint_sdiff_self_right : Disjoint S (s \ S)).mono_left inter_subset_right
    have hEq := T.of_union hd (hs.inter hS) (hs.diff hS)
    rw [inter_union_sdiff, hzero, add_zero] at hEq
    exact hEq.symm
  rcases S.eq_empty_or_nonempty with hSempty | hSnonempty
  · refine ⟨Empty, inferInstance, fun j => j.elim, fun j => j.elim, fun j => j.elim,
      fun j => j.elim, fun j => j.elim, fun j => j.elim, ?_, ?_⟩
    · intro s hs
      have hz : P.fourierBoundaryVectorMeasure f s = 0 := by simpa [hSempty] using (hT s hs).symm
      rw [hz]
      simp
    · have hz : P.fourierPerimeterMeasure f univ = 0 := by simpa [hSempty] using hMass.symm
      simp [hz]
  let _ : Nonempty S := hSnonempty.to_subtype
  have hData (x : S) := hlocal x.val x.property.2 x.property.1
  choose A hA hNodal hEq using hData
  have hcover : S ⊆ ⋃ x : S, (A x).neighborhood := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hA ⟨x, hx⟩⟩
  obtain ⟨select, hselect⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    (fun x => (A x).neighborhood) (fun x => (A x).isOpen_image) hcover
  let patch (j : ℕ) := A (select j)
  let U (j : ℕ) := (patch j).neighborhood
  let B (j : ℕ) := S ∩ U j
  let piece := disjointed B
  have hU (j : ℕ) : MeasurableSet (U j) := (patch j).isOpen_image.measurableSet
  have hPiece (j : ℕ) : MeasurableSet (piece j) := MeasurableSet.disjointed (fun j => hS.inter (hU j)) j
  have hSub (j : ℕ) : piece j ⊆ U j := (disjointed_le B j).trans inter_subset_right
  have hDisj : Pairwise (Disjoint on piece) := disjoint_disjointed B
  have hUnion : ⋃ j, piece j = S := by
    rw [iUnion_disjointed]
    change ⋃ j, S ∩ U j = S
    rw [← inter_iUnion, inter_eq_left.mpr hselect]
  have hRestrict (j : ℕ) : T.restrict (U j) = (patch j).vectorMeasure.restrict (U j) := hEq (select j)
  have hLocal (j : ℕ) : T.restrict (piece j) = (patch j).vectorMeasure.restrict (piece j) := by
    apply VectorMeasure.ext
    intro s hs
    have hE := congrArg (fun ν : VectorMeasure (Torus basis) Plane => ν (s ∩ piece j)) (hRestrict j)
    rw [VectorMeasure.restrict_apply _ (hPiece j) hs, VectorMeasure.restrict_apply _ (hPiece j) hs]
    simpa only [VectorMeasure.restrict_apply _ (hU j) (hs.inter (hPiece j)),
      inter_eq_left.mpr (inter_subset_right.trans (hSub j))] using hE
  refine ⟨ℕ, inferInstance, patch, piece, fun j => ⟨hPiece j, hSub j⟩, hDisj,
    fun j a ha => hNodal (select j) a ha, hLocal, ?_, ?_⟩
  · intro s hs
    have hsum := VectorMeasure.hasSum_of_disjoint_iUnion (v := T) (fun j => hs.inter (hPiece j))
      (hDisj.mono fun _ _ hd => hd.mono inter_subset_right inter_subset_right)
    rw [← inter_iUnion, hUnion, hT s hs] at hsum
    convert hsum using 1
    funext j
    have hE := congrArg (fun ν : VectorMeasure (Torus basis) Plane => ν (s ∩ piece j)) (hRestrict j)
    simpa only [VectorMeasure.restrict_apply _ (hU j) (hs.inter (hPiece j)),
      inter_eq_left.mpr (inter_subset_right.trans (hSub j))] using hE.symm
  · have hMassEq (j : ℕ) : (patch j).vectorMeasure.variation (piece j) = T.variation (piece j) := by
      have hR := congrArg VectorMeasure.variation (hRestrict j)
      rw [VectorMeasure.variation_restrict (hU j), VectorMeasure.variation_restrict (hU j)] at hR
      have hs := congrArg (fun μ : Measure (Torus basis) => μ (piece j)) hR
      simpa only [Measure.restrict_apply (hPiece j), inter_eq_left.mpr (hSub j)] using hs.symm
    rw [tsum_congr hMassEq, ← measure_iUnion hDisj hPiece, hUnion, hMass]

set_option maxHeartbeats 600000 in
/-- The real Fourier boundary acts on every continuous one-form by the sum of
the integer-weighted line integrals on its disjoint measurable graph pieces. -/
theorem LatticePolygon.fourierBoundaryCurrent_hasSum_graphIntegrals
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) (hf : f ≠ 0) :
    ∃ (J : Type) (_ : Countable J) (patch : J → LatticeGraphPatch basis)
        (piece : J → Set (Torus basis)),
      (∀ j, MeasurableSet (piece j) ∧ piece j ⊆ (patch j).neighborhood) ∧
      Pairwise (Disjoint on piece) ∧
      (∀ j a, a ∈ Icc (patch j).left (patch j).right → f.val ((patch j).curve a) = 0) ∧
      (∑' j, (patch j).vectorMeasure.variation (piece j)) = P.fourierPerimeterMeasure f univ ∧
      ∀ ω : ContinuousOneForm basis,
        HasSum (fun j => ∫ a in (patch j).curve ⁻¹' (piece j) ∩ Icc (patch j).left (patch j).right,
          ω ((patch j).curve a) (((patch j).multiplicity : ℝ) •
            latticeGraphVelocity basis (patch j).swapAxes (patch j).graph a)) (P.fourierBoundaryCurrent f ω) := by
  obtain ⟨J, hJ, patch, piece, hPiece, hDisj, hNodal, hLocal, hSum, hMass⟩ :=
    P.fourierBoundaryVectorMeasure_hasSum_graphMeasures f hf
  let _ : Countable J := hJ
  let U := ⋃ j, piece j
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun j => (hPiece j).1)
  have hSub (j : J) : piece j ⊆ U := subset_iUnion piece j
  let ν := P.fourierBoundaryCoordinateMeasure f
  have hRestrict (i : Fin 2) : (ν i).restrict U = ν i := by
    apply VectorMeasure.ext
    intro s hs
    rw [VectorMeasure.restrict_apply _ hU hs, P.fourierBoundaryCoordinateMeasure_apply f i (hs.inter hU),
      P.fourierBoundaryCoordinateMeasure_apply f i hs]
    have hs' := hSum (s ∩ U) (hs.inter hU)
    have heq (j : J) : (s ∩ U) ∩ piece j = s ∩ piece j := by
      rw [inter_assoc, inter_eq_right.mpr (hSub j)]
    simp only [heq] at hs'
    exact congrArg (fun w : Plane => w i) (hs'.unique (hSum s hs))
  have hCoord (i : Fin 2) (j : J) :
      (ν i).restrict (piece j) = ((patch j).coordinateMeasure i).restrict (piece j) := by
    apply VectorMeasure.ext
    intro s hs
    have ht := hs.inter (hPiece j).1
    rw [VectorMeasure.restrict_apply _ (hPiece j).1 hs, VectorMeasure.restrict_apply _ (hPiece j).1 hs,
      P.fourierBoundaryCoordinateMeasure_apply f i ht, (patch j).coordinateMeasure_apply i ht]
    have he := congrArg (fun ξ : VectorMeasure (Torus basis) Plane => ξ s i) (hLocal j)
    simpa only [VectorMeasure.restrict_apply _ (hPiece j).1 hs] using he
  refine ⟨J, hJ, patch, piece, hPiece, hDisj, hNodal, hMass, fun ω => ?_⟩
  let φ (i : Fin 2) := formComponent i ω
  let R (j : J) := (patch j).curve ⁻¹' (piece j) ∩ Icc (patch j).left (patch j).right
  let w (j : J) (a : ℝ) : Plane := ((patch j).multiplicity : ℝ) •
    latticeGraphVelocity basis (patch j).swapAxes (patch j).graph a
  let H (i : Fin 2) (j : J) (a : ℝ) : ℝ := φ i ((patch j).curve a) * w j a i
  have hTestIntegrable (i : Fin 2) : (ν i).Integrable (φ i) := by
    change Integrable (φ i) (ν i).variation
    rw [← (ν i).totalVariation_eq_variation]
    exact (φ i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRep (i : Fin 2) (j : J) :
      (∫ᵛ x in piece j, φ i x ∂<•ν i) = ∫ a in R j, H i j a := by
    change (∫ᵛ x, φ i x ∂<•(ν i).restrict (piece j)) = _
    rw [hCoord i j]
    exact (patch j).setIntegral_coordinateMeasure i (hPiece j).1 (φ i)
  have hSeries (i : Fin 2) :
      HasSum (fun j => ∫ a in R j, H i j a) (∫ᵛ x, φ i x ∂<•ν i) := by
    have hh := VectorMeasure.hasSum_setIntegral_iUnion
      (B := ((ContinuousLinearMap.lsmul ℝ ℝ).flip : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      (fun j => (hPiece j).1) hDisj (hTestIntegrable i).integrableOn
    change HasSum (fun j => ∫ᵛ x in piece j, φ i x ∂<•ν i) (∫ᵛ x, φ i x ∂<•(ν i).restrict U) at hh
    simpa only [hRep, hRestrict i] using hh
  have hInt (i : Fin 2) (j : J) : IntegrableOn (H i j) (R j) := by
    have hv : ContinuousOn (w j) (Icc (patch j).left (patch j).right) :=
      (continuousOn_latticeGraphVelocity basis (patch j).swapAxes (patch j).contDiffAt_graph).const_smul
        ((patch j).multiplicity : ℝ)
    let pr : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    have hv' : IntegrableOn (fun a => w j a i) (R j) :=
      ((pr.continuous.comp_continuousOn hv).integrableOn_compact (μ := volume) isCompact_Icc).mono_set inter_subset_right
    exact hv'.bdd_mul ((φ i).continuous.measurable.comp (patch j).measurable_curve).aestronglyMeasurable
      (.of_forall fun a => (φ i).norm_coe_le_norm ((patch j).curve a))
  have hh := (hSeries 0).add (hSeries 1)
  rw [P.fourierBoundaryCurrent_eq_coordinateIntegrals f ω, Fin.sum_univ_two]
  convert hh using 1
  funext j
  rw [← integral_add (hInt 0 j) (hInt 1 j)]
  apply integral_congr_ae
  filter_upwards with a
  have hvec : w j a = w j a 0 • coordinateVector 0 + w j a 1 • coordinateVector 1 := by
    ext i
    fin_cases i <;> simp [coordinateVector, PiLp.smul_apply, PiLp.add_apply]
  change ω ((patch j).curve a) (w j a) =
    ω ((patch j).curve a) (coordinateVector 0) * w j a 0 +
      ω ((patch j).curve a) (coordinateVector 1) * w j a 1
  conv_lhs => rw [hvec]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

end MinMax.FlatTorus
