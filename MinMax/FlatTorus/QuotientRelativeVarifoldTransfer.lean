import MinMax.FlatTorus.QuotientRelativeIntrinsicCycleMeasure
import MinMax.FlatTorus.TorusAmbientCycleVarifold

/-! # Flat and varifold continuity of affine quotient transfer -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set Topology UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The relaxed mass of a relative cycle scales by the degree under transfer. -/
theorem sInf_ambientMassBounds_relativeCycleTransfer
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles)
    {B : ℝ} (hB : A.HasRelativePolyhedralMassBound x B) :
    sInf {b | HasTorusAmbientMassBound (A.relativePolyhedralTransferOneCompletion x) b} =
      (Fintype.card G : ℝ) * sInf {b | A.HasRelativePolyhedralMassBound x b} := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨T, R, _, _, _, hClass, hMin, hRM, hMass⟩ :=
    A.exists_intrinsic_quotientRelativeCycleCarrier hEffective x hx (hB.transfer A)
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hCosts : {b | A.HasRelativePolyhedralMassBound x b} =
      Ici ((μH[1] : Measure (TorusOrbit G basis)).real T) := Set.ext hMass
  have hLen : (μH[1] : Measure (TorusOrbit G basis)).real T =
      R.toVectorMeasure.variation.real univ / (Fintype.card G : ℝ) := by
    have h := congrArg (fun μ : Measure (TorusOrbit G basis) => μ univ) hRM
    rw [A.normalizedOrbitMeasure_apply _ _ MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] at h
    rw [measureReal_def, ← h, ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.card_eq_fintype_card]
    rfl
  rw [hClass] at hMin
  rw [← hMin, hCosts, csInf_Ici, hLen, mul_comm, div_mul_cancel₀ _ hN.ne']

/-- The torus transfer of a finite-mass relative cycle, with its endpoint
and mass properties. -/
noncomputable def relativeCycleTransferFiniteMass
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles)
    (hMass : ∃ B, A.HasRelativePolyhedralMassBound x B) : TorusFiniteMassAmbientCycle basis := by
  refine ⟨A.relativePolyhedralTransferOneCompletion x,
    A.torusAmbientEndpoint_relativePolyhedralTransferOneCompletion_eq_zero x hx, ?_⟩
  obtain ⟨B, hB⟩ := hMass
  exact ⟨(Fintype.card G : ℝ) * B, hB.transfer A⟩

/-- Relative flat continuity and continuity of relative masses give
continuity of the torus transfer in the flat and varifold topology. -/
theorem continuous_relativeCycleTransfer_flatVarifold
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    {X : Type*} [TopologicalSpace X] [SequentialSpace X]
    (x : X → Completion A.RelativePolyhedralOneChains) (hx : ∀ p, x p ∈ A.completedRelativeCycles)
    (hFinite : ∀ p, ∃ B, A.HasRelativePolyhedralMassBound (x p) B)
    (hFlat : Continuous x)
    (hMass : Continuous fun p => sInf {b | A.HasRelativePolyhedralMassBound (x p) b}) :
    Continuous fun p => ((A.relativeCycleTransferFiniteMass (x p) (hx p) (hFinite p)).val,
      (A.relativeCycleTransferFiniteMass (x p) (hx p) (hFinite p)).varifold) := by
  let K := A.relativePolyhedralTransferOneCompletion
  have hTransfer (p : X) : sInf {b | HasTorusAmbientMassBound (K (x p)) b} =
      (Fintype.card G : ℝ) * sInf {b | A.HasRelativePolyhedralMassBound (x p) b} := by
    obtain ⟨B, hB⟩ := hFinite p
    exact A.sInf_ambientMassBounds_relativeCycleTransfer hEffective (x p) (hx p) hB
  have hT := K.continuous.comp hFlat
  have hMassT : Continuous (fun p => sInf {b | HasTorusAmbientMassBound (K (x p)) b}) := by
    simp only [hTransfer]
    exact continuous_const.mul hMass
  apply SeqContinuous.continuous
  intro u p hp
  apply (tendsto_torusCycle_flatVarifold_iff_flat_and_mass
    (fun n => A.relativeCycleTransferFiniteMass (x (u n)) (hx (u n)) (hFinite (u n)))
    (A.relativeCycleTransferFiniteMass (x p) (hx p) (hFinite p))).mpr
  exact ⟨(hT.tendsto p).comp hp, (hMassT.tendsto p).comp hp⟩

end MinMax.FlatTorus.AffineTorusAction
