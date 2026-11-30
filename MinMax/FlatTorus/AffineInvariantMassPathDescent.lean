import MinMax.FlatTorus.AffineTorusMassIsometries
import MinMax.FlatTorus.MassContinuousSweepoutLowerBounds
import MinMax.FlatTorus.QuotientFillingDescent
import MinMax.FlatTorus.QuotientMassDescent
import MinMax.VolumeSpectrum.InvariantCoverPathLift

/-!
# Descent of an affine-invariant path of torus classes

An invariant class can have its two orientations exchanged by a group
element. A path starting at a genuinely invariant filling retains that
property because its continuous orientation lift is unique.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory
open scoped unitInterval

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 900000 in
/-- An upstairs mass path fixed as a class by every affine symmetry
descends when its endpoints are lifted quotient classes. -/
theorem exists_quotientMass_path_of_affine_fixed_classes_of_transport
    (hμ : latticeArea basis Set.univ ≠ 0)
    (T : G → C(IndicatorFilling (latticeArea basis), IndicatorFilling (latticeArea basis)))
    (hT : ∀ g f, ∀ᵐ x ∂latticeArea basis, (T g f).val x = f.val (A.smulHomeomorph g⁻¹ x)) :
    letI := A.torusMulAction
    letI := torusIndicatorMassMetric (basis := basis)
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∀ (a b : FinitePerimeterQuotientIndicatorClass G basis)
      (γ : Path (liftQuotientMassClass a) (liftQuotientMassClass b)),
      (∀ g : G, ∀ t : I, ∀ f : IndicatorFilling (latticeArea basis),
        IndicatorFilling.project (latticeArea basis) f = (γ t).val →
        ∃ f' : IndicatorFilling (latticeArea basis),
          (∀ᵐ x ∂latticeArea basis, f'.val x = f.val (A.smulHomeomorph g⁻¹ x)) ∧
          IndicatorFilling.project (latticeArea basis) f' = (γ t).val) →
      ∃ p : Path a b, (∀ t, liftQuotientMassClass (p t) = γ t) ∧
        ∀ s t, dist (p s) (p t) = dist (γ s) (γ t) / (Nat.card G : ℝ) := by
  classical
  let _ := A.torusMulAction
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  intro a b γ hFixed
  let μ := latticeArea basis
  let π := IndicatorFilling.project μ
  let γFlat := γ.map (torusMassClassToFlat (basis := basis)).continuous
  obtain ⟨f₀, hf₀⟩ := Quotient.mk''_surjective a.val
  change IndicatorFilling.project (torusOrbitArea G basis) f₀ = a.val at hf₀
  let e := liftTorusOrbitFilling f₀
  have he : (liftQuotientMassClass a).val = π e := by
    change liftTorusOrbitFillingClass a.val = π e
    rw [← hf₀]
    rfl
  have hSource (g : G) : T g e = e := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hT g e, A.ae_affineInvariant_liftTorusOrbitFilling g f₀] with x h hInv
    exact h.trans hInv
  have hProj (g : G) (t : I) (f : IndicatorFilling μ) (hf : π f = γFlat t) : π (T g f) = γFlat t := by
    obtain ⟨f', hA, hP⟩ := hFixed g t f hf
    have he : T g f = f' := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [hT g f, hA] with x h h'
      exact h.trans h'.symm
    rw [he]
    exact hP
  obtain ⟨F, _, hLift, hInv⟩ := exists_coverPath_lift_in_fixed_locus
    (IndicatorFilling.isAddQuotientCoveringMap_project μ hμ).isCoveringMap γFlat e he T hProj hSource
  have hRange (t : I) : γ t ∈ Set.range (liftQuotientMassClass (G := G) (basis := basis)) := by
    have hF (g : G) : ∀ᵐ x ∂μ, (F t).val (A.smulHomeomorph g⁻¹ x) = (F t).val x := by
      have h := hT g (F t)
      rw [hInv g t] at h
      filter_upwards [h] with x hx
      exact hx.symm
    obtain ⟨q, hq, _⟩ := A.existsUnique_quotientFilling_of_ae_affineInvariant (F t) hF
    let z := IndicatorFilling.project (torusOrbitArea G basis) q
    have hz : liftTorusOrbitFillingClass z = (γ t).val := by
      change π (liftTorusOrbitFilling q) = _
      rw [hq]
      exact hLift t
    let q' : FinitePerimeterQuotientIndicatorClass G basis := ⟨z, by rw [hz]; exact (γ t).property⟩
    exact ⟨q', FinitePerimeterIndicatorClass.ext hz⟩
  exact exists_quotientMass_path_of_lifted_path_in_range a b γ hRange

/-- A path of affine-fixed mass classes with lifted quotient endpoints descends,
with mass distances divided by the group order. -/
theorem exists_quotientMass_path_of_affine_fixed_classes
    (hμ : latticeArea basis Set.univ ≠ 0) :
    letI := A.torusMulAction
    letI := torusIndicatorMassMetric (basis := basis)
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∀ (a b : FinitePerimeterQuotientIndicatorClass G basis)
      (γ : Path (liftQuotientMassClass a) (liftQuotientMassClass b)),
      (∀ g : G, ∀ t : I, A.transportFinitePerimeterIndicatorClass g (γ t) = γ t) →
      ∃ p : Path a b, (∀ t, liftQuotientMassClass (p t) = γ t) ∧
        ∀ s t, dist (p s) (p t) = dist (γ s) (γ t) / (Nat.card G : ℝ) := by
  let _ := A.torusMulAction
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  intro a b γ hFixed
  let T (g : G) : C(IndicatorFilling (latticeArea basis), IndicatorFilling (latticeArea basis)) :=
    ⟨A.transportIndicatorFilling g, by
      have hIso := Lp.isometry_compMeasurePreserving (E := ℝ) (p := 1)
        (f := (A.smulHomeomorph g⁻¹ : Torus basis → Torus basis))
        (A.measurePreserving_flatArea_torusMulAction g⁻¹)
      apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
      intro f₁ f₂
      rw [NNReal.coe_one, one_mul]
      change dist (A.transportDensity g 1 f₁.val) (A.transportDensity g 1 f₂.val) ≤ dist f₁.val f₂.val
      simpa only [transportDensity, one_smul] using (hIso.dist_eq f₁.val f₂.val).le⟩
  have hT (g : G) (f : IndicatorFilling (latticeArea basis)) :
      ∀ᵐ x ∂latticeArea basis, (T g f).val x = f.val (A.smulHomeomorph g⁻¹ x) := by
    filter_upwards [A.ae_transportDensity g 1 f.val] with x hx
    simpa only [T, ContinuousMap.coe_mk, transportIndicatorFilling_val, one_mul] using hx
  refine A.exists_quotientMass_path_of_affine_fixed_classes_of_transport hμ T hT a b γ ?_
  intro g t f hf
  refine ⟨A.transportIndicatorFilling g f, hT g f, ?_⟩
  rw [← A.transportIndicatorComplementClass_project, hf]
  exact congrArg FinitePerimeterIndicatorClass.val (hFixed g t)

end MinMax.FlatTorus.AffineTorusAction
