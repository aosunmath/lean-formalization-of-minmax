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
open scoped ENNReal unitInterval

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

/-- Lifted quotient classes are fixed under the affine mass action. -/
theorem transportFinitePerimeterIndicatorClass_liftQuotientMassClass (g : G) :
    letI := A.torusMulAction
    ∀ a : FinitePerimeterQuotientIndicatorClass G basis,
      A.transportFinitePerimeterIndicatorClass g (liftQuotientMassClass a) = liftQuotientMassClass a := by
  let _ := A.torusMulAction
  intro a
  obtain ⟨f, hf⟩ := Quotient.mk''_surjective a.val
  change IndicatorFilling.project (torusOrbitArea G basis) f = a.val at hf
  let u := liftTorusOrbitFilling f
  have hU : A.transportIndicatorFilling g u = u := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [A.ae_transportDensity g 1 u.val, A.ae_affineInvariant_liftTorusOrbitFilling g f]
      with x hx h
    change (A.transportDensity g 1 u.val) x = u.val x
    rw [hx, one_mul]
    exact h
  apply FinitePerimeterIndicatorClass.ext
  change A.transportIndicatorComplementClass g (liftTorusOrbitFillingClass a.val) =
    liftTorusOrbitFillingClass a.val
  rw [← hf, liftTorusOrbitFillingClass_project, A.transportIndicatorComplementClass_project, hU]

/-- An invariant family of paths with lifted quotient endpoints descends
jointly and continuously over the parameter space. -/
theorem exists_quotientMass_descent_intervalFamily {X : Type*} [TopologicalSpace X] :
    letI := A.torusMulAction
    letI := torusIndicatorMassMetric (basis := basis)
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∀ (a : FinitePerimeterQuotientIndicatorClass G basis) (b : X → FinitePerimeterQuotientIndicatorClass G basis)
      (P : C(X × I, FinitePerimeterIndicatorClass basis)),
      (∀ x, P (x, 0) = liftQuotientMassClass a ∧ P (x, 1) = liftQuotientMassClass (b x)) →
      (∀ g : G, ∀ y, A.transportFinitePerimeterIndicatorClass g (P y) = P y) →
      ∃ p : C(X × I, FinitePerimeterQuotientIndicatorClass G basis),
        (∀ x, p (x, 0) = a ∧ p (x, 1) = b x) ∧ ∀ y, liftQuotientMassClass (p y) = P y := by
  let _ := A.torusMulAction
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  intro a b P hP hInv
  have hμ : latticeArea basis Set.univ ≠ 0 := by
    rw [latticeArea_univ]
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (signedLatticeArea_ne_zero basis))).ne'
  have hRange (y : X × I) : P y ∈ Set.range (liftQuotientMassClass (G := G) (basis := basis)) := by
    let γ : Path (liftQuotientMassClass a) (liftQuotientMassClass (b y.1)) :=
      { toContinuousMap := ⟨fun t => P (y.1, t), P.continuous.comp (continuous_const.prodMk continuous_id)⟩
        source' := (hP y.1).1
        target' := (hP y.1).2 }
    obtain ⟨q, hq, _⟩ := A.exists_quotientMass_path_of_affine_fixed_classes hμ a (b y.1) γ
      (fun g t => hInv g (y.1, t))
    exact ⟨q y.2, hq y.2⟩
  obtain ⟨q, hq⟩ := exists_continuous_quotientMassDescent_of_range P hRange
  exact ⟨q, fun x => ⟨liftQuotientMassClass_injective ((hq (x, 0)).trans (hP x).1),
    liftQuotientMassClass_injective ((hq (x, 1)).trans (hP x).2)⟩, hq⟩

end MinMax.FlatTorus.AffineTorusAction
