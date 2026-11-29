import MinMax.FlatTorus.AffineDensityPhase
import MinMax.FlatTorus.AffineDensitySymmetry
import MinMax.FlatTorus.TorusDensityCircleMap

/-!
# Fixed and reversing affine symmetries of a density stratum

A common extreme label supplies the compact representative space.
An affine shift acts continuously on its fibers and acts on the real
area cocycle by the frequency eigenvalue.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

variable {basis : LatticeBasis} {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

private theorem areaExp_neg_eq_inv (x : ℝ) : areaExp (-x) = (areaExp x)⁻¹ := by
  simp only [areaExp, mul_neg, Circle.exp_neg]

set_option maxHeartbeats 2000000 in
/-- A fixed frequency has trivial translation phase, and a reversed
frequency gives an odd sign map on the invariant filling cover. -/
theorem fixed_translation_and_reversing_sign_of_density_extreme_label
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Nonempty Z]
    (π : C(Z, X)) (τ : Z → Z) (hτ : ∀ z, π (τ z) = π z)
    (σ : C(X, IndicatorFilling.ComplementQuotient (latticeArea basis)))
    (f : X → IndicatorFilling (latticeArea basis))
    (hσ : ∀ x, IndicatorFilling.project (latticeArea basis) (f x) = σ x)
    (E : C(Z, IndicatorFilling (latticeArea basis)))
    (hE : ∀ z, IndicatorFilling.project (latticeArea basis) (E z) = σ (π z))
    (hComp : ∀ z, E (τ z) = IndicatorFilling.complement (latticeArea basis) (E z))
    (W : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (W x).variation]
    (hW : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (W x) ω.val)
    (hm : Continuous fun x => (W x).variation.real univ)
    (S : X → Set (Torus basis)) (hS : ∀ x, MeasurableSet (S x))
    (hCarrier : ∀ x, (W x).variation = (μH[1] : Measure (Torus basis)).restrict (S x))
    (P : X → LatticePolygon basis)
    (hP : ∀ x k, k ∈ (P x).generators ↔ ∃ V : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative V (IndicatorFilling.project (latticeArea basis) (f x))
        ((W x).variation.real univ) ∧ V univ = (2 : ℝ) • (k : Plane))
    (k : lattice basis) (hk : ∀ x, (k : Plane) ∈ (P x).carrier.extremePoints ℝ)
    (g : G) {t : Plane} (ht : (t : Torus basis) = A.translation g)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hEig : A.linear g (frequencyDirection basis (k : Plane)) = s • frequencyDirection basis (k : Plane))
    (hfInv : ∀ x, ∀ᵐ q ∂latticeArea basis, (f x).val (A.smulHomeomorph g⁻¹ q) = (f x).val q)
    (hEInv : ∀ z, ∀ᵐ q ∂latticeArea basis, (E z).val (A.smulHomeomorph g⁻¹ q) = (E z).val q) :
    let a := signedLatticeArea basis * detInBasis basis (k : Plane) t / |signedLatticeArea basis|
    (s = 1 → (a : AddCircle (1 : ℝ)) = 0) ∧
    (s = -1 → ∃ ψ : C(Z, ℝ), (∀ z, ‖ψ z‖ = 1) ∧ ∀ z, ψ (τ z) = -ψ z) := by
  intro a
  have hRealized (x : X) : ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (σ x) ((W x).variation.real univ) ∧
        U univ = (2 : ℝ) • (k : Plane) := by
    obtain ⟨l, hl, he⟩ := (P x).exists_generator_of_mem_extremePoints (hk x)
    have hk' : k ∈ (P x).generators := Subtype.ext he ▸ hl
    rw [← hσ x]
    exact (hP x k).mp hk'
  obtain ⟨Y, topY, hCY, hT2Y, hMY, p, U, hSurj, hUσ, hLabel, hEval, hInj, hEndo⟩ :=
    exists_compact_torusDensityRepresentativeResolution_with_endomorphisms σ f hσ W hW hm k hRealized
  let := topY
  let := hCY
  let := hT2Y
  let := hMY
  have hU (y : Y) : IsTorusDensityRepresentative (U y)
      (IndicatorFilling.project (latticeArea basis) (f (p y))) ((W (p y)).variation.real univ) :=
    (hσ (p y)).symm ▸ hUσ y
  let _ : ∀ y, IsFiniteMeasure (U y).variation := fun y => (hU y).finiteVariation
  let B (y : Y) := A.signedPushVectorMeasure g s (U y)
  have hB (y : Y) : IsTorusDensityRepresentative (B y) (σ (p y)) ((W (p y)).variation.real univ) :=
    hσ (p y) ▸ A.isTorusDensityRepresentative_signedPushVectorMeasure g s hs (f (p y))
      (hfInv (p y)) (hU y)
  have hBL (y : Y) : B y univ = (2 : ℝ) • (k : Plane) :=
    A.signedPushVectorMeasure_univ_of_frequency_eigenvalue g s hs k hEig (U y) (hLabel y)
  have hBE (ω : ContinuousOneForm basis) : Continuous fun y => vectorMeasureOneFormEval (B y) ω := by
    have he (y : Y) : vectorMeasureOneFormEval (B y) ω =
        (s * LinearMap.det (A.linear g).toLinearMap) *
          vectorMeasureOneFormEval (U y) (A.pullbackOneForm g ω) := by
      rw [show B y = A.signedPushVectorMeasure g s (U y) from rfl, A.signedPushVectorMeasure_eq,
        vectorMeasureOneFormEval_smul, A.vectorMeasureOneFormEval_pushVectorMeasure]
    simp_rw [he]
    exact (hEval (A.pullbackOneForm g ω)).const_mul _
  obtain ⟨T, hT, hTU⟩ := hEndo B hB hBL hBE
  have hE' (z : Z) : IndicatorFilling.project (latticeArea basis) (E z) =
      IndicatorFilling.project (latticeArea basis) (f (π z)) := (hE z).trans (hσ _).symm
  obtain ⟨D, hArea, hPhase⟩ := exists_torusRepresentativeAreaPhase_of_extreme_label_with_formulas
    p π τ hτ f E hE' hComp W hW hm S hS hCarrier P hP k hk U hU hLabel (fun ω => hEval ω.val)
  have hPair (y : FiberPair p) : ∃ H : Set (Torus basis), MeasurableSet H ∧
      (μH[1] : Measure (Torus basis)) H < ∞ ∧ MeasuredArcInessential H ∧
      ∃ L : SupportedLoopFamily H, L.Represents ((1 / 2 : ℝ) • (U y.val.1 - U y.val.2)) := by
    let x := p y.val.1
    let R : Fin 2 → VectorMeasure (Torus basis) Plane := ![U y.val.1, U y.val.2]
    have hR (j : Fin 2) : IsTorusDensityRepresentative (R j)
        (IndicatorFilling.project (latticeArea basis) (f x)) ((W x).variation.real univ) := by
      fin_cases j
      · exact hU y.val.1
      · change IsTorusDensityRepresentative (U y.val.2)
          (IndicatorFilling.project (latticeArea basis) (f (p y.val.1))) ((W (p y.val.1)).variation.real univ)
        rw [y.property]
        exact hU y.val.2
    have hRL (j : Fin 2) : R j univ = (2 : ℝ) • (k : Plane) := by
      fin_cases j
      · exact hLabel y.val.1
      · exact hLabel y.val.2
    obtain ⟨H, hHM, hHL, hHI, hD⟩ := exists_common_inessentialCarrier_of_extreme_halfDifferences
      (f x) (W x) (hW x) (hS x) (hCarrier x) (P x) (hP x) k (hk x) (by decide) R hR hRL
    obtain ⟨L, hL, _⟩ := hD 0 1
    exact ⟨H, hHM, hHL, hHI, L, hL⟩
  have hCoc := A.cocycle_signedPushVectorMeasure p D.cocycle D.isCocycle U g s hs T hT hTU hPair hArea
  obtain ⟨b, hb, _, hbR⟩ := exists_integralDensity_latticeReference_sub_straight k
  let r := (∫ q, b q ∂latticeArea basis) / |signedLatticeArea basis|
  have hPhaseRaw (y : Y) (z : Z) (hy : p y = π z) :
      D.phase ⟨(T y, z), (hT y).trans hy⟩ =
        areaExp (-a + (s - 1) * r) * if s = 1 then D.phase ⟨(y, z), hy⟩
          else (D.phase ⟨(y, z), hy⟩)⁻¹ := by
    have hParity (w : Y) (hw : p w = π z) :
        HasTorusDensityParity (U w) (IndicatorFilling.project (latticeArea basis) (E z)) := by
      rw [hE' z, ← hw]
      exact (hU w).parity
    obtain ⟨u, hu, huP⟩ := exists_hasTorusRelativeDensity_of_chosenFilling (E z) (hParity y hy)
    obtain ⟨v, hv, hvP⟩ := exists_hasTorusRelativeDensity_of_chosenFilling (E z)
      (hParity (T y) ((hT y).trans hy))
    have hFormula := A.torusAreaHalfPhase_affine_linear_reference g ht k s hs hEig
      (E z) (hEInv z) (U y) (U (T y))
      ((hTU y).trans (A.signedPushVectorMeasure_eq g s _))
      (hLabel y) (hLabel (T y)) hu hv huP hvP hb
      (fun ω => hbR ω.val ω.property)
    rw [hPhase ⟨(y, z), hy⟩ u hu huP, hPhase ⟨(T y, z), (hT y).trans hy⟩ v hv hvP]
    rw [hFormula]
    congr 1
    rcases hs with h | h
    · rw [h, ite_eq_left rfl, one_mul, torusAreaHalfPhase_eq_areaExp]
    · rw [h, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1), neg_one_mul, areaExp_neg_eq_inv,
        torusAreaHalfPhase_eq_areaExp]
  constructor
  · intro hs₁
    have hPiter (n : ℕ) (y : Y) : p (T^[n] y) = p y := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', hT, ih]
    have hUiter (n : ℕ) (y : Y) :
        U (T^[n] y) = (A.signedPushVectorMeasure g s)^[n] (U y) := by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hTU]
          change A.signedPushVectorMeasure g s (U (T^[n] y)) = _
          rw [ih]
    let N := 2 * orderOf g
    have hN : N ≠ 0 := Nat.mul_ne_zero (by decide) (orderOf_pos g).ne'
    have hPeriod (y : Y) : T^[N] y = y := by
      apply hInj
      exact Prod.ext (hPiter N y) ((hUiter N y).trans
        (A.iterate_signedPushVectorMeasure_period g s hs (orderOf g) (pow_orderOf_eq_one g) (U y)))
    let z : Z := Classical.choice ‹Nonempty Z›
    obtain ⟨y, hy⟩ := hSurj (π z)
    apply D.translation_phase_eq_zero_of_fixing_symmetry T hT a _ _ y z hy N hN (hPeriod y)
    · intro u v huv
      exact by simpa only [hs₁, one_mul] using hCoc u v huv
    · intro u z hu
      have h := hPhaseRaw u z hu
      rw [hs₁, sub_self, zero_mul, add_zero, ite_eq_left rfl] at h
      exact h
  · intro hs₁
    apply D.exists_odd_sign_map_of_reversing_symmetry hSurj T hT (a + 2 * r)
    · intro u v huv
      simpa only [hs₁, neg_one_mul] using hCoc u v huv
    · intro u z hu
      have h := hPhaseRaw u z hu
      rw [hs₁, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)] at h
      rw [h]
      congr 2
      ring

end MinMax.FlatTorus.AffineTorusAction
