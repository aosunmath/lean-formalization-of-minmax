import MinMax.FlatTorus.AffineDensityLocalMap
import MinMax.FlatTorus.QuotientSpectrum

/-!
# Associated polygons of invariant density fillings

An affine-invariant filling gives an invariant polygon of realized
half-labels. Its extreme frequencies are compatible with the translations.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

variable {basis : LatticeBasis} {G : Type*} [Group G] (A : AffineTorusAction G basis)

/-- The frequency action on lattice indices agrees with the real linear action on frequencies. -/
theorem linear_frequencyDirection_smul (g : G) (z : lattice basis) :
    letI := A.frequencyMulAction
    A.linear g (frequencyDirection basis (z : Plane)) = frequencyDirection basis (↑(g • z) : Plane) := by
  let := A.frequencyMulAction
  let L := A.linear g
  let δ := LinearMap.det L.toLinearMap
  apply ext_inner_right ℝ
  intro x
  obtain ⟨y, rfl⟩ := L.surjective x
  change ⟪L (frequencyDirection basis (z : Plane)), L y⟫_ℝ =
    ⟪frequencyDirection basis (δ • L (z : Plane)), L y⟫_ℝ
  have hMap : detInBasis basis (L y) (L (z : Plane)) = δ * detInBasis basis y (z : Plane) :=
    detInBasis_map_map basis L.toLinearMap y (z : Plane)
  rw [L.inner_map_map, frequencyDirection_smul, real_inner_smul_left, inner_frequencyDirection,
    inner_frequencyDirection, hMap]
  rcases det_isometry_eq_one_or_neg_one L with h | h <;> simp [δ, h]

/-- The complement of an affine-invariant indicator filling is also invariant. -/
theorem ae_affineInvariant_complement (g : G) (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ᵐ q ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ q) = f.val q) :
    ∀ᵐ q ∂latticeArea basis,
      (IndicatorFilling.complement (latticeArea basis) f).val (A.smulHomeomorph g⁻¹ q) =
        (IndicatorFilling.complement (latticeArea basis) f).val q := by
  let μ := latticeArea basis
  let one := Lp.const 1 μ (1 : ℝ)
  have hC : ∀ᵐ q ∂μ, (IndicatorFilling.complement μ f).val q = 1 - f.val q := by
    filter_upwards [Lp.coeFn_sub one f.val, Lp.coeFn_const (p := 1) (μ := μ) (1 : ℝ)] with q hq hOne
    change (one - f.val) q = _
    change one q = 1 at hOne
    rw [hq, Pi.sub_apply, hOne]
  have hmp := A.measurePreserving_flatArea_torusMulAction g⁻¹
  filter_upwards [hC, hmp.quasiMeasurePreserving.ae hC, hf] with q hq hq' hf'
  exact hq'.trans ((congrArg (1 - ·) hf').trans hq.symm)

/-- The associated polygon of an affine-invariant filling is invariant for the Fourier action. -/
noncomputable def invariantPolygon_of_density
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ g : G, ∀ᵐ q ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ q) = f.val q)
    (m : ℝ) (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) f) m ∧
        U univ = (2 : ℝ) • (z : Plane)) :
    @InvariantPolygon G basis _ A.frequencyMulAction := by
  let := A.frequencyMulAction
  refine ⟨P, fun g z hz => ?_⟩
  have hg := A.image_carrier_eq_of_affine_invariant_density g f hf m P hP
  have hL : A.linear g (z : Plane) ∈ P.carrier := by
    rw [← hg]
    exact ⟨z, hz, rfl⟩
  change LinearMap.det (A.linear g).toLinearMap • A.linear g (z : Plane) ∈ P.carrier
  rcases det_isometry_eq_one_or_neg_one (A.linear g) with h | h
  · simpa only [h, one_smul] using hL
  · simpa only [h, neg_one_smul ℝ] using P.neg_mem_carrier hL

variable [Finite G]

set_option maxHeartbeats 950000 in
/-- Every extreme frequency of a density polygon of an invariant filling
is compatible with the affine translation action. -/
theorem compatible_of_extreme_density_polygon
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ g : G, ∀ᵐ q ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ q) = f.val q)
    (W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    (S : Set (Torus basis)) (hS : MeasurableSet S)
    (hCarrier : W.variation = (μH[1] : Measure (Torus basis)).restrict S)
    (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) f)
        (W.variation.real univ) ∧ U univ = (2 : ℝ) • (z : Plane))
    (k : lattice basis) (hk : (k : Plane) ∈ P.carrier.extremePoints ℝ) :
    letI := A.frequencyMulAction
    A.frequencyPhase.Compatible k := by
  let := A.frequencyMulAction
  apply (A.compatible_iff k).mpr
  intro g hFix
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  have hEig : A.linear g (frequencyDirection basis (k : Plane)) = (1 : ℝ) • frequencyDirection basis (k : Plane) := by
    rw [A.linear_frequencyDirection_smul, hFix, one_smul]
  let μ := latticeArea basis
  let π : C(Bool, Unit) := ContinuousMap.const _ ()
  let τ (b : Bool) := !b
  let σ : C(Unit, IndicatorFilling.ComplementQuotient μ) :=
    ContinuousMap.const _ (IndicatorFilling.project μ f)
  let E : C(Bool, IndicatorFilling μ) :=
    ⟨fun b => if b then IndicatorFilling.complement μ f else f, continuous_of_discreteTopology⟩
  have hE (b : Bool) : IndicatorFilling.project μ (E b) = σ (π b) := by
    cases b
    · rfl
    · exact (IndicatorFilling.project_eq_iff μ).mpr (Or.inr rfl)
  have hComp (b : Bool) : E (τ b) = IndicatorFilling.complement μ (E b) := by
    cases b
    · rfl
    · exact (IndicatorFilling.complement_complement μ f).symm
  have hEInv (b : Bool) : ∀ᵐ q ∂μ, (E b).val (A.smulHomeomorph g⁻¹ q) = (E b).val q := by
    cases b
    · exact hf g
    · exact A.ae_affineInvariant_complement g f (hf g)
  have hPhase := (A.fixed_translation_and_reversing_sign_of_density_extreme_label π τ (fun _ => rfl)
    σ (fun _ => f) (fun _ => rfl) E hE hComp (fun _ => W) (fun _ => hW) continuous_const
    (fun _ => S) (fun _ => hS) (fun _ => hCarrier) (fun _ => P) (fun _ => hP) k (fun _ => hk)
    g ht 1 (Or.inl rfl) hEig (fun _ => hf g) hEInv).1 rfl
  have hPhase' : (detInBasis basis (k : Plane) t : AddCircle (1 : ℝ)) = 0 := by
    rcases le_or_gt 0 (signedLatticeArea basis) with hA | hA
    · have he : signedLatticeArea basis * detInBasis basis (k : Plane) t / |signedLatticeArea basis| =
          detInBasis basis (k : Plane) t := by
        rw [abs_of_nonneg hA, mul_comm, mul_div_cancel_right₀ _ (signedLatticeArea_ne_zero basis)]
      rwa [he] at hPhase
    · have he : signedLatticeArea basis * detInBasis basis (k : Plane) t / |signedLatticeArea basis| =
          -detInBasis basis (k : Plane) t := by
        rw [abs_of_neg hA, div_neg, mul_comm, mul_div_cancel_right₀ _ (signedLatticeArea_ne_zero basis)]
      rw [he, AddCircle.coe_neg] at hPhase
      exact neg_eq_zero.mp hPhase
  rw [← ht, torusPhase_coe]
  exact hPhase'

end MinMax.FlatTorus.AffineTorusAction
