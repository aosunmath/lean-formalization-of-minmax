import MinMax.FlatTorus.QuotientIndicatorCompactness
import MinMax.FlatTorus.QuotientIndicatorFlatMetric
import MinMax.FlatTorus.TorusMassCompactness

/-!
# The normalized mass metric on quotient fillings

Mass distance is the boundary mass of the symmetric difference of the
lifted fillings, divided by the order of the group.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

theorem lipschitzWith_flatClass_of_torusMass :
    letI := torusIndicatorMassMetric (basis := basis)
    letI := torusIndicatorFlatMetric (basis := basis)
    LipschitzWith ⟨max 0 (torusFillingPoincareConstant basis), le_max_left _ _⟩
      (FinitePerimeterIndicatorClass.val (basis := basis)) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := torusIndicatorFlatMetric (basis := basis)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change torusIndicatorFlatDist a.val b.val ≤
    max 0 (torusFillingPoincareConstant basis) * torusIndicatorMassDist a b
  exact (torusIndicatorFlatDist_le_massDist a b).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (show 0 ≤ dist a b from dist_nonneg))

variable {G : Type*} [Group G] [Finite G] [MulAction G (Torus basis)]

/-- Quotient complement classes with finite perimeter on the covering torus. -/
@[ext]
structure FinitePerimeterQuotientIndicatorClass (G : Type*) [Group G] [Finite G]
    (basis : LatticeBasis) [MulAction G (Torus basis)] where
  val : IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)
  property : torusIndicatorClassPerimeter (liftTorusOrbitFillingClass val) ≠ ∞

/-- Pullback of a quotient class to the finite-perimeter torus model. -/
noncomputable def liftQuotientMassClass (a : FinitePerimeterQuotientIndicatorClass G basis) :
    FinitePerimeterIndicatorClass basis :=
  ⟨liftTorusOrbitFillingClass a.val, a.property⟩

theorem liftQuotientMassClass_injective :
    Injective (liftQuotientMassClass (G := G) (basis := basis)) := by
  intro a b hab
  apply FinitePerimeterQuotientIndicatorClass.ext
  exact isEmbedding_liftTorusOrbitFillingClass.injective
    (congrArg FinitePerimeterIndicatorClass.val hab)

noncomputable def quotientIndicatorMassDist
    (a b : FinitePerimeterQuotientIndicatorClass G basis) : ℝ :=
  torusIndicatorMassDist (liftQuotientMassClass a) (liftQuotientMassClass b) /
    (Nat.card G : ℝ)

/-- The metric induced by normalized lifted mass. -/
@[instance_reducible]
noncomputable def quotientIndicatorMassMetric :
    MetricSpace (FinitePerimeterQuotientIndicatorClass G basis) := by
  letI := torusIndicatorMassMetric (basis := basis)
  have hG : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  refine
    { dist := quotientIndicatorMassDist
      dist_self := ?_
      dist_comm := ?_
      dist_triangle := ?_
      eq_of_dist_eq_zero := ?_ }
  · intro a
    change dist (liftQuotientMassClass a) (liftQuotientMassClass a) / (Nat.card G : ℝ) = 0
    simp
  · intro a b
    change dist (liftQuotientMassClass a) (liftQuotientMassClass b) / (Nat.card G : ℝ) =
      dist (liftQuotientMassClass b) (liftQuotientMassClass a) / (Nat.card G : ℝ)
    rw [dist_comm]
  · intro a b c
    change dist (liftQuotientMassClass a) (liftQuotientMassClass c) / (Nat.card G : ℝ) ≤
      dist (liftQuotientMassClass a) (liftQuotientMassClass b) / (Nat.card G : ℝ) +
        dist (liftQuotientMassClass b) (liftQuotientMassClass c) / (Nat.card G : ℝ)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hG.le
  · intro a b h
    change dist (liftQuotientMassClass a) (liftQuotientMassClass b) / (Nat.card G : ℝ) = 0 at h
    exact liftQuotientMassClass_injective (dist_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hG.ne'))

/-- The normalized quotient mass distance controls the normalized flat distance. -/
theorem quotientLiftedIndicatorFlatDist_le_massDist
    (a b : FinitePerimeterQuotientIndicatorClass G basis) :
    quotientLiftedIndicatorFlatDist a.val b.val ≤
      torusFillingPoincareConstant basis * quotientIndicatorMassDist a b := by
  unfold quotientLiftedIndicatorFlatDist quotientIndicatorMassDist
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (torusIndicatorFlatDist_le_massDist (liftQuotientMassClass a) (liftQuotientMassClass b))
    (Nat.cast_nonneg _)

/-- The lift to the torus multiplies mass distances by the order of the group. -/
theorem lipschitzWith_liftQuotientMassClass :
    letI := torusIndicatorMassMetric (basis := basis)
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    LipschitzWith (Nat.card G : ℝ≥0) (liftQuotientMassClass (G := G) (basis := basis)) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  let L := liftQuotientMassClass (G := G) (basis := basis)
  have hG : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  change dist (L a) (L b) ≤ ((Nat.card G : ℝ≥0) : ℝ) *
    (dist (L a) (L b) / (Nat.card G : ℝ))
  rw [NNReal.coe_natCast, mul_comm, div_mul_cancel₀ _ hG.ne']

/-- Lifted classes form a closed subspace of the mass-metric torus model. -/
theorem isClosed_range_liftQuotientMassClass :
    letI := torusIndicatorMassMetric (basis := basis)
    IsClosed (range (liftQuotientMassClass (G := G) (basis := basis))) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := torusIndicatorFlatMetric (basis := basis)
  have hRange : range (liftQuotientMassClass (G := G) (basis := basis)) =
      FinitePerimeterIndicatorClass.val ⁻¹'
        range (liftTorusOrbitFillingClass (G := G) (basis := basis)) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.val, rfl⟩
    · rintro ⟨a, ha⟩
      have hFin : torusIndicatorClassPerimeter (liftTorusOrbitFillingClass a) ≠ ∞ :=
        ha.symm ▸ x.property
      exact ⟨⟨a, hFin⟩, FinitePerimeterIndicatorClass.ext ha⟩
  rw [hRange]
  exact isClosed_range_liftTorusOrbitFillingClass.preimage lipschitzWith_flatClass_of_torusMass.continuous

/-- Completeness of the torus mass metric transfers to the normalized
quotient mass metric. -/
theorem completeSpace_quotientIndicatorMassMetric_of_torus
    (hComplete : letI := torusIndicatorMassMetric (basis := basis)
      CompleteSpace (FinitePerimeterIndicatorClass basis)) :
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    CompleteSpace (FinitePerimeterQuotientIndicatorClass G basis) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := hComplete
  let L := liftQuotientMassClass (G := G) (basis := basis)
  have hG : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hDist (a b : FinitePerimeterQuotientIndicatorClass G basis) :
      dist a b = dist (L a) (L b) / (Nat.card G : ℝ) := rfl
  have hInv : AntilipschitzWith ⟨(Nat.card G : ℝ)⁻¹, inv_nonneg.mpr hG.le⟩ L := by
    apply AntilipschitzWith.of_le_mul_dist
    intro a b
    rw [hDist]
    exact (div_eq_inv_mul _ _).le
  exact (hInv.isUniformInducing lipschitzWith_liftQuotientMassClass.uniformContinuous).completeSpace
    isClosed_range_liftQuotientMassClass.isComplete

/-- The normalized quotient mass metric is complete. -/
theorem completeSpace_quotientIndicatorMassMetric :
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    CompleteSpace (FinitePerimeterQuotientIndicatorClass G basis) :=
  completeSpace_quotientIndicatorMassMetric_of_torus completeSpace_torusIndicatorMassMetric

end MinMax.FlatTorus
