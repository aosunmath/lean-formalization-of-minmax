import MinMax.FlatTorus.CanonicalLoopFilling
import MinMax.FlatTorus.TorusBVCompactness
import MinMax.VolumeSpectrum.VectorMeasureSeries

/-!
# Fillings of countable loop families

Summing the projected fillings of a summable family gives an integer
density with the sharp bound in terms of the sum of the lengths. On a
common arc-inessential set it depends only on the sum of the vector measures.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set unitInterval
open scoped ENNReal NNReal Topology

/-- A convergent `L¹` sum of integer-valued densities has integer values. -/
theorem ae_integer_of_hasSum_L1 {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    {v : J → Lp ℝ 1 μ} {u : Lp ℝ 1 μ} (hv : ∀ j, ∀ᵐ q ∂μ, ∃ k : ℤ, v j q = k)
    (hSum : HasSum v u) : ∀ᵐ q ∂μ, ∃ k : ℤ, u q = k := by
  let S := {w : Lp ℝ 1 μ | ∀ᵐ q ∂μ, ∃ k : ℤ, w q = k}
  have hS : IsClosed S := by
    convert isClosed_ae_mem_of_closed μ Real.isClosed_range_intCast using 1
    ext w
    simp only [S, mem_ofPred_eq, mem_range, eq_comm]
  change u ∈ S
  apply hS.mem_of_tendsto hSum
  refine Eventually.of_forall fun s => ?_
  change ∀ᵐ q ∂μ, ∃ k : ℤ, (∑ j ∈ s, v j) q = k
  have hTerm : ∀ᵐ q ∂μ, ∀ j, ∃ k : ℤ, v j q = k := ae_all_iff.mpr hv
  filter_upwards [hTerm, Lp.coeFn_finsetSum s v] with q hq he
  choose k hk using hq
  refine ⟨∑ j ∈ s, k j, ?_⟩
  change (∑ j ∈ s, v j) q = _ at he
  rw [he]
  simp only [Finset.sum_apply, hk, Int.cast_sum]

/-- A countable family of oriented simple Lipschitz loops on a common
support, with summable lengths. -/
structure SupportedLoopFamily {basis : LatticeBasis} (H : Set (Torus basis)) where
  Index : Type
  countable : Countable Index
  base : Index → Torus basis
  loop : ∀ j, Path (base j) (base j)
  lipschitzBound : Index → ℝ≥0
  lipschitz : ∀ j, LipschitzWith (lipschitzBound j) (loop j)
  simple : ∀ j, InjOn (loop j) {t : I | 0 < t.val ∧ t.val < 1}
  supported : ∀ j, range (loop j) ⊆ H
  summableLength : Summable fun j => (eVariationOn (loop j) univ).toReal

namespace SupportedLoopFamily

attribute [instance] countable

variable {basis : LatticeBasis} {H : Set (Torus basis)}

/-- The length of the indicated loop. -/
noncomputable def length (D : SupportedLoopFamily H) (j : D.Index) : ℝ :=
  (eVariationOn (D.loop j) univ).toReal

theorem length_nonneg (D : SupportedLoopFamily H) (j : D.Index) : 0 ≤ D.length j := ENNReal.toReal_nonneg

/-- The sum of the component lengths. -/
noncomputable def totalLength (D : SupportedLoopFamily H) : ℝ := ∑' j, D.length j

theorem length_le_totalLength (D : SupportedLoopFamily H) (j : D.Index) : D.length j ≤ D.totalLength := by
  classical
  have h : Summable D.length := D.summableLength
  simpa only [Finset.sum_singleton, totalLength] using h.sum_le_tsum {j} (fun i _ => D.length_nonneg i)

noncomputable def initialLift (D : SupportedLoopFamily H) (j : D.Index) : Plane :=
  (QuotientAddGroup.mk_surjective (D.base j)).choose

theorem initialLift_coe (D : SupportedLoopFamily H) (j : D.Index) :
    (D.initialLift j : Torus basis) = D.base j := (QuotientAddGroup.mk_surjective (D.base j)).choose_spec

/-- The vector measure of a component loop. -/
noncomputable def loopMeasure (D : SupportedLoopFamily H) (j : D.Index) : VectorMeasure (Torus basis) Plane :=
  torusPathVectorMeasure (D.initialLift j) (D.loop j) (D.initialLift_coe j)

/-- The family represents a vector measure when its component measures
converge to it on every Borel set. -/
def Represents (D : SupportedLoopFamily H) (U : VectorMeasure (Torus basis) Plane) : Prop :=
  ∀ s, MeasurableSet s → HasSum (fun j => D.loopMeasure j s) (U s)

theorem closedLift (D : SupportedLoopFamily H) (hH : (μH[1] : Measure (Torus basis)) H < ∞)
    (hI : ArcInessential H) (j : D.Index) :
    liftTorusPath basis (D.initialLift j) (D.loop j) (D.initialLift_coe j) 0 =
      liftTorusPath basis (D.initialLift j) (D.loop j) (D.initialLift_coe j) 1 :=
  liftTorusPath_closed_of_supportedArcPath hH hI (D.initialLift j) (D.loop j) (D.initialLift_coe j)
    (.arc (D.lipschitz j) (D.simple j) (D.supported j))

/-- The canonical projected filling of a component loop. -/
noncomputable def fillingTerm (D : SupportedLoopFamily H) (hH : (μH[1] : Measure (Torus basis)) H < ∞)
    (hI : ArcInessential H) (j : D.Index) : Lp ℝ 1 (latticeArea basis) :=
  projectedLoopFilling (D.initialLift j) (D.loop j) (D.initialLift_coe j) (D.lipschitz j) (D.closedLift hH hI j)

theorem fillingTerm_spec (D : SupportedLoopFamily H) (hH : (μH[1] : Measure (Torus basis)) H < ∞)
    (hI : ArcInessential H) (j : D.Index) :
    let v := D.fillingTerm hH hI j
    (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, v q = k) ∧
    ‖v‖ ≤ (D.length j)^2 / (4 * Real.pi) ∧
    ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      (∫ q, v q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
        vectorMeasureOneFormEval (D.loopMeasure j) ω :=
  projectedLoopFilling_spec (D.initialLift j) (D.loop j) (D.initialLift_coe j) (D.lipschitz j) (D.closedLift hH hI j)

theorem summable_sq_length (D : SupportedLoopFamily H) : Summable fun j => (D.length j)^2 := by
  simpa only [Int.cast_one, abs_one, one_mul] using
    summable_abs_mul_sq_of_integer_weights D.length_nonneg (fun _ => (1 : ℤ))
      (by simpa only [length, Int.cast_one, abs_one, one_mul] using D.summableLength)

theorem summable_norm_fillingTerm (D : SupportedLoopFamily H)
    (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H) :
    Summable fun j => ‖D.fillingTerm hH hI j‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (D.fillingTerm_spec hH hI j).2.1)
    (D.summable_sq_length.div_const (4 * Real.pi))

/-- The filling obtained by adding the projected densities of the loops. -/
noncomputable def filling (D : SupportedLoopFamily H) (hH : (μH[1] : Measure (Torus basis)) H < ∞)
    (hI : ArcInessential H) : Lp ℝ 1 (latticeArea basis) := ∑' j, D.fillingTerm hH hI j

theorem hasSum_filling (D : SupportedLoopFamily H) (hH : (μH[1] : Measure (Torus basis)) H < ∞)
    (hI : ArcInessential H) : HasSum (D.fillingTerm hH hI) (D.filling hH hI) :=
  (Summable.of_norm (D.summable_norm_fillingTerm hH hI)).hasSum

theorem norm_tsum_le_of_component_filling_bounds {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (D : SupportedLoopFamily H) (u : D.Index → E) (hu : ∀ j, ‖u j‖ ≤ (D.length j)^2 / (4 * Real.pi)) :
    ‖∑' j, u j‖ ≤ D.totalLength^2 / (4 * Real.pi) := by
  have hs : Summable D.length := D.summableLength
  have hn : Summable fun j => ‖u j‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu (D.summable_sq_length.div_const (4 * Real.pi))
  calc
    _ ≤ ∑' j, ‖u j‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' j, (D.length j)^2 / (4 * Real.pi) := hn.tsum_le_tsum hu (D.summable_sq_length.div_const _)
    _ = (∑' j, (D.length j)^2) / (4 * Real.pi) := tsum_div_const
    _ ≤ D.totalLength^2 / (4 * Real.pi) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ∑' j, D.totalLength * D.length j := D.summable_sq_length.tsum_le_tsum
          (fun j => by rw [pow_two]; exact mul_le_mul_of_nonneg_right (D.length_le_totalLength j) (D.length_nonneg j))
          (hs.mul_left _)
        _ = _ := by rw [hs.tsum_mul_left, ← totalLength, pow_two]

theorem norm_filling_le (D : SupportedLoopFamily H) (hH : (μH[1] : Measure (Torus basis)) H < ∞)
    (hI : ArcInessential H) : ‖D.filling hH hI‖ ≤ D.totalLength^2 / (4 * Real.pi) :=
  D.norm_tsum_le_of_component_filling_bounds _ (fun j => (D.fillingTerm_spec hH hI j).2.1)

theorem ae_integer_filling (D : SupportedLoopFamily H) (hH : (μH[1] : Measure (Torus basis)) H < ∞)
    (hI : ArcInessential H) : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, D.filling hH hI q = k :=
  ae_integer_of_hasSum_L1 (fun j => (D.fillingTerm_spec hH hI j).1) (D.hasSum_filling hH hI)

/-- Join two families on the same support by disjoint union of the indices. -/
def concat (D E : SupportedLoopFamily H) : SupportedLoopFamily H where
  Index := D.Index ⊕ E.Index
  countable := inferInstance
  base := Sum.elim D.base E.base
  loop := fun j => match j with
    | .inl i => D.loop i
    | .inr i => E.loop i
  lipschitzBound := Sum.elim D.lipschitzBound E.lipschitzBound
  lipschitz := fun j => match j with
    | .inl i => D.lipschitz i
    | .inr i => E.lipschitz i
  simple := fun j => match j with
    | .inl i => D.simple i
    | .inr i => E.simple i
  supported := fun j => match j with
    | .inl i => D.supported i
    | .inr i => E.supported i
  summableLength := Summable.sum _ D.summableLength E.summableLength

private theorem length_concat_inl (D E : SupportedLoopFamily H) (j : D.Index) :
    (D.concat E).length (.inl j) = D.length j := rfl

private theorem length_concat_inr (D E : SupportedLoopFamily H) (j : E.Index) :
    (D.concat E).length (.inr j) = E.length j := rfl

private theorem loopMeasure_concat_inl (D E : SupportedLoopFamily H) (j : D.Index) :
    (D.concat E).loopMeasure (.inl j) = D.loopMeasure j := rfl

private theorem loopMeasure_concat_inr (D E : SupportedLoopFamily H) (j : E.Index) :
    (D.concat E).loopMeasure (.inr j) = E.loopMeasure j := rfl

private theorem fillingTerm_concat_inl (D E : SupportedLoopFamily H)
    (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H) (j : D.Index) :
    (D.concat E).fillingTerm hH hI (.inl j) = D.fillingTerm hH hI j := rfl

private theorem fillingTerm_concat_inr (D E : SupportedLoopFamily H)
    (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H) (j : E.Index) :
    (D.concat E).fillingTerm hH hI (.inr j) = E.fillingTerm hH hI j := rfl

theorem represents_concat {D E : SupportedLoopFamily H} {U V : VectorMeasure (Torus basis) Plane}
    (hD : D.Represents U) (hE : E.Represents V) : (D.concat E).Represents (U + V) := by
  intro s hs
  exact HasSum.sum (f := fun j => (D.concat E).loopMeasure j s) (hD s hs) (hE s hs)

theorem filling_concat (D E : SupportedLoopFamily H) (hH : (μH[1] : Measure (Torus basis)) H < ∞)
    (hI : ArcInessential H) : (D.concat E).filling hH hI = D.filling hH hI + E.filling hH hI :=
  ((D.concat E).hasSum_filling hH hI).unique
    (HasSum.sum (f := (D.concat E).fillingTerm hH hI) (D.hasSum_filling hH hI) (E.hasSum_filling hH hI))

set_option maxHeartbeats 550000 in
/-- Two summable loop families on the same arc-inessential set have equal
filled densities whenever they represent the same vector measure. -/
theorem filling_eq_of_represents {D E : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane}
    (hD : D.Represents U) (hE : E.Represents U)
    (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H) : D.filling hH hI = E.filling hH hI := by
  let R := D.concat E
  let c : R.Index → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hDℓ : Summable D.length := D.summableLength
  have hEℓ : Summable E.length := E.summableLength
  have hℓ : Summable fun j => |(c j : ℝ)| * R.length j := by
    apply Summable.sum (fun j => |(c j : ℝ)| * R.length j)
    · simpa only [Function.comp_def, c, Sum.elim_inl, Int.cast_one, abs_one, one_mul, R, length_concat_inl]
        using hDℓ
    · simpa only [Function.comp_def, c, Sum.elim_inr, Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_mul,
        R, length_concat_inr]
        using hEℓ
  have hCancel (s : Set (Torus basis)) (hs : MeasurableSet s) :
      HasSum (fun j => ((c j : ℝ) • R.loopMeasure j) s) 0 := by
    have hf : HasSum (fun j => ((c j : ℝ) • R.loopMeasure j) s) (U s + -(U s)) := by
      apply HasSum.sum (f := fun j => ((c j : ℝ) • R.loopMeasure j) s)
      · simpa only [Function.comp_def, c, Sum.elim_inl, Int.cast_one, one_smul, R, loopMeasure_concat_inl] using hD s hs
      · simpa only [Function.comp_def, c, Sum.elim_inr, Int.cast_neg, Int.cast_one, smul_apply, neg_one_smul, neg_apply,
          R, loopMeasure_concat_inr]
          using (hE s hs).neg
    simpa only [add_neg_cancel] using hf
  have hZ : HasSum (fun j => (c j : ℝ) • R.fillingTerm hH hI j) 0 :=
    hasSum_projectedLoopFillings_eq_zero hH hI R.loop R.lipschitz R.simple R.supported c hℓ R.initialLift
      R.initialLift_coe (R.closedLift hH hI) hCancel
  have hF : HasSum (fun j => (c j : ℝ) • R.fillingTerm hH hI j)
      (D.filling hH hI + -(E.filling hH hI)) := by
    apply HasSum.sum (f := fun j => (c j : ℝ) • R.fillingTerm hH hI j)
    · simpa only [Function.comp_def, c, Sum.elim_inl, Int.cast_one, one_smul, R, fillingTerm_concat_inl]
        using D.hasSum_filling hH hI
    · simpa only [Function.comp_def, c, Sum.elim_inr, Int.cast_neg, Int.cast_one, neg_one_smul, R, fillingTerm_concat_inr]
        using (E.hasSum_filling hH hI).neg
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hF.unique hZ)

theorem variation_loopMeasure_univ (D : SupportedLoopFamily H) (j : D.Index) :
    (D.loopMeasure j).variation univ = eVariationOn (D.loop j) univ :=
  variation_torusPathVectorMeasure_univ_eq_length_of_injOn (D.initialLift j) (D.loop j) (D.initialLift_coe j)
    (D.lipschitz j) (D.simple j)

private theorem variation_loopMeasure_lt_top (D : SupportedLoopFamily H) (j : D.Index) :
    (D.loopMeasure j).variation univ < ∞ := by
  have hF := lipschitzWith_liftTorusPath basis (D.initialLift j) (D.loop j) (D.initialLift_coe j) (D.lipschitz j)
  rw [D.variation_loopMeasure_univ, ← eVariationOn_liftTorusPath basis (D.initialLift j) (D.loop j) (D.initialLift_coe j),
    ← ofReal_integral_planePathVelocity_norm_eq_length hF]
  exact ENNReal.ofReal_lt_top

/-- Setwise summation cannot increase variation beyond the sum of the
component variations. -/
theorem variation_le_sum_of_represents {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane}
    (hD : D.Represents U) : U.variation ≤ Measure.sum (fun j => (D.loopMeasure j).variation) :=
  variation_le_sum_of_vectorMeasure_hasSum D.loopMeasure U hD

/-- A representation with additive total mass has additive mass on every
Borel set. -/
theorem variation_eq_sum_of_mass_additive {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane}
    (hD : D.Represents U) (hM : D.totalLength = U.variation.real univ) :
    U.variation = Measure.sum (fun j => (D.loopMeasure j).variation) := by
  let ν := Measure.sum (fun j => (D.loopMeasure j).variation)
  have hν : ν univ = ENNReal.ofReal D.totalLength := by
    rw [Measure.sum_apply _ MeasurableSet.univ, totalLength,
      ENNReal.ofReal_tsum_of_nonneg D.length_nonneg D.summableLength]
    apply tsum_congr
    intro j
    rw [length, ← D.variation_loopMeasure_univ]
    exact (ENNReal.ofReal_toReal (D.variation_loopMeasure_lt_top j).ne).symm
  have hle : U.variation ≤ ν := variation_le_sum_of_represents hD
  have hfin : U.variation univ < ∞ := (hle univ).trans_lt (hν.trans_lt ENNReal.ofReal_lt_top)
  let : IsFiniteMeasure U.variation := ⟨hfin⟩
  apply Measure.eq_of_le_of_measure_univ_eq hle
  rw [hν, hM, Measure.real_def, ENNReal.ofReal_toReal hfin.ne]

/-- The summed density gives the boundary of the represented vector
measure on every smooth periodic one-form. -/
theorem boundary_filling {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane}
    (hD : D.Represents U) (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
    (∫ q, D.filling hH hI q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) = vectorMeasureOneFormEval U ω := by
  let ψ : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
  let Λ := integralAgainstBoundedTest (latticeArea basis) ψ ψ.continuous.aestronglyMeasurable
    (Eventually.of_forall ψ.norm_coe_le_norm)
  have hΛ (u : Lp ℝ 1 (latticeArea basis)) : Λ u =
      ∫ q, u q * exteriorDerivativeCoefficient ω q ∂latticeArea basis := integralAgainstBoundedTest_apply ..
  have hTerm (j : D.Index) : Λ (D.fillingTerm hH hI j) = vectorMeasureOneFormEval (D.loopMeasure j) ω :=
    (hΛ _).trans ((D.fillingTerm_spec hH hI j).2.2 ω hω)
  have hMass : Summable fun j => (D.loopMeasure j).variation.real univ := by
    simpa only [Measure.real_def, D.variation_loopMeasure_univ] using D.summableLength
  have hSum := hasSum_vectorMeasureOneFormEval D.loopMeasure U D.variation_loopMeasure_lt_top hMass hD
    ω.continuous.measurable ω.norm_coe_le_norm
  rw [← hΛ]
  exact ((D.hasSum_filling hH hI).mapL Λ).unique (by simpa only [hTerm] using hSum)

end SupportedLoopFamily

variable {basis : LatticeBasis} {H : Set (Torus basis)}

/-- A vector measure in the countable-loop model has a canonical density
filling on an arc-inessential set. -/
noncomputable def canonicalLoopFamilyFilling (hH : (μH[1] : Measure (Torus basis)) H < ∞)
    (hI : ArcInessential H) {U : VectorMeasure (Torus basis) Plane}
    (hU : ∃ D : SupportedLoopFamily H, D.Represents U) : Lp ℝ 1 (latticeArea basis) := hU.choose.filling hH hI

theorem canonicalLoopFamilyFilling_eq (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    {U : VectorMeasure (Torus basis) Plane} (hU : ∃ D : SupportedLoopFamily H, D.Represents U)
    {D : SupportedLoopFamily H} (hD : D.Represents U) : canonicalLoopFamilyFilling hH hI hU = D.filling hH hI :=
  SupportedLoopFamily.filling_eq_of_represents hU.choose_spec hD hH hI

theorem canonicalLoopFamilyFilling_boundary (hH : (μH[1] : Measure (Torus basis)) H < ∞)
    (hI : ArcInessential H) {U : VectorMeasure (Torus basis) Plane}
    (hU : ∃ D : SupportedLoopFamily H, D.Represents U)
    (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
    (∫ q, canonicalLoopFamilyFilling hH hI hU q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
      vectorMeasureOneFormEval U ω :=
  SupportedLoopFamily.boundary_filling hU.choose_spec hH hI ω hω

theorem canonicalLoopFamilyFilling_ae_integer (hH : (μH[1] : Measure (Torus basis)) H < ∞)
    (hI : ArcInessential H) {U : VectorMeasure (Torus basis) Plane}
    (hU : ∃ D : SupportedLoopFamily H, D.Represents U) :
    ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, canonicalLoopFamilyFilling hH hI hU q = k :=
  hU.choose.ae_integer_filling hH hI

/-- The canonical filling is additive on loops represented on a common
arc-inessential set. -/
theorem canonicalLoopFamilyFilling_add (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    {U V : VectorMeasure (Torus basis) Plane} (hU : ∃ D : SupportedLoopFamily H, D.Represents U)
    (hV : ∃ E : SupportedLoopFamily H, E.Represents V) :
    let hAdd : ∃ R : SupportedLoopFamily H, R.Represents (U + V) :=
      ⟨hU.choose.concat hV.choose, SupportedLoopFamily.represents_concat hU.choose_spec hV.choose_spec⟩
    canonicalLoopFamilyFilling hH hI hAdd = canonicalLoopFamilyFilling hH hI hU +
      canonicalLoopFamilyFilling hH hI hV := by
  intro hAdd
  rw [canonicalLoopFamilyFilling_eq hH hI hAdd (SupportedLoopFamily.represents_concat hU.choose_spec hV.choose_spec),
    SupportedLoopFamily.filling_concat]
  rfl

/-- A representation with additive mass gives the sharp bound in terms
of the mass of the represented measure. -/
theorem canonicalLoopFamilyFilling_norm_le_of_mass_additive
    (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    {U : VectorMeasure (Torus basis) Plane} (hU : ∃ D : SupportedLoopFamily H, D.Represents U)
    {D : SupportedLoopFamily H} (hD : D.Represents U) (hMass : D.totalLength = U.variation.real univ) :
    ‖canonicalLoopFamilyFilling hH hI hU‖ ≤ (U.variation.real univ)^2 / (4 * Real.pi) := by
  rw [canonicalLoopFamilyFilling_eq hH hI hU hD, ← hMass]
  exact D.norm_filling_le hH hI

/-- Normalized signed area associated to a represented vector measure. -/
noncomputable def canonicalLoopFamilyArea (hH : (μH[1] : Measure (Torus basis)) H < ∞)
    (hI : ArcInessential H) {U : VectorMeasure (Torus basis) Plane}
    (hU : ∃ D : SupportedLoopFamily H, D.Represents U) : ℝ :=
  (∫ q, canonicalLoopFamilyFilling hH hI hU q ∂latticeArea basis) / |signedLatticeArea basis|

theorem canonicalLoopFamilyArea_add (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    {U V : VectorMeasure (Torus basis) Plane} (hU : ∃ D : SupportedLoopFamily H, D.Represents U)
    (hV : ∃ E : SupportedLoopFamily H, E.Represents V) :
    let hAdd : ∃ R : SupportedLoopFamily H, R.Represents (U + V) :=
      ⟨hU.choose.concat hV.choose, SupportedLoopFamily.represents_concat hU.choose_spec hV.choose_spec⟩
    canonicalLoopFamilyArea hH hI hAdd = canonicalLoopFamilyArea hH hI hU +
      canonicalLoopFamilyArea hH hI hV := by
  intro hAdd
  let u := canonicalLoopFamilyFilling hH hI hU
  let v := canonicalLoopFamilyFilling hH hI hV
  unfold canonicalLoopFamilyArea
  rw [canonicalLoopFamilyFilling_add hH hI hU hV, ← add_div,
    ← integral_add (L1.integrable_coeFn u) (L1.integrable_coeFn v)]
  exact congrArg (· / |signedLatticeArea basis|) (integral_congr_ae (Lp.coeFn_add u v))

theorem abs_canonicalLoopFamilyArea_le_of_mass_additive
    (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    {U : VectorMeasure (Torus basis) Plane} (hU : ∃ D : SupportedLoopFamily H, D.Represents U)
    {D : SupportedLoopFamily H} (hD : D.Represents U) (hMass : D.totalLength = U.variation.real univ) :
    |canonicalLoopFamilyArea hH hI hU| ≤ (U.variation.real univ)^2 / (4 * Real.pi * |signedLatticeArea basis|) := by
  let u := canonicalLoopFamilyFilling hH hI hU
  have hB := canonicalLoopFamilyFilling_norm_le_of_mass_additive hH hI hU hD hMass
  have hInt : |∫ q, u q ∂latticeArea basis| ≤ ‖u‖ := by
    rw [L1.norm_eq_integral_norm, ← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  unfold canonicalLoopFamilyArea
  rw [abs_div, abs_abs, ← div_div]
  exact div_le_div_of_nonneg_right (hInt.trans hB) (abs_nonneg _)

end MinMax.FlatTorus
