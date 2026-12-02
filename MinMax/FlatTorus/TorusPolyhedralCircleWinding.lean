import MinMax.FlatTorus.TorusAmbientPolyhedralFlatGroup
import MinMax.FlatTorus.TorusPolyhedralEvenWinding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Circle densities and the ambient flat gap between torus winding classes

The scalar component of a projected polyhedral current is pushed to a basis
circle.  On a segment its density is the difference of two fundamental-interval
primitives plus the difference of the endpoint floors.  Closed-chain endpoint
cancellation turns this into the constant lattice winding.  Odd winding then
forces unit scalar variation, uniformly over all even corrections.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal Interval NNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The primitive indicator of `(0,r]` in the standard `(0,1]` coordinate
on the unit additive circle. -/
noncomputable def circlePrimitive (r : ℝ) (q : UnitAddCircle) : ℝ :=
  if (AddCircle.equivIoc 1 0 q).val ≤ r then 1 else 0

theorem circlePrimitive_coe {r x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    circlePrimitive r (x : UnitAddCircle) = if x ≤ r then 1 else 0 := by
  have hx' : x ∈ Ioc (0 : ℝ) (0 + 1) := by simpa only [zero_add] using hx
  rw [circlePrimitive, AddCircle.equivIoc_coe_eq hx']

theorem measurable_circlePrimitive (r : ℝ) : Measurable (circlePrimitive r) := by
  let e : UnitAddCircle → ℝ := fun q => (AddCircle.equivIoc 1 0 q).val
  have he : Measurable e := by
    change Measurable (Subtype.val ∘ ⇑(AddCircle.measurableEquivIoc 1 0))
    exact measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
  exact Measurable.ite (he measurableSet_Iic) measurable_const measurable_const

theorem integrable_circlePrimitive (r : ℝ) :
    Integrable (circlePrimitive r) (volume : Measure UnitAddCircle) := by
  let e : UnitAddCircle → ℝ := fun q => (AddCircle.equivIoc 1 0 q).val
  let S : Set UnitAddCircle := {q | e q ≤ r}
  have hS : MeasurableSet S := by
    apply (show Measurable e from ?_) measurableSet_Iic
    change Measurable (Subtype.val ∘ ⇑(AddCircle.measurableEquivIoc 1 0))
    exact measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
  have hEq : circlePrimitive r = S.indicator (fun _ => (1 : ℝ)) := by
    funext q
    by_cases h : e q ≤ r <;> simp [circlePrimitive, S, e, h]
  rw [hEq]
  exact (integrable_const (1 : ℝ)).indicator hS

theorem circlePrimitive_eq_zero_of_nonpos {r : ℝ} (hr : r ≤ 0) : circlePrimitive r = 0 := by
  funext q
  rw [circlePrimitive]
  split_ifs with h
  · have hpos := (AddCircle.equivIoc 1 0 q).property.1
    exact ((not_lt_of_ge (h.trans hr)) hpos).elim
  · rfl

/-- The integer density on the circle traversed by the oriented real interval
from `s` to `t`. -/
noncomputable def circleSegmentDensity (s t : ℝ) (q : UnitAddCircle) : ℝ :=
  ((⌊t⌋ - ⌊s⌋ : ℤ) : ℝ) + circlePrimitive (Int.fract t) q - circlePrimitive (Int.fract s) q

theorem measurable_circleSegmentDensity (s t : ℝ) : Measurable (circleSegmentDensity s t) :=
  (measurable_const.add (measurable_circlePrimitive _)).sub (measurable_circlePrimitive _)

theorem integrable_circleSegmentDensity (s t : ℝ) :
    Integrable (circleSegmentDensity s t) (volume : Measure UnitAddCircle) := by
  exact ((integrable_const (((⌊t⌋ - ⌊s⌋ : ℤ) : ℝ))).add
    (integrable_circlePrimitive (Int.fract t))).sub
      (integrable_circlePrimitive (Int.fract s))

theorem circleSegmentDensity_integer (s t : ℝ) (q : UnitAddCircle) :
    ∃ k : ℤ, circleSegmentDensity s t q = k := by
  have hp (r : ℝ) : ∃ n : ℤ, circlePrimitive r q = n := by
    rw [circlePrimitive]
    split_ifs
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  obtain ⟨m, hm⟩ := hp (Int.fract t)
  obtain ⟨n, hn⟩ := hp (Int.fract s)
  refine ⟨⌊t⌋ - ⌊s⌋ + m - n, ?_⟩
  rw [circleSegmentDensity, hm, hn]
  push_cast
  rfl

/-- The signed circle measure with the explicit segment density. -/
noncomputable def circleSegmentMeasure (s t : ℝ) : SignedMeasure UnitAddCircle :=
  (volume : Measure UnitAddCircle).withDensityᵥ (circleSegmentDensity s t)

instance (s t : ℝ) : IsFiniteMeasure (circleSegmentMeasure s t).variation := by
  rw [circleSegmentMeasure, Measure.variation_withDensityᵥ (integrable_circleSegmentDensity s t)]
  exact isFiniteMeasure_withDensity (integrable_circleSegmentDensity s t).2.ne

private noncomputable def circleSetIndicator (S : Set UnitAddCircle) (x : ℝ) : ℝ :=
  S.indicator (fun _ => (1 : ℝ)) (x : UnitAddCircle)

private theorem measurable_circleSetIndicator {S : Set UnitAddCircle} (hS : MeasurableSet S) :
    Measurable (circleSetIndicator S) := by
  exact (measurable_const.indicator hS).comp AddCircle.measurable_mk'

private theorem periodic_circleSetIndicator (S : Set UnitAddCircle) :
    Periodic (circleSetIndicator S) 1 := by
  intro x
  unfold circleSetIndicator
  rw [AddCircle.coe_add_period]

private theorem intervalIntegrable_circleSetIndicator {S : Set UnitAddCircle}
    (hS : MeasurableSet S) (a b : ℝ) :
    IntervalIntegrable (circleSetIndicator S) volume a b := by
  let A : Set ℝ := ((fun x : ℝ => (x : UnitAddCircle)) ⁻¹' S)
  have hA : MeasurableSet A := hS.preimage AddCircle.measurable_mk'
  have hEq : circleSetIndicator S = A.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : (x : UnitAddCircle) ∈ S <;> simp [circleSetIndicator, A, hx]
  apply IntegrableOn.intervalIntegrable
  rw [hEq]
  exact (integrableOn_const (by simp [uIcc, Real.volume_Icc])).indicator hA

private theorem intervalIntegral_shift_int_circleSetIndicator
    (S : Set UnitAddCircle) (n : ℤ) (a b : ℝ) :
    (∫ x in (n : ℝ) + a..(n : ℝ) + b, circleSetIndicator S x) =
      ∫ x in a..b, circleSetIndicator S x := by
  rw [add_comm (n : ℝ) a, add_comm (n : ℝ) b,
    ← intervalIntegral.integral_comp_add_right (circleSetIndicator S) (n : ℝ)]
  apply intervalIntegral.integral_congr
  intro x _
  simpa only [zsmul_eq_mul, mul_one] using (periodic_circleSetIndicator S).zsmul n x

private theorem intervalIntegral_zero_to_eq_floor_add_fract
    {S : Set UnitAddCircle} (hS : MeasurableSet S) (t : ℝ) :
    (∫ x in (0 : ℝ)..t, circleSetIndicator S x) =
      (⌊t⌋ : ℝ) * (∫ x in (0 : ℝ)..1, circleSetIndicator S x) +
        ∫ x in (0 : ℝ)..Int.fract t, circleSetIndicator S x := by
  let g := circleSetIndicator S
  have hInt (a b : ℝ) : IntervalIntegrable g volume a b :=
    intervalIntegrable_circleSetIndicator hS a b
  have hWhole := (periodic_circleSetIndicator S).intervalIntegral_add_zsmul_eq
    ⌊t⌋ (0 : ℝ) hInt
  have hSplit := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 (⌊t⌋ : ℝ)) (hInt (⌊t⌋ : ℝ) t)
  have hTail : (∫ x in (⌊t⌋ : ℝ)..t, g x) =
      ∫ x in (0 : ℝ)..Int.fract t, g x := by
    convert intervalIntegral_shift_int_circleSetIndicator S ⌊t⌋ 0 (Int.fract t) using 1
    all_goals norm_num; linarith only [Int.fract_add_floor t]
  rw [hTail] at hSplit
  have hWhole' : (∫ x in (0 : ℝ)..(⌊t⌋ : ℝ), g x) =
      (⌊t⌋ : ℝ) * (∫ x in (0 : ℝ)..1, g x) := by
    simpa only [zero_add, zsmul_eq_mul, mul_one] using hWhole
  rw [hWhole'] at hSplit
  simpa only [g] using hSplit.symm

private theorem intervalIntegral_circleSetIndicator_eq_density
    {S : Set UnitAddCircle} (hS : MeasurableSet S) (s t : ℝ) :
    (∫ x in s..t, circleSetIndicator S x) =
      ∫ q in S, circleSegmentDensity s t q ∂(volume : Measure UnitAddCircle) := by
  let g := circleSetIndicator S
  have hInt (a b : ℝ) : IntervalIntegrable g volume a b :=
    intervalIntegrable_circleSetIndicator hS a b
  have hSub : (∫ x in s..t, g x) = (∫ x in (0 : ℝ)..t, g x) - ∫ x in (0 : ℝ)..s, g x := by
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hInt 0 s) (hInt s t)]
  rw [hSub, intervalIntegral_zero_to_eq_floor_add_fract hS t,
    intervalIntegral_zero_to_eq_floor_add_fract hS s]
  rw [← integral_indicator hS]
  rw [← UnitAddCircle.intervalIntegral_preimage 0
    (S.indicator (fun q => circleSegmentDensity s t q))]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 0 + 1)]
  simp only [zero_add]
  change _ = ∫ x in Ioc (0 : ℝ) 1,
    S.indicator (fun q => circleSegmentDensity s t q) (x : UnitAddCircle) ∂volume
  have hFrac (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
      (∫ x in (0 : ℝ)..r, g x) =
        ∫ x in Ioc (0 : ℝ) 1, g x * circlePrimitive r (x : UnitAddCircle) := by
    rw [intervalIntegral.integral_of_le hr]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ Ioc (0 : ℝ) r
    · have hx1 : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hr1⟩
      rw [indicator_of_mem hx, indicator_of_mem hx1, circlePrimitive_coe hx1]
      simp only [ite_eq_left hx.2, mul_one]
    · by_cases hx1 : x ∈ Ioc (0 : ℝ) 1
      · have hxr : ¬x ≤ r := fun hle => hx ⟨hx1.1, hle⟩
        rw [indicator_of_notMem hx, indicator_of_mem hx1, circlePrimitive_coe hx1]
        simp only [ite_eq_right hxr, mul_zero]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx1]
  have ht := hFrac (Int.fract t) (Int.fract_nonneg t) (Int.fract_lt_one t).le
  have hs := hFrac (Int.fract s) (Int.fract_nonneg s) (Int.fract_lt_one s).le
  rw [ht, hs]
  have hUnit : (∫ x in (0 : ℝ)..1, g x) = ∫ x in Ioc (0 : ℝ) 1, g x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
  rw [hUnit]
  have hProd (r : ℝ) : Integrable
      (fun x : ℝ => g x * circlePrimitive r (x : UnitAddCircle))
      ((volume : Measure ℝ).restrict (Ioc 0 1)) := by
    let A : Set ℝ := {x | (x : UnitAddCircle) ∈ S ∧
      (AddCircle.equivIoc 1 0 (x : UnitAddCircle)).val ≤ r}
    have hA : MeasurableSet A := (hS.preimage AddCircle.measurable_mk').inter
      (((measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable).comp
        AddCircle.measurable_mk') measurableSet_Iic)
    have hEq : (fun x : ℝ => g x * circlePrimitive r (x : UnitAddCircle)) =
        A.indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hxS : (x : UnitAddCircle) ∈ S <;>
        by_cases hxr : (AddCircle.equivIoc 1 0 (x : UnitAddCircle)).val ≤ r <;>
          simp [g, circleSetIndicator, circlePrimitive, A, hxS, hxr]
    rw [hEq]
    exact (integrable_const (1 : ℝ)).indicator hA
  have hct : Integrable (fun x => (⌊t⌋ : ℝ) * g x)
      ((volume : Measure ℝ).restrict (Ioc 0 1)) := (hInt 0 1).1.const_mul _
  have hcs : Integrable (fun x => (⌊s⌋ : ℝ) * g x)
      ((volume : Measure ℝ).restrict (Ioc 0 1)) := (hInt 0 1).1.const_mul _
  have hpt := hProd (Int.fract t)
  have hps := hProd (Int.fract s)
  calc
    _ = ((∫ x in Ioc (0 : ℝ) 1, (⌊t⌋ : ℝ) * g x) +
          ∫ x in Ioc (0 : ℝ) 1, g x * circlePrimitive (Int.fract t) (x : UnitAddCircle)) -
        ((∫ x in Ioc (0 : ℝ) 1, (⌊s⌋ : ℝ) * g x) +
          ∫ x in Ioc (0 : ℝ) 1, g x * circlePrimitive (Int.fract s) (x : UnitAddCircle)) := by
      rw [integral_const_mul, integral_const_mul]
    _ = (∫ x in Ioc (0 : ℝ) 1,
          ((⌊t⌋ : ℝ) * g x + g x * circlePrimitive (Int.fract t) (x : UnitAddCircle))) -
        ∫ x in Ioc (0 : ℝ) 1,
          ((⌊s⌋ : ℝ) * g x + g x * circlePrimitive (Int.fract s) (x : UnitAddCircle)) := by
      rw [integral_add hct hpt, integral_add hcs hps]
    _ = ∫ x in Ioc (0 : ℝ) 1,
        (((⌊t⌋ : ℝ) * g x + g x * circlePrimitive (Int.fract t) (x : UnitAddCircle)) -
          ((⌊s⌋ : ℝ) * g x + g x * circlePrimitive (Int.fract s) (x : UnitAddCircle))) := by
      simpa only [Pi.add_apply, Pi.sub_apply] using
        (integral_sub (hct.add hpt) (hcs.add hps)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
      simp only [g, circleSetIndicator]
      by_cases hxS : (x : UnitAddCircle) ∈ S
      · rw [indicator_of_mem hxS, indicator_of_mem hxS, circleSegmentDensity,
          circlePrimitive_coe hx, circlePrimitive_coe hx]
        push_cast
        ring
      · rw [indicator_of_notMem hxS, indicator_of_notMem hxS]
        ring

/-- The `i`th real coordinate in a lattice basis. -/
noncomputable def latticeCoordinate (basis : LatticeBasis) (i : Fin 2) : Plane →L[ℝ] ℝ :=
  ((Finsupp.lapply i).comp basis.repr.toLinearMap).toContinuousLinearMap

@[simp] theorem latticeCoordinate_apply (basis : LatticeBasis) (i : Fin 2) (x : Plane) :
    latticeCoordinate basis i x = basis.repr x i := by
  simp [latticeCoordinate]

private theorem latticeCoordinateHomeomorph_symm_coe_all (basis : LatticeBasis) (x : Plane) :
    (latticeCoordinateHomeomorph basis).symm (x : Torus basis) =
      ((basis.repr x 0 : UnitAddCircle), (basis.repr x 1 : UnitAddCircle)) := by
  apply (latticeCoordinateHomeomorph basis).injective
  rw [(latticeCoordinateHomeomorph basis).apply_symm_apply]
  symm
  change latticeLine basis (latticeBasisVector basis 0) (basis.repr x 0 : UnitAddCircle) +
      latticeLine basis (latticeBasisVector basis 1) (basis.repr x 1 : UnitAddCircle) = _
  rw [latticeLine_coe, latticeLine_coe, ← QuotientAddGroup.mk_add]
  congr 1
  exact (Fin.sum_univ_two (fun j => basis.repr x j • basis j)).symm.trans (basis.sum_repr x)

/-- The `i`th period-one circle coordinate on the lattice torus. -/
noncomputable def torusCircleCoordinate (basis : LatticeBasis) (i : Fin 2) :
    Torus basis → UnitAddCircle := fun q =>
  ![((latticeCoordinateHomeomorph basis).symm q).1,
    ((latticeCoordinateHomeomorph basis).symm q).2] i

theorem continuous_torusCircleCoordinate (basis : LatticeBasis) (i : Fin 2) :
    Continuous (torusCircleCoordinate basis i) := by
  fin_cases i
  · exact continuous_fst.comp (latticeCoordinateHomeomorph basis).symm.continuous
  · exact continuous_snd.comp (latticeCoordinateHomeomorph basis).symm.continuous

@[simp] theorem torusCircleCoordinate_coe (basis : LatticeBasis) (i : Fin 2) (x : Plane) :
    torusCircleCoordinate basis i (x : Torus basis) =
      (latticeCoordinate basis i x : UnitAddCircle) := by
  rw [torusCircleCoordinate, latticeCoordinateHomeomorph_symm_coe_all]
  fin_cases i <;> simp

/-- Apply a lattice covector to a torus vector measure and push the resulting
signed measure to the corresponding basis circle. -/
noncomputable def torusCircleCurrent (basis : LatticeBasis) (i : Fin 2)
    (U : VectorMeasure (Torus basis) Plane) : SignedMeasure UnitAddCircle :=
  ((VectorMeasure.mapRangeL (latticeCoordinate basis i)) U).map (torusCircleCoordinate basis i)

theorem torusCircleCurrent_segment (basis : LatticeBasis) (i : Fin 2) (a b : Plane) :
    torusCircleCurrent basis i (torusSegmentVectorMeasure basis a b) =
      circleSegmentMeasure (latticeCoordinate basis i a) (latticeCoordinate basis i b) := by
  ext S hS
  rw [torusCircleCurrent, VectorMeasure.map_apply _ (continuous_torusCircleCoordinate basis i).measurable hS]
  change latticeCoordinate basis i
      (torusSegmentVectorMeasure basis a b (torusCircleCoordinate basis i ⁻¹' S)) = _
  rw [torusSegmentVectorMeasure_eq_withDensity_const,
    withDensityᵥ_apply (integrable_const _)
      ((continuous_torusCircleCoordinate basis i).measurable hS),
    circleSegmentMeasure, withDensityᵥ_apply
      (integrable_circleSegmentDensity _ _) hS]
  simp only [integral_const]
  simp only [map_smul, map_sub, smul_eq_mul]
  rw [← intervalIntegral_circleSetIndicator_eq_density hS]
  rw [Measure.real_def, Measure.restrict_apply_univ,
    Measure.map_apply (torusSegmentPath basis a b).extend.continuous.measurable
      ((continuous_torusCircleCoordinate basis i).measurable hS)]
  let L := latticeCoordinate basis i
  let s := L a
  let c := L b - s
  let B := (torusSegmentPath basis a b).extend ⁻¹' (torusCircleCoordinate basis i ⁻¹' S)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hB : MeasurableSet B := (torusSegmentPath basis a b).extend.continuous.measurable
    ((continuous_torusCircleCoordinate basis i).measurable hS)
  have hE : ∀ᵐ t ∂μ, circleSetIndicator S (s + c * t) = B.indicator (fun _ => (1 : ℝ)) t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    have hPath : (torusSegmentPath basis a b).extend t = ((a + t • (b - a) : Plane) : Torus basis) := by
      change ((Path.segment a b (projIcc 0 1 zero_le_one t) : Plane) : Torus basis) = _
      rw [projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht), Path.segment_apply,
        AffineMap.lineMap_apply_module', add_comm]
    have hCoord : torusCircleCoordinate basis i ((torusSegmentPath basis a b).extend t) =
        ((s + c * t : ℝ) : UnitAddCircle) := by
      rw [hPath, torusCircleCoordinate_coe]
      change (L (a + t • (b - a)) : UnitAddCircle) = _
      rw [map_add, map_smul, map_sub, smul_eq_mul, mul_comm t]
    by_cases ht' : t ∈ B
    · have htS : ((s + c * t : ℝ) : UnitAddCircle) ∈ S := hCoord ▸ ht'
      rw [circleSetIndicator, indicator_of_mem htS, indicator_of_mem ht']
    · have htS : ((s + c * t : ℝ) : UnitAddCircle) ∉ S := by
        intro h
        apply ht'
        change torusCircleCoordinate basis i ((torusSegmentPath basis a b).extend t) ∈ S
        rwa [hCoord]
      rw [circleSetIndicator, indicator_of_notMem htS, indicator_of_notMem ht']
  have hInt : (∫ t in (0 : ℝ)..1, circleSetIndicator S (s + c * t)) = (μ B).toReal := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hE,
      integral_indicator hB, integral_const, Measure.real_def, Measure.restrict_apply_univ,
      smul_eq_mul, mul_one]
  change (μ B).toReal * c = ∫ t in s..L b, circleSetIndicator S t
  rw [← hInt, mul_comm, ← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul,
    mul_zero, add_zero, mul_one, show s + c = L b by dsimp [c]; ring]

/-- A centered primitive depending only on a point of the circle.  Centering
makes the endpoint primitive invariant under changing a real lift. -/
noncomputable def circleCenteredPrimitive (p q : UnitAddCircle) : ℝ :=
  let r := (AddCircle.equivIoc 1 0 p).val
  circlePrimitive r q - r

theorem circleCenteredPrimitive_coe (t : ℝ) (q : UnitAddCircle) :
    circleCenteredPrimitive (t : UnitAddCircle) q =
      circlePrimitive (Int.fract t) q - Int.fract t := by
  by_cases h : Int.fract t = 0
  · have ht : (t : UnitAddCircle) = 0 := by
      rw [← AddCircle.coe_fract t, h]
      rfl
    rw [ht]
    have h01 : (0 : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle) := by
      change ((0 : ℝ) : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle)
      simpa only [zero_add] using (AddCircle.coe_add_period (p := (1 : ℝ)) 0).symm
    rw [h01, circleCenteredPrimitive, AddCircle.equivIoc_coe_eq
      (show (1 : ℝ) ∈ Ioc (0 : ℝ) (0 + 1) by norm_num), h]
    have hle : (AddCircle.equivIoc 1 0 q).val ≤ 1 := by
      simpa only [zero_add] using (AddCircle.equivIoc 1 0 q).property.2
    have hgt : 0 < (AddCircle.equivIoc 1 0 q).val :=
      (AddCircle.equivIoc 1 0 q).property.1
    simp [circlePrimitive, hle, not_le_of_gt hgt]
  · have hpos : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm h)
    have hmem : Int.fract t ∈ Ioc (0 : ℝ) (0 + 1) := ⟨hpos, by simpa using (Int.fract_lt_one t).le⟩
    rw [← AddCircle.coe_fract t, circleCenteredPrimitive,
      AddCircle.equivIoc_coe_eq hmem]

theorem circleSegmentDensity_eq_centered (s t : ℝ) (q : UnitAddCircle) :
    circleSegmentDensity s t q = (t - s) +
      circleCenteredPrimitive (t : UnitAddCircle) q -
        circleCenteredPrimitive (s : UnitAddCircle) q := by
  rw [circleSegmentDensity, circleCenteredPrimitive_coe, circleCenteredPrimitive_coe]
  push_cast
  linarith only [Int.fract_add_floor t, Int.fract_add_floor s]

/-- The canonical circle density attached to the total vector and endpoint
chain of an oriented polyhedral torus chain. -/
noncomputable def torusPolyhedralCircleDensity (basis : LatticeBasis) (i : Fin 2)
    (U : torusPolyhedralOneChains basis) (q : UnitAddCircle) : ℝ :=
  latticeCoordinate basis i (U.val univ) +
    endpointEval (fun p : Torus basis =>
      circleCenteredPrimitive (torusCircleCoordinate basis i p) q)
      (torusPolyhedralEndpoint basis U)

@[simp] theorem torusPolyhedralCircleDensity_zero (basis : LatticeBasis) (i : Fin 2) :
    torusPolyhedralCircleDensity basis i 0 = 0 := by
  funext q
  simp [torusPolyhedralCircleDensity]

theorem torusPolyhedralCircleDensity_add (basis : LatticeBasis) (i : Fin 2)
    (U V : torusPolyhedralOneChains basis) :
    torusPolyhedralCircleDensity basis i (U + V) =
      torusPolyhedralCircleDensity basis i U + torusPolyhedralCircleDensity basis i V := by
  funext q
  simp only [torusPolyhedralCircleDensity, map_add, Pi.add_apply]
  change latticeCoordinate basis i (U.val univ + V.val univ) + _ = _
  rw [map_add]
  ring

theorem torusPolyhedralCircleDensity_neg (basis : LatticeBasis) (i : Fin 2)
    (U : torusPolyhedralOneChains basis) :
    torusPolyhedralCircleDensity basis i (-U) = -torusPolyhedralCircleDensity basis i U := by
  funext q
  simp [torusPolyhedralCircleDensity]
  abel

theorem torusPolyhedralCircleDensity_segment (basis : LatticeBasis) (i : Fin 2) (a b : Plane) :
    torusPolyhedralCircleDensity basis i (torusPolyhedralSegment basis a b) =
      circleSegmentDensity (latticeCoordinate basis i a) (latticeCoordinate basis i b) := by
  funext q
  let E := endpointEval (fun p : Torus basis => circleCenteredPrimitive (torusCircleCoordinate basis i p) q)
  rw [torusPolyhedralCircleDensity, torusPolyhedralSegment, torusSegmentVectorMeasure_univ,
    torusPolyhedralEndpoint_segment, (latticeCoordinate basis i).map_sub]
  change _ + E (_ - _) = _
  rw [E.map_sub]
  dsimp only [E]
  rw [endpointEval_single, endpointEval_single, one_zsmul, one_zsmul,
    torusCircleCoordinate_coe, torusCircleCoordinate_coe, circleSegmentDensity_eq_centered]
  ring

@[simp] theorem torusCircleCurrent_zero (basis : LatticeBasis) (i : Fin 2) :
    torusCircleCurrent basis i 0 = 0 := by
  simp [torusCircleCurrent]

theorem torusCircleCurrent_add (basis : LatticeBasis) (i : Fin 2)
    (U V : VectorMeasure (Torus basis) Plane) :
    torusCircleCurrent basis i (U + V) =
      torusCircleCurrent basis i U + torusCircleCurrent basis i V := by
  simp [torusCircleCurrent, VectorMeasure.map_add]

theorem torusCircleCurrent_neg (basis : LatticeBasis) (i : Fin 2)
    (U : VectorMeasure (Torus basis) Plane) :
    torusCircleCurrent basis i (-U) = -torusCircleCurrent basis i U := by
  apply eq_neg_of_add_eq_zero_left
  rw [← torusCircleCurrent_add, neg_add_cancel, torusCircleCurrent_zero]

set_option maxHeartbeats 900000 in
/-- Every oriented polyhedral chain has its canonical endpoint density, and
the scalar circle projection is exactly the signed measure with that density. -/
theorem torusCircleCurrent_eq_withDensity (basis : LatticeBasis) (i : Fin 2)
    (U : torusPolyhedralOneChains basis) :
    Integrable (torusPolyhedralCircleDensity basis i U) (volume : Measure UnitAddCircle) ∧
      torusCircleCurrent basis i U.val =
        (volume : Measure UnitAddCircle).withDensityᵥ (torusPolyhedralCircleDensity basis i U) := by
  let μ : Measure UnitAddCircle := volume
  let P (W : torusPolyhedralOneChains basis) : Prop :=
    Integrable (torusPolyhedralCircleDensity basis i W) μ ∧
      torusCircleCurrent basis i W.val = μ.withDensityᵥ (torusPolyhedralCircleDensity basis i W)
  have hAdd (V W : torusPolyhedralOneChains basis) (hV : P V) (hW : P W) : P (V + W) := by
    obtain ⟨hIV, hV⟩ := hV
    obtain ⟨hIW, hW⟩ := hW
    dsimp only [P]
    constructor
    · rw [torusPolyhedralCircleDensity_add]
      exact hIV.add hIW
    · change torusCircleCurrent basis i (V.val + W.val) = μ.withDensityᵥ (torusPolyhedralCircleDensity basis i (V + W))
      rw [torusPolyhedralCircleDensity_add, torusCircleCurrent_add, withDensityᵥ_add hIV hIW, hV, hW]
  have hNeg (V : torusPolyhedralOneChains basis) (hV : P V) : P (-V) := by
    obtain ⟨hIV, hV⟩ := hV
    dsimp only [P]
    constructor
    · rw [torusPolyhedralCircleDensity_neg]
      exact hIV.neg
    · change torusCircleCurrent basis i (-V.val) = μ.withDensityᵥ (torusPolyhedralCircleDensity basis i (-V))
      rw [torusPolyhedralCircleDensity_neg, torusCircleCurrent_neg, withDensityᵥ_neg, hV]
  change P U
  apply AddSubgroup.closure_induction (p := fun v hv => P ⟨v, hv⟩) ?_ ?_ ?_ ?_ U.property
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    change P (torusPolyhedralSegment basis a b)
    dsimp only [P]
    rw [torusPolyhedralCircleDensity_segment, show (torusPolyhedralSegment basis a b).val =
      torusSegmentVectorMeasure basis a b from rfl, torusCircleCurrent_segment]
    exact ⟨integrable_circleSegmentDensity _ _, rfl⟩
  · change P 0
    dsimp only [P]
    change Integrable (torusPolyhedralCircleDensity basis i 0) μ ∧
      torusCircleCurrent basis i (0 : VectorMeasure (Torus basis) Plane) =
        μ.withDensityᵥ (torusPolyhedralCircleDensity basis i 0)
    rw [torusPolyhedralCircleDensity_zero, torusCircleCurrent_zero, withDensityᵥ_zero]
    exact ⟨integrable_zero _ _ _, rfl⟩
  · intro u v hu hv hU hV
    exact hAdd ⟨u, hu⟩ ⟨v, hv⟩ hU hV
  · intro u hu hU
    exact hNeg ⟨u, hu⟩ hU

/-- The canonical density is pointwise integer-valued, including for open
chains.  This is the parity input that total-vector arguments alone miss. -/
theorem torusPolyhedralCircleDensity_integer (basis : LatticeBasis) (i : Fin 2)
    (U : torusPolyhedralOneChains basis) (q : UnitAddCircle) :
    ∃ k : ℤ, torusPolyhedralCircleDensity basis i U q = k := by
  apply AddSubgroup.closure_induction
    (p := fun v hv => ∃ k : ℤ, torusPolyhedralCircleDensity basis i ⟨v, hv⟩ q = k)
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    rw [show (⟨torusSegmentVectorMeasure basis a b,
      torusSegmentVectorMeasure_mem_oneChains a b⟩ : torusPolyhedralOneChains basis) =
        torusPolyhedralSegment basis a b from rfl,
      torusPolyhedralCircleDensity_segment]
    exact circleSegmentDensity_integer _ _ _
  · refine ⟨0, ?_⟩
    have h : (⟨0, (torusPolyhedralOneChains basis).zero_mem⟩ : torusPolyhedralOneChains basis) = 0 := rfl
    simp only [h, torusPolyhedralCircleDensity_zero, Pi.zero_apply, Int.cast_zero]
  · rintro u v hu hv ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    change torusPolyhedralCircleDensity basis i
      ((⟨u, hu⟩ : torusPolyhedralOneChains basis) + ⟨v, hv⟩) q = _
    rw [torusPolyhedralCircleDensity_add, Pi.add_apply, hm, hn]
    push_cast
    rfl
  · rintro u hu ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    change torusPolyhedralCircleDensity basis i
      (-(⟨u, hu⟩ : torusPolyhedralOneChains basis)) q = _
    rw [torusPolyhedralCircleDensity_neg, Pi.neg_apply, hm]
    push_cast
    rfl

/-- Endpoint cancellation makes the density of a closed chain constant and
equal to its lattice-coordinate winding. -/
theorem torusPolyhedralCircleDensity_eq_const_of_endpoint_eq_zero
    (basis : LatticeBasis) (i : Fin 2) (U : torusPolyhedralOneChains basis)
    (hU : torusPolyhedralEndpoint basis U = 0) :
    torusPolyhedralCircleDensity basis i U =
      fun _ => latticeCoordinate basis i (U.val univ) := by
  funext q
  simp [torusPolyhedralCircleDensity, hU]

theorem torusCircleCurrent_closed (basis : LatticeBasis) (i : Fin 2)
    (U : torusPolyhedralOneChains basis) (hU : torusPolyhedralEndpoint basis U = 0) :
    torusCircleCurrent basis i U.val =
      (volume : Measure UnitAddCircle).withDensityᵥ
        (fun _ => latticeCoordinate basis i (U.val univ)) := by
  rw [(torusCircleCurrent_eq_withDensity basis i U).2,
    torusPolyhedralCircleDensity_eq_const_of_endpoint_eq_zero basis i U hU]

/-- The projected scalar variation of a closed chain is exactly the absolute
value of its integer winding coordinate. -/
theorem torusCircleCurrent_closed_variation (basis : LatticeBasis) (i : Fin 2)
    (U : torusPolyhedralOneChains basis) (hU : torusPolyhedralEndpoint basis U = 0) :
    (torusCircleCurrent basis i U.val).variation.real univ =
      |latticeCoordinate basis i (U.val univ)| := by
  rw [torusCircleCurrent_closed basis i U hU,
    Measure.variation_withDensityᵥ (integrable_const _)]
  simp [Measure.real_def, AddCircle.measure_univ]

/-- Scalar projection and pushforward increase variation by at most the
operator norm of the lattice covector. -/
theorem torusCircleCurrent_variation_le (basis : LatticeBasis) (i : Fin 2)
    (U : torusPolyhedralOneChains basis) :
    (torusCircleCurrent basis i U.val).variation.real univ ≤
      ‖latticeCoordinate basis i‖ * U.val.variation.real univ := by
  let L := latticeCoordinate basis i
  let V : SignedMeasure (Torus basis) :=
    (VectorMeasure.mapRangeL L) U.val
  have hRange : V.variation ≤ ‖L‖ₑ • U.val.variation := by
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro E hE
    change ‖L (U.val E)‖ₑ ≤ (‖L‖ₑ • U.val.variation) E
    rw [Measure.smul_apply, smul_eq_mul]
    exact (ContinuousLinearMap.le_opENorm L (U.val E)).trans
      (mul_le_mul_of_nonneg_left (U.val.enorm_measure_le_variation E) bot_le)
  have hENN : (torusCircleCurrent basis i U.val).variation univ ≤
      ‖L‖ₑ * U.val.variation univ := by
    calc
      _ ≤ V.variation.map (torusCircleCoordinate basis i) univ :=
        VectorMeasure.variation_map_le univ
      _ = V.variation univ := by
        rw [Measure.map_apply (continuous_torusCircleCoordinate basis i).measurable
          MeasurableSet.univ, preimage_univ]
      _ ≤ (‖L‖ₑ • U.val.variation) univ := hRange univ
      _ = _ := by rw [Measure.smul_apply, smul_eq_mul]
  have hTop : ‖L‖ₑ * U.val.variation univ ≠ ∞ := by finiteness
  have hReal := ENNReal.toReal_mono hTop hENN
  simpa only [Measure.real_def, ENNReal.toReal_mul, toReal_enorm, L] using hReal

private theorem one_le_torusCircleCurrent_variation_of_odd_density
    (basis : LatticeBasis) (i : Fin 2) (U : torusPolyhedralOneChains basis)
    (hOdd : ∀ q, ∃ m : ℤ, Odd m ∧ torusPolyhedralCircleDensity basis i U q = m) :
    1 ≤ (torusCircleCurrent basis i U.val).variation.real univ := by
  have hIU := (torusCircleCurrent_eq_withDensity basis i U).1
  rw [(torusCircleCurrent_eq_withDensity basis i U).2,
    Measure.variation_withDensityᵥ hIU]
  have hPoint (q : UnitAddCircle) : (1 : ℝ≥0∞) ≤
      ‖torusPolyhedralCircleDensity basis i U q‖ₑ := by
    obtain ⟨m, hmOdd, hm⟩ := hOdd q
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact Int.not_odd_zero hmOdd
    rw [hm, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast Int.one_le_abs hm0)
  have hMeasure : (volume : Measure UnitAddCircle) ≤
      (volume : Measure UnitAddCircle).withDensity
        (fun q => ‖torusPolyhedralCircleDensity basis i U q‖ₑ) := by
    calc
      _ = (volume : Measure UnitAddCircle).withDensity 1 := (withDensity_one (μ := volume)).symm
      _ ≤ _ := withDensity_mono (Filter.Eventually.of_forall hPoint)
  have hENN := hMeasure univ
  let _ : IsFiniteMeasure ((volume : Measure UnitAddCircle).withDensity
      (fun q => ‖torusPolyhedralCircleDensity basis i U q‖ₑ)) := isFiniteMeasure_withDensity hIU.2.ne
  have hTop : ((volume : Measure UnitAddCircle).withDensity
      (fun q => ‖torusPolyhedralCircleDensity basis i U q‖ₑ)) univ ≠ ∞ :=
    measure_ne_top _ _
  have hReal := ENNReal.toReal_mono hTop hENN
  simpa [Measure.real_def, AddCircle.measure_univ] using hReal

/-- In an oriented decomposition of an odd closed winding into a residual,
a polyhedral boundary, and twice another chain, the residual has unit projected
variation and hence a uniform ambient mass lower bound. -/
theorem one_le_norm_mul_variation_of_odd_winding_decomposition
    (basis : LatticeBasis) (i : Fin 2)
    (R U W : torusPolyhedralOneChains basis) (v : torusPolyhedralDensities basis)
    (hR : torusPolyhedralEndpoint basis R = 0) (k : ℤ) (hk : Odd k)
    (hCoord : latticeCoordinate basis i (R.val univ) = k)
    (hEq : R = U + torusPolyhedralBoundary basis v + W + W) :
    1 ≤ ‖latticeCoordinate basis i‖ * U.val.variation.real univ := by
  have hBEndpoint := torusPolyhedralEndpoint_boundary v
  have hBTotal := (torusPolyhedralBoundary_zero_totalVector_and_exact_eval v).1
  have hOddU : ∀ q, ∃ m : ℤ, Odd m ∧
      torusPolyhedralCircleDensity basis i U q = m := by
    intro q
    obtain ⟨n, hn⟩ := torusPolyhedralCircleDensity_integer basis i W q
    obtain ⟨z, hz⟩ := hk
    let m : ℤ := k - n - n
    refine ⟨m, ?_, ?_⟩
    · refine ⟨z - n, ?_⟩
      dsimp only [m]
      omega
    · have hD := congrArg (fun X : torusPolyhedralOneChains basis =>
          torusPolyhedralCircleDensity basis i X q) hEq
      rw [torusPolyhedralCircleDensity_eq_const_of_endpoint_eq_zero basis i R hR,
        torusPolyhedralCircleDensity_add, torusPolyhedralCircleDensity_add,
        torusPolyhedralCircleDensity_add, Pi.add_apply, Pi.add_apply, Pi.add_apply,
        torusPolyhedralCircleDensity_eq_const_of_endpoint_eq_zero basis i
          (torusPolyhedralBoundary basis v) hBEndpoint,
        hBTotal, map_zero, hn, hCoord] at hD
      dsimp only [m]
      push_cast
      linarith
  exact (one_le_torusCircleCurrent_variation_of_odd_density basis i U hOddU).trans
    (torusCircleCurrent_variation_le basis i U)

/-- A closed polyhedral mod-two chain with odd lattice winding stays a positive
ambient flat distance from zero.  The explicit gap is the reciprocal norm of
the chosen lattice covector. -/
theorem one_div_norm_latticeCoordinate_le_flatSeminorm_of_odd_winding
    (basis : LatticeBasis) (i : Fin 2) (R : torusPolyhedralOneChains basis)
    (hR : torusPolyhedralEndpoint basis R = 0) (k : ℤ) (hk : Odd k)
    (hCoord : latticeCoordinate basis i (R.val univ) = k) :
    1 / ‖latticeCoordinate basis i‖ ≤
      torusPolyhedralFlatSeminorm basis (torusPolyhedralOneChainModTwo basis R) := by
  have hL : 0 < ‖latticeCoordinate basis i‖ := by
    rw [norm_pos_iff]
    intro hZero
    have hApply := DFunLike.congr_fun hZero (basis i)
    simp [latticeCoordinate] at hApply
  apply le_csInf
  · refine ⟨_, R, 0, ?_, rfl⟩
    rw [map_zero, add_zero]
  · rintro r ⟨U, v, hMod, rfl⟩
    obtain ⟨W, hW⟩ := (torusPolyhedralOneChainModTwo_eq_iff R
      (U + torusPolyhedralBoundary basis v)).mp hMod
    have hDecomp : R = U + torusPolyhedralBoundary basis v + W + W := by
      rw [sub_eq_iff_eq_add.mp hW]
      abel
    have hMass := one_le_norm_mul_variation_of_odd_winding_decomposition
      basis i R U W v hR k hk hCoord hDecomp
    have hResidual : 1 / ‖latticeCoordinate basis i‖ ≤ U.val.variation.real univ :=
      (div_le_iff₀ hL).2 (by simpa only [one_mul, mul_comm] using hMass)
    exact hResidual.trans (le_add_of_nonneg_right (norm_nonneg v.val))

/-- Two closed polyhedral chains whose winding difference is odd in one basis
coordinate are separated by the same explicit positive ambient flat gap. -/
theorem one_div_norm_latticeCoordinate_le_dist_of_odd_winding_difference
    (basis : LatticeBasis) (i : Fin 2) (R S : torusPolyhedralOneChains basis)
    (hR : torusPolyhedralEndpoint basis R = 0)
    (hS : torusPolyhedralEndpoint basis S = 0) (k : ℤ) (hk : Odd k)
    (hCoord : latticeCoordinate basis i ((R - S).val univ) = k) :
    letI := torusAmbientPolyhedralFlatGroup basis
    1 / ‖latticeCoordinate basis i‖ ≤
      dist (torusPolyhedralOneChainModTwo basis R)
        (torusPolyhedralOneChainModTwo basis S) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  rw [dist_eq_norm, ← map_sub]
  change 1 / ‖latticeCoordinate basis i‖ ≤
    torusPolyhedralFlatSeminorm basis (torusPolyhedralOneChainModTwo basis (R - S))
  apply one_div_norm_latticeCoordinate_le_flatSeminorm_of_odd_winding
    basis i (R - S) (k := k) (hk := hk) (hCoord := hCoord)
  rw [map_sub, hR, hS, sub_self]

theorem zero_lt_dist_of_odd_winding_difference
    (basis : LatticeBasis) (i : Fin 2) (R S : torusPolyhedralOneChains basis)
    (hR : torusPolyhedralEndpoint basis R = 0)
    (hS : torusPolyhedralEndpoint basis S = 0) (k : ℤ) (hk : Odd k)
    (hCoord : latticeCoordinate basis i ((R - S).val univ) = k) :
    letI := torusAmbientPolyhedralFlatGroup basis
    0 < dist (torusPolyhedralOneChainModTwo basis R)
      (torusPolyhedralOneChainModTwo basis S) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  have hL : 0 < ‖latticeCoordinate basis i‖ := by
    rw [norm_pos_iff]
    intro hZero
    have hApply := DFunLike.congr_fun hZero (basis i)
    simp [latticeCoordinate] at hApply
  exact (div_pos zero_lt_one hL).trans_le
    (one_div_norm_latticeCoordinate_le_dist_of_odd_winding_difference
      basis i R S hR hS k hk hCoord)

end MinMax.FlatTorus
