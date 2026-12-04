import MinMax.FlatTorus.QuotientRelativeMetricPolyhedralInjective

/-! # Detecting a carrier with a test on its interior subsegment -/

namespace MinMax.MetricCurrent

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-- A nonnegative coefficient positive somewhere in the interior detects an
oriented interval when the coordinate is affine with positive slope there. -/
theorem pushforwardIntervalCurrentAction_pos_of_affine_coordinate
    {a b t m c : ℝ} {K : ℝ≥0} (ht : t ∈ Ioo a b) (hm : 0 < m)
    (γ : ℝ → X) (hγ : LipschitzWith K γ) (f π : LipschitzTest X)
    (hf : ∀ s, 0 ≤ f (γ s)) (hft : 0 < f (γ t))
    (hπ : ∀ s ∈ Icc a b, π (γ s) = m * s + c) :
    0 < pushforwardIntervalCurrentAction a b γ hγ f π := by
  have hab : a < b := ht.1.trans ht.2
  let F := (f.comp γ hγ).toFun
  let P := (π.comp γ hγ).toFun
  have hEq : (∫ s in a..b, F s * deriv P s) = ∫ s in a..b, F s * m := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      ← restrict_Ioo_eq_restrict_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo a b))] with s hs
    have he : P =ᶠ[𝓝 s] fun r => m * r + c := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact hπ r (Ioo_subset_Icc_self hr)
    have hd : deriv P s = m :=
      (((hasDerivAt_id s).const_mul m).add_const c).congr_of_eventuallyEq he |>.deriv.trans (mul_one m)
    rw [hd]
  have hF : Continuous F := f.lipschitzWith.continuous.comp hγ.continuous
  have hSupp : 0 < (volume : Measure ℝ) (Function.support F ∩ Ioc a b) := by
    have hOpen : IsOpen (Function.support F ∩ Ioo a b) :=
      (isOpen_ne_fun hF continuous_const).inter isOpen_Ioo
    have hNonempty : (Function.support F ∩ Ioo a b).Nonempty := ⟨t, hft.ne', ht⟩
    exact (hOpen.measure_pos volume hNonempty).trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))
  have hIntegral : 0 < ∫ s in a..b, F s := by
    have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ)] F := Eventually.of_forall hf
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae hNonneg
      (hF.intervalIntegrable a b)]
    exact ⟨hab, hSupp⟩
  change 0 < ∫ s in a..b, F s * deriv P s
  rw [hEq, intervalIntegral.integral_mul_const]
  exact mul_pos hIntegral hm

end MinMax.MetricCurrent

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
variable (A : AffineTorusAction G basis)

/-- A relative test localized to the interior of one segment extracts its
coefficient even if the other segments share its endpoints. -/
theorem coefficient_eq_zero_of_relativeVanishing_of_interior_test
    (S : OrientedSegmentSum) (a b : Plane) {s t u m c : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hu : u ∈ Ioo s t) (hm : 0 < m) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ f π : LipschitzTest (TorusOrbit G basis),
      A.IsRelativeCoefficientTest f →
      (∀ v, 0 ≤ f (A.quotientCurrentLine a b v)) →
      (0 < f (A.quotientCurrentLine a b u)) →
      (∀ v ∈ Icc s t, π (A.quotientCurrentLine a b v) = m * v + c) →
      (∀ v ∈ Icc 0 s ∪ Icc t 1, f (A.quotientCurrentLine a b v) = 0) →
      (∀ cd ∈ S.support, cd ≠ (a, b) → ∀ v ∈ Icc 0 1,
        f (A.quotientCurrentLine cd.1 cd.2 v) = 0) →
      (∀ g, A.IsRelativeCoefficientTest g → ∀ ρ, A.quotientSegmentSumCurrentAction g ρ S = 0) →
      S (a, b) = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  intro f π hf hNonneg hPos hπ hTails hExcluded hVanish
  have hZero (p q : Plane) {v w : ℝ} (hvw : v ≤ w)
      (hOff : ∀ r ∈ Icc v w, f (A.quotientCurrentLine p q r) = 0) :
      pushforwardIntervalCurrentAction v w (A.quotientCurrentLine p q)
        (A.lipschitzWith_quotientCurrentLine p q) f π = 0 := by
    apply intervalCurrentAction_eq_zero_of_deriv_eq_zero hvw
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc v w))] with r hr
    change f (A.quotientCurrentLine p q r) * _ = 0
    rw [hOff r (Ioc_subset_Icc_self hr), zero_mul]
  let γ := A.quotientCurrentLine a b
  let hγ := A.lipschitzWith_quotientCurrentLine a b
  have hFirst := hZero a b hs fun v hv => hTails v (Or.inl hv)
  have hLast := hZero a b ht fun v hv => hTails v (Or.inr hv)
  have hCurrent : 0 < A.quotientSegmentCurrentAction a b f π := by
    unfold quotientSegmentCurrentAction
    rw [← pushforwardIntervalCurrentAction_subdivision 0 s 1 γ hγ f π, hFirst, zero_add,
      ← pushforwardIntervalCurrentAction_subdivision s t 1 γ hγ f π, hLast, add_zero]
    exact pushforwardIntervalCurrentAction_pos_of_affine_coordinate hu hm γ hγ f π hNonneg hPos hπ
  have hS := hVanish f hf π
  change (∑ cd ∈ S.support, S cd • A.quotientSegmentCurrentAction cd.1 cd.2 f π) = 0 at hS
  rw [Finset.sum_eq_single (a, b)] at hS
  · have hc : (S (a, b) : ℝ) = 0 :=
      (mul_eq_zero.mp (by simpa only [zsmul_eq_mul] using hS)).resolve_right hCurrent.ne'
    exact_mod_cast hc
  · intro cd hcd hne
    exact (congrArg (fun x : ℝ => S cd • x) (hZero cd.1 cd.2 zero_le_one (hExcluded cd hcd hne))).trans
      (smul_zero _)
  · intro hAb
    rw [Finsupp.notMem_support_iff.mp hAb, zero_zsmul]

end MinMax.FlatTorus.AffineTorusAction
