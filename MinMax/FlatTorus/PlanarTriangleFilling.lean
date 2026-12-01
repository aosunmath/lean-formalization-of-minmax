import MinMax.FlatTorus.PlanarBoundaryKernel
import MinMax.FlatTorus.ParallelogramDensity

/-!
# Oriented planar triangles

The map `(r,u) ↦ a + r • (t + u • z)` sends the unit square to the
triangle with ordered vertices `a`, `a + t`, and `a + t + z`. Its
collapsed edge contributes zero to the boundary integral.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval

/-- Integration of a one-form along the oriented straight segment from `a` to `b`. -/
noncomputable def planeSegmentEval (a b : Plane) (ω : Plane → Plane →L[ℝ] ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ω (a + s • (b - a)) (b - a)

@[simp] theorem planeSegmentEval_self (a : Plane) (ω : Plane → Plane →L[ℝ] ℝ) :
    planeSegmentEval a a ω = 0 := by simp [planeSegmentEval]

/-- The determinant is bounded by the product of the lengths of its two vectors. -/
theorem abs_parallelogramDet_le (t z : Plane) : |parallelogramDet t z| ≤ ‖t‖ * ‖z‖ := by
  have h := abs_real_inner_le_norm (clockwiseQuarterTurn z) t
  rwa [inner_clockwiseQuarterTurn, LatticePolygon.norm_clockwiseQuarterTurn, mul_comm ‖z‖ ‖t‖] at h

/-- Signed sweep integration over the oriented planar triangle. -/
noncomputable def planeTriangleSweepEval (a t z : Plane) (φ : Plane → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
    (r * parallelogramDet t z) * φ (a + r • (t + u • z))

set_option maxHeartbeats 600000 in
/-- Stokes' formula for an oriented triangle, including degenerate vertices. -/
theorem planeTriangleSweepEval_exteriorDerivative (a t z : Plane)
    (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) :
    planeTriangleSweepEval a t z (planarExteriorDerivativeCoefficient ω) =
      planeSegmentEval a (a + t) ω + planeSegmentEval (a + t) (a + t + z) ω -
        planeSegmentEval a (a + t + z) ω := by
  let v (u : ℝ) := t + u • z
  let w (r : ℝ) := r • z
  let q (p : ℝ × ℝ) := a + p.1 • v p.2
  let D := fderiv ℝ ω
  let P (p : ℝ × ℝ) := ω (q p) (v p.2)
  let Q (p : ℝ × ℝ) := ω (q p) (w p.1)
  let dP (p : ℝ × ℝ) := D (q p) (w p.1) (v p.2) + ω (q p) z
  let dQ (p : ℝ × ℝ) := D (q p) (v p.2) (w p.1) + ω (q p) z
  have hv : Continuous v := continuous_const.add (continuous_id.smul continuous_const)
  have hw : Continuous w := continuous_id.smul continuous_const
  have hq : Continuous q := continuous_const.add (continuous_fst.smul (hv.comp continuous_snd))
  have hD : Continuous D := hω.continuous_fderiv one_ne_zero
  have hωz : Continuous (fun p => ω (q p) z) := (hω.continuous.comp hq).clm_apply continuous_const
  have hdP : Continuous dP :=
    ((((hD.comp hq).clm_apply (hw.comp continuous_fst)).clm_apply (hv.comp continuous_snd))).add hωz
  have hdQ : Continuous dQ :=
    ((((hD.comp hq).clm_apply (hv.comp continuous_snd)).clm_apply (hw.comp continuous_fst))).add hωz
  have hv' (u : ℝ) : HasDerivAt v z u := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id u).smul_const z).const_add t
  have hw' (r : ℝ) : HasDerivAt w z r := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id r).smul_const z
  have hP (r u : ℝ) : HasDerivAt (fun s => P (r, s)) (dP (r, u)) u := by
    have hqu : HasDerivAt (fun s => q (r, s)) (w r) u := ((hv' u).const_smul r).const_add a
    have hd : HasDerivAt (fun s => ω (q (r, s))) (D (q (r, u)) (w r)) u :=
      (hω.differentiable one_ne_zero (q (r, u))).hasFDerivAt.comp_hasDerivAt u hqu
    exact hd.clm_apply (hv' u)
  have hQ (r u : ℝ) : HasDerivAt (fun s => Q (s, u)) (dQ (r, u)) r := by
    have hqr : HasDerivAt (fun s => q (s, u)) (v u) r := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const (v u)).const_add a
    have hd : HasDerivAt (fun s => ω (q (s, u))) (D (q (r, u)) (v u)) r :=
      (hω.differentiable one_ne_zero (q (r, u))).hasFDerivAt.comp_hasDerivAt r hqr
    exact hd.clm_apply (hw' r)
  have hdet (r u : ℝ) : parallelogramDet (v u) (w r) = r * parallelogramDet t z := by
    simp only [v, w, parallelogramDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcurl (r u : ℝ) : dQ (r, u) - dP (r, u) =
      (r * parallelogramDet t z) * planarExteriorDerivativeCoefficient ω (q (r, u)) := by
    dsimp only [dQ, dP]
    rw [add_sub_add_right_eq_sub, alternating_apply_eq_det, hdet]
    rfl
  have hcP (u : ℝ) : Continuous (fun r => P (r, u)) := by
    change Continuous (fun r => ω (q (r, u)) (v u))
    exact (hω.continuous.comp (hq.comp (continuous_id.prodMk continuous_const))).clm_apply continuous_const
  unfold planeTriangleSweepEval
  change (∫ r in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
    (r * parallelogramDet t z) * planarExteriorDerivativeCoefficient ω (q (r, u))) = _
  simp_rw [← hcurl]
  rw [rectangle_stokes hdP hdQ hP hQ,
    intervalIntegral.integral_sub ((hcP 1).intervalIntegrable _ _) ((hcP 0).intervalIntegrable _ _)]
  have hQ₀ (u : ℝ) : Q (0, u) = 0 := by simp [Q, w]
  simp only [hQ₀, sub_zero, planeSegmentEval]
  have h₁ (u : ℝ) : Q (1, u) = ω (a + t + u • z) z := by
    simp [Q, q, w, v, add_assoc]
  have h₂ (r : ℝ) : P (r, 1) = ω (a + r • (t + z)) (t + z) := by simp [P, q, v]
  have h₃ (r : ℝ) : P (r, 0) = ω (a + r • t) t := by simp [P, q, v]
  have h₄ : a + t + z - a = t + z := by abel
  simp only [h₁, h₂, h₃, add_sub_cancel_left, h₄]
  ring

/-- The reference triangle with its bottom edge omitted. -/
def triangleParameters : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioc 0 1 ∧ p.2 ∈ Ioc 0 p.1}

private theorem measurableSet_triangleParameters : MeasurableSet triangleParameters :=
  (measurable_fst measurableSet_Ioc).inter
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))

private theorem triangleParameters_subset : triangleParameters ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  intro p hp
  exact ⟨Ioc_subset_Icc_self hp.1, hp.2.1.le, hp.2.2.trans hp.1.2⟩

private theorem setIntegral_triangleParameters {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    (∫ p in triangleParameters, g p) = ∫ r in (0 : ℝ)..1, ∫ u in (0 : ℝ)..r, g (r, u) := by
  have hInt : IntegrableOn g triangleParameters :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set triangleParameters_subset
  have hi := (integrable_indicator_iff measurableSet_triangleParameters).mpr hInt
  rw [← integral_indicator measurableSet_triangleParameters, Measure.volume_eq_prod] at ⊢
  rw [Measure.volume_eq_prod] at hi
  rw [integral_prod _ hi, intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : r ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem hr, intervalIntegral.integral_of_le hr.1.le, ← integral_indicator measurableSet_Ioc]
    congr 1
    funext u
    by_cases hu : u ∈ Ioc (0 : ℝ) r
    · rw [indicator_of_mem hu, indicator_of_mem (show (r, u) ∈ triangleParameters from ⟨hr, hu⟩)]
    · rw [indicator_of_notMem hu, indicator_of_notMem (show (r, u) ∉ triangleParameters from fun h => hu h.2)]
  · rw [indicator_of_notMem hr]
    have he (u : ℝ) : triangleParameters.indicator g (r, u) = 0 :=
      indicator_of_notMem (show (r, u) ∉ triangleParameters from fun h => hr h.1) _
    simp only [he, integral_zero]

private theorem volume_triangleParameters : (volume triangleParameters).toReal = 1 / 2 := by
  have h := setIntegral_triangleParameters (g := fun _ => 1) continuous_const
  simp only [integral_const, Measure.restrict_apply_univ, Measure.real_def, smul_eq_mul, mul_one,
    intervalIntegral.integral_const, sub_zero, integral_id] at h
  norm_num at h
  exact h

private theorem planeTriangleSweepEval_eq_setIntegral (a t z : Plane) {φ : Plane → ℝ}
    (hφ : Continuous φ) :
    planeTriangleSweepEval a t z φ =
      ∫ p in triangleParameters, parallelogramDet t z * φ (a + (p.1 • t + p.2 • z)) := by
  have hc : Continuous (fun p : ℝ × ℝ => a + (p.1 • t + p.2 • z)) :=
    continuous_const.add ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
  have hg : Continuous (fun p : ℝ × ℝ => parallelogramDet t z * φ (a + (p.1 • t + p.2 • z))) :=
    continuous_const.mul (hφ.comp hc)
  rw [setIntegral_triangleParameters hg, planeTriangleSweepEval]
  apply intervalIntegral.integral_congr
  intro r _
  let f (s : ℝ) := parallelogramDet t z * φ (a + (r • t + s • z))
  calc
    _ = r * (∫ u in (0 : ℝ)..1, f (r * u)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      simp only [f, mul_assoc, smul_add, smul_smul]
    _ = _ := by
      simpa only [smul_eq_mul, mul_zero, mul_one, f] using
        intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f r

/-- The signed indicator of the triangle with ordered vertices
\(a,a+t,a+t+z\), using \(0<u\le r\le1\) as its parameter domain. -/
noncomputable def planarTriangleDensity (a t z : Plane) : Plane → ℝ :=
  planarAffineImageDensity a t z triangleParameters

private theorem planarTriangleDensity_aux (a t z : Plane) :
    let f := planarTriangleDensity a t z
    Integrable f volume ∧ HasCompactSupport f ∧ (∀ x, ∃ n : ℤ, f x = n) ∧
      (∫ x, ‖f x‖) = |parallelogramDet t z| / 2 ∧
      ∀ φ : Plane → ℝ, Continuous φ → (∫ x, f x * φ x) = planeTriangleSweepEval a t z φ := by
  obtain ⟨_, hInt, hSupport, hz, _, hNorm, _, hEval⟩ :=
    planarAffineImageDensity_spec a t z triangleParameters measurableSet_triangleParameters
    ((isCompact_Icc.prod isCompact_Icc).isBounded.subset triangleParameters_subset)
  refine ⟨hInt, hSupport, hz, ?_, fun φ hφ => ?_⟩
  · simpa only [planarTriangleDensity, volume_triangleParameters, mul_one_div] using hNorm
  · change (∫ x, planarAffineImageDensity a t z triangleParameters x * φ x) = _
    rw [hEval, ← planeTriangleSweepEval_eq_setIntegral a t z hφ]

theorem integrable_planarTriangleDensity (a t z : Plane) : Integrable (planarTriangleDensity a t z) volume :=
  (planarTriangleDensity_aux a t z).1

theorem hasCompactSupport_planarTriangleDensity (a t z : Plane) : HasCompactSupport (planarTriangleDensity a t z) :=
  (planarTriangleDensity_aux a t z).2.1

/-- The signed triangle indicator as an \(L^1\) density. -/
noncomputable def planarTriangleDensityL1 (a t z : Plane) : Lp ℝ 1 (volume : Measure Plane) :=
  ((memLp_one_iff_integrable).mpr (integrable_planarTriangleDensity a t z)).toLp (planarTriangleDensity a t z)

theorem ae_planarTriangleDensityL1 (a t z : Plane) :
    (planarTriangleDensityL1 a t z : Plane → ℝ) =ᵐ[volume] planarTriangleDensity a t z :=
  ((memLp_one_iff_integrable).mpr (integrable_planarTriangleDensity a t z)).coeFn_toLp

/-- The planar triangle indicator has integer values, mass equal to its
area, and the usual signed integral on continuous tests. -/
theorem planarTriangleDensityL1_spec (a t z : Plane) :
    let u := planarTriangleDensityL1 a t z
    (∀ᵐ x ∂(volume : Measure Plane), ∃ n : ℤ, u x = n) ∧
      ‖u‖ = |parallelogramDet t z| / 2 ∧
      ∀ φ : Plane → ℝ, Continuous φ → (∫ x, u x * φ x) = planeTriangleSweepEval a t z φ := by
  obtain ⟨_, _, hz, hMass, hEval⟩ := planarTriangleDensity_aux a t z
  have hu := ae_planarTriangleDensityL1 a t z
  refine ⟨hu.mono (fun x hx => hx ▸ hz x), ?_, fun φ hφ => ?_⟩
  · rw [L1.norm_eq_integral_norm, integral_congr_ae (hu.mono fun x hx => congrArg norm hx), hMass]
  · rw [integral_congr_ae (hu.mono fun x hx => congrArg (· * φ x) hx), hEval φ hφ]

/-- The signed area of an oriented triangle has an integrable integer
density and evaluates continuous functions by the triangle parameter map. -/
theorem exists_integral_planar_triangle_density (a t z : Plane) :
    ∃ u : Lp ℝ 1 (volume : Measure Plane),
      (∀ᵐ x ∂(volume : Measure Plane), ∃ n : ℤ, u x = n) ∧
      ‖u‖ = |parallelogramDet t z| / 2 ∧
      ∀ φ : Plane → ℝ, Continuous φ → (∫ x, u x * φ x) = planeTriangleSweepEval a t z φ :=
  ⟨planarTriangleDensityL1 a t z, planarTriangleDensityL1_spec a t z⟩

/-- The triangle density is carried by every convex set containing its
three ordered vertices. -/
theorem exists_supported_integral_planar_triangle_filling (a t z : Plane) :
    ∃ f : Plane → ℝ, Measurable f ∧ Integrable f volume ∧ HasCompactSupport f ∧
      (∀ x, ∃ n : ℤ, f x = n) ∧ (∫ x, ‖f x‖) = |parallelogramDet t z| / 2 ∧
      (∀ {S : Set Plane}, Convex ℝ S → a ∈ S → a + t ∈ S → a + t + z ∈ S → Function.support f ⊆ S) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
        (∫ x, f x * planarExteriorDerivativeCoefficient ω x) =
          planeSegmentEval a (a + t) ω + planeSegmentEval (a + t) (a + t + z) ω -
            planeSegmentEval a (a + t + z) ω := by
  obtain ⟨f, hf, hfi, hfs, hz, _, hmass, hs, hEval⟩ :=
    exists_supported_planarDensity_of_affine_image a t z triangleParameters measurableSet_triangleParameters
      ((isCompact_Icc.prod isCompact_Icc).isBounded.subset triangleParameters_subset)
  refine ⟨f, hf, hfi, hfs, hz, ?_, ?_, ?_⟩
  · rw [hmass, volume_triangleParameters, mul_one_div]
  · intro S hConv ha hb hc x hx
    obtain ⟨p, hp, rfl⟩ := hs hx
    let u := p.2 / p.1
    have hu : u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hp.2.1.le hp.1.1.le, (div_le_one hp.1.1).mpr hp.2.2⟩
    have hm := hConv.add_smul_mem hb hc hu
    have hm' : a + (t + u • z) ∈ S := by simpa only [add_assoc] using hm
    have hx' := hConv.add_smul_mem ha hm' (Ioc_subset_Icc_self hp.1)
    have he : p.1 * u = p.2 := by dsimp [u]; field_simp [hp.1.1.ne']
    simpa only [smul_add, smul_smul, he] using hx'
  · intro ω hω
    rw [hEval, ← planeTriangleSweepEval_eq_setIntegral a t z (continuous_planarExteriorDerivativeCoefficient hω)]
    exact planeTriangleSweepEval_exteriorDerivative a t z ω hω

/-- The ordered triangle has a compactly supported integer density with
the three oriented edges as boundary and mass equal to its Euclidean area. -/
theorem exists_integral_planar_triangle_filling (a t z : Plane) :
    ∃ f : Plane → ℝ, Measurable f ∧ Integrable f volume ∧ HasCompactSupport f ∧
      (∀ x, ∃ n : ℤ, f x = n) ∧ (∫ x, ‖f x‖) = |parallelogramDet t z| / 2 ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
        (∫ x, f x * planarExteriorDerivativeCoefficient ω x) =
          planeSegmentEval a (a + t) ω + planeSegmentEval (a + t) (a + t + z) ω -
            planeSegmentEval a (a + t + z) ω := by
  obtain ⟨f, hf, hfi, hfs, hz, hm, _, hbd⟩ := exists_supported_integral_planar_triangle_filling a t z
  exact ⟨f, hf, hfi, hfs, hz, hm, hbd⟩

/-- A closed planar polygon admits a compactly supported integer density.
The sum of the absolute areas of the fan triangles bounds its mass. -/
theorem exists_integral_planar_polygon_filling (a : Plane) (q : ℕ → Plane) (n : ℕ)
    (hclosed : q n = q 0) :
    ∃ f : Plane → ℝ, Measurable f ∧ Integrable f volume ∧ HasCompactSupport f ∧
      (∀ x, ∃ k : ℤ, f x = k) ∧
      (∫ x, ‖f x‖) ≤ ∑ j ∈ Finset.range n, |parallelogramDet (q j - a) (q (j + 1) - q j)| / 2 ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
        (∫ x, f x * planarExteriorDerivativeCoefficient ω x) =
          ∑ j ∈ Finset.range n, planeSegmentEval (q j) (q (j + 1)) ω := by
  classical
  choose f hf hfi hfs hfz hmass hbd using fun j : ℕ =>
    exists_integral_planar_triangle_filling a (q j - a) (q (j + 1) - q j)
  let F (x : Plane) := ∑ j ∈ Finset.range n, f j x
  have hInt : Integrable F volume := integrable_finsetSum _ (fun j _ => hfi j)
  have hs (m : ℕ) : HasCompactSupport (fun x => ∑ j ∈ Finset.range m, f j x) := by
    induction m with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty, Pi.zero_def] using
        (HasCompactSupport.zero : HasCompactSupport (0 : Plane → ℝ))
    | succ m ih => simpa only [Finset.sum_range_succ, Pi.add_def] using ih.add (hfs m)
  refine ⟨F, Finset.measurable_sum _ (fun j _ => hf j), hInt, hs n, ?_, ?_, ?_⟩
  · intro x
    choose k hk using fun j => hfz j x
    exact ⟨∑ j ∈ Finset.range n, k j, by simp only [F, hk, Int.cast_sum]⟩
  · calc
      (∫ x, ‖F x‖) ≤ ∫ x, ∑ j ∈ Finset.range n, ‖f j x‖ :=
        integral_mono hInt.norm (integrable_finsetSum _ (fun j _ => (hfi j).norm))
          (fun x => norm_sum_le _ _)
      _ = _ := by rw [integral_finsetSum _ (fun j _ => (hfi j).norm)]; simp only [hmass]
  intro ω hω hωs
  let φ := planarExteriorDerivativeCoefficient ω
  have hc := continuous_planarExteriorDerivativeCoefficient hω
  obtain ⟨C, hC⟩ := (hasCompactSupport_planarExteriorDerivativeCoefficient hωs).exists_bound_of_continuous hc
  have hI (j : ℕ) : Integrable (fun x => f j x * φ x) volume :=
    (hfi j).mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have hEdge (j : ℕ) : (∫ x, f j x * φ x) =
      planeSegmentEval a (q j) ω + planeSegmentEval (q j) (q (j + 1)) ω -
        planeSegmentEval a (q (j + 1)) ω := by
    have h₁ : a + (q j - a) = q j := by abel
    have h₂ : q j + (q (j + 1) - q j) = q (j + 1) := by abel
    simpa only [h₁, h₂] using hbd j ω hω
  change (∫ x, (∑ j ∈ Finset.range n, f j x) * φ x) = _
  simp_rw [Finset.sum_mul, integral_finsetSum _ (fun j _ => hI j), hEdge,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hTel := Finset.sum_range_sub (fun j => planeSegmentEval a (q j) ω) n
  rw [hclosed, sub_self, Finset.sum_sub_distrib] at hTel
  linarith

end MinMax.FlatTorus
