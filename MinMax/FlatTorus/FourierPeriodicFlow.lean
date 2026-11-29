import MinMax.FlatTorus.FourierTangentFlow
import MinMax.FlatTorus.PeriodicOrbit
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Periods of the tangent flow on the flat torus

Repeated projected points give two time shifts of the same integral
curve up to a lattice translation. Local injectivity at a nonzero
initial velocity and the arclength identity then give simple periods
when the level has finite length.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology unitInterval

variable {basis : LatticeBasis}

/-- Projected integral curves through the same point agree after translating the time origins. -/
theorem projection_eq_of_integralCurves {F : Torus basis → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K (fun x : Plane => F (x : Torus basis))) {γ η : ℝ → Plane}
    (hγ : ∀ t, HasDerivAt γ (F (γ t : Torus basis)) t)
    (hη : ∀ t, HasDerivAt η (F (η t : Torus basis)) t) {a b : ℝ}
    (hab : (γ a : Torus basis) = (η b : Torus basis)) (t : ℝ) :
    (γ (t + a) : Torus basis) = (η (t + b) : Torus basis) := by
  let z : Plane := η b - γ a
  have hz : (z : Torus basis) = 0 := by
    change ((η b - γ a : Plane) : Torus basis) = 0
    rw [QuotientAddGroup.mk_sub, hab, sub_self]
  let α (t : ℝ) := γ (t + a)
  let β (t : ℝ) := η (t + b) - z
  have hProj (t : ℝ) : (β t : Torus basis) = (η (t + b) : Torus basis) := by
    change ((η (t + b) - z : Plane) : Torus basis) = _
    rw [QuotientAddGroup.mk_sub, hz, sub_zero]
  have heq : α = β := by
    apply ODE_solution_unique_univ (t₀ := 0) (v := fun _ x => F (x : Torus basis)) (s := fun _ => univ)
      (fun _ => hF.lipschitzOnWith)
    · exact fun t => ⟨(hγ (t + a)).comp_add_const t a, mem_univ _⟩
    · intro t
      rw [hProj]
      exact ⟨((hη (t + b)).comp_add_const t b).sub_const z, mem_univ _⟩
    · change γ (0 + a) = η (0 + b) - z
      simp only [zero_add, z]
      abel
  exact (congrArg (fun x : Plane => (x : Torus basis)) (congrFun heq t)).trans (hProj t)

/-- Two visits to the same torus point give a period for the projected autonomous flow. -/
theorem periodic_projection_of_equal_integralCurve {F : Torus basis → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K (fun x : Plane => F (x : Torus basis))) {γ : ℝ → Plane}
    (hγ : ∀ t, HasDerivAt γ (F (γ t : Torus basis)) t) {a b : ℝ}
    (hab : (γ a : Torus basis) = (γ b : Torus basis)) :
    Periodic (fun t : ℝ => (γ t : Torus basis)) (b - a) := by
  intro t
  have h := (projection_eq_of_integralCurves hF hγ hγ hab (t - a)).symm
  rwa [sub_add_cancel, show t - a + b = t + (b - a) by ring] at h

theorem exists_no_small_projection_returns {γ : ℝ → Plane} {v : Plane}
    (hγ : HasDerivAt γ v 0) (hv : v ≠ 0) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → (γ t : Torus basis) ≠ (γ 0 : Torus basis) := by
  obtain ⟨r, hr, hDist⟩ := exists_torusProjection_edist_eq_of_lt basis
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), dist (γ t) (γ 0) < r :=
    hγ.continuousAt.eventually (Metric.ball_mem_nhds _ hr)
  have hNe : ∀ᶠ t in 𝓝[≠] (0 : ℝ), γ t ≠ γ 0 := hγ.eventually_ne hv
  have hBoth : ∀ᶠ t in 𝓝 (0 : ℝ), dist (γ t) (γ 0) < r ∧ (t ≠ 0 → γ t ≠ γ 0) :=
    hNear.and (by simpa only [mem_compl_iff, mem_singleton_iff] using eventually_nhdsWithin_iff.mp hNe)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hBoth
  refine ⟨δ, hδ, fun t ht htδ he => ?_⟩
  have hData := hball (show t ∈ Metric.ball 0 δ by
    simpa [Real.dist_eq, abs_of_pos ht] using htδ)
  have h := hDist (γ t) (γ 0) hData.1
  rw [he, edist_self, eq_comm, edist_eq_zero] at h
  exact (hData.2 ht.ne') h

/-- Projection to the flat torus preserves length on real intervals. -/
theorem eVariationOn_torusProjection_Icc {γ : ℝ → Plane} (hγ : Continuous γ)
    {a b : ℝ} (hab : a ≤ b) :
    eVariationOn (fun t : ℝ => (γ t : Torus basis)) (Icc a b) = eVariationOn γ (Icc a b) := by
  let φ (t : I) : ℝ := a + (b - a) * (t : ℝ)
  have hφ : Continuous φ := continuous_const.add (continuous_const.mul continuous_subtype_val)
  have hMon : Monotone φ := by
    intro t u h
    change (t : ℝ) ≤ (u : ℝ) at h
    exact add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)) a
  have hφ0 : φ 0 = a := by simp [φ]
  have hφ1 : φ 1 = b := by simp [φ]
  have hImage : φ '' univ = Icc a b := by
    apply subset_antisymm
    · rintro _ ⟨t, _, rfl⟩
      rw [← hφ0, ← hφ1]
      exact ⟨hMon (unitInterval.nonneg t), hMon (unitInterval.le_one t)⟩
    · intro y hy
      by_cases h : a = b
      · exact ⟨0, mem_univ _, hφ0.trans (le_antisymm hy.1 (hy.2.trans h.ge))⟩
      have hp : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab h)
      let t : I := ⟨(y - a) / (b - a), div_nonneg (sub_nonneg.mpr hy.1) hp.le,
        (div_le_iff₀ hp).mpr (by linarith [hy.2])⟩
      refine ⟨t, mem_univ _, ?_⟩
      change a + (b - a) * ((y - a) / (b - a)) = y
      rw [mul_div_cancel₀ _ hp.ne']
      ring
  let p : C(I, Plane) := ⟨γ ∘ φ, hγ.comp hφ⟩
  have h := eVariationOn_projectedPath_eq basis p
  change eVariationOn ((fun t : ℝ => (γ t : Torus basis)) ∘ φ) univ = eVariationOn (γ ∘ φ) univ at h
  simpa only [eVariationOn.comp_eq_of_monotoneOn _ _ (hMon.monotoneOn univ), hImage] using h

/-- A projected unit-speed plane curve has length equal to elapsed time. -/
theorem eVariationOn_torusProjection_of_unitSpeed {γ : ℝ → Plane} {v : ℝ → Plane}
    (hv : Continuous v) (hγ : ∀ t, HasDerivAt γ (v t) t) (hUnit : ∀ t, ‖v t‖ = 1)
    {b : ℝ} (hb : 0 ≤ b) : eVariationOn (fun t : ℝ => (γ t : Torus basis)) (Icc 0 b) = ENNReal.ofReal b := by
  have hLip : LipschitzWith 1 γ := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hγ t).differentiableAt)
    intro t
    change ‖deriv γ t‖ ≤ 1
    rw [(hγ t).deriv, hUnit t]
  rw [eVariationOn_torusProjection_Icc (basis := basis) hLip.continuous hb,
    ← ofReal_integral_speed_eq_variation hLip hb (Eventually.of_forall hγ) (hv.intervalIntegrable 0 b)]
  simp only [hUnit, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- A Lipschitz torus field has a uniform no-small-return time for all of its
unit-speed lifted integral curves. -/
theorem exists_uniform_no_small_integralCurve_returns {F : Torus basis → Plane}
    {K : ℝ≥0} (hF : LipschitzWith K (fun x : Plane => F (x : Torus basis))) :
    ∃ δ > 0, ∀ γ : ℝ → Plane, (∀ t, HasDerivAt γ (F (γ t : Torus basis)) t) →
      (∀ t, ‖F (γ t : Torus basis)‖ = 1) →
      ∀ t, 0 < t → t < δ → (γ t : Torus basis) ≠ (γ 0 : Torus basis) := by
  obtain ⟨r, hr, hProj⟩ := exists_torusProjection_edist_eq_of_lt basis
  let δ := min r (1 / ((K : ℝ) + 1))
  have hK : 0 < (K : ℝ) + 1 := by positivity
  have hδ : 0 < δ := lt_min hr (div_pos zero_lt_one hK)
  refine ⟨δ, hδ, fun γ hD hUnit t ht htδ he => ?_⟩
  let v (u : ℝ) := F (γ u : Torus basis)
  have hγ : LipschitzWith 1 γ := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hD t).differentiableAt)
    intro t
    change ‖deriv γ t‖ ≤ 1
    rw [(hD t).deriv, hUnit t]
  have hDist (u : ℝ) (hu : 0 ≤ u) : dist (γ 0) (γ u) ≤ u := by
    simpa [Real.dist_eq, abs_of_nonpos (neg_nonpos.mpr hu)] using hγ.dist_le_mul 0 u
  have hrr : dist (γ 0) (γ t) < r :=
    (hDist t ht.le).trans_lt (htδ.trans_le (min_le_left _ _))
  have heq := hProj (γ 0) (γ t) hrr
  rw [he, edist_self, eq_comm, edist_eq_zero] at heq
  let ℓ := innerSL ℝ (v 0)
  let a (u : ℝ) : ℝ := ℓ (γ u)
  have ha (u : ℝ) : HasDerivAt a ⟪v 0, v u⟫_ℝ u :=
    ℓ.hasFDerivAt.comp_hasDerivAt u (hD u)
  have hStrict : StrictMonoOn a (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      (continuousOn_of_forall_continuousAt fun u _ => (ha u).continuousAt)
    intro u hu
    rw [interior_Icc] at hu
    rw [(ha u).deriv]
    have hU : u < 1 / ((K : ℝ) + 1) :=
      hu.2.trans (htδ.trans_le (min_le_right _ _))
    have hSmall : (K : ℝ) * u < 1 :=
      (mul_lt_mul_of_pos_right (lt_add_one (K : ℝ)) hu.1).trans (by
        rw [mul_comm]
        exact (lt_div_iff₀ hK).mp hU)
    have hV : ‖v 0 - v u‖ ≤ (K : ℝ) * u := by
      rw [← dist_eq_norm]
      exact (hF.dist_le_mul (γ 0) (γ u)).trans
        (mul_le_mul_of_nonneg_left (hDist u hu.1.le) K.coe_nonneg)
    have hBound := (real_inner_le_norm (v 0) (v 0 - v u)).trans_lt
      (by rw [hUnit 0, one_mul]; exact hV.trans_lt hSmall)
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hUnit 0, one_pow] at hBound
    linarith
  exact (hStrict ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht).ne (congrArg ℓ heq)

/-- A regular Fourier tangent orbit on a level of finite length traces a simple loop. -/
theorem exists_simple_fourierTangentPeriod {P : LatticePolygon basis} (f : P.continuousRealFourierSpace)
    {s : ℝ} (hs : IsRegularFourierLevel f s)
    (hH : (μH[1] : Measure (Torus basis)) {q | f.val q = s} ≠ ⊤)
    {x : Plane} (hx : f.val (x : Torus basis) = s) :
    ∃ (γ : ℝ → Plane) (T : ℝ), γ 0 = x ∧ 0 < T ∧
      (∀ t, HasDerivAt γ (fourierTangentField f s (γ t : Torus basis)) t) ∧
      (∀ t, f.val (γ t : Torus basis) = s) ∧
      Periodic (fun t : ℝ => (γ t : Torus basis)) T ∧
      InjOn (fun t : ℝ => (γ t : Torus basis)) (Ico 0 T) ∧
      (fun t : ℝ => (γ t : Torus basis)) '' Icc 0 T = range (fun t : ℝ => (γ t : Torus basis)) := by
  obtain ⟨γ, hγ, hD, hLevel, hUnit⟩ := exists_unitSpeed_fourierTangentCurve f hs hx
  let v (t : ℝ) := fourierTangentField f s (γ t : Torus basis)
  have hNorm (t : ℝ) : ‖v t‖ = 1 := by
    simpa only [(hD t).deriv] using hUnit t
  have hγLip : LipschitzWith 1 γ := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hD t).differentiableAt)
    intro t
    change ‖deriv γ t‖ ≤ 1
    rw [hUnit t]
  let q (t : ℝ) : Torus basis := γ t
  have hq : LipschitzWith (‖(lattice basis).toAddSubgroup.normedMk‖₊ * 1) q :=
    (lattice basis).toAddSubgroup.normedMk.lipschitz.comp hγLip
  have hvc : Continuous v := (contDiff_fourierTangentField f hs).continuous.comp hγLip.continuous
  have hNe : v 0 ≠ 0 := fun h => by simpa [h] using hNorm 0
  obtain ⟨δ, hδ, hLocal⟩ := exists_no_small_projection_returns (basis := basis) (hD 0) hNe
  obtain ⟨K, hF⟩ := exists_lipschitzWith_periodicLift (contDiff_fourierTangentField f hs)
  obtain ⟨T, hT, hPeriod, hInj, hIm⟩ := exists_simple_period_of_unit_speed_in_finite_length q hq
    (fun _ hb => eVariationOn_torusProjection_of_unitSpeed (basis := basis) hvc hD hNorm hb)
    (fun h => periodic_projection_of_equal_integralCurve hF hD h) hδ hLocal hH
    (by rintro _ ⟨t, rfl⟩; exact hLevel t)
  exact ⟨γ, T, hγ, hT, hD, hLevel, hPeriod, hInj, hIm⟩

end MinMax.FlatTorus
