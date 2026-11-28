import MinMax.FlatTorus.LatticePolygon
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Data.Set.Finite.Powerset

/-!
# Cauchy perimeter of a lattice polygon

For a convex body symmetric about zero, its directional width is twice its
support function. Integrating the support function over unoriented directions
therefore gives half the Cauchy perimeter. This convention gives twice the
segment length as the full perimeter of a degenerate segment.
-/

namespace MinMax.FlatTorus.LatticePolygon

open scoped ENNReal InnerProductSpace

variable {basis : LatticeBasis} (P : LatticePolygon basis)

/-- The support function evaluated on the direction vector `u`. -/
noncomputable def support (u : Plane) : ℝ :=
  P.generators.sup' P.nonempty_generators fun z => ⟪u, (z : Plane)⟫_ℝ

theorem continuous_support : Continuous P.support := by
  unfold support
  exact Continuous.finset_sup'_apply _ fun _ _ => continuous_id.inner continuous_const

theorem inner_le_support {x : Plane} (hx : x ∈ P.carrier) (u : Plane) :
    ⟪u, x⟫_ℝ ≤ P.support u := by
  refine (mem_convexHull_iff.mp hx) {y | ⟪u, y⟫_ℝ ≤ P.support u} ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact Finset.le_sup' (fun z : lattice basis => ⟪u, (z : Plane)⟫_ℝ) hz
  · intro x hx y hy a b ha hb hab
    change ⟪u, x⟫_ℝ ≤ P.support u at hx
    change ⟪u, y⟫_ℝ ≤ P.support u at hy
    change ⟪u, a • x + b • y⟫_ℝ ≤ P.support u
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc
      a * ⟪u, x⟫_ℝ + b * ⟪u, y⟫_ℝ ≤
          a * P.support u + b * P.support u :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = P.support u := by rw [← add_mul, hab, one_mul]

theorem abs_inner_le_support {x : Plane} (hx : x ∈ P.carrier) (u : Plane) :
    |⟪u, x⟫_ℝ| ≤ P.support u := by
  have hneg := P.inner_le_support (P.neg_mem_carrier hx) u
  rw [inner_neg_right] at hneg
  exact abs_le.mpr ⟨by linarith only [hneg], P.inner_le_support hx u⟩

theorem support_nonneg (u : Plane) : 0 ≤ P.support u := by
  simpa using P.inner_le_support P.zero_mem_carrier u

theorem support_le_iff (u : Plane) {bound : ℝ} :
    P.support u ≤ bound ↔ ∀ x ∈ P.carrier, ⟪u, x⟫_ℝ ≤ bound := by
  constructor
  · intro h x hx
    exact (P.inner_le_support hx u).trans h
  · intro h
    exact Finset.sup'_le _ _ fun _ hz => h _ (P.mem_carrier_of_mem_generators hz)

/-- The support maximum is attained at a lattice generator. -/
theorem exists_generator_eq_support (u : Plane) :
    ∃ z ∈ P.generators, P.support u = ⟪u, (z : Plane)⟫_ℝ :=
  Finset.exists_mem_eq_sup' P.nonempty_generators _

theorem support_neg (u : Plane) : P.support (-u) = P.support u := by
  apply le_antisymm
  · apply (P.support_le_iff _).mpr
    intro x hx
    simpa only [inner_neg_left, inner_neg_right] using
      P.inner_le_support (P.neg_mem_carrier hx) u
  · apply (P.support_le_iff _).mpr
    intro x hx
    simpa only [inner_neg_left, inner_neg_right, neg_neg] using
      P.inner_le_support (P.neg_mem_carrier hx) (-u)

theorem support_smul (u : Plane) (a : ℝ) : P.support (a • u) = |a| * P.support u := by
  have hpos (c : ℝ) (hc : 0 ≤ c) (v : Plane) : P.support (c • v) = c * P.support v := by
    apply le_antisymm
    · apply (P.support_le_iff _).mpr
      intro x hx
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (P.inner_le_support hx v) hc
    · obtain ⟨z, hz, hmax⟩ := P.exists_generator_eq_support v
      rw [hmax, ← real_inner_smul_left]
      exact P.inner_le_support (P.mem_carrier_of_mem_generators hz) (c • v)
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha, hpos a ha u]
  · rw [show a • u = (-a) • (-u) by simp, hpos (-a) (by linarith) (-u),
      P.support_neg, abs_of_neg ha]

/-- The width of the projection onto a direction. For a centered polygon it is
twice the support function. -/
noncomputable def directionalWidth (u : Plane) : ℝ :=
  2 * P.support u

theorem sub_inner_le_directionalWidth {x y : Plane} (hx : x ∈ P.carrier) (hy : y ∈ P.carrier)
    (u : Plane) : ⟪u, x⟫_ℝ - ⟪u, y⟫_ℝ ≤ P.directionalWidth u := by
  have hx' := P.inner_le_support hx u
  have hy' := P.inner_le_support (P.neg_mem_carrier hy) u
  rw [inner_neg_right] at hy'
  unfold directionalWidth
  linarith only [hx', hy']

/-- The two antipodal support points realize the entire directional width. -/
theorem exists_directionalWidth_extrema (u : Plane) :
    ∃ z : Plane, z ∈ P.carrier ∧ -z ∈ P.carrier ∧
      P.directionalWidth u = ⟪u, z⟫_ℝ - ⟪u, -z⟫_ℝ := by
  obtain ⟨z, hz, heq⟩ := P.exists_generator_eq_support u
  have hzP := P.mem_carrier_of_mem_generators hz
  refine ⟨z, hzP, P.neg_mem_carrier hzP, ?_⟩
  rw [directionalWidth, heq, inner_neg_right]
  ring

theorem support_le_of_subset {Q : LatticePolygon basis} (h : P.carrier ⊆ Q.carrier)
    (u : Plane) : P.support u ≤ Q.support u :=
  Finset.sup'_le _ _ fun _ hz => Q.inner_le_support (h (P.mem_carrier_of_mem_generators hz)) u

/-- Unit direction at angle `θ` in radians. -/
noncomputable def direction (θ : ℝ) : Plane :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

theorem continuous_direction : Continuous direction := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

/-- Half the perimeter, defined by the Cauchy integral of the support function. -/
noncomputable def halfPerimeter : ℝ≥0∞ :=
  ENNReal.ofReal (∫ θ in (0 : ℝ)..Real.pi, P.support (direction θ))

theorem halfPerimeter_ne_top : P.halfPerimeter ≠ ⊤ :=
  ENNReal.ofReal_ne_top

theorem halfPerimeter_mono {Q : LatticePolygon basis} (h : P.carrier ⊆ Q.carrier) :
    P.halfPerimeter ≤ Q.halfPerimeter := by
  apply ENNReal.ofReal_le_ofReal
  exact intervalIntegral.integral_mono_on Real.pi_pos.le
    ((P.continuous_support.comp continuous_direction).intervalIntegrable 0 Real.pi)
    ((Q.continuous_support.comp continuous_direction).intervalIntegrable 0 Real.pi)
    (fun θ _ => P.support_le_of_subset h (direction θ))

private theorem integral_abs_cos_sub (a : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, |Real.cos (θ - a)|) = 2 := by
  let f : ℝ → ℝ := fun θ => |Real.cos θ|
  have hperiod : Function.Periodic f Real.pi := fun θ => by
    simp [f, Real.cos_add_pi]
  have hshift : (∫ θ in (0 : ℝ)..Real.pi, |Real.cos (θ - a)|) =
      ∫ θ in (0 : ℝ)..Real.pi, |Real.cos (θ - Real.pi / 2)| := by
    change (∫ θ in (0 : ℝ)..Real.pi, f (θ - a)) =
      ∫ θ in (0 : ℝ)..Real.pi, f (θ - Real.pi / 2)
    simp only [intervalIntegral.integral_comp_sub_right]
    simpa only [sub_eq_neg_add, add_zero] using
      hperiod.intervalIntegral_add_eq (-a) (-(Real.pi / 2))
  rw [hshift]
  calc
    (∫ θ in (0 : ℝ)..Real.pi, |Real.cos (θ - Real.pi / 2)|) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      simp [Real.cos_sub, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)]
    _ = 2 := by simp; norm_num

/-- Each vector has total absolute projection over unoriented directions equal to twice its norm. -/
theorem integral_abs_inner_direction (x : Plane) :
    (∫ θ in (0 : ℝ)..Real.pi, |⟪direction θ, x⟫_ℝ|) = 2 * ‖x‖ := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hnorm : ‖z‖ = ‖x‖ := by
    rw [Complex.norm_def, EuclideanSpace.norm_eq]
    congr 1
    simp [z, Complex.normSq_apply, Fin.sum_univ_two, pow_two]
  have hinner (θ : ℝ) : ⟪direction θ, x⟫_ℝ = ‖z‖ * Real.cos (θ - z.arg) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply, Real.cos_sub]
    change Real.cos θ * x 0 + Real.sin θ * x 1 = _
    rw [← show z.re = x 0 from rfl, ← show z.im = x 1 from rfl,
      ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
    ring
  simp only [hinner, abs_mul, abs_of_nonneg (norm_nonneg z)]
  rw [intervalIntegral.integral_const_mul, integral_abs_cos_sub, hnorm, mul_comm]

/-- A point of a centered lattice polygon contributes at least twice its norm to
the half-perimeter. -/
theorem ofReal_two_mul_norm_le_halfPerimeter {x : Plane} (hx : x ∈ P.carrier) :
    ENNReal.ofReal (2 * ‖x‖) ≤ P.halfPerimeter := by
  rw [halfPerimeter, ← integral_abs_inner_direction x]
  apply ENNReal.ofReal_le_ofReal
  exact intervalIntegral.integral_mono_on Real.pi_pos.le
    ((continuous_direction.inner continuous_const).abs.intervalIntegrable 0 Real.pi)
    ((P.continuous_support.comp continuous_direction).intervalIntegrable 0 Real.pi)
    (fun θ _ => P.abs_inner_le_support hx (direction θ))

/-- For the centered segment with endpoints `z` and `-z`, the half-perimeter
is twice the norm of `z`. -/
theorem halfPerimeter_ofSegment (z : lattice basis) :
    (ofSegment z).halfPerimeter = ENNReal.ofReal (2 * ‖(z : Plane)‖) := by
  classical
  unfold halfPerimeter
  have hsupport (u : Plane) : (ofSegment z).support u = |⟪u, (z : Plane)⟫_ℝ| := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro w hw
      change w ∈ ({z, -z} : Finset (lattice basis)) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact le_abs_self _
      · simpa only [Submodule.coe_neg, inner_neg_right] using neg_le_abs ⟪u, (z : Plane)⟫_ℝ
    · exact (ofSegment z).abs_inner_le_support
        ((ofSegment z).mem_carrier_of_mem_generators (by simp [ofSegment])) u
  simp only [hsupport, integral_abs_inner_direction]

/-- Every finite half-perimeter bound leaves only finitely many lattice polygons. -/
theorem finite_halfPerimeter_sublevel (basis : LatticeBasis) {bound : ℝ≥0∞}
    (hbound : bound ≠ ⊤) : {Q : LatticePolygon basis | Q.halfPerimeter ≤ bound}.Finite := by
  let points : Set (lattice basis) :=
    {z | (z : Plane) ∈ Metric.closedBall 0 (bound.toReal / 2)}
  have hpoints : points.Finite := finite_lattice_inter basis Metric.isBounded_closedBall
  let generators : LatticePolygon basis → Set (lattice basis) := fun Q => Q.generators
  have hinj : Function.Injective generators := by
    intro Q R h
    have hgen : Q.generators = R.generators := Finset.coe_injective h
    cases Q
    cases R
    cases hgen
    rfl
  apply (hpoints.powerset.preimage hinj.injOn).subset
  intro Q hQ z hz
  have hnorm := Q.ofReal_two_mul_norm_le_halfPerimeter (Q.mem_carrier_of_mem_generators hz)
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hbound).mp (hnorm.trans hQ)
  change (z : Plane) ∈ Metric.closedBall 0 (bound.toReal / 2)
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith

/-- Any nonempty class of lattice polygons contains one of least half-perimeter. -/
theorem exists_min_halfPerimeter {admissible : LatticePolygon basis → Prop}
    (hexists : ∃ Q, admissible Q) :
    ∃ Q, admissible Q ∧ ∀ R, admissible R → Q.halfPerimeter ≤ R.halfPerimeter := by
  obtain ⟨Q₀, hQ₀⟩ := hexists
  let s : Set (LatticePolygon basis) :=
    {Q | admissible Q ∧ Q.halfPerimeter ≤ Q₀.halfPerimeter}
  have hs : s.Finite :=
    (finite_halfPerimeter_sublevel basis Q₀.halfPerimeter_ne_top).subset (fun _ h => h.2)
  have hs₀ : s.Nonempty := ⟨Q₀, hQ₀, le_rfl⟩
  obtain ⟨Q, hQ, hmin⟩ := s.exists_min_image halfPerimeter hs hs₀
  refine ⟨Q, hQ.1, fun R hR => ?_⟩
  by_cases hle : R.halfPerimeter ≤ Q₀.halfPerimeter
  · exact hmin R ⟨hR, hle⟩
  · exact hQ.2.trans (le_of_not_ge hle)

end MinMax.FlatTorus.LatticePolygon
