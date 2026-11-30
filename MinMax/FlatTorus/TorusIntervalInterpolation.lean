import MinMax.FlatTorus.TorusControlledMassInterpolation
import MinMax.VolumeSpectrum.IntervalPathGluing
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Mass-continuous approximation on an interval

A uniformly fine parameter mesh and the pairwise torus interpolation
theorem give a mass-continuous replacement with fixed endpoints.
-/

namespace MinMax.FlatTorus

open MeasureTheory Metric Set
open scoped ENNReal unitInterval

variable {basis : LatticeBasis}

/-- A flat-continuous interval family with uniform no concentration admits
a uniformly flat-close mass-continuous approximation with fixed endpoints
and arbitrarily small increase in its maximal perimeter. -/
theorem exists_massContinuous_interval_approximation
    (b : C(I, IndicatorFilling.ComplementQuotient (latticeArea basis)))
    (f : I → FinitePerimeterFilling basis)
    (hf : ∀ t, (finitePerimeterIndicatorClass (f t)).val = b t)
    (U : I → VectorMeasure (Torus basis) Plane) [∀ t, IsFiniteMeasure (U t).variation]
    (hU : ∀ t (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f t).val.val =
      vectorMeasureOneFormEval (U t) ω.val)
    (hSmall : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ t x, (U t).variation (ball x r) ≤ ENNReal.ofReal ε)
    (M : ℝ) (hM : ∀ t, (U t).variation.real univ ≤ M) {τ : ℝ} (hτ : 0 < τ) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ a : C(I, FinitePerimeterIndicatorClass basis),
      a 0 = finitePerimeterIndicatorClass (f 0) ∧ a 1 = finitePerimeterIndicatorClass (f 1) ∧
      ∀ t, torusIndicatorFlatDist (a t).val (b t) ≤ τ ∧ torusFinitePerimeterClassPerimeter (a t) ≤ M + τ := by
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := torusIndicatorFlatMetric (basis := basis)
  have hHalf := half_pos hτ
  obtain ⟨rMax, ε, hR, hε, hRefine⟩ := exists_indicatorMassPath_of_small_flatDist_at_scale (basis := basis) hHalf
  obtain ⟨r₀, hr₀, hBall⟩ := hSmall (ε / 4) (by positivity)
  let r := min r₀ rMax
  have hr : 0 < r := lt_min hr₀ hR
  have hB (t : I) (x : Torus basis) : (U t).variation (ball x r) ≤ ENNReal.ofReal (ε / 4) :=
    (measure_mono (ball_subset_ball (min_le_left _ _))).trans (hBall t x)
  obtain ⟨η, hη, hPath⟩ := hRefine r hr (min_le_right _ _)
  have hb : UniformContinuous (fun t : I => b t) := CompactSpace.uniformContinuous_of_continuous b.continuous
  obtain ⟨δ, hδ, hCont⟩ := Metric.uniformContinuous_iff.mp hb
    (min η (τ / 2)) (lt_min hη hHalf)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1 / δ))
  have hNpos : 0 < N := by
    have h : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hN)
    exact_mod_cast h
  have hReal : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hStep : 1 / (N : ℝ) < δ := by
    have h := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hN)
    exact (div_lt_iff₀ hReal).mpr (by rwa [mul_comm])
  let s (k : ℕ) : I := projIcc 0 1 zero_le_one ((k : ℝ) / N)
  have hs (k : ℕ) (hk : k ≤ N) : (s k : ℝ) = (k : ℝ) / N := by
    have hMem : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hReal.le, (div_le_one hReal).mpr (by exact_mod_cast hk)⟩
    exact congrArg Subtype.val (projIcc_of_mem (h := zero_le_one) hMem)
  have hs₀ : s 0 = 0 := by apply Subtype.ext; rw [hs 0 (Nat.zero_le _)]; simp
  have hs₁ : s N = 1 := by apply Subtype.ext; rw [hs N le_rfl, div_self hReal.ne']; rfl
  let a (k : ℕ) := finitePerimeterIndicatorClass (f (s k))
  have hEdges (k : Fin N) : ∃ γ : Path (a k.val) (a (k.val + 1)),
      ∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤ M + τ / 2 ∧
        torusIndicatorFlatDist (γ t).val (b (s k.val)) ≤ τ / 2 := by
    have hk : k.val + 1 ≤ N := k.isLt
    have hDist : dist (s k.val) (s (k.val + 1)) = 1 / (N : ℝ) := by
      rw [dist_comm]
      change |(s (k.val + 1) : ℝ) - (s k.val : ℝ)| = _
      rw [hs _ hk, hs _ k.isLt.le, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
        abs_of_nonneg (one_div_nonneg.mpr hReal.le)]
    have hNear := (hCont (hDist.trans_lt hStep)).trans_le (min_le_left _ _)
    have hFlat : torusIndicatorFlatDist (a k.val).val (a (k.val + 1)).val < η := by
      change torusIndicatorFlatDist (finitePerimeterIndicatorClass (f (s k.val))).val
        (finitePerimeterIndicatorClass (f (s (k.val + 1)))).val < η
      rw [hf, hf]
      exact hNear
    obtain ⟨γ, hγ⟩ := hPath (f (s k.val)) (f (s (k.val + 1))) (U (s k.val)) (U (s (k.val + 1)))
      (hU _) (hU _) (hB _) (hB _) hFlat
    refine ⟨γ, fun t => ⟨(hγ t).1.trans (add_le_add (max_le (hM _) (hM _)) le_rfl), ?_⟩⟩
    rw [← hf (s k.val)]
    exact (hγ t).2
  choose γ hγ using hEdges
  obtain ⟨A, hA₀, hA₁, hA⟩ := exists_continuous_glue_interval_paths hNpos a γ
  refine ⟨A, hA₀.trans (congrArg (finitePerimeterIndicatorClass ∘ f) hs₀),
    hA₁.trans (congrArg (finitePerimeterIndicatorClass ∘ f) hs₁), fun t => ?_⟩
  obtain ⟨k, hlo, hhi⟩ := exists_unitInterval_mesh_edge hNpos t
  rw [hA k t hlo hhi]
  let z := projIcc 0 1 zero_le_one ((N : ℝ) * (t : ℝ) - k.val)
  have hlo' : (k.val : ℝ) / N ≤ (t : ℝ) := (div_le_iff₀ hReal).mpr (hlo.trans_eq (mul_comm _ _))
  have hhi' : (t : ℝ) ≤ ((k.val : ℝ) + 1) / N := (le_div_iff₀ hReal).mpr ((mul_comm _ _).trans_le hhi)
  have hDist : dist (s k.val) t ≤ 1 / (N : ℝ) := by
    rw [dist_comm]
    change |(t : ℝ) - (s k.val : ℝ)| ≤ _
    rw [hs _ k.isLt.le, abs_of_nonneg (sub_nonneg.mpr hlo')]
    calc
      _ ≤ ((k.val : ℝ) + 1) / N - (k.val : ℝ) / N := sub_le_sub_right hhi' _
      _ = _ := by rw [← sub_div, add_sub_cancel_left]
  have hBClose := (hCont (hDist.trans_lt hStep)).trans_le (min_le_right _ _)
  refine ⟨?_, (hγ k z).1.trans (add_le_add le_rfl (half_le_self hτ.le))⟩
  change dist (γ k z).val (b t) ≤ τ
  exact (dist_triangle _ (b (s k.val)) _).trans ((add_le_add (hγ k z).2 hBClose.le).trans_eq (add_halves τ))

end MinMax.FlatTorus
