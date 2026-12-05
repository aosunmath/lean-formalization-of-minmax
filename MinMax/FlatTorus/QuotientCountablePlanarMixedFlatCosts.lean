import MinMax.FlatTorus.QuotientIntrinsicPlanarFilling
import MinMax.FlatTorus.QuotientPlanarMixedFlatCosts

/-! # Flat costs over countable planar fillings -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Allow countably many planar densities with mutually disjoint quotient
images as the filling part of a relative mixed decomposition. -/
def relativeCountablePlanarMixedFlatCosts (T : TorusIntegerFlatPresentation basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Set ℝ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let p := fun x : Plane => torusOrbitProjection G basis (x : Torus basis)
  exact {c | ∃ (R : TorusIntegerRectifiableOne basis) (H : TorusIntegerFlatPresentation basis)
    (V : ℕ → Set Plane) (a : ∀ n, Lp ℝ 1 ((volume : Measure Plane).restrict (V n))),
      (∀ n, MeasurableSet (V n)) ∧ (∀ n, (volume : Measure Plane) (V n) ≠ ∞) ∧
      (∀ n, InjOn p (V n)) ∧ Pairwise (Disjoint on fun n => p '' V n) ∧
      (∀ n, ∀ᵐ x ∂((volume : Measure Plane).restrict (V n)), ∃ k : ℤ, a n x = k) ∧
      (∑' n, ‖a n‖ₑ) < ∞ ∧
      (∀ (f : {f : LipschitzTest (TorusOrbit G basis) // A.IsRelativeCoefficientTest f}) π,
        A.relativeProjectedMixedAction T f π - A.relativeProjectedMixedAction (2 • H) f π =
        (A.quotientRectifiableMetricOneCurrent R).action f.val π +
          ∑' n, A.quotientPlanarDensityBoundary (V n) (a n) f.val π) ∧
      c = R.toVectorMeasure.variation.real univ + (∑' n, ‖a n‖ₑ).toReal}

/-- Countable planar fillings give projected decompositions at equal cost. -/
theorem relativeCountablePlanarMixedFlatCosts_subset_projected (T : TorusIntegerFlatPresentation basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativeCountablePlanarMixedFlatCosts T ⊆ A.relativeProjectedMixedFlatCosts T := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  rintro c ⟨R, H, V, a, hV, hFinite, hInj, hDis, hInt, hSum, hEq, rfl⟩
  obtain ⟨u, hNorm, hArea⟩ := A.exists_quotientMetricAreaAction_of_disjoint_planar_densities
    V hV hFinite a hInt hSum hInj hDis
  refine ⟨(R.toRectifiableMeasure, u), H, ?_, ?_⟩
  · rw [map_sub]
    funext f π
    change A.relativeProjectedMixedAction T f π -
      A.relativeProjectedMixedAction (R.toRectifiableMeasure, u) f π =
        A.relativeProjectedMixedAction (2 • H) f π
    have hBoundary : (∑' n, A.quotientPlanarDensityBoundary (V n) (a n) f.val π) =
        A.quotientMetricAreaAction u.val (LipschitzTest.const 1) f.val π := by
      simpa only [quotientPlanarDensityBoundary, LipschitzTest.const, mul_one] using
        (hArea (LipschitzTest.const 1) f.val π).tsum_eq
    rw [A.relativeProjectedMixedAction_apply, ← hBoundary]
    linarith only [hEq f π]
  · change R.toVectorMeasure.variation.real univ + (∑' n, ‖a n‖ₑ).toReal =
      R.toVectorMeasure.variation.real univ + ‖u.val‖
    rw [← hNorm, toReal_enorm]

set_option maxHeartbeats 600000 in
/-- A single admissible planar sheet is a countable filling with all the
remaining patches empty. -/
theorem relativePlanarMixedFlatCosts_subset_countable (T : TorusIntegerFlatPresentation basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativePlanarMixedFlatCosts T ⊆ A.relativeCountablePlanarMixedFlatCosts T := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  rintro c ⟨R, H, W, w, hW, hFinite, hInj, _, hInt, hEq, rfl⟩
  let V : ℕ → Set Plane
    | 0 => W
    | _ + 1 => ∅
  let a : ∀ n, Lp ℝ 1 ((volume : Measure Plane).restrict (V n))
    | 0 => w
    | _ + 1 => 0
  have hNorm : (∑' n, ‖a n‖ₑ) = ‖w‖ₑ := by
    rw [tsum_eq_single (f := fun n => ‖a n‖ₑ) 0]
    intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact enorm_zero
  refine ⟨R, H, V, a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | n)
    · exact hW
    · exact MeasurableSet.empty
  · rintro (_ | n)
    · exact hFinite
    · exact (measure_empty (μ := (volume : Measure Plane))).trans_ne ENNReal.zero_ne_top
  · rintro (_ | n)
    · exact hInj
    · exact injOn_empty _
  · intro m n hmn
    cases m <;> cases n <;> simp_all [Function.onFun, V]
  · rintro (_ | n)
    · exact hInt
    · change ∀ᵐ x ∂((volume : Measure Plane).restrict ∅), _
      apply ae_iff.mpr
      simp
  · rw [hNorm]
    exact enorm_lt_top
  · intro f π
    rw [tsum_eq_single 0]
    · exact hEq f π
    · intro n hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => simp [V, quotientPlanarDensityBoundary]
  · rw [hNorm, toReal_enorm]

/-- The full infimum is unchanged when the projected area fillings are
replaced by countably many independent planar densities. -/
theorem sInf_relativeCountablePlanarMixedFlatCosts_eq_projected
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T : TorusIntegerFlatPresentation basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    sInf (A.relativeCountablePlanarMixedFlatCosts T) = sInf (A.relativeProjectedMixedFlatCosts T) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let C := A.relativeCountablePlanarMixedFlatCosts T
  let M := A.relativeProjectedMixedFlatCosts T
  have hMne : M.Nonempty := by
    refine ⟨_, T, 0, ?_, rfl⟩
    rw [sub_self, nsmul_zero]
  have hSubset : C ⊆ M := A.relativeCountablePlanarMixedFlatCosts_subset_projected T
  have hCofinal : ∀ c ∈ M, ∃ d ∈ C, d ≤ c := by
    intro c hc
    obtain ⟨d, hd, hdc⟩ := A.exists_planarMixedFlatCost_le_of_mem_projected hEffective T c hc
    exact ⟨d, A.relativePlanarMixedFlatCosts_subset_countable T hd, hdc⟩
  have hCne : C.Nonempty := by
    obtain ⟨c, hc⟩ := hMne
    obtain ⟨d, hd, _⟩ := hCofinal c hc
    exact ⟨d, hd⟩
  have hMb : BddBelow M := ⟨_, fun c => A.norm_relativeProjectedMixedReduction_le_of_mem_mixedCosts T c
    (A.relativeProjectedMixedReduction_eq_zero_of_tests hEffective)⟩
  refine le_antisymm (le_csInf hMne ?_) (le_csInf hCne fun c hc => csInf_le hMb (hSubset hc))
  intro c hc
  obtain ⟨d, hd, hdc⟩ := hCofinal c hc
  exact (csInf_le (hMb.mono hSubset) hd).trans hdc

end MinMax.FlatTorus.AffineTorusAction
