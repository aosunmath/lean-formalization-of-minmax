import MinMax.FlatTorus.AffineInvariantRectifiableFlatCosts
import MinMax.FlatTorus.AffineFixedIndicatorClasses
import MinMax.FlatTorus.TorusAmbientWindingSeparation
import MinMax.FlatTorus.TorusIndicatorCompactness

/-! # Optimal invariant indicator decompositions -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

set_option maxHeartbeats 1200000 in
/-- An invariant finite-perimeter indicator boundary attains its ambient flat norm
with an invariant finite-perimeter remainder and an invariant filling. -/
theorem exists_invariantIndicatorDecomposition_eq_flatNorm
    (f : FinitePerimeterFilling basis) (hf : ∀ g : G, A.transportIndicatorFilling g f.val = f.val) :
    ∃ e v : FinitePerimeterFilling basis,
      (∀ g : G, A.transportIndicatorFilling g e.val = e.val) ∧
      (∀ g : G, A.transportIndicatorFilling g v.val = v.val) ∧
      torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ f.val) =
        torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ e.val) +
          torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ v.val) ∧
      (torusAreaDensityPerimeter e.val.val).toReal + ‖v.val.val‖ =
        ‖torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ f.val)‖ := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  let X := IndicatorFilling (latticeArea basis)
  let J (u : X) := torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ u)
  let P (u : X) := torusAreaDensityPerimeter u.val
  let c := ‖J f.val‖
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε₁ (n : ℕ) : ε n ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hεLim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose e v hE hV hEq hCost using fun n => A.exists_invariantIndicatorDecomposition_near_flatNorm f hf (hε n)
  have hMass (u : FinitePerimeterFilling basis) : HasTorusAmbientMassBound (J u.val) (P u.val).toReal := by
    apply (hasTorusAmbientMassBound_iff_indicatorPerimeter_le _ ENNReal.toReal_nonneg).mpr
    change torusIndicatorClassPerimeter (IndicatorFilling.project _ u.val) ≤
      ENNReal.ofReal (torusAreaDensityPerimeter u.val.val).toReal
    rw [torusIndicatorClassPerimeter_project, ENNReal.ofReal_toReal u.property]
  have hCap (n : ℕ) : (P (e n).val).toReal ≤ c + 1 := by
    linarith only [hCost n, norm_nonneg (v n).val.val, hε₁ n]
  have hPB (n : ℕ) : P (e n).val ≤ ENNReal.ofReal (c + 1) := by
    exact (ENNReal.ofReal_toReal (e n).property).symm.le.trans (ENNReal.ofReal_le_ofReal (hCap n))
  have hVB (n : ℕ) : P (v n).val ≤ ENNReal.ofReal ((P f.val).toReal + (c + 1)) := by
    have hVeq : J (v n).val = J f.val + J (e n).val := by
      calc
        J (v n).val = (J (e n).val + J (e n).val) + J (v n).val := by
          rw [torusAmbientFlatChains_add_self, zero_add]
        _ = (J (e n).val + J (v n).val) + J (e n).val := by ac_rfl
        _ = J f.val + J (e n).val :=
          congrArg (fun y => y + J (e n).val) (hEq n).symm
    have h := (hMass f).add ((hMass (e n)).mono_bound (hCap n))
    rw [← hVeq] at h
    have hPos : 0 ≤ (P f.val).toReal + (c + 1) := by positivity
    have h' := (hasTorusAmbientMassBound_iff_indicatorPerimeter_le
      (IndicatorFilling.project _ (v n).val) hPos).mp h
    rwa [torusIndicatorClassPerimeter_project] at h'
  have hCompact := (isCompact_torusIndicatorFillings_perimeter_le (basis := basis)
    (B := c + 1) (by positivity)).prod
    (isCompact_torusIndicatorFillings_perimeter_le (basis := basis)
      (B := (P f.val).toReal + (c + 1)) (by positivity))
  let w (n : ℕ) : X × X := ((e n).val, (v n).val)
  obtain ⟨⟨a, b⟩, hab, k, hk, hLim⟩ := hCompact.tendsto_subseq (x := w) fun n => ⟨hPB n, hVB n⟩
  have ha : Tendsto (fun n => (e (k n)).val) atTop (𝓝 a) := (continuous_fst.tendsto (a, b)).comp hLim
  have hb : Tendsto (fun n => (v (k n)).val) atTop (𝓝 b) := (continuous_snd.tendsto (a, b)).comp hLim
  have hInvariant (w : ℕ → X) (u : X) (hL : Tendsto w atTop (𝓝 u))
      (hW : ∀ n g, A.transportIndicatorFilling g (w n) = w n) (g : G) :
      A.transportIndicatorFilling g u = u :=
    tendsto_nhds_unique ((A.continuous_transportIndicatorFilling g).continuousAt.tendsto.comp hL)
      (by simpa only [Function.comp_def, hW] using hL)
  have hAFin : P a ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hab.1
  have hBFin : P b ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hab.2
  have hJ : Continuous J := isometry_torusIndicatorBoundaryInAmbientCompletion.continuous.comp continuous_quotient_mk'
  have hSum : J f.val = J a + J b := by
    have hConst : Tendsto (fun n => J (e (k n)).val + J (v (k n)).val) atTop (𝓝 (J f.val)) := by
      have hPoint : (fun n => J (e (k n)).val + J (v (k n)).val) = (fun _ : ℕ => J f.val) :=
        funext fun n => (hEq (k n)).symm
      rw [hPoint]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hConst (((hJ.tendsto a).comp ha).add ((hJ.tendsto b).comp hb))
  let C (z : X × X) := P z.1 + ENNReal.ofReal ‖z.2.val‖
  have hLower : LowerSemicontinuous C :=
    ((lowerSemicontinuous_torusAreaDensityPerimeter.comp continuous_subtype_val).comp continuous_fst).add
      (ENNReal.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd).norm).lowerSemicontinuous
  have hBt : Tendsto (fun n => ENNReal.ofReal (c + ε (k n))) atTop (𝓝 (ENNReal.ofReal c)) := by
    simpa only [add_zero, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (c + 0)).comp
      (tendsto_const_nhds.add (hεLim.comp hk.tendsto_atTop))
  have hOp : C (a, b) ≤ ENNReal.ofReal c := by
    apply hLower.isClosed_epigraph.mem_of_tendsto (hLim.prodMk_nhds hBt)
    apply Eventually.of_forall
    intro n
    change torusAreaDensityPerimeter (e (k n)).val.val + ENNReal.ofReal ‖(v (k n)).val.val‖ ≤ _
    rw [← ENNReal.ofReal_toReal (e (k n)).property,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hCost (k n)).le
  have hOpReal : (P a).toReal + ‖b.val‖ ≤ c := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hOp
    change (P a + ENNReal.ofReal ‖b.val‖).toReal ≤ (ENNReal.ofReal c).toReal at h
    rwa [ENNReal.toReal_add hAFin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (norm_nonneg _)] at h
  have hBest : c ≤ (P a).toReal + ‖b.val‖ := by
    change ‖J f.val‖ ≤ _
    rw [hSum]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_le_of_hasTorusAmbientMassBound _ (hMass ⟨a, hAFin⟩))
      (norm_torusIndicatorBoundaryInAmbientCompletion_le_area b))
  exact ⟨⟨a, hAFin⟩, ⟨b, hBFin⟩, hInvariant _ a ha (fun n => hE (k n)),
    hInvariant _ b hb (fun n => hV (k n)), hSum, le_antisymm hOpReal hBest⟩

end MinMax.FlatTorus.AffineTorusAction
