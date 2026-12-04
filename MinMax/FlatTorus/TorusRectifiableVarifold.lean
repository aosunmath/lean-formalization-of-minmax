import MinMax.FlatTorus.TorusOrientedRectifiableFlatCompactness
import MinMax.FlatTorus.TorusRectifiableTangentTests

/-! # Tangent-line measures of torus cycles

In the flat trivialization a unit vector represents its tangent line by the
matrix of the rank-one orthogonal projection onto that line. The resulting
measure records position and the unoriented tangent line.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The matrix of the orthogonal projection onto a unit vector's line. -/
def tangentProjector (v : Plane) : Fin 2 → Fin 2 → ℝ := fun i j => v i * v j

theorem continuous_tangentProjector : Continuous tangentProjector :=
  continuous_pi fun i => continuous_pi fun j =>
    (PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)

@[simp] theorem tangentProjector_neg (v : Plane) : tangentProjector (-v) = tangentProjector v := by
  ext i j
  simp [tangentProjector, PiLp.neg_apply]

/-- Two vectors have the same rank-one matrix precisely when they differ
by a sign. In particular the matrix distinguishes unoriented unit lines. -/
theorem tangentProjector_eq_iff (v w : Plane) :
    tangentProjector v = tangentProjector w ↔ w = v ∨ w = -v := by
  constructor
  · intro h
    have hEq (i j : Fin 2) : v i * v j = w i * w j := congrFun (congrFun h i) j
    by_cases hv : v = 0
    · left
      subst v
      ext i
      have hi := hEq i i
      simp only [PiLp.zero_apply, zero_mul] at hi ⊢
      exact (mul_eq_zero.mp hi.symm).elim id id
    · obtain ⟨i, hi⟩ : ∃ i : Fin 2, v i ≠ 0 := by
        by_contra! hZero
        apply hv
        ext j
        exact hZero j
      have hPair : (w i - v i) * (w i + v i) = 0 := by nlinarith only [hEq i i]
      rcases mul_eq_zero.mp hPair with hp | hn
      · have hSame := sub_eq_zero.mp hp
        left
        ext j
        apply mul_left_cancel₀ hi
        simpa only [hSame] using (hEq i j).symm
      · have hNeg := eq_neg_of_add_eq_zero_left hn
        right
        ext j
        simp only [PiLp.neg_apply]
        apply mul_left_cancel₀ hi
        have hj := hEq i j
        rw [hNeg, neg_mul] at hj
        rw [mul_neg, hj, neg_neg]
  · rintro (rfl | rfl)
    · rfl
    · exact (tangentProjector_neg _).symm

private def TorusIntegerRectifiableOne.tangentLineMap (R : TorusIntegerRectifiableOne basis) :
    Torus basis → Torus basis × (Fin 2 → Fin 2 → ℝ) := fun q => (q, tangentProjector (R.tangent q))

private theorem TorusIntegerRectifiableOne.measurable_tangentLineMap (R : TorusIntegerRectifiableOne basis) :
    Measurable R.tangentLineMap := measurable_id.prodMk (continuous_tangentProjector.measurable.comp R.orientation.measurable)

/-- The varifold of a rectifiable cycle, with lines represented by their
projector matrices in the global flat trivialization. -/
noncomputable def TorusIntegerRectifiableOne.tangentLineMeasure (R : TorusIntegerRectifiableOne basis) :
    FiniteMeasure (Torus basis × (Fin 2 → Fin 2 → ℝ)) :=
  ⟨R.toVectorMeasure.variation.map R.tangentLineMap, inferInstance⟩

private noncomputable def pullTangentLineTest (φ : (Torus basis × (Fin 2 → Fin 2 → ℝ)) →ᵇ ℝ) :
    (Torus basis × Plane) →ᵇ ℝ :=
  φ.compContinuous ⟨fun p => (p.1, tangentProjector p.2), continuous_fst.prodMk (continuous_tangentProjector.comp continuous_snd)⟩

private theorem pullTangentLineTest_even (φ : (Torus basis × (Fin 2 → Fin 2 → ℝ)) →ᵇ ℝ)
    (q : Torus basis) (v : Plane) : pullTangentLineTest φ (q, -v) = pullTangentLineTest φ (q, v) := by
  change φ (q, tangentProjector (-v)) = φ (q, tangentProjector v)
  rw [tangentProjector_neg]

private theorem integral_tangentLineMeasure (R : TorusIntegerRectifiableOne basis)
    (φ : (Torus basis × (Fin 2 → Fin 2 → ℝ)) →ᵇ ℝ) :
    (∫ z, φ z ∂(R.tangentLineMeasure : Measure _)) = R.tangentTestIntegral (pullTangentLineTest φ) :=
  integral_map R.measurable_tangentLineMap.aemeasurable φ.continuous.aestronglyMeasurable

/-- Forgetting the tangent line gives the original variation measure. -/
@[simp] theorem TorusIntegerRectifiableOne.map_fst_tangentLineMeasure
    (R : TorusIntegerRectifiableOne basis) :
    (R.tangentLineMeasure : Measure (Torus basis × (Fin 2 → Fin 2 → ℝ))).map Prod.fst = R.toVectorMeasure.variation := by
  change (R.toVectorMeasure.variation.map R.tangentLineMap).map Prod.fst = _
  rw [Measure.map_map measurable_fst R.measurable_tangentLineMap]
  exact Measure.map_id

/-- The varifold has the same mass as the oriented rectifiable measure. -/
@[simp] theorem TorusIntegerRectifiableOne.ennreal_mass_tangentLineMeasure
    (R : TorusIntegerRectifiableOne basis) :
    (R.tangentLineMeasure.mass : ℝ≥0∞) = R.toVectorMeasure.variation univ := by
  rw [FiniteMeasure.ennreal_mass]
  change R.toVectorMeasure.variation.map R.tangentLineMap univ = _
  rw [Measure.map_apply R.measurable_tangentLineMap MeasurableSet.univ, preimage_univ]

/-- The varifold depends only on the ambient class among its closed
mass-attaining rectifiable representatives. -/
theorem TorusIntegerRectifiableOne.tangentLineMeasure_eq_of_modTwoClass_eq
    (R S : TorusIntegerRectifiableOne basis)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0) (hS : HasTorusFiniteOrientedBoundary S.toVectorMeasure 0)
    (hClass : R.modTwoClass = S.modTwoClass)
    (hRM : R.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound R.modTwoClass b})
    (hSM : S.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound S.modTwoClass b}) :
    R.tangentLineMeasure = S.tangentLineMeasure := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro φ
  rw [integral_tangentLineMeasure, integral_tangentLineMeasure]
  exact R.tangentTestIntegral_eq_of_modTwoClass_eq S hR hS hClass hRM hSM _ (pullTangentLineTest_even φ)

/-- Strict convergence implies weak convergence of the associated varifolds. -/
theorem tendsto_tangentLineMeasure_of_strict_convergence
    (R : ℕ → TorusIntegerRectifiableOne basis) (S : TorusIntegerRectifiableOne basis)
    {C : ℝ≥0} (hBound : ∀ n, (R n).toVectorMeasure.variation univ ≤ (C : ℝ≥0∞))
    (hMass : Tendsto (fun n => (R n).toVectorMeasure.variation.real univ) atTop (𝓝 (S.toVectorMeasure.variation.real univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (R n).toVectorMeasure ω) atTop (𝓝 (vectorMeasureOneFormEval S.toVectorMeasure ω))) :
    Tendsto (fun n => (R n).tangentLineMeasure) atTop (𝓝 S.tangentLineMeasure) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  simp_rw [integral_tangentLineMeasure]
  exact tendsto_tangentTestIntegral_of_strict_convergence R S hBound hMass hWeak _ (pullTangentLineTest_even φ)

set_option maxHeartbeats 900000 in
/-- For closed rectifiable torus cycles, ambient mod-two flat convergence
and convergence of mass to that of a minimizing representative imply weak
convergence of their varifolds. The orientations may vary with the sequence. -/
theorem tendsto_tangentLineMeasure_of_modTwo_flat_and_mass
    (R : ℕ → TorusIntegerRectifiableOne basis) (S : TorusIntegerRectifiableOne basis)
    (hR : ∀ n, HasTorusFiniteOrientedBoundary (R n).toVectorMeasure 0)
    (hS : HasTorusFiniteOrientedBoundary S.toVectorMeasure 0)
    (hMin : S.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound S.modTwoClass b})
    (hFlat : Tendsto (fun n => (R n).modTwoClass) atTop (𝓝 S.modTwoClass))
    (hMass : Tendsto (fun n => (R n).toVectorMeasure.variation.real univ) atTop
      (𝓝 (S.toVectorMeasure.variation.real univ))) :
    Tendsto (fun n => (R n).tangentLineMeasure) atTop (𝓝 S.tangentLineMeasure) := by
  obtain ⟨B, hB⟩ := hMass.bddAbove_range
  have hBound (n : ℕ) : (R n).toVectorMeasure.variation.real univ ≤ B := hB (mem_range_self n)
  have hBoundENN (n : ℕ) : (R n).toVectorMeasure.variation univ ≤ (B.toNNReal : ℝ≥0∞) := by
    have h := ENNReal.ofReal_le_ofReal (hBound n)
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨T, k, _, hk, hT, _, _, hWeak, _, _, hModTwo⟩ :=
    exists_subseq_rectifiableCycles_with_integral_flatFillings (fun n => R (r n))
      (fun n => hR (r n)) (fun n => hBound (r n))
  have hSeq := hr.comp hk.tendsto_atTop
  have hClass : T.modTwoClass = S.modTwoClass := tendsto_nhds_unique hModTwo (hFlat.comp hSeq)
  have hUpper : T.toVectorMeasure.variation.real univ ≤ S.toVectorMeasure.variation.real univ :=
    torusVectorMeasure_variation_le_of_weak_convergence (fun n => (R (r (k n))).toVectorMeasure) T.toVectorMeasure
      (fun _ => le_rfl) (hMass.comp hSeq) (fun ω _ => hWeak ω)
  have hInf : sInf {b | HasTorusAmbientMassBound S.modTwoClass b} ≤ T.toVectorMeasure.variation.real univ := by
    rw [← hClass]
    exact csInf_le (bddBelow_torusAmbientMassBounds _) T.hasAmbientMassBound_modTwoClass
  have hEqual := hUpper.antisymm (hMin.trans hInf)
  have hLimit := tendsto_tangentLineMeasure_of_strict_convergence (fun n => R (r (k n))) T
    (fun n => hBoundENN (r (k n))) (hEqual.symm ▸ hMass.comp hSeq) (fun ω _ => hWeak ω)
  have hMeasure := T.tangentLineMeasure_eq_of_modTwoClass_eq S hT hS hClass
    (by rw [hClass]; exact hUpper.trans hMin) hMin
  exact ⟨k, hMeasure ▸ hLimit⟩

/-- For the varifold of a torus cycle, weak convergence gives convergence
of the real masses. -/
theorem tendsto_mass_of_tangentLineMeasure_tendsto
    (R : ℕ → TorusIntegerRectifiableOne basis) (S : TorusIntegerRectifiableOne basis)
    (h : Tendsto (fun n => (R n).tangentLineMeasure) atTop (𝓝 S.tangentLineMeasure)) :
    Tendsto (fun n => (R n).toVectorMeasure.variation.real univ) atTop
      (𝓝 (S.toVectorMeasure.variation.real univ)) := by
  have hReal (T : TorusIntegerRectifiableOne basis) :
      (T.tangentLineMeasure.mass : ℝ) = T.toVectorMeasure.variation.real univ := by
    simpa only [measureReal_def, ENNReal.coe_toReal] using congrArg ENNReal.toReal T.ennreal_mass_tangentLineMeasure
  have hCast := (NNReal.continuous_coe.tendsto S.tangentLineMeasure.mass).comp h.mass
  change Tendsto (fun n => ((R n).tangentLineMeasure.mass : ℝ)) atTop
    (𝓝 (S.tangentLineMeasure.mass : ℝ)) at hCast
  simpa only [hReal] using hCast

/-- The flat and varifold topology on closed rectifiable torus cycles is
sequentially equivalent to ambient mod-two flat convergence plus mass
convergence when the limit is represented with minimum mass. -/
theorem tendsto_torusFlatVarifold_iff_flat_and_mass
    (R : ℕ → TorusIntegerRectifiableOne basis) (S : TorusIntegerRectifiableOne basis)
    (hR : ∀ n, HasTorusFiniteOrientedBoundary (R n).toVectorMeasure 0)
    (hS : HasTorusFiniteOrientedBoundary S.toVectorMeasure 0)
    (hMin : S.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound S.modTwoClass b}) :
    Tendsto (fun n => ((R n).modTwoClass, (R n).tangentLineMeasure)) atTop (𝓝 (S.modTwoClass, S.tangentLineMeasure)) ↔
      Tendsto (fun n => (R n).modTwoClass) atTop (𝓝 S.modTwoClass) ∧
      Tendsto (fun n => (R n).toVectorMeasure.variation.real univ) atTop (𝓝 (S.toVectorMeasure.variation.real univ)) := by
  constructor
  · intro h
    exact ⟨(continuous_fst.tendsto _).comp h,
      tendsto_mass_of_tangentLineMeasure_tendsto R S ((continuous_snd.tendsto _).comp h)⟩
  · rintro ⟨hf, hm⟩
    exact hf.prodMk_nhds (tendsto_tangentLineMeasure_of_modTwo_flat_and_mass R S hR hS hMin hf hm)

end MinMax.FlatTorus
