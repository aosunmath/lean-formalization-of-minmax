import MinMax.FlatTorus.AffineGraphJump
import MinMax.FlatTorus.AffineGraphOrientation
import MinMax.FlatTorus.TorusAffineLevelApproximation
import MinMax.FlatTorus.TorusSmoothFormLocalization

/-!
# The boundary of a regular rounded affine density

The local rounded jump integrates against the clockwise tangent on the
regular level. Localized tests extend this identity to every smooth form.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval

variable {basis : LatticeBasis} {P : LatticePolygon basis}

private theorem mem_affineFourierLevel_iff_of_close (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ} (k : ℤ) (x : Plane)
    (hx : |f.val (x : Torus basis) + ℓ x - (s + (k : ℝ))| < 1) :
    (x : Torus basis) ∈ affineFourierLevel f ℓ hℓ s ↔ f.val (x : Torus basis) + ℓ x = s + k := by
  rw [mem_affineFourierLevel_coe_iff]
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨k, h⟩⟩
  rw [hn, abs_lt] at hx
  have hLower : k - 1 < n := by exact_mod_cast (show (k : ℝ) - 1 < (n : ℝ) by linarith [hx.1])
  have hUpper : n < k + 1 := by exact_mod_cast (show (n : ℝ) < (k : ℝ) + 1 by linarith [hx.2])
  rwa [show n = k by omega] at hn

set_option maxHeartbeats 1100000 in
private theorem exists_correctedAffineThresholdTrace_eq_tangent_near_level
    (z : lattice basis) (f : P.continuousRealFourierSpace) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f (latticeHeight z).toContinuousLinearMap s)
    {x : Torus basis}
    (hx : x ∈ affineFourierLevel f (latticeHeight z).toContinuousLinearMap (latticeHeight_isLatticeIntegral z) s) :
    let ℓ := (latticeHeight z).toContinuousLinearMap
    let hℓ := latticeHeight_isLatticeIntegral z
    ∃ U : Set (Torus basis), IsOpen U ∧ x ∈ U ∧
      ∀ ω : SmoothTorusOneForm basis, tsupport (fun q => ω.val q) ⊆ U →
        correctedAffineThresholdTrace z f.val s ω.val ω.property =
          ∫ q, ω.val q (affineTangentField f ℓ hℓ s q) ∂((μH[1] : Measure (Torus basis)).restrict
            (affineFourierLevel f ℓ hℓ s)) := by
  intro ℓ hℓ
  obtain ⟨sw, a, b, c, g, hg, hcell, hpoint, hNear⟩ := exists_affineFourierLevel_latticeGraph f ℓ hℓ hx hs
  let L := latticePlaneLift basis sw
  let F (p : ℝ × ℝ) := f.val (L p : Torus basis) + ℓ (L p)
  have hF : Continuous F := (f.val.continuous.comp (QuotientAddGroup.continuous_mk.comp L.continuous)).add
    (ℓ.continuous.comp L.continuous)
  have hCenter : (L (c, g c) : Torus basis) ∈ affineFourierLevel f ℓ hℓ s := by
    rw [show (L (c, g c) : Torus basis) = _ from latticePlaneLift_coe basis sw _, hpoint]
    exact hx
  obtain ⟨k, hk⟩ := (mem_affineFourierLevel_coe_iff f ℓ hℓ s (L (c, g c))).mp hCenter
  let C := s + (k : ℝ)
  let S := F ⁻¹' Metric.ball C 1
  have hScope : S ∈ 𝓝 (c, g c) := hF.continuousAt
    (by simpa only [show F (c, g c) = C from hk] using Metric.ball_mem_nhds C zero_lt_one)
  have hClose (p : ℝ × ℝ) (hp : p ∈ S) : |F p - C| < 1 := by
    simpa only [S, mem_preimage, Metric.mem_ball, Real.dist_eq] using hp
  have hNear' : ∀ᶠ p in 𝓝 (c, g c), F p - C = 0 ↔ p.2 = g p.1 := by
    filter_upwards [hNear, hScope] with p hP hp
    have he := mem_affineFourierLevel_iff_of_close f ℓ hℓ k (L p) (hClose p hp)
    rw [sub_eq_zero, ← show (L p : Torus basis) ∈ affineFourierLevel f ℓ hℓ s ↔ F p = C from he,
      show (L p : Torus basis) = realLatticeCoordinates basis (latticeAxisOrder sw p) from latticePlaneLift_coe basis sw p]
    exact hP
  obtain ⟨g', u, v, t, above, below, huv, ht, hgm, hg', hBox, hInj, hOpen, hPoint, hSigns⟩ :=
    exists_latticeGraphChart_rectangle sw (hF.sub continuous_const) hg hcell hpoint hNear' hScope
  let m := latticeGraphBoundaryMultiplicity basis sw above below
  let p : LatticeGraphPatch basis := ⟨sw, g', u, v, t, m, huv, ht, hgm,
    latticeGraphBoundaryMultiplicity_bounds basis sw above below, hg', hInj, hOpen⟩
  let B := Icc (u, -t) (v, t)
  let E (q : ℝ × ℝ) := (q.1, q.2 + g' q.1)
  have hCell : graphShear g' hgm '' B ⊆ openLatticeCell a b := hBox.trans inter_subset_left
  have hIn (q : ℝ × ℝ) (hq : q ∈ B) : E q ∈ S := (hBox ⟨q, hq, rfl⟩).2
  have hPhase (q : ℝ × ℝ) (hq : q ∈ B) :
      latticeGraphChart basis sw g' q ∈ affineFourierLevel f ℓ hℓ s ↔ q.2 = 0 := by
    change (L (E q) : Torus basis) ∈ affineFourierLevel f ℓ hℓ s ↔ q.2 = 0
    rw [mem_affineFourierLevel_iff_of_close f ℓ hℓ k (L (E q)) (hClose (E q) (hIn q hq))]
    exact sub_eq_zero.symm.trans (hSigns q hq).1
  have hSign (q : ℝ × ℝ) (hq : q ∈ B) : F (E q) < C ↔
      (0 < q.2 ∧ above = true) ∨ (q.2 < 0 ∧ below = true) :=
    sub_neg.symm.trans (hSigns q hq).2
  have hRange (q : ℝ × ℝ) (hq : q ∈ B) : (k : ℝ) - 1 < F (E q) - s ∧ F (E q) - s < (k : ℝ) + 1 := by
    have hq' := abs_lt.mp (hClose (E q) (hIn q hq))
    dsimp only [C] at hq'
    exact ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
  have hGraph (r : ℝ) (hr : r ∈ Icc p.left p.right) : f.val (p.curve r) + ℓ (p.lift r) = s + k := by
    have hr' : (r, (0 : ℝ)) ∈ B := ⟨⟨hr.1, neg_nonpos.mpr ht.le⟩, ⟨hr.2, ht.le⟩⟩
    have h := sub_eq_zero.mp ((hSigns (r, 0) hr').1.mpr rfl)
    rw [← p.coe_lift]
    change F (r, g' r) = C
    simpa only [zero_add] using h
  refine ⟨p.neighborhood, p.isOpen_image, hPoint, fun ω hω => ?_⟩
  have hJump := correctedAffineThresholdTrace_eq_localGraphIntegral z f.val s k sw hgm huv.le ht.le hg'
    hCell hRange above below
    (fun q hq hpos => by
      have h := hSign q ⟨⟨hq.1.1, (neg_nonpos.mpr ht.le).trans hq.1.2⟩, hq.2⟩
      change F (E q) < C ↔ above = true
      simpa only [hpos, hpos.asymm, true_and, false_and, or_false] using h)
    (fun q hq hneg => by
      have h := hSign q ⟨hq.1, ⟨hq.2.1, hq.2.2.trans ht.le⟩⟩
      change F (E q) < C ↔ below = true
      simpa only [hneg, hneg.asymm, true_and, false_and, false_or] using h)
    ω.val ω.property hω
  have hIntegral := p.neg_multiplicity_graphIntegral_eq_affineLevelIntegral f ℓ hℓ hs k hGraph rfl hPhase hSign ω.val hω
  rw [hJump]
  simpa only [LatticeGraphPatch.curve, latticeGraphVelocity, p, m, latticeGraphBoundaryMultiplicity_cast, neg_mul]
    using hIntegral

set_option maxHeartbeats 1150000 in
private theorem exists_correctedAffineThresholdTrace_eq_tangent_off_level
    (z : lattice basis) (f : P.continuousRealFourierSpace) (s : ℝ) {x : Torus basis}
    (hx : x ∉ affineFourierLevel f (latticeHeight z).toContinuousLinearMap (latticeHeight_isLatticeIntegral z) s) :
    let ℓ := (latticeHeight z).toContinuousLinearMap
    let hℓ := latticeHeight_isLatticeIntegral z
    ∃ U : Set (Torus basis), IsOpen U ∧ x ∈ U ∧
      ∀ ω : SmoothTorusOneForm basis, tsupport (fun q => ω.val q) ⊆ U →
        correctedAffineThresholdTrace z f.val s ω.val ω.property =
          ∫ q, ω.val q (affineTangentField f ℓ hℓ s q) ∂((μH[1] : Measure (Torus basis)).restrict
            (affineFourierLevel f ℓ hℓ s)) := by
  intro ℓ hℓ
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  let H := affineFourierLevel f ℓ hℓ s
  let L := latticePlaneLift basis false
  let r : ℝ × ℝ := (basis.repr y 0, basis.repr y 1)
  have hL : L r = y := by
    change (basis.repr y 0 • basis 0 + basis.repr y 1 • basis 1 : Plane) = y
    rw [← Fin.sum_univ_two (fun i => basis.repr y i • basis i)]
    exact basis.sum_repr y
  let F (p : ℝ × ℝ) := f.val (L p : Torus basis) + ℓ (L p)
  have hF : Continuous F := (f.val.continuous.comp (QuotientAddGroup.continuous_mk.comp L.continuous)).add
    (ℓ.continuous.comp L.continuous)
  let k : ℤ := ⌊F r - s⌋
  let S : Set (ℝ × ℝ) := {p | (k : ℝ) < F p - s ∧ F p - s < (k : ℝ) + 1}
  have hS : IsOpen S :=
    (isOpen_lt continuous_const (hF.sub continuous_const)).inter (isOpen_lt (hF.sub continuous_const) continuous_const)
  have hr : r ∈ S := by
    refine ⟨lt_of_le_of_ne (Int.floor_le _) ?_, Int.lt_floor_add_one _⟩
    intro he
    apply hx
    apply (mem_affineFourierLevel_coe_iff f ℓ hℓ s y).mpr
    refine ⟨k, ?_⟩
    have hValue : F r = f.val (y : Torus basis) + ℓ y := by simp only [F, hL]
    linarith only [he, hValue]
  let g : ℝ → ℝ := fun _ => r.2
  have hCell : (r.1, g r.1) ∈ openLatticeCell (r.1 - 1 / 2) (r.2 - 1 / 2) := by
    exact ⟨⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩,
      ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩⟩
  have hPoint : realLatticeCoordinates basis (latticeAxisOrder false (r.1, g r.1)) = (y : Torus basis) := by
    rw [← latticePlaneLift_coe, show latticePlaneLift basis false (r.1, g r.1) = L r from rfl, hL]
  have hNear : ∀ᶠ p : ℝ × ℝ in 𝓝 (r.1, g r.1), p.2 - r.2 = 0 ↔ p.2 = g p.1 :=
    Eventually.of_forall fun _ => sub_eq_zero
  obtain ⟨g', u, v, t, _, _, huv, ht, hgm, hg', hBox, hInj, hOpen, hU, _⟩ :=
    exists_latticeGraphChart_rectangle (basis := basis) false (continuous_snd.sub continuous_const)
      contDiff_const.contDiffAt hCell hPoint hNear (hS.mem_nhds hr)
  let Q := latticeGraphChart basis false g'
  let U := Q '' (Ioo u v ×ˢ Ioo (-t) t)
  let B := Icc (u, -t) (v, t)
  let E (q : ℝ × ℝ) := (q.1, q.2 + g' q.1)
  have hIn (q : ℝ × ℝ) (hq : q ∈ B) : E q ∈ S := (hBox ⟨q, hq, rfl⟩).2
  have hInside (q : ℝ × ℝ) (hq : q ∈ B) : (k : ℝ) < F (E q) - s ∧ F (E q) - s < (k : ℝ) + 1 := hIn q hq
  have hRange (q : ℝ × ℝ) (hq : q ∈ B) : (k : ℝ) - 1 < F (E q) - s ∧ F (E q) - s < (k : ℝ) + 1 :=
    ⟨by linarith [(hInside q hq).1], (hInside q hq).2⟩
  have hNoPhase (q : Torus basis) (hq : q ∈ U) : q ∉ H := by
    rintro hp
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hq
    have hB : (a, b) ∈ B := ⟨⟨ha.1.le, hb.1.le⟩, ⟨ha.2.le, hb.2.le⟩⟩
    have hp' : (L (E (a, b)) : Torus basis) ∈ H := hp
    obtain ⟨n, hn⟩ := (mem_affineFourierLevel_coe_iff f ℓ hℓ s (L (E (a, b)))).mp hp'
    change F (E (a, b)) = s + n at hn
    have hI := hInside (a, b) hB
    have hLower : k < n := by exact_mod_cast (show (k : ℝ) < (n : ℝ) by linarith [hI.1])
    have hUpper : n < k + 1 := by exact_mod_cast (show (n : ℝ) < (k : ℝ) + 1 by linarith [hI.2])
    omega
  refine ⟨U, hOpen, hU, fun ω hω => ?_⟩
  have hStokes := correctedAffineThresholdTrace_eq_zero_of_offLevel z f.val s k false hgm huv.le ht.le hg'
    (hBox.trans inter_subset_left) hRange false (fun q hq => by
      have hn : ¬ F (E q) < s + (k : ℝ) := by linarith [(hInside q hq).1]
      exact iff_of_false hn (by decide)) ω.val ω.property hω
  rw [hStokes]
  have hMeas : MeasurableSet H := (isClosed_affineFourierLevel f ℓ hℓ s).measurableSet
  have hZero : ∀ᵐ q ∂((μH[1] : Measure (Torus basis)).restrict H),
      ω.val q (affineTangentField f ℓ hℓ s q) = 0 := by
    filter_upwards [ae_restrict_mem hMeas] with q hq
    have he : ω.val q = 0 := by
      by_contra h
      exact hNoPhase q (hω (subset_tsupport _ h)) hq
    rw [he, zero_apply]
  exact (integral_congr_ae hZero).trans (integral_zero _ _ ) |>.symm

/-- The corrected boundary of a regular affine threshold is its oriented
Hausdorff length measure. The identity holds for every smooth periodic form. -/
theorem correctedAffineThresholdTrace_eq_affineLevelVectorMeasure
    (z : lattice basis) (f : P.continuousRealFourierSpace) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f (latticeHeight z).toContinuousLinearMap s)
    (ω : SmoothTorusOneForm basis) :
    correctedAffineThresholdTrace z f.val s ω.val ω.property =
      vectorMeasureOneFormEval (affineLevelVectorMeasure f (latticeHeight z).toContinuousLinearMap
        (latticeHeight_isLatticeIntegral z) s) ω.val := by
  let ℓ := (latticeHeight z).toContinuousLinearMap
  let hℓ := latticeHeight_isLatticeIntegral z
  have hInt := integrable_affineTangentField_on_level f ℓ hℓ hs
  have hEval : vectorMeasureOneFormEval (affineLevelVectorMeasure f ℓ hℓ s) ω.val =
      ∫ q, ω.val q (affineTangentField f ℓ hℓ s q) ∂((μH[1] : Measure (Torus basis)).restrict
        (affineFourierLevel f ℓ hℓ s)) :=
    vectorMeasureOneFormEval_eq_integral_of_density (continuous_affineTangentField f ℓ hℓ hs).measurable
      hInt rfl ω.val.continuous.measurable ω.val.norm_coe_le_norm
  refine Eq.trans ?_ hEval.symm
  apply areaDensityBoundary_add_tangent_eq_integral_of_local _ _ hInt
  intro q
  by_cases hq : q ∈ affineFourierLevel f ℓ hℓ s
  · exact exists_correctedAffineThresholdTrace_eq_tangent_near_level z f hs hq
  · exact exists_correctedAffineThresholdTrace_eq_tangent_off_level z f s hq

/-- A finite torus distributional boundary of an integral density with a
lattice winding reference has a mass-additive simple-loop representation. -/
theorem exists_mass_additive_simpleLoopFamily_of_windingDensityBoundary
    (z : lattice basis) (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u + latticeReferenceEval (z : Plane) ω.val =
        vectorMeasureOneFormEval U ω.val) :
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents U ∧
      D.totalLength = U.variation.real univ :=
  exists_mass_additive_simpleLoopFamily_of_windingDensityBoundary_of_affineIdentity z u hu U hU
    (fun _ f _ hs ω => correctedAffineThresholdTrace_eq_affineLevelVectorMeasure z f hs ω)

end MinMax.FlatTorus
