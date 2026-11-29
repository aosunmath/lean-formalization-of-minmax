import MinMax.FlatTorus.AffineTangentFlow
import MinMax.FlatTorus.FourierGraphOrientation
import MinMax.FlatTorus.LatticeGraphArcLength

/-!
# Orientation of an affine threshold graph

On a local branch of the lifted phase, the sign of the regular graph
is determined by the affine gradient. Rounding has the opposite jump
to the sublevel indicator and gives the clockwise normalized tangent.
-/

namespace MinMax.FlatTorus.LatticeGraphPatch

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval

variable {basis : LatticeBasis} {P : LatticePolygon basis}

/-- The upward-jump graph velocity agrees with the affine tangent field
times the graph speed. -/
theorem neg_multiplicity_smul_velocity_eq_speed_smul_affineTangent
    (p : LatticeGraphPatch basis) (f : P.continuousRealFourierSpace) (ℓ : Plane →L[ℝ] ℝ)
    (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ} (hs : IsRegularAffineFourierPhase f ℓ s) (k : ℤ)
    (hGraph : ∀ t ∈ Icc p.left p.right, f.val (p.curve t) + ℓ (p.lift t) = s + k)
    {above below : Bool} (hm : p.multiplicity = latticeGraphBoundaryMultiplicity basis p.swapAxes above below)
    {a : ℝ} (ha : a ∈ Ioo p.left p.right)
    (hSides : ∀ t ∈ Icc (-p.radius) p.radius,
      let y := p.lift a + t • latticePlaneLift basis p.swapAxes (0, 1)
      f.val (y : Torus basis) + ℓ y < s + k ↔
        (0 < t ∧ above = true) ∨ (t < 0 ∧ below = true)) :
    let w := latticeGraphVelocity basis p.swapAxes p.graph a
    (-(p.multiplicity : ℝ)) • w = ‖w‖ • affineTangentField f ℓ hℓ s (p.curve a) := by
  let F (x : Plane) := f.val (x : Torus basis) + ℓ x - (s + (k : ℝ))
  let g := affineFourierGradient f ℓ (p.curve a)
  have hQ : p.curve a ∈ affineFourierLevel f ℓ hℓ s := by
    rw [← p.coe_lift]
    refine (mem_affineFourierLevel_coe_iff f ℓ hℓ s (p.lift a)).mpr ⟨k, ?_⟩
    rw [p.coe_lift]
    exact hGraph a (Ioo_subset_Icc_self ha)
  have hDifferential : testDerivative f.val (p.curve a) + ℓ = innerSL ℝ g := by
    ext v
    exact affineDifferential_eq_inner_affineFourierGradient f ℓ (p.curve a) v
  have hD : HasFDerivAt F (innerSL ℝ g) (p.lift a) := by
    have h := ((hasFDerivAt_testDerivative (P.contDiff_continuousRealFourierSpace f) (p.lift a)).add
      ℓ.hasFDerivAt).sub_const (s + (k : ℝ))
    rw [p.coe_lift, hDifferential] at h
    exact h
  have hg : g ≠ 0 := by
    intro h
    apply hs k (p.lift a) (by rw [p.coe_lift]; exact hGraph a (Ioo_subset_Icc_self ha))
    rw [fderiv_affineFourierHeight, p.coe_lift, hDifferential, h, map_zero]
  have hZero (t : ℝ) (ht : t ∈ Icc p.left p.right) : F (p.lift t) = 0 := by
    dsimp only [F]
    rw [p.coe_lift, hGraph t ht, sub_self]
  have hSign (t : ℝ) (ht : t ∈ Icc (-p.radius) p.radius) :
      F (p.lift a + t • latticePlaneLift basis p.swapAxes (0, 1)) < 0 ↔
        (0 < t ∧ above = true) ∨ (t < 0 ∧ below = true) := by
    simpa only [F, sub_neg] using hSides t ht
  have h := (p.smul_velocity_eq_speed_smul_negativeNormalizedRotation ha hD hg hZero hm hSign).2
  rw [affineTangentField_eq_normalized_rotation_of_level f ℓ hℓ hQ]
  simpa only [smul_neg, neg_smul, neg_neg] using congrArg Neg.neg h

set_option maxHeartbeats 650000 in
/-- On a regular chart, the signed jump integral of a supported form is its
pairing with the clockwise tangent on the entire phase level. -/
theorem neg_multiplicity_graphIntegral_eq_affineLevelIntegral
    (p : LatticeGraphPatch basis) (f : P.continuousRealFourierSpace) (ℓ : Plane →L[ℝ] ℝ)
    (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ} (hs : IsRegularAffineFourierPhase f ℓ s) (k : ℤ)
    (hGraph : ∀ t ∈ Icc p.left p.right, f.val (p.curve t) + ℓ (p.lift t) = s + k)
    {above below : Bool} (hm : p.multiplicity = latticeGraphBoundaryMultiplicity basis p.swapAxes above below)
    (hLevel : ∀ z ∈ Icc (p.left, -p.radius) (p.right, p.radius),
      latticeGraphChart basis p.swapAxes p.graph z ∈ affineFourierLevel f ℓ hℓ s ↔ z.2 = 0)
    (hSides : ∀ z ∈ Icc (p.left, -p.radius) (p.right, p.radius),
      let y := latticePlaneLift basis p.swapAxes (z.1, z.2 + p.graph z.1)
      f.val (y : Torus basis) + ℓ y < s + k ↔
        (0 < z.2 ∧ above = true) ∨ (z.2 < 0 ∧ below = true))
    (ω : ContinuousOneForm basis) (hSupp : tsupport (fun q => ω q) ⊆ p.neighborhood) :
    -(p.multiplicity : ℝ) * (∫ t in p.left..p.right, ω (p.curve t)
      (latticeGraphVelocity basis p.swapAxes p.graph t)) =
    ∫ q, ω q (affineTangentField f ℓ hℓ s q) ∂((μH[1] : Measure (Torus basis)).restrict
      (affineFourierLevel f ℓ hℓ s)) := by
  let T := affineTangentField f ℓ hℓ s
  let H := affineFourierLevel f ℓ hℓ s
  let G := p.curve '' Icc p.left p.right
  let ν : Measure (Torus basis) := μH[1]
  have hVel (a : ℝ) (ha : a ∈ Ioo p.left p.right) :
      let w := latticeGraphVelocity basis p.swapAxes p.graph a
      (p.multiplicity : ℝ) • w = ‖w‖ • (-T (p.curve a)) := by
    have hLine (t : ℝ) : p.lift a + t • latticePlaneLift basis p.swapAxes (0, 1) =
        latticePlaneLift basis p.swapAxes (a, t + p.graph a) := by
      rw [lift, ← map_smul, ← map_add]
      congr 1
      simp [add_comm]
    have hSign (t : ℝ) (ht : t ∈ Icc (-p.radius) p.radius) :
        let y := p.lift a + t • latticePlaneLift basis p.swapAxes (0, 1)
        f.val (y : Torus basis) + ℓ y < s + k ↔
          (0 < t ∧ above = true) ∨ (t < 0 ∧ below = true) := by
      simpa only [hLine] using hSides (a, t) ⟨⟨ha.1.le, ht.1⟩, ⟨ha.2.le, ht.2⟩⟩
    have h := p.neg_multiplicity_smul_velocity_eq_speed_smul_affineTangent f ℓ hℓ hs k hGraph hm ha hSign
    simpa only [T, neg_smul, neg_neg, smul_neg] using congrArg Neg.neg h
  have hEval := p.integral_tangent_eq_graphIntegral (continuous_affineTangentField f ℓ hℓ hs).neg.measurable ω hVel
  have hInt : (∫ q, ω q (T q) ∂(ν.restrict G)) =
      -(p.multiplicity : ℝ) * ∫ t in p.left..p.right,
        ω (p.curve t) (latticeGraphVelocity basis p.swapAxes p.graph t) := by
    simp only [Pi.neg_apply, map_neg, integral_neg] at hEval
    change -(∫ q, ω q (T q) ∂(ν.restrict G)) = _ at hEval
    linarith only [hEval]
  have hG : MeasurableSet G := by
    obtain ⟨_, hLip⟩ := p.exists_lipschitzOnWith_curve
    exact (isCompact_Icc.image_of_continuousOn hLip.continuousOn).measurableSet
  have hH : MeasurableSet H := (isClosed_affineFourierLevel f ℓ hℓ s).measurableSet
  have hSub : G ⊆ H := by
    rintro _ ⟨a, ha, rfl⟩
    have ha' : (a, (0 : ℝ)) ∈ Icc (p.left, -p.radius) (p.right, p.radius) :=
      ⟨⟨ha.1, neg_nonpos.mpr p.radius_pos.le⟩, ⟨ha.2, p.radius_pos.le⟩⟩
    exact (hLevel (a, 0) ha').mpr rfl
  have hEquiv (q : Torus basis) (hq : q ∈ p.neighborhood) : q ∈ G ↔ q ∈ H := by
    refine ⟨fun h => hSub h, fun h => ?_⟩
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hq
    have hb' : b = 0 := (hLevel (a, b) ⟨⟨ha.1.le, hb.1.le⟩, ⟨ha.2.le, hb.2.le⟩⟩).mp h
    subst b
    exact ⟨a, Ioo_subset_Icc_self ha, rfl⟩
  change -(p.multiplicity : ℝ) * (∫ t in p.left..p.right, ω (p.curve t)
    (latticeGraphVelocity basis p.swapAxes p.graph t)) = ∫ q, ω q (T q) ∂(ν.restrict H)
  rw [← hInt, ← integral_indicator hG, ← integral_indicator hH]
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : q ∈ p.neighborhood
  · by_cases hGq : q ∈ G
    · rw [indicator_of_mem hGq, indicator_of_mem ((hEquiv q hq).mp hGq)]
    · rw [indicator_of_notMem hGq, indicator_of_notMem (fun h => hGq ((hEquiv q hq).mpr h))]
  · have hZero : ω q = 0 := by
      by_contra h
      exact hq (hSupp (subset_tsupport _ h))
    have he : ω q (T q) = 0 := by rw [hZero, zero_apply]
    have hz (S : Set (Torus basis)) : S.indicator (fun x => ω x (T x)) q = 0 := by
      by_cases hMem : q ∈ S
      · exact (indicator_of_mem hMem _).trans he
      · exact indicator_of_notMem hMem _
    exact (hz G).trans (hz H).symm

end MinMax.FlatTorus.LatticeGraphPatch
