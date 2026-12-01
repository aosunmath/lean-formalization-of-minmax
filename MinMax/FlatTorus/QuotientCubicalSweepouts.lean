import MinMax.FlatTorus.QuotientCubicalApproximation
import MinMax.FlatTorus.QuotientGraphInterpolation
import MinMax.VolumeSpectrum.UnitGridComplexSubdivision

/-! # Interpolation of flat-continuous cubical quotient sweepouts -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric ProjectiveSignSimplices Set UnitGridFace
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 2000000 in
/-- A flat-continuous quotient family on any finite cubical parameter
complex, with uniform absence of concentration, has mass-continuous
approximations of arbitrarily small flat error and perimeter excess. -/
theorem exists_quotientMass_cubical_approximation
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K₀ : UnitGridComplex ι)
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (a : K₀.skeleton (Fintype.card ι) → A.QuotientFinitePerimeterFilling)
    (V : K₀.skeleton (Fintype.card ι) → VectorMeasure (Torus basis) Plane)
    [∀ x, IsFiniteMeasure (V x).variation]
    (B : ℝ≥0) {τ : ℝ} (hτ : 0 < τ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    let π := torusOrbitProjection G basis
    let m : ℝ := Nat.card G
    let X := K₀.skeleton (Fintype.card ι)
    let Y := FinitePerimeterQuotientIndicatorClass G basis
    Continuous (fun x => (A.quotientMassClass (a x)).val) →
    (∀ x (ω : SmoothTorusOneForm basis),
      areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling (a x).val).val =
        vectorMeasureOneFormEval (V x) ω.val) →
    (∀ x, (V x).variation univ ≤ (B : ℝ≥0∞)) →
    (∀ b : ℝ, 0 < b → ∃ r > 0, ∀ x q,
      (V x).variation (π ⁻¹' ball (π q) r) ≤ ENNReal.ofReal b) →
    ∃ F : C(X, Y), ∀ x,
      dist (F x).val (A.quotientMassClass (a x)).val ≤ τ ∧
      quotientMassPerimeter (F x) ≤ (B : ℝ) / m + τ := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro π m X Y ha hV hB hConc
  let n := Fintype.card ι
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp (K₀.isCompact_skeleton n)
  have hDilation (K : UnitGridComplex ι) {S : ℤ} (hS : 0 < S) (x : ι → ℝ)
      (hx : x ∈ K.skeleton n) : (fun i => (S : ℝ) * x i) ∈ (K.subdivision S).skeleton n := by
    obtain ⟨f, hf, _, hxf⟩ := K.mem_skeleton_iff.mp hx
    have hS₀ : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    have hDiv : (fun i => (S : ℝ) * x i / (S : ℝ)) ∈ f.carrier := by
      simpa only [mul_div_cancel_left₀ _ hS₀] using hxf
    obtain ⟨g, hg, hxg, _, hdim⟩ := K.exists_subdivision_face_of_div_mem_carrier hS hf hDiv
    exact (K.subdivision S).carrier_subset_skeleton hg hdim hxg
  by_cases hX : Nonempty X
  · let x₀ := Classical.choice hX
    obtain ⟨L, hL, κ, hκ, hApprox⟩ := A.exists_quotientMass_approximation_from_refined_grid
      (ι := ι) hEffective a V B n hτ ha hV hB hConc
    have hCont := CompactSpace.uniformContinuous_of_continuous ha
    obtain ⟨ρ, hρ, hClose⟩ := Metric.uniformContinuous_iff.mp hCont (min κ (τ / 4))
      (lt_min hκ (by positivity))
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ρ)
    let S : ℤ := (N : ℤ) + 1
    have hS : 0 < S := by dsimp [S]; omega
    have hSr : 0 < (S : ℝ) := by exact_mod_cast hS
    have hMesh : 1 / (S : ℝ) < ρ := by
      have h' : 1 / ρ < (S : ℝ) := hN.trans_le (by dsimp only [S]; push_cast; linarith)
      have h'' := (div_lt_iff₀ hρ).mp h'
      exact (div_lt_iff₀ hSr).mpr (by simpa only [mul_comm] using h'')
    let K := K₀.subdivision S
    let R := K.subdivision (2 * L)
    have hDim (f : UnitGridFace ι) : f.active.card ≤ n := Finset.card_le_univ _
    have hLower (f : UnitGridFace ι) (hf : f ∈ K.faces) :
        (fun i => (f.lower i : ℝ) / (S : ℝ)) ∈ K₀.skeleton n := by
      obtain ⟨g, hg, _, hScale⟩ := UnitGridComplex.exists_parent_carrier_of_mem_subdivision hS hf
      exact K₀.carrier_subset_skeleton hg (hDim g) (hScale _ f.lower_mem_carrier)
    let p (f : UnitGridFace ι) : X := if hf : f ∈ K.faces then
      ⟨_, hLower f hf⟩ else x₀
    have hp (f : UnitGridFace ι) (hf : f ∈ K.faces) :
        (p f).val = fun i => (f.lower i : ℝ) / (S : ℝ) := by simp [p, hf]
    have hCoherent (f : UnitGridFace ι) (hf : f ∈ K.faces) (i : ι) (hi : i ∈ f.active)
        (upper : Bool) : dist (A.quotientMassClass (a (p (f.fixCoordinate i upper)))).val
          (A.quotientMassClass (a (p f))).val < κ := by
      let g := f.fixCoordinate i upper
      have hg : g ∈ K.faces := K.fix_mem hf hi upper
      have hg' : (fun j => (g.lower j : ℝ)) ∈ f.carrier :=
        ((f.mem_carrier_fixCoordinate_iff hi upper).mp g.lower_mem_carrier).1
      have hDist : dist (p g) (p f) ≤ 1 / (S : ℝ) := by
        rw [Subtype.dist_eq, hp g hg, hp f hf]
        exact f.dist_div_lower_le hSr hg'
      exact (hClose (hDist.trans_lt hMesh)).trans_le (min_le_left _ _)
    have hT : 0 < 2 * L := by omega
    have hTr : 0 < ((2 * L : ℤ) : ℝ) := by exact_mod_cast hT
    have hECont : Continuous (fun (x : X) (i : ι) => ((2 * L : ℤ) : ℝ) * ((S : ℝ) * x.val i)) :=
      continuous_pi fun i => by
        have hx : Continuous (fun (x : X) => x.val i) := (continuous_apply i).comp continuous_subtype_val
        exact continuous_const.mul (continuous_const.mul hx)
    let e : C(X, R.skeleton n) :=
      ⟨fun x => ⟨fun i => ((2 * L : ℤ) : ℝ) * ((S : ℝ) * x.val i),
          hDilation K hT _ (hDilation K₀ hS x.val x.property)⟩,
        hECont.subtype_mk _⟩
    have hParents (g : UnitGridFace ι) (hg : g ∈ R.faces) :=
      UnitGridComplex.mem_subdivision_iff.mp hg
    let parent (g : UnitGridFace ι) := if hg : g ∈ R.faces then (hParents g hg).choose else g
    have hParent (g : UnitGridFace ι) (hg : g ∈ R.faces) :
        parent g ∈ K.faces ∧ g.IsSubfaceOfDilation (2 * L) (parent g) := by
      simpa only [parent, dite_eq_left hg] using (hParents g hg).choose_spec
    have hParentCarrier (g : UnitGridFace ι) (hg : g ∈ R.faces) {x : ι → ℝ}
        (hx : x ∈ g.carrier) : (fun i => x i / ((2 * L : ℤ) : ℝ)) ∈ (parent g).carrier :=
      UnitGridFace.div_mem_carrier_of_isSubfaceOfDilation hT (hParent g hg).2 hx
    have hGridVertex (g : UnitGridFace ι) (hg : g ∈ R.faces) {z : ι → ℤ}
        (hz : (fun i => (z i : ℝ)) ∈ g.carrier) : z ∈ (parent g).scaledVertices L := by
      apply ((parent g).mem_scaledVertices_iff_scaleDown hL).mpr
      change (fun i => (z i : ℝ) / (2 * (L : ℝ))) ∈ (parent g).carrier
      simpa only [Int.cast_mul, Int.cast_ofNat] using hParentCarrier g hg hz
    refine hApprox K R p parent e hCoherent ?_ ?_
    · intro g hg
      refine ⟨(hParent g hg).1, hDim _, hGridVertex g hg g.lower_mem_carrier, fun i hi => ?_⟩
      apply hGridVertex g hg
      exact ((g.mem_carrier_fixCoordinate_iff hi true).mp (g.fixCoordinate i true).lower_mem_carrier).1
    · intro x g hg _ hx
      let f := parent g
      have hf := (hParent g hg).1
      have hScaled : (fun i => (S : ℝ) * x.val i) ∈ f.carrier := by
        have h := hParentCarrier g hg hx
        have he : (fun i => (e x).val i / ((2 * L : ℤ) : ℝ)) = fun i => (S : ℝ) * x.val i := by
          funext i
          change ((2 * L : ℤ) : ℝ) * ((S : ℝ) * x.val i) / ((2 * L : ℤ) : ℝ) = _
          exact mul_div_cancel_left₀ _ hTr.ne'
        rwa [he] at h
      have hDist := f.dist_div_lower_le hSr hScaled
      have hDist' : dist x (p f) ≤ 1 / (S : ℝ) := by
        rw [Subtype.dist_eq, hp f hf]
        simpa only [mul_div_cancel_left₀ _ hSr.ne'] using hDist
      rw [dist_comm]
      exact ((hClose (hDist'.trans_lt hMesh)).trans_le (min_le_right _ _)).le
  · let _ : IsEmpty X := not_nonempty_iff.mp hX
    exact ⟨ContinuousMap.const X (A.quotientMassClass A.emptyQuotientFinitePerimeterFilling),
      fun x => isEmptyElim x⟩

/-- The polygon lower bound for every flat-continuous detecting cubical
quotient family with uniform absence of concentration. -/
theorem quotientPolygonWidth_le_of_flatContinuous_cubical_detection
    {ι : Type*} [Fintype ι] [DecidableEq ι] (K : UnitGridComplex ι)
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.frequencyMulAction
    let X := K.skeleton (Fintype.card ι)
    ∀ (f : X → A.QuotientFinitePerimeterFilling)
      (hf : Continuous fun x => (A.quotientMassClass (f x)).val)
      (U : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (U x).variation],
      (∀ x (ω : SmoothTorusOneForm basis),
        areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling (f x).val).val =
          vectorMeasureOneFormEval (U x) ω.val) →
      (∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x q, A.quotientBoundaryMeasure (U x) (ball q r) ≤ ENNReal.ofReal ε) →
      ∀ (M : ℝ), (∀ x, (U x).variation.real univ / (Nat.card G : ℝ) ≤ M) →
      ∀ (hμ : torusOrbitArea G basis univ ≠ 0) (n : ℕ),
      DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project (torusOrbitArea G basis) hμ) n
        ⟨fun x => (A.quotientMassClass (f x)).val, hf⟩ →
      quotientPolygonWidth A.frequencyPhase (n + 1) ≤ ENNReal.ofReal M := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.frequencyMulAction
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro X f hf U _ hU hConc M hM hμ n hDetect
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp (K.isCompact_skeleton (Fintype.card ι))
  refine A.quotientPolygonWidth_le_of_mass_approximations ⟨_, hf⟩ M ?_ hμ n hDetect
  intro τ hτ
  by_cases hX : Nonempty X
  · let m : ℝ := Nat.card G
    have hm : 0 < m := Nat.cast_pos.mpr Nat.card_pos
    have hM₀ : 0 ≤ M := (div_nonneg measureReal_nonneg hm.le).trans (hM (Classical.choice hX))
    let B : ℝ≥0 := ⟨m * M, mul_nonneg hm.le hM₀⟩
    have hB (x : X) : (U x).variation univ ≤ (B : ℝ≥0∞) := by
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp
      change (U x).variation.real univ ≤ m * M
      exact ((div_le_iff₀ hm).mp (hM x)).trans_eq (mul_comm _ _)
    obtain ⟨F, hF⟩ := A.exists_quotientMass_cubical_approximation K hEffective f U B hτ hf hU hB
      (A.exists_lifted_ball_bound_of_quotient_noConcentration U hConc)
    refine ⟨F, fun x => ⟨(hF x).1, ?_⟩⟩
    have h := (hF x).2
    change quotientMassPerimeter (F x) ≤ m * M / m + τ at h
    rwa [mul_div_cancel_left₀ _ hm.ne'] at h
  · let _ : IsEmpty X := not_nonempty_iff.mp hX
    exact ⟨ContinuousMap.const X (A.quotientMassClass A.emptyQuotientFinitePerimeterFilling),
      fun x => isEmptyElim x⟩

end MinMax.FlatTorus.AffineTorusAction
