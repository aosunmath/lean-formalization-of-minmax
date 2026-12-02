import MinMax.FlatTorus.AffineInessentialCarriers
import MinMax.FlatTorus.QuotientFillingLift
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.Compactness.Lindelof

/-!
# Normalized measure descent on regular affine quotient charts

An invariant Borel measure on the flat torus descends, after division by the
order of the finite affine group, to the measure in one sheet of every regular
quotient chart.  For one-dimensional Hausdorff measure restricted to an
invariant measurable free carrier, the local identities globalize to the
Hausdorff restriction on the projected carrier.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

/-- The pushforward of a torus measure to the affine orbit quotient, normalized
by the cardinality of the acting group. -/
noncomputable def normalizedOrbitMeasure (μ : Measure (Torus basis)) :
    letI := A.torusMulAction
    Measure (TorusOrbit G basis) := by
  let := A.torusMulAction
  exact (Nat.card G : ℝ≥0∞)⁻¹ • μ.map (torusOrbitProjection G basis)

omit [Finite G] in
theorem normalizedOrbitMeasure_apply (μ : Measure (Torus basis)) :
    letI := A.torusMulAction
    ∀ s : Set (TorusOrbit G basis), MeasurableSet s →
      A.normalizedOrbitMeasure μ s =
        μ (torusOrbitProjection G basis ⁻¹' s) / (Nat.card G : ℝ≥0∞) := by
  let := A.torusMulAction
  intro s hs
  rw [normalizedOrbitMeasure, Measure.smul_apply, Measure.map_apply
    (continuous_torusOrbitProjection G basis).measurable hs, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

/-- Normalized orbit pushforward on the space of finite measures. -/
noncomputable def normalizedOrbitFiniteMeasure :
    letI := A.torusMulAction
    FiniteMeasure (Torus basis) → FiniteMeasure (TorusOrbit G basis) := by
  let _ := A.torusMulAction
  exact fun μ => (((Nat.card G : ℝ≥0∞)⁻¹).toNNReal) • μ.map (torusOrbitProjection G basis)

theorem coe_normalizedOrbitFiniteMeasure (μ : FiniteMeasure (Torus basis)) :
    letI := A.torusMulAction
    (A.normalizedOrbitFiniteMeasure μ : Measure (TorusOrbit G basis)) = A.normalizedOrbitMeasure μ := by
  let _ := A.torusMulAction
  have hG : (Nat.card G : ℝ≥0∞) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)
  change (((Nat.card G : ℝ≥0∞)⁻¹).toNNReal : ℝ≥0∞) • (μ : Measure (Torus basis)).map _ = _
  rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hG)]
  rfl

omit [Finite G] in
theorem continuous_normalizedOrbitFiniteMeasure :
    letI := A.torusMulAction
    Continuous A.normalizedOrbitFiniteMeasure := by
  let _ := A.torusMulAction
  exact (continuous_const (y := ((Nat.card G : ℝ≥0∞)⁻¹).toNNReal)).smul
    (FiniteMeasure.continuous_map (continuous_torusOrbitProjection G basis))

/-- On a regular quotient ball, the normalized pushforward of an invariant
measure agrees with the measure in any one sheet. -/
theorem exists_normalizedOrbitMeasure_apply_of_trivial_stabilizer
    (μ : Measure (Torus basis))
    (hInv : ∀ g : G, μ.map (A.smulHomeomorph g) = μ) (x : Torus basis)
    (hFree : ∀ g : G, A.smulHomeomorph g x = x → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ r : ℝ, 0 < r ∧
      Isometry (fun y : ball x r => torusOrbitProjection G basis y.val) ∧
      ∀ s : Set (TorusOrbit G basis), MeasurableSet s →
      s ⊆ ball (torusOrbitProjection G basis x) r →
        A.normalizedOrbitMeasure μ s =
          μ (torusOrbitProjection G basis ⁻¹' s ∩ ball x r) := by
  let := A.torusMulAction
  let := A.orbitMetric
  classical
  obtain ⟨R, hR, hSep⟩ := exists_radius_of_orbit_separation G (Torus basis) x
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let q := torusOrbitProjection G basis
  have hLocal : Isometry (fun y : ball x r => q y.val) := by
    apply Isometry.of_dist_eq
    intro u v
    change orbitRepresentativeDist G (Torus basis) u.val v.val = dist u.val v.val
    apply le_antisymm
    · simpa only [one_smul] using
        orbitRepresentativeDist_le G (Torus basis) u.val v.val 1
    · obtain ⟨g, hg⟩ :=
        exists_orbitRepresentativeDist_eq G (Torus basis) u.val v.val
      rw [hg]
      by_cases h : g = 1
      · rw [h, one_smul]
      have hDist := hSep g (fun he => h (hFree g he))
      have hu : dist u.val x < r := u.property
      have hv : dist v.val x < r := v.property
      have hTriangle := dist_triangle (g • x) (g • v.val) x
      have hTriangle' := dist_triangle (g • v.val) u.val x
      have hTriangle'' := dist_triangle u.val x v.val
      rw [(A.isometry_smul g).dist_eq, dist_comm x v.val] at hTriangle
      rw [dist_comm (g • v.val) u.val] at hTriangle'
      rw [dist_comm x v.val] at hTriangle''
      dsimp only [r] at hu hv
      linarith
  refine ⟨r, hr, hLocal, ?_⟩
  intro s hs hSub
  let T (g : G) := q ⁻¹' s ∩ ball (g • x) r
  have hTm (g : G) : MeasurableSet (T g) :=
    (hs.preimage (continuous_torusOrbitProjection G basis).measurable).inter
      measurableSet_ball
  have hUnion : q ⁻¹' s = ⋃ g : G, T g := by
    have hBall : q ⁻¹' ball (q x) r = ⋃ g : G, ball (g • x) r :=
      preimage_orbitQuotientProjection_ball G (Torus basis) A.isometry_smul x r
    refine subset_antisymm ?_ ?_
    · intro y hy
      have hB : y ∈ q ⁻¹' ball (q x) r := hSub hy
      rw [hBall] at hB
      obtain ⟨g, hg⟩ := mem_iUnion.mp hB
      exact mem_iUnion.mpr ⟨g, hy, hg⟩
    · exact iUnion_subset fun _ => inter_subset_left
  have hDisjoint : Pairwise (Disjoint on T) := by
    intro g k hgk
    refine disjoint_left.mpr fun y hy hz => ?_
    have hk : (k⁻¹ * g) • x ≠ x := fun h =>
      hgk (inv_mul_eq_one.mp (hFree (k⁻¹ * g) h)).symm
    have hS := hSep (k⁻¹ * g) hk
    have hEqual : dist ((k⁻¹ * g) • x) x = dist (g • x) (k • x) := by
      rw [mul_smul, ← (A.isometry_smul k⁻¹).dist_eq (g • x) (k • x),
        inv_smul_smul]
    rw [hEqual] at hS
    have h1 : dist y (g • x) < r := hy.2
    have h2 : dist y (k • x) < r := hz.2
    have hTri := dist_triangle (g • x) y (k • x)
    rw [dist_comm (g • x) y] at hTri
    dsimp only [r] at h1 h2
    linarith
  have hMeasure (g : G) : μ (T g) = μ (q ⁻¹' s ∩ ball x r) := by
    have hPre : A.smulHomeomorph g ⁻¹' T g = q ⁻¹' s ∩ ball x r := by
      ext y
      have he : q (g • y) = q y := Quotient.sound ⟨g, rfl⟩
      change (q (g • y) ∈ s ∧ dist (g • y) (g • x) < r) ↔
        (q y ∈ s ∧ dist y x < r)
      rw [he, (A.isometry_smul g).dist_eq]
    rw [← hPre, ← Measure.map_apply (A.smulHomeomorph g).continuous.measurable
      (hTm g), hInv g]
  conv_lhs =>
    rw [A.normalizedOrbitMeasure_apply μ s hs, hUnion,
      measure_iUnion hDisjoint hTm]
  simp only [hMeasure, ENNReal.tsum_const, ENat.card_eq_coe_natCard,
    ENat.toENNReal_coe]
  rw [div_eq_mul_inv, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel
    (by exact Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩))
    (ENNReal.natCast_ne_top (Nat.card G)), one_mul]

set_option maxHeartbeats 1400000 in
/-- One-dimensional Hausdorff measure on a measurable invariant carrier of
free points descends to Hausdorff measure on its quotient image. -/
theorem normalizedOrbitMeasure_hausdorff_restrict
    (S : Set (Torus basis)) (hSm : MeasurableSet S)
    (hStable : ∀ g : G, (A.smulHomeomorph g) '' S = S)
    (hFree : ∀ x ∈ S, ∀ g : G, A.smulHomeomorph g x = x → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.normalizedOrbitMeasure ((μH[1] : Measure (Torus basis)).restrict S) =
      (μH[1] : Measure (TorusOrbit G basis)).restrict
        (torusOrbitProjection G basis '' S) := by
  let := A.torusMulAction
  let := A.orbitMetric
  classical
  let q := torusOrbitProjection G basis
  let μ := (μH[1] : Measure (Torus basis)).restrict S
  let T := q '' S
  have hStableIff (g : G) (x : Torus basis) : g • x ∈ S ↔ x ∈ S := by
    constructor
    · intro hx
      rw [← hStable g] at hx
      obtain ⟨y, hy, hgy⟩ := hx
      simpa only [(A.smulHomeomorph g).injective hgy] using hy
    · intro hx
      rw [← hStable g]
      exact ⟨x, hx, rfl⟩
  have hPre : q ⁻¹' T = S := by
    apply subset_antisymm ?_ (subset_preimage_image q S)
    rintro x ⟨y, hy, he⟩
    obtain ⟨g, hg⟩ := Quotient.exact he
    change g • x = y at hg
    exact (hStableIff g x).mp (hg.symm ▸ hy)
  have hq : Measurable q := (continuous_torusOrbitProjection G basis).measurable
  have hTm : MeasurableSet T :=
    (hq.measurableSet_preimage_iff_of_surjective Quotient.mk''_surjective).mp
      (hPre.symm ▸ hSm)
  have hInv (g : G) : μ.map (A.smulHomeomorph g) = μ := by
    have hm := (A.measurePreserving_hausdorff_affine g 1).restrict_image_emb
      (A.smulHomeomorph g).measurableEmbedding S
    simpa only [μ, hStable g] using hm.map_eq
  let ν := A.normalizedOrbitMeasure μ
  let η := (μH[1] : Measure (TorusOrbit G basis)).restrict T
  have hLocal (x : S) : ∃ r : ℝ, 0 < r ∧
      ν.restrict (ball (q x.val) r) = η.restrict (ball (q x.val) r) := by
    obtain ⟨r, hr, hIso, hMass⟩ :=
      A.exists_normalizedOrbitMeasure_apply_of_trivial_stabilizer μ hInv x.val
        (hFree x.val x.property)
    have hImage : q '' (ball x.val r ∩ S) = ball (q x.val) r ∩ T := by
      calc
        q '' (ball x.val r ∩ S) = q '' (ball x.val r ∩ q ⁻¹' T) :=
          congrArg (fun Z : Set (Torus basis) => q '' (ball x.val r ∩ Z)) hPre.symm
        _ = q '' ball x.val r ∩ T := image_inter_preimage q (ball x.val r) T
        _ = ball (q x.val) r ∩ T := congrArg (fun B => B ∩ T)
          (image_ball_orbitQuotientProjection G (Torus basis) A.isometry_smul
            x.val r)
    refine ⟨r, hr, (Measure.restrict_congr_meas measurableSet_ball).mpr ?_⟩
    intro s hSub hs
    change ν s = (μH[1] : Measure (TorusOrbit G basis)).restrict T s
    rw [hMass s hs hSub, Measure.restrict_apply
      ((hs.preimage (continuous_torusOrbitProjection G basis).measurable).inter
        measurableSet_ball), Measure.restrict_apply hs]
    let U : Set (ball x.val r) := {y | q y.val ∈ s ∧ y.val ∈ S}
    have hU : Subtype.val '' U = (q ⁻¹' s ∩ ball x.val r) ∩ S := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨hz.1, z.property⟩, hz.2⟩
      · rintro ⟨⟨hy, hyB⟩, hyS⟩
        exact ⟨⟨y, hyB⟩, ⟨hy, hyS⟩, rfl⟩
    have hQU : (fun y : ball x.val r => q y.val) '' U =
        s ∩ q '' (ball x.val r ∩ S) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz.1, ⟨z.val, ⟨z.property, hz.2⟩, rfl⟩⟩
      · rintro ⟨hy, ⟨z, ⟨hz, hzS⟩, rfl⟩⟩
        exact ⟨⟨z, hz⟩, ⟨hy, hzS⟩, rfl⟩
    have hv : Isometry (Subtype.val : ball x.val r → Torus basis) :=
      isometry_subtype_coe
    have hRight : s ∩ T = (fun y : ball x.val r => q y.val) '' U := by
      symm
      rw [hQU, hImage, ← inter_assoc, inter_eq_self_of_subset_left hSub]
    rw [← hU, hRight,
      hv.hausdorffMeasure_image (d := 1) (Or.inl zero_le_one),
      hIso.hausdorffMeasure_image (d := 1) (Or.inl zero_le_one)]
  choose r hr hEq using hLocal
  let V (x : S) := ball (q x.val) (r x)
  have hCover : S ⊆ ⋃ x : S, q ⁻¹' V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨J, hJ, hJC⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    (fun x : S => q ⁻¹' V x)
    (fun _ => isOpen_ball.preimage (continuous_torusOrbitProjection G basis)) hCover
  have hTotal : Tᶜ ∪ (⋃ x ∈ J, V x) = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ T
    · right
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hJC hx)
      obtain ⟨hjJ, hjx⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjJ, hjx⟩⟩
    · exact Or.inl hy
  have hνzero : ν Tᶜ = 0 := by
    change A.normalizedOrbitMeasure μ Tᶜ = 0
    rw [A.normalizedOrbitMeasure_apply μ Tᶜ hTm.compl, preimage_compl, hPre,
      Measure.restrict_apply hSm.compl]
    simp
  have hηzero : η Tᶜ = 0 := by
    change (μH[1] : Measure (TorusOrbit G basis)).restrict T Tᶜ = 0
    rw [Measure.restrict_apply hTm.compl]
    simp
  have hOutside : ν.restrict Tᶜ = η.restrict Tᶜ := by
    rw [Measure.restrict_eq_zero.mpr hνzero, Measure.restrict_eq_zero.mpr hηzero]
  have hCharts : ν.restrict (⋃ x ∈ J, V x) = η.restrict (⋃ x ∈ J, V x) :=
    (Measure.restrict_biUnion_congr hJ).mpr fun x _ => hEq x
  have hUnion := (Measure.restrict_union_congr).mpr ⟨hOutside, hCharts⟩
  simpa only [hTotal, Measure.restrict_univ, ν, η, μ, T] using hUnion

end MinMax.FlatTorus.AffineTorusAction
