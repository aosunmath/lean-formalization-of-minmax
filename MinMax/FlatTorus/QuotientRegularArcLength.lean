import MinMax.FlatTorus.QuotientRegularArcExtension
import MinMax.VolumeSpectrum.SimpleArcMeasure

/-! # Length of regular quotient arcs and their lifts -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem eVariationOn_unitInterval_eq_interior {Y : Type*} [EMetricSpace Y]
    {f : I → Y} (hf : Continuous f) :
    eVariationOn f univ = eVariationOn f (Ioo (0 : I) 1) := by
  have hUniv : Icc (0 : I) 1 = univ := eq_univ_of_forall fun t => t.property
  have hSub : Ioc (0 : I) 1 ∩ Iio 1 = Ioo (0 : I) 1 := by ext t; simp; grind
  have hSub' : Ioc (0 : I) 1 ∩ Iic 1 = Ioc (0 : I) 1 := by ext t; simp
  have hNhds : (𝓝[Ioo (0 : I) 1] (1 : I)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have h := eVariationOn.eVariationOn_inter_Iio_eq_inter_Iic_of_continuousWithinAt
    (f := f) (s := Ioc (0 : I) 1) (a := 1) (hSub.symm ▸ hNhds) hf.continuousAt.continuousWithinAt
  rw [hSub, hSub'] at h
  rw [← hUniv, ← eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt
    (f := f) (a := 0) (b := 1) hf.continuousAt.continuousWithinAt]
  exact h.symm

/-- A lift and its projection have equal variations over the full interval
when the projected path is regular in the interior. -/
theorem eVariationOn_eq_of_regularOrbitArcLift : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (Γ : C(I, Torus basis)) (γ : C(I, TorusOrbit G basis)),
      (∀ t, torusOrbitProjection G basis (Γ t) = γ t) →
      (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
      eVariationOn Γ univ = eVariationOn γ univ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro Γ γ hΓ hγ
  let q := torusOrbitProjection G basis
  have hq : LipschitzWith 1 q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change orbitRepresentativeDist G (Torus basis) x y ≤ (1 : ℝ) * dist x y
    simpa only [one_smul, one_mul] using orbitRepresentativeDist_le G (Torus basis) x y 1
  have hqΓ : q ∘ Γ = γ := funext hΓ
  have hProj : eVariationOn γ univ ≤ eVariationOn Γ univ := by
    simpa only [hqΓ, ENNReal.coe_one, one_mul] using
      hq.lipschitzOnWith.comp_eVariationOn_le (s := (univ : Set I)) (g := Γ) (fun _ _ => mem_univ _)
  refine le_antisymm ?_ hProj
  let D := Ioo (0 : I) 1
  rw [eVariationOn_unitInterval_eq_interior Γ.continuous, eVariationOn_unitInterval_eq_interior γ.continuous]
  change eVariationOn Γ D ≤ eVariationOn γ D
  have hLocal (w : D) : ∃ U : Set I, IsOpen U ∧ w.val ∈ U ∧
      ∀ s ∈ U, ∀ t ∈ U, edist (Γ s) (Γ t) = edist (γ s) (γ t) := by
    obtain ⟨r, hr, hIso⟩ := A.exists_isometry_projection_ball_of_regularOrbit (Γ w) (by
      rw [hΓ w]
      exact hγ w w.property)
    refine ⟨Γ ⁻¹' ball (Γ w) r, isOpen_ball.preimage Γ.continuous, mem_ball_self hr,
      fun s hs t ht => ?_⟩
    have he := hIso ⟨Γ s, hs⟩ ⟨Γ t, ht⟩
    change edist (torusOrbitProjection G basis (Γ s)) (torusOrbitProjection G basis (Γ t)) =
      edist (Γ s) (Γ t) at he
    simpa only [hΓ s, hΓ t] using he.symm
  classical
  choose U hU hMem hIso using hLocal
  have hPair (s t : I) (hs : s ∈ D) (ht : t ∈ D) (hst : s ≤ t) :
      edist (Γ s) (Γ t) ≤ eVariationOn γ (Icc s t) := by
    let j (u : Icc (s : ℝ) (t : ℝ)) : I :=
      ⟨u, s.property.1.trans u.property.1, u.property.2.trans t.property.2⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have hjMem (u : Icc (s : ℝ) (t : ℝ)) : j u ∈ D :=
      ⟨hs.1.trans_le u.property.1, u.property.2.trans_lt ht.2⟩
    obtain ⟨p, hp₀, hpMono, ⟨N, hpN⟩, hpPiece⟩ :=
      exists_monotone_Icc_subset_open_cover_Icc (show (s : ℝ) ≤ t from hst)
        (c := fun w => j ⁻¹' U w) (fun w => (hU w).preimage hj)
        (fun u _ => mem_iUnion.mpr ⟨⟨j u, hjMem u⟩, hMem ⟨j u, hjMem u⟩⟩)
    have hStart : j (p 0) = s := Subtype.ext hp₀
    have hEnd : j (p N) = t := Subtype.ext (hpN N le_rfl)
    calc
      edist (Γ s) (Γ t) ≤ ∑ i ∈ Finset.range N, edist (Γ (j (p i))) (Γ (j (p (i + 1)))) := by
        simpa only [hStart, hEnd] using edist_le_range_sum_edist (fun i => Γ (j (p i))) N
      _ = ∑ i ∈ Finset.range N, edist (γ (j (p (i + 1)))) (γ (j (p i))) := by
        apply Finset.sum_congr rfl
        intro i _
        obtain ⟨w, hw⟩ := hpPiece i
        have hi := hpMono (Nat.le_succ i)
        rw [edist_comm (γ (j (p (i + 1))))]
        exact hIso w _ (hw ⟨le_rfl, hi⟩) _ (hw ⟨hi, le_rfl⟩)
      _ ≤ eVariationOn γ (Icc s t) :=
        eVariationOn.sum_le (f := γ) (s := Icc s t) (u := j ∘ p)
          (fun i k hik => hpMono hik) fun i => ⟨(p i).property.1, (p i).property.2⟩
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, u, hu, hMemD⟩
  change (∑ i ∈ Finset.range n, edist (Γ (u (i + 1))) (Γ (u i))) ≤ eVariationOn γ D
  calc
    _ ≤ ∑ i ∈ Finset.range n, eVariationOn γ (Icc (u i) (u (i + 1))) := by
      apply Finset.sum_le_sum
      intro i _
      rw [edist_comm]
      exact hPair _ _ (hMemD i) (hMemD (i + 1)) (hu (Nat.le_succ i))
    _ = eVariationOn γ (Icc (u 0) (u n)) := eVariationOn.sum' γ hu
    _ ≤ eVariationOn γ D := eVariationOn.mono γ (ordConnected_Ioo.out (hMemD 0) (hMemD n))

private theorem hausdorffMeasure_range_eq_eVariationOn_of_injOn {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {p : I → Y} {K : ℝ≥0}
    (hLip : LipschitzWith K p) (hInj : InjOn p (Ioo (0 : I) 1)) :
    μH[1] (range p) = eVariationOn p univ := by
  let cl := projIcc (0 : ℝ) 1 zero_le_one
  have hRange : cl '' (Icc 0 1 : Set ℝ) = univ := by
    apply eq_univ_of_forall
    intro t
    exact ⟨t.val, t.property, projIcc_of_mem zero_le_one t.property⟩
  have hCl : LipschitzWith 1 cl := LipschitzWith.projIcc zero_le_one
  have hComp : LipschitzWith K (p ∘ cl) := by simpa only [mul_one] using hLip.comp hCl
  have hSimple : InjOn (p ∘ cl) (Ioo 0 1) := by
    intro s hs t ht he
    have hs' : cl s = ⟨s, Ioo_subset_Icc_self hs⟩ := projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)
    have ht' : cl t = ⟨t, Ioo_subset_Icc_self ht⟩ := projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)
    have hS : cl s ∈ Ioo (0 : I) 1 := hs'.symm ▸ (show (⟨s, Ioo_subset_Icc_self hs⟩ : I) ∈ Ioo 0 1 from hs)
    have hT : cl t ∈ Ioo (0 : I) 1 := ht'.symm ▸ (show (⟨t, Ioo_subset_Icc_self ht⟩ : I) ∈ Ioo 0 1 from ht)
    simpa only [hs', ht'] using congrArg Subtype.val (hInj hS hT he)
  have h := hausdorffMeasure_image_Icc_eq_eVariationOn_of_injOn hComp zero_le_one hSimple
  rw [image_comp, hRange, image_univ] at h
  have hMono : Monotone cl := monotone_projIcc zero_le_one
  exact h.trans ((eVariationOn.comp_eq_of_monotoneOn p cl (hMono.monotoneOn _)).trans
    (congrArg (eVariationOn p) hRange))

/-- A simple Lipschitz quotient arc with regular interior and any Lipschitz
lift have the same Hausdorff length. -/
theorem hausdorffMeasure_range_eq_of_regularOrbitArcLift : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (Γ : C(I, Torus basis)) (γ : C(I, TorusOrbit G basis)) {K L : ℝ≥0},
      LipschitzWith K Γ → LipschitzWith L γ →
      (∀ t, torusOrbitProjection G basis (Γ t) = γ t) →
      (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) → InjOn γ (Ioo (0 : I) 1) →
      (μH[1] : Measure (Torus basis)) (range Γ) = (μH[1] : Measure (TorusOrbit G basis)) (range γ) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro Γ γ K L hΓLip hγLip hΓ hγ hγInj
  have hΓInj : InjOn Γ (Ioo (0 : I) 1) := by
    intro s hs t ht he
    apply hγInj hs ht
    rw [← hΓ s, ← hΓ t, he]
  rw [hausdorffMeasure_range_eq_eVariationOn_of_injOn hΓLip hΓInj,
    hausdorffMeasure_range_eq_eVariationOn_of_injOn hγLip hγInj]
  exact A.eVariationOn_eq_of_regularOrbitArcLift Γ γ hΓ hγ

/-- The complete inverse image of a simple Lipschitz quotient arc with
regular interior has Hausdorff length equal to its length times the covering degree. -/
theorem hausdorffMeasure_preimage_range_of_regularOrbitArcLift : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (Γ : C(I, Torus basis)) (γ : C(I, TorusOrbit G basis)) {K L : ℝ≥0},
      LipschitzWith K Γ → LipschitzWith L γ →
      (∀ t, torusOrbitProjection G basis (Γ t) = γ t) →
      (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) → InjOn γ (Ioo (0 : I) 1) →
      (μH[1] : Measure (Torus basis)) (torusOrbitProjection G basis ⁻¹' range γ) =
        (Nat.card G : ℝ≥0∞) * (μH[1] : Measure (TorusOrbit G basis)) (range γ) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro Γ γ K L hΓLip hγLip hΓ hγ hγInj
  classical
  let _ := Fintype.ofFinite G
  let q := torusOrbitProjection G basis
  let S (g : G) : Set (Torus basis) := (fun y : Torus basis => g • y) '' range Γ
  have hS (g : G) : MeasurableSet (S g) :=
    ((isCompact_range Γ.continuous).image (A.isometry_smul g).continuous).isClosed.measurableSet
  have hUnion : q ⁻¹' range γ = ⋃ g : G, S g := by
    ext y
    constructor
    · rintro ⟨t, ht⟩
      have hOrbit : MulAction.orbitRel G (Torus basis) y (Γ t) := Quotient.exact' ((hΓ t).trans ht).symm
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hOrbit)
      exact mem_iUnion.mpr ⟨g, Γ t, mem_range_self t, hg⟩
    · intro hy
      obtain ⟨g, ⟨z, ⟨t, rfl⟩, rfl⟩⟩ := mem_iUnion.mp hy
      exact ⟨t, (hΓ t).symm.trans (Quotient.sound' (MulAction.orbitRel_apply.mpr
        (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))).symm⟩
  let D := Ioo (0 : I) 1
  have hEnds (t : I) (ht : t ∉ D) : t = 0 ∨ t = 1 := by
    change ¬ (0 < t ∧ t < 1) at ht
    rcases not_and_or.mp ht with h | h
    · exact Or.inl (le_antisymm (le_of_not_gt h) t.property.1)
    · exact Or.inr (le_antisymm t.property.2 (le_of_not_gt h))
  have hDis : Pairwise (AEDisjoint (μH[1] : Measure (Torus basis)) on S) := by
    intro g k hgk
    change (μH[1] : Measure (Torus basis)) (S g ∩ S k) = 0
    let _ : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
      Measure.nullSingletonClass_hausdorff _ (by norm_num)
    let T : Set (Torus basis) := {g • Γ 0, g • Γ 1, k • Γ 0, k • Γ 1}
    have hT : T.Finite := by simp [T]
    apply measure_mono_null _ (hT.measure_zero (μH[1] : Measure (Torus basis)))
    rintro y ⟨⟨u, ⟨s, rfl⟩, rfl⟩, ⟨v, ⟨t, rfl⟩, he⟩⟩
    change k • Γ t = g • Γ s at he
    by_cases hs : s ∈ D
    · by_cases ht : t ∈ D
      · have hproj (l : G) (u : I) : q (l • Γ u) = γ u :=
          (Quotient.sound' (MulAction.orbitRel_apply.mpr
            (MulAction.mem_orbit_iff.mpr ⟨l, rfl⟩))).trans (hΓ u)
        have hst : s = t := hγInj hs ht ((hproj g s).symm.trans ((congrArg q he).symm.trans (hproj k t)))
        subst t
        have hStab := A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus (Γ s) (by
          rw [hΓ s]
          exact hγ s hs)
        have hm : (g⁻¹ * k) ∈ MulAction.stabilizer G (Γ s) := by
          change (g⁻¹ * k) • Γ s = Γ s
          rw [mul_smul, he, inv_smul_smul]
        rw [hStab, Subgroup.mem_bot] at hm
        exact (hgk (inv_mul_eq_one.mp hm)).elim
      · rcases hEnds t ht with rfl | rfl <;> simp [T, ← he]
    · rcases hEnds s hs with rfl | rfl <;> simp [T]
  have hMass (g : G) : (μH[1] : Measure (Torus basis)) (S g) =
      (μH[1] : Measure (TorusOrbit G basis)) (range γ) :=
    ((A.isometry_smul g).hausdorffMeasure_image (Or.inl zero_le_one) (range Γ)).trans
      (A.hausdorffMeasure_range_eq_of_regularOrbitArcLift Γ γ hΓLip hγLip hΓ hγ hγInj)
  rw [hUnion, measure_iUnion₀ hDis (fun g => (hS g).nullMeasurableSet)]
  simp only [hMass, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

end MinMax.FlatTorus.AffineTorusAction
