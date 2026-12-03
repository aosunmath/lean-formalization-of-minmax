import MinMax.FlatTorus.QuotientRegularArcDecomposition
import MinMax.FlatTorus.QuotientRegularArcExtension
import MinMax.FlatTorus.QuotientRegularBorelSection
import MinMax.FlatTorus.TorusRectifiableLipschitzCover

/-!
# Rectifiable lifts through the regular affine quotient

The regular part of the full inverse image of a Lipschitz quotient path is
covered by countably many Lipschitz torus arcs.  The construction decomposes
the regular parameter set into open intervals, lifts each reparametrized
interval to its endpoints, and takes all finite affine translates.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

/-- The regular inverse image of the trace of one Lipschitz quotient path is
countably Lipschitz-rectifiable upstairs. -/
theorem torusArcRectifiableCarrier_regularPreimage_range_of_lipschitzPath :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (γ : C(I, TorusOrbit G basis)) (K : ℝ≥0), LipschitzWith K γ →
      TorusArcRectifiableCarrier
        (torusOrbitProjection G basis ⁻¹' (range γ ∩ A.regularOrbitLocus)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  intro γ K hγ
  let q := torusOrbitProjection G basis
  let f := (γ : I → TorusOrbit G basis) ∘ projIcc 0 1 zero_le_one
  let U := Ioo (0 : ℝ) 1 ∩ f ⁻¹' A.regularOrbitLocus
  obtain ⟨J, hJcount, hBounds, _, hCover, _⟩ :=
    A.exists_regularParameterIntervals γ
  let ι := {p : ℝ × ℝ // p ∈ J}
  let φ (p : ι) : C(I, I) :=
    ⟨fun t => ⟨p.val.1 + (p.val.2 - p.val.1) * (t : ℝ), by
        have hp := hBounds p.val p.property
        constructor <;> nlinarith [t.property.1, t.property.2]⟩,
      by fun_prop⟩
  let L (p : ι) : ℝ≥0 :=
    ⟨p.val.2 - p.val.1, sub_nonneg.mpr (hBounds p.val p.property).2.1.le⟩
  have hφLip (p : ι) : LipschitzWith (L p) (φ p) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    change |(p.val.1 + (p.val.2 - p.val.1) * (s : ℝ)) -
        (p.val.1 + (p.val.2 - p.val.1) * (t : ℝ))| ≤
      (p.val.2 - p.val.1) * |(s : ℝ) - (t : ℝ)|
    rw [show (p.val.1 + (p.val.2 - p.val.1) * (s : ℝ)) -
        (p.val.1 + (p.val.2 - p.val.1) * (t : ℝ)) =
          (p.val.2 - p.val.1) * ((s : ℝ) - (t : ℝ)) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr (hBounds p.val p.property).2.1.le)]
  let δ (p : ι) : C(I, TorusOrbit G basis) := γ.comp (φ p)
  have hδLip (p : ι) : LipschitzWith (K * L p) (δ p) :=
    hγ.comp (hφLip p)
  have hφInterior (p : ι) (t : I) (ht : t ∈ Ioo (0 : I) 1) :
      ((φ p t : I) : ℝ) ∈ Ioo p.val.1 p.val.2 := by
    have hp := hBounds p.val p.property
    have hw : 0 < p.val.2 - p.val.1 := sub_pos.mpr hp.2.1
    change p.val.1 < p.val.1 + (p.val.2 - p.val.1) * (t : ℝ) ∧
      p.val.1 + (p.val.2 - p.val.1) * (t : ℝ) < p.val.2
    constructor
    · exact lt_add_of_pos_right _ (mul_pos hw ht.1)
    · have ht' : (t : ℝ) < 1 := ht.2
      nlinarith [mul_lt_mul_of_pos_left ht' hw]
  have hδRegular (p : ι) (t : I) (ht : t ∈ Ioo (0 : I) 1) :
      δ p t ∈ A.regularOrbitLocus := by
    have hu : ((φ p t : I) : ℝ) ∈ U := by
      change ((φ p t : I) : ℝ) ∈
        Ioo (0 : ℝ) 1 ∩
          ((γ : I → TorusOrbit G basis) ∘ projIcc 0 1 zero_le_one) ⁻¹'
            A.regularOrbitLocus
      rw [hCover]
      exact mem_iUnion₂.mpr ⟨p.val, p.property, hφInterior p t ht⟩
    have hmem := hu.2
    change f ((φ p t : I) : ℝ) ∈ A.regularOrbitLocus at hmem
    change γ (φ p t) ∈ A.regularOrbitLocus
    simpa only [f, Function.comp_apply,
      projIcc_of_mem zero_le_one (φ p t).property] using hmem
  let m : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let mI : I := ⟨m, Ioo_subset_Icc_self m.property⟩
  choose x hx using fun p : ι => Quotient.mk''_surjective (δ p mI)
  have hLiftExists (p : ι) : ∃ Γ : C(I, Torus basis),
      LipschitzWith (K * L p) Γ ∧ Γ mI = x p ∧
      ∀ t, q (Γ t) = δ p t := by
    exact A.exists_lipschitz_lift_of_regularOrbitArc (δ p) m (x p)
      (hδLip p) (hδRegular p) (hx p)
  choose Γ hΓLip _ hΓproj using hLiftExists
  let arc (p : ι) (g : G) : C(I, Torus basis) :=
    ⟨fun t => A.smulHomeomorph g (Γ p t),
      (A.smulHomeomorph g).continuous.comp (Γ p).continuous⟩
  let Δ : Set C(I, Torus basis) := range fun z : ι × G => arc z.1 z.2
  have hι : Countable ι := hJcount.to_subtype
  let _ : Countable ι := hι
  have hΔcount : Δ.Countable := countable_range _
  have hLip (η : C(I, Torus basis)) (hη : η ∈ Δ) : ∃ M : ℝ≥0, LipschitzWith M η := by
    obtain ⟨z, rfl⟩ := hη
    refine ⟨K * L z.1, ?_⟩
    change LipschitzWith (K * L z.1)
      ((fun x : Torus basis => z.2 • x) ∘ (Γ z.1 : I → Torus basis))
    simpa only [one_mul] using
      (A.isometry_smul z.2).lipschitzWith.comp (hΓLip z.1)
  have hNull : (μH[1] : Measure (Torus basis))
      ((q ⁻¹' (range γ ∩ A.regularOrbitLocus)) \ ⋃ η ∈ Δ, range η) = 0 := by
    let endpoints : Set (TorusOrbit G basis) := {γ 0, γ 1}
    have hFiberFinite (y : TorusOrbit G basis) : (q ⁻¹' {y}).Finite := by
      obtain ⟨z, rfl⟩ := Quotient.mk''_surjective y
      have heq : q ⁻¹' {q z} = MulAction.orbit G z := by
        ext w
        rw [mem_preimage, mem_singleton_iff]
        exact (MulAction.orbitRel.Quotient.mem_orbit (G := G)).symm
      change (q ⁻¹' {q z}).Finite
      exact heq ▸ Finite.finite_mulAction_orbit z
    have hEndpointsFinite : (q ⁻¹' endpoints).Finite := by
      have heq : q ⁻¹' endpoints = q ⁻¹' {γ 0} ∪ q ⁻¹' {γ 1} := by
        change q ⁻¹' ({γ 0} ∪ {γ 1}) = q ⁻¹' {γ 0} ∪ q ⁻¹' {γ 1}
        exact preimage_union
      rw [heq]
      exact (hFiberFinite (γ 0)).union (hFiberFinite (γ 1))
    apply measure_mono_null (t := q ⁻¹' endpoints)
    · rintro z ⟨hzS, hz⟩
      obtain ⟨⟨t, htEq⟩, htRegular⟩ := hzS
      by_cases ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1
      · have htU : (t : ℝ) ∈ U := by
          change (t : ℝ) ∈ Ioo (0 : ℝ) 1 ∩
            ((γ : I → TorusOrbit G basis) ∘ projIcc 0 1 zero_le_one) ⁻¹'
              A.regularOrbitLocus
          refine ⟨ht, ?_⟩
          change γ (projIcc 0 1 zero_le_one (t : ℝ)) ∈ A.regularOrbitLocus
          rw [projIcc_of_mem zero_le_one t.property, htEq]
          exact htRegular
        change (t : ℝ) ∈ Ioo (0 : ℝ) 1 ∩
          ((γ : I → TorusOrbit G basis) ∘ projIcc 0 1 zero_le_one) ⁻¹'
            A.regularOrbitLocus at htU
        rw [hCover] at htU
        obtain ⟨p, hpJ, htp⟩ := mem_iUnion₂.mp htU
        let p' : ι := ⟨p, hpJ⟩
        have hp := hBounds p hpJ
        have hs0 : 0 < ((t : ℝ) - p.1) / (p.2 - p.1) :=
          div_pos (sub_pos.mpr htp.1) (sub_pos.mpr hp.2.1)
        have hs1 : ((t : ℝ) - p.1) / (p.2 - p.1) < 1 :=
          (div_lt_one (sub_pos.mpr hp.2.1)).mpr (by linarith [htp.2])
        let s : I := ⟨((t : ℝ) - p.1) / (p.2 - p.1), hs0.le, hs1.le⟩
        have hsInterior : s ∈ Ioo (0 : I) 1 := by
          exact ⟨hs0, hs1⟩
        have hφs : φ p' s = t := by
          apply Subtype.ext
          change p.1 + (p.2 - p.1) * (((t : ℝ) - p.1) / (p.2 - p.1)) = (t : ℝ)
          have hne : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp.2.1)
          field_simp [hne]
          ring
        have hqΓ : q (Γ p' s) = q z := by
          rw [hΓproj p' s]
          change γ (φ p' s) = q z
          rw [hφs, htEq]
        have hOrbit : MulAction.orbitRel G (Torus basis) (Γ p' s) z :=
          Quotient.exact' hqΓ
        obtain ⟨g, hg⟩ :=
          MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hOrbit)
        exfalso
        apply hz
        refine mem_iUnion₂.mpr ⟨arc p' g⁻¹, ⟨(p', g⁻¹), rfl⟩, s, ?_⟩
        change g⁻¹ • Γ p' s = z
        rw [← hg, inv_smul_smul]
      · have htEnd : t = 0 ∨ t = 1 := by
          have hb := t.property
          simp only [mem_Ioo, not_and_or, not_lt] at ht
          rcases ht with h | h
          · exact Or.inl (Subtype.ext (le_antisymm h hb.1))
          · exact Or.inr (Subtype.ext (le_antisymm hb.2 h))
        rcases htEnd with rfl | rfl
        · change q z ∈ endpoints
          change q z = γ 0 ∨ q z = γ 1
          exact Or.inl htEq.symm
        · change q z ∈ endpoints
          change q z = γ 0 ∨ q z = γ 1
          exact Or.inr htEq.symm
    · let _ : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
        Measure.nullSingletonClass_hausdorff _ one_pos
      exact hEndpointsFinite.measure_zero (μH[1] : Measure (Torus basis))
  let _ : Countable Δ := hΔcount.to_subtype
  let W (j : Option Δ) : Set (Torus basis) := j.elim ∅ (fun η => range η.val)
  have hW (j : Option Δ) : TorusArcRectifiableCarrier (W j) := by
    cases j with
    | none =>
      obtain ⟨η⟩ := nonempty_embeddedTorusArc basis
      exact ⟨fun _ => η, by simp [W]⟩
    | some η =>
      obtain ⟨M, hM⟩ := hLip η.val η.property
      let p : Path (η.val 0) (η.val 1) := ⟨η.val, rfl, rfl⟩
      exact torusArcRectifiableCarrier_range_of_lipschitzPath p hM
  obtain ⟨e, he⟩ := exists_surjective_nat (Option Δ)
  have hUnion : (⋃ n, W (e n)) = ⋃ η ∈ Δ, range η := by
    rw [he.iUnion_comp W]
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      cases j with
      | none => simp [W] at hj
      | some η => exact mem_iUnion₂.mpr ⟨η.val, η.property, hj⟩
    · intro hx
      obtain ⟨η, hη, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨some ⟨η, hη⟩, hx⟩
  apply TorusArcRectifiableCarrier.of_ae_countable_cover (fun n => W (e n)) (fun n => hW (e n))
  rw [hUnion]
  exact hNull

/-- A length-preserving Borel sheet pulls a measurable regular carrier with a
countable Lipschitz cover back to a rectifiable torus carrier. -/
theorem torusArcRectifiableCarrier_regularSheet_preimage :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (F : Set (Torus basis))
      (_hSheet : ∀ D : Set (TorusOrbit G basis), MeasurableSet D →
        D ⊆ A.regularOrbitLocus →
        (μH[1] : Measure (Torus basis))
            (torusOrbitProjection G basis ⁻¹' D ∩ F) =
          (μH[1] : Measure (TorusOrbit G basis)) D)
      (E : Set (TorusOrbit G basis)), MeasurableSet E →
      E ⊆ A.regularOrbitLocus →
      ∀ (γ : ℕ → C(I, TorusOrbit G basis)) (K : ℕ → ℝ≥0),
        (∀ n, LipschitzWith (K n) (γ n)) →
        (μH[1] : Measure (TorusOrbit G basis))
            (E \ ⋃ n, range (γ n)) = 0 →
        TorusArcRectifiableCarrier
          (torusOrbitProjection G basis ⁻¹' E ∩ F) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro F hSheet E hE hER γ K hγ hNull
  let q := torusOrbitProjection G basis
  let T (n : ℕ) : Set (Torus basis) :=
    q ⁻¹' (range (γ n) ∩ A.regularOrbitLocus)
  have hT (n : ℕ) : TorusArcRectifiableCarrier (T n) := by
    exact A.torusArcRectifiableCarrier_regularPreimage_range_of_lipschitzPath
      (γ n) (K n) (hγ n)
  apply TorusArcRectifiableCarrier.of_ae_countable_cover T hT
  let D : Set (TorusOrbit G basis) := E \ ⋃ n, range (γ n)
  have hRangeMeas (n : ℕ) : MeasurableSet (range (γ n)) :=
    (isCompact_range (γ n).continuous).isClosed.measurableSet
  have hDMeas : MeasurableSet D := hE.diff (MeasurableSet.iUnion hRangeMeas)
  have hDRegular : D ⊆ A.regularOrbitLocus := sdiff_subset.trans hER
  have hLiftNull : (μH[1] : Measure (Torus basis)) (q ⁻¹' D ∩ F) = 0 := by
    rw [hSheet D hDMeas hDRegular]
    exact hNull
  apply measure_mono_null (t := q ⁻¹' D ∩ F) _ hLiftNull
  rintro x ⟨⟨hxE, hxF⟩, hxNot⟩
  refine ⟨⟨hxE, ?_⟩, hxF⟩
  intro hxRanges
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hxRanges
  apply hxNot
  refine mem_iUnion.mpr ⟨n, ?_⟩
  exact ⟨hxn, hER hxE⟩

/-- There is a Borel regular sheet which both preserves Hausdorff length and
pulls every measurable countably Lipschitz-rectifiable regular carrier back
to a rectifiable torus carrier. -/
theorem exists_borel_regularOrbit_sheet_rectifiable_lifts :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ F : Set (Torus basis),
      MeasurableSet F ∧
      Set.InjOn (torusOrbitProjection G basis) F ∧
      torusOrbitProjection G basis '' F = A.regularOrbitLocus ∧
      (∀ D : Set (TorusOrbit G basis), MeasurableSet D →
        D ⊆ A.regularOrbitLocus →
        (μH[1] : Measure (Torus basis))
            (torusOrbitProjection G basis ⁻¹' D ∩ F) =
          (μH[1] : Measure (TorusOrbit G basis)) D) ∧
      ∀ (E : Set (TorusOrbit G basis)), MeasurableSet E →
        E ⊆ A.regularOrbitLocus →
        ∀ (γ : ℕ → C(I, TorusOrbit G basis)) (K : ℕ → ℝ≥0),
          (∀ n, LipschitzWith (K n) (γ n)) →
          (μH[1] : Measure (TorusOrbit G basis))
              (E \ ⋃ n, range (γ n)) = 0 →
          TorusArcRectifiableCarrier
            (torusOrbitProjection G basis ⁻¹' E ∩ F) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨F, hFMeas, hFInj, hFImage, hFLength⟩ :=
    A.exists_borel_regularOrbit_sheet
  refine ⟨F, hFMeas, hFInj, hFImage, hFLength, ?_⟩
  intro E hE hER γ K hγ hNull
  exact A.torusArcRectifiableCarrier_regularSheet_preimage
    F hFLength E hE hER γ K hγ hNull

end MinMax.FlatTorus.AffineTorusAction
