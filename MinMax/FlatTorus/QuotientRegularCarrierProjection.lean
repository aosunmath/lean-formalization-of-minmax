import MinMax.FlatTorus.AffineBoundarySingularSets
import MinMax.FlatTorus.FiniteCarrierParity
import MinMax.FlatTorus.QuotientRegularCarrierAlgebra
import MinMax.FlatTorus.QuotientRelativeMirrorCarrier
import MinMax.FlatTorus.QuotientSingularSegmentCuts

/-! # Projecting rectifiable torus carriers in the free locus -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set Topology UniformSpace
open scoped ENNReal symmDiff

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A rectifiable carrier over regular orbits projects to the relative class
of the quotient carrier whose inverse image has odd orbit multiplicity. -/
theorem exists_quotientRegularCarrierClass_of_projected_regularCarrier_with_parity
    (S : Set (Torus basis)) (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    {z : TorusAmbientFlatChains basis} (hz : HasTorusRectifiableCarrierClass S z) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    torusOrbitProjection G basis '' S ⊆ A.regularOrbitLocus →
      ∃ T : Set (TorusOrbit G basis), MeasurableSet T ∧
        A.HasQuotientRegularCarrierClass T (A.projectRelativePolyhedralOneCompletion z) ∧
        torusOrbitProjection G basis ⁻¹' T =
          finiteParityCarrier Finset.univ (fun g : G => A.smulHomeomorph g '' S) := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hReg
  obtain ⟨F, hF, hFInj, hFImg, _⟩ := A.exists_borel_regularOrbit_sheet
  let q := torusOrbitProjection G basis
  let μ := (μH[1] : Measure (Torus basis))
  let e := A.smulHomeomorph
  let P (g : G) := S ∩ e g ⁻¹' F
  have hOrbit (g : G) (x : Torus basis) : q (e g x) = q x := A.torusOrbitProjection_affine g x
  have hP (g : G) : MeasurableSet (P g) := hS.inter (hF.preimage (e g).continuous.measurable)
  have hPS (g : G) : P g ⊆ S := inter_subset_left
  have hPL (g : G) : μ (P g) < ∞ := (measure_mono (hPS g)).trans_lt hSL
  have hInj (g : G) : Set.InjOn q (P g) := by
    intro x hx y hy hxy
    exact (e g).injective (hFInj hx.2 hy.2 ((hOrbit g x).trans (hxy.trans (hOrbit g y).symm)))
  have hDis : Pairwise (AEDisjoint μ on P) := by
    intro g h hne
    apply Disjoint.aedisjoint
    apply disjoint_left.mpr
    intro x hx hy
    have hEq := hFInj hx.2 hy.2 ((hOrbit g x).trans (hOrbit h x).symm)
    have hStab := A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus x (hReg (mem_image_of_mem q hx.1))
    have hFix : h⁻¹ * g ∈ MulAction.stabilizer G x := by
      change (h⁻¹ * g) • x = x
      rw [mul_smul, show g • x = h • x from hEq, inv_smul_smul]
    rw [hStab, Subgroup.mem_bot] at hFix
    exact hne (inv_mul_eq_one.mp hFix).symm
  have hUnion : (⋃ g, P g) = S := by
    apply subset_antisymm (iUnion_subset hPS)
    intro x hx
    have hq : q x ∈ q '' F := hFImg.symm ▸ hReg (mem_image_of_mem q hx)
    obtain ⟨y, hy, he⟩ := hq
    obtain ⟨g, hg⟩ := Quotient.exact he
    change g • x = y at hg
    refine mem_iUnion.mpr ⟨g, hx, ?_⟩
    change e g x ∈ F
    rwa [show e g x = y from hg]
  choose u hu _ using fun g => (hz.arcRectifiableCarrier.mono (hPS g)).exists_hasTorusRectifiableCarrierClass
    (hP g) (hPL g)
  have hClass : HasTorusRectifiableCarrierClass S (∑ g : G, u g) := by
    have hSum : (∑' g : G, μ (P g)) < ∞ := by
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun g _ => hPL g
    have h := hasTorusRectifiableCarrierClass_iUnion_of_pairwise P hP u hu hSum hDis
    rwa [hUnion, tsum_fintype] at h
  let C (g : G) := q '' P g
  have hCM (g : G) : MeasurableSet (C g) :=
    (hP g).image_of_continuousOn_injOn (continuous_torusOrbitProjection G basis).continuousOn (hInj g)
  let J := A.projectRelativePolyhedralOneCompletion
  have hC (g : G) : A.HasQuotientRegularCarrierClass (C g) (J (u g)) :=
    ⟨P g, u g, hP g, hPL g, hInj g, rfl, (image_mono (hPS g)).trans hReg, hu g, rfl⟩
  have hFin (s : Finset G) :
      A.HasQuotientRegularCarrierClass (finiteParityCarrier s C) (∑ g ∈ s, J (u g)) := by
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, finiteParityCarrier_empty]
        obtain ⟨γ⟩ := nonempty_embeddedTorusArc basis
        exact ⟨∅, 0, MeasurableSet.empty, by simp, injOn_empty _, image_empty _,
          empty_subset _, γ.emptyCarrierClass, map_zero J⟩
    | insert g s hg ih =>
        rw [Finset.sum_insert hg, finiteParityCarrier_insert s C hg]
        exact (hC g).symmDiff A (hCM g) (measurableSet_finiteParityCarrier s C (fun j _ => hCM j)) ih
  let T := finiteParityCarrier Finset.univ C
  have hTC := hFin (Finset.univ : Finset G)
  rw [← map_sum J, ← hz.unique hSL hClass] at hTC
  refine ⟨T, measurableSet_finiteParityCarrier _ _ (fun j _ => hCM j), hTC, ?_⟩
  ext x
  change q x ∈ finiteParityCarrier Finset.univ C ↔ x ∈ finiteParityCarrier Finset.univ (fun g => e g '' S)
  rw [mem_finiteParityCarrier, mem_finiteParityCarrier]
  by_cases hx : q x ∈ A.regularOrbitLocus
  · obtain ⟨p, hp, hpx⟩ := (show q x ∈ q '' F from hFImg.symm ▸ hx)
    obtain ⟨h, hh⟩ := Quotient.exact hpx
    change h • x = p at hh
    have hhF : e h x ∈ F := by change (h • x : Torus basis) ∈ F; rwa [hh]
    have hMem (g : G) : q x ∈ C g ↔ x ∈ e (h⁻¹ * g) '' S := by
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hMatch : e g y = e h x := hFInj hy.2 hhF
          ((hOrbit g y).trans (hyx.trans (hOrbit h x).symm))
        refine ⟨y, hy.1, ?_⟩
        change (h⁻¹ * g) • y = x
        rw [mul_smul, show g • y = h • x from hMatch, inv_smul_smul]
      · rintro ⟨y, hy, he⟩
        have hMatch : e g y = e h x := by
          change g • y = h • x
          rw [← he]
          change g • y = h • ((h⁻¹ * g) • y)
          rw [mul_smul, smul_inv_smul]
        have hF' : e g y ∈ F := hMatch.symm ▸ hhF
        exact ⟨y, ⟨hy, hF'⟩, by rw [← he, hOrbit]⟩
    have hSums : (∑ g : G, (C g).indicator (fun _ => (1 : ZMod 2)) (q x)) =
        ∑ g : G, (e g '' S).indicator (fun _ => (1 : ZMod 2)) x := by
      calc
        _ = ∑ g : G, (e (h⁻¹ * g) '' S).indicator (fun _ => (1 : ZMod 2)) x :=
          Finset.sum_congr rfl fun g _ => by simp only [indicator, hMem g]
        _ = _ := Equiv.sum_comp (Equiv.mulLeft h⁻¹) (fun g => (e g '' S).indicator (fun _ => (1 : ZMod 2)) x)
    rw [hSums]
  · have hCoff (g : G) : q x ∉ C g := fun h => hx ((image_mono (hPS g)).trans hReg h)
    have hSoff (g : G) : x ∉ e g '' S := by
      rintro ⟨y, hy, rfl⟩
      exact hx ((hOrbit g y).symm ▸ hReg (mem_image_of_mem q hy))
    simp only [indicator_of_notMem (hCoff _), indicator_of_notMem (hSoff _), Finset.sum_const_zero]

/-- A finite-length rectifiable torus carrier over regular quotient orbits
projects to the relative class of a regular quotient carrier. -/
theorem exists_quotientRegularCarrierClass_of_projected_regularCarrier
    (S : Set (Torus basis)) (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    {z : TorusAmbientFlatChains basis} (hz : HasTorusRectifiableCarrierClass S z) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    torusOrbitProjection G basis '' S ⊆ A.regularOrbitLocus →
      ∃ T : Set (TorusOrbit G basis), MeasurableSet T ∧
        A.HasQuotientRegularCarrierClass T (A.projectRelativePolyhedralOneCompletion z) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hReg
  obtain ⟨T, hT, hClass, _⟩ :=
    A.exists_quotientRegularCarrierClass_of_projected_regularCarrier_with_parity S hS hSL hz hReg
  exact ⟨T, hT, hClass⟩

/-- A finite-length torus carrier over singular quotient orbits has zero
relative class. Preserving fixed loci have zero length, and reversing
fixed loci vanish by the mirror relation. -/
theorem projectRelativeCarrier_eq_zero_of_singularCarrier
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (S : Set (Torus basis)) (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    {z : TorusAmbientFlatChains basis} (hz : HasTorusRectifiableCarrierClass S z) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    torusOrbitProjection G basis '' S ⊆ A.regularOrbitLocusᶜ →
      A.projectRelativePolyhedralOneCompletion z = 0 := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hSing
  let μ := (μH[1] : Measure (Torus basis))
  let q := torusOrbitProjection G basis
  let _ : NullSingletonClass μ := Measure.nullSingletonClass_hausdorff _ (by norm_num)
  obtain ⟨g, hgSurj⟩ := exists_surjective_nat G
  let F (n : ℕ) : Set (Torus basis) :=
    if g n = 1 then ∅ else {p | A.smulHomeomorph (g n) p = p}
  let P (n : ℕ) := S ∩ F n
  let D := disjointed P
  have hF (n : ℕ) : MeasurableSet (F n) := by
    unfold F
    split
    · exact MeasurableSet.empty
    · exact (isClosed_eq (A.smulHomeomorph (g n)).continuous continuous_id).measurableSet
  have hD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed (fun k => hS.inter (hF k)) n
  have hSub (n : ℕ) : D n ⊆ P n := disjointed_subset P n
  have hDL (n : ℕ) : μ (D n) < ∞ := (measure_mono ((hSub n).trans inter_subset_left)).trans_lt hSL
  have hUnion : (⋃ n, D n) = S := by
    rw [show D = disjointed P from rfl, iUnion_disjointed]
    apply subset_antisymm (iUnion_subset fun _ => inter_subset_left)
    intro p hp
    by_contra h
    have hFree (a : G) (ha : A.smulHomeomorph a p = p) : a = 1 := by
      by_contra hNe
      obtain ⟨n, hn⟩ := hgSurj a
      apply h
      exact mem_iUnion.mpr ⟨n, hp, by simp [F, hn, hNe, ha]⟩
    exact (hSing (mem_image_of_mem q hp)) ((A.mem_regularOrbitLocus_torusOrbitProjection_iff p).mpr hFree)
  have hDis : Pairwise (Disjoint on D) := disjoint_disjointed P
  choose w hw _ using fun n => (hz.arcRectifiableCarrier.mono ((hSub n).trans inter_subset_left)).exists_hasTorusRectifiableCarrierClass
    (hD n) (hDL n)
  have hSum : (∑' n, μ (D n)) < ∞ := by
    rw [← measure_iUnion hDis hD, hUnion]
    exact hSL
  have hClass := hasTorusRectifiableCarrierClass_iUnion_of_pairwise D hD w hw hSum
    (fun _ _ hne => (hDis hne).aedisjoint)
  rw [hUnion] at hClass
  let J := A.projectRelativePolyhedralOneCompletion
  obtain ⟨γ⟩ := nonempty_embeddedTorusArc basis
  have hZero (n : ℕ) : J (w n) = 0 := by
    have hNull (h : μ (D n) = 0) : w n = 0 := by
      have hAE : (∅ : Set (Torus basis)) =ᵐ[μ] D n := by
        apply ae_eq_set.mpr
        simp [h]
      exact (hw n).unique (hDL n) (γ.emptyCarrierClass.of_ae_eq (hD n) hAE)
    by_cases hg : g n = 1
    · have hEmpty : D n ⊆ ∅ := (hSub n).trans (inter_subset_right.trans (by simp [F, hg]))
      rw [hNull (measure_mono_null hEmpty measure_empty), map_zero]
    · have hFix : D n ⊆ {p | A.smulHomeomorph (g n) p = p} :=
        (hSub n).trans (inter_subset_right.trans (by simp [F, hg]))
      rcases det_isometry_eq_one_or_neg_one (A.linear (g n)) with hp | hn
      · have hPos : 0 < LinearMap.det (A.linear (g n)).toLinearMap := by rw [hp]; exact zero_lt_one
        have hFinite := A.finite_fixedSet_of_det_pos_of_effective hEffective (g n) hg hPos
        rw [hNull (measure_mono_null hFix (hFinite.countable.measure_zero μ)), map_zero]
      · have hNeg : LinearMap.det (A.linear (g n)).toLinearMap < 0 := by rw [hn]; norm_num
        exact A.projectRelativeCarrier_eq_zero_of_subset_reversing_fixed hEffective (g n) hNeg
          (hD n) (hDL n) hFix (hw n)
  have hBound (n : ℕ) : ‖w n‖ ≤ μ.real (D n) :=
    norm_le_of_hasTorusAmbientMassBound _ ((hw n).hasAmbientMassBound (hD n) (hDL n))
  have hW : Summable w := ((ENNReal.summable_toReal hSum.ne).of_nonneg_of_le (fun _ => norm_nonneg _) hBound).of_norm
  rw [hz.unique hSL hClass]
  change J (∑' n, w n) = 0
  rw [hW.map_tsum J J.continuous]
  simp only [hZero, tsum_zero]

/-- Projection of any finite-length rectifiable torus carrier admits a
regular quotient carrier for the same relative class. Its full inverse
image over regular points has odd orbit multiplicity. -/
theorem exists_quotientRegularCarrierClass_of_projectedCarrier
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (S : Set (Torus basis)) (hS : MeasurableSet S) (hSL : (μH[1] : Measure (Torus basis)) S < ∞)
    {z : TorusAmbientFlatChains basis} (hz : HasTorusRectifiableCarrierClass S z) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ T : Set (TorusOrbit G basis), MeasurableSet T ∧
      A.HasQuotientRegularCarrierClass T (A.projectRelativePolyhedralOneCompletion z) ∧
      torusOrbitProjection G basis ⁻¹' T =
        finiteParityCarrier Finset.univ (fun g : G => A.smulHomeomorph g '' S) ∩
          torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  let μ := (μH[1] : Measure (Torus basis))
  let E := q ⁻¹' A.regularOrbitLocus
  let R := S ∩ E
  let N := S \ E
  have hE : MeasurableSet E :=
    A.isOpen_regularOrbitLocus.measurableSet.preimage (continuous_torusOrbitProjection G basis).measurable
  have hR : MeasurableSet R := hS.inter hE
  have hN : MeasurableSet N := hS.diff hE
  have hRL : μ R < ∞ := (measure_mono inter_subset_left).trans_lt hSL
  have hNL : μ N < ∞ := (measure_mono sdiff_subset).trans_lt hSL
  obtain ⟨a, ha, _⟩ := (hz.arcRectifiableCarrier.mono inter_subset_left).exists_hasTorusRectifiableCarrierClass hR hRL
  obtain ⟨b, hb, _⟩ := (hz.arcRectifiableCarrier.mono sdiff_subset).exists_hasTorusRectifiableCarrierClass hN hNL
  have hSum := ha.union_of_disjoint (disjoint_left.mpr fun _ hp hn => hn.2 hp.2) hb
  have hUnion : R ∪ N = S := inter_union_sdiff S E
  rw [hUnion] at hSum
  have hZ := hz.unique hSL hSum
  have hB : A.projectRelativePolyhedralOneCompletion b = 0 :=
    A.projectRelativeCarrier_eq_zero_of_singularCarrier hEffective N hN hNL hb (by
      rintro _ ⟨p, hp, rfl⟩
      exact hp.2)
  have hStable (g : G) : (A.smulHomeomorph g) '' E = E := by
    apply subset_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      change q (A.smulHomeomorph g p) ∈ A.regularOrbitLocus
      rw [show q (A.smulHomeomorph g p) = q p from A.torusOrbitProjection_affine g p]
      exact hp
    · intro p hp
      obtain ⟨t, rfl⟩ := (A.smulHomeomorph g).surjective p
      refine ⟨t, ?_, rfl⟩
      change q (A.smulHomeomorph g t) ∈ A.regularOrbitLocus at hp
      rwa [show q (A.smulHomeomorph g t) = q t from A.torusOrbitProjection_affine g t] at hp
  obtain ⟨T, hT, hClass, hParity⟩ :=
    A.exists_quotientRegularCarrierClass_of_projected_regularCarrier_with_parity R hR hRL ha (by
      rintro _ ⟨p, hp, rfl⟩
      exact hp.2)
  refine ⟨T, hT, ?_, ?_⟩
  · rw [hZ, map_add, hB, add_zero]
    exact hClass
  · have hImage (g : G) : (A.smulHomeomorph g) '' R = (A.smulHomeomorph g) '' S ∩ E := by
      change (A.smulHomeomorph g) '' (S ∩ E) = _
      rw [image_inter (A.smulHomeomorph g).injective, hStable g]
    rw [hParity]
    simp_rw [hImage]
    exact finiteParityCarrier_inter _ _ _

end MinMax.FlatTorus.AffineTorusAction
