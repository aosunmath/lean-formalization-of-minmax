import MinMax.FlatTorus.QuotientRegularBorelSection

/-!
# Saturated carriers for invariant regular quotient measures

An invariant Hausdorff-length restriction has a Borel representative which is
exactly invariant, hence exactly saturated over the orbit quotient.  Cutting
that representative by the global regular Borel sheet gives a one-sheet
carrier with exactly the quotient length.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

/-- A finite Borel carrier over the regular locus whose restricted Hausdorff
length is invariant has an exactly saturated Borel representative contained
in the original carrier and equal to it almost everywhere. -/
theorem exists_saturated_regularCarrier
    (S : Set (Torus basis)) (hSm : MeasurableSet S)
    (hSregular : letI := A.torusMulAction
      letI := A.orbitMetric
      S ⊆ torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus)
    (hSfinite : (μH[1] : Measure (Torus basis)) S < ⊤)
    (hInvariant : ∀ g : G,
      ((μH[1] : Measure (Torus basis)).restrict S).map (A.smulHomeomorph g) =
        (μH[1] : Measure (Torus basis)).restrict S) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ E : Set (Torus basis), ∃ T : Set (TorusOrbit G basis),
      MeasurableSet E ∧
      MeasurableSet T ∧
      T ⊆ A.regularOrbitLocus ∧
      E = torusOrbitProjection G basis ⁻¹' T ∧
      E ⊆ S ∧
      E =ᵐ[(μH[1] : Measure (Torus basis))] S ∧
      (μH[1] : Measure (Torus basis)) E < ⊤ ∧
      ∀ g : G, (A.smulHomeomorph g) '' E = E := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  let μ : Measure (Torus basis) := μH[1]
  let q := torusOrbitProjection G basis
  let E : Set (Torus basis) := ⋂ g : G, A.smulHomeomorph g ⁻¹' S
  let T : Set (TorusOrbit G basis) := q '' E
  have hImageMeas (g : G) : MeasurableSet ((A.smulHomeomorph g) '' S) :=
    (A.smulHomeomorph g).measurableEmbedding.measurableSet_image.mpr hSm
  have hImageRestrict (g : G) :
      μ.restrict ((A.smulHomeomorph g) '' S) = μ.restrict S := by
    have hm := (A.measurePreserving_hausdorff_affine g 1).restrict_image_emb
      (A.smulHomeomorph g).measurableEmbedding S
    exact hm.map_eq.symm.trans (hInvariant g)
  have hImageAE (g : G) :
      (A.smulHomeomorph g) '' S =ᵐ[μ] S := by
    rw [ae_eq_set]
    constructor
    · let D := (A.smulHomeomorph g) '' S \ S
      have hDm : MeasurableSet D := (hImageMeas g).diff hSm
      have hEq := congrArg (fun ν : Measure (Torus basis) => ν D) (hImageRestrict g)
      rw [Measure.restrict_apply hDm, Measure.restrict_apply hDm] at hEq
      simpa only [D, sdiff_inter_self, measure_empty,
        inter_eq_left.mpr sdiff_subset] using hEq
    · let D := S \ (A.smulHomeomorph g) '' S
      have hDm : MeasurableSet D := hSm.diff (hImageMeas g)
      have hEq := congrArg (fun ν : Measure (Torus basis) => ν D) (hImageRestrict g)
      rw [Measure.restrict_apply hDm, Measure.restrict_apply hDm] at hEq
      simpa only [D, sdiff_inter_self, measure_empty,
        inter_eq_left.mpr sdiff_subset] using hEq.symm
  have hPreimageEqImage (g : G) :
      A.smulHomeomorph g ⁻¹' S = (A.smulHomeomorph g⁻¹) '' S := by
    ext x
    constructor
    · intro hx
      refine ⟨A.smulHomeomorph g x, hx, ?_⟩
      change g⁻¹ • g • x = x
      simp
    · rintro ⟨y, hy, rfl⟩
      change g • (g⁻¹ • y) ∈ S
      simpa only [smul_inv_smul] using hy
  have hPreimageAE (g : G) :
      A.smulHomeomorph g ⁻¹' S =ᵐ[μ] S := by
    rw [hPreimageEqImage]
    exact hImageAE g⁻¹
  have hEAE : E =ᵐ[μ] S := by
    change (⋂ g : G, A.smulHomeomorph g ⁻¹' S) =ᵐ[μ] S
    simpa only [iInter_const] using
      (Filter.EventuallyEqSet.iInter (fun g : G => hPreimageAE g))
  have hEm : MeasurableSet E := by
    exact MeasurableSet.iInter fun g =>
      hSm.preimage (A.smulHomeomorph g).continuous.measurable
  have hES : E ⊆ S := by
    intro x hx
    have hx1 := Set.mem_iInter.mp hx (1 : G)
    change (1 : G) • x ∈ S at hx1
    simpa only [one_smul] using hx1
  have hStable (k : G) : (A.smulHomeomorph k) '' E = E := by
    apply subset_antisymm
    · rintro x ⟨y, hy, rfl⟩
      apply Set.mem_iInter.mpr
      intro g
      have h := Set.mem_iInter.mp hy (g * k)
      change (g * k) • y ∈ S at h
      change g • k • y ∈ S
      simpa only [mul_smul] using h
    · intro x hx
      refine ⟨A.smulHomeomorph k⁻¹ x, ?_, ?_⟩
      apply Set.mem_iInter.mpr
      intro g
      have h := Set.mem_iInter.mp hx (g * k⁻¹)
      change (g * k⁻¹) • x ∈ S at h
      change g • k⁻¹ • x ∈ S
      simpa only [mul_smul] using h
      change k • (k⁻¹ • x) = x
      simp
  have hTregular : T ⊆ A.regularOrbitLocus := by
    rintro y ⟨x, hx, rfl⟩
    exact hSregular (hES hx)
  have hSat : q ⁻¹' T = E := by
    apply subset_antisymm
    · intro x hx
      change q x ∈ q '' E at hx
      obtain ⟨z, hz, he⟩ := hx
      obtain ⟨g, hg⟩ := Quotient.exact he
      change g • x = z at hg
      have hgz : g⁻¹ • z ∈ E := by
        rw [← hStable g⁻¹]
        exact ⟨z, hz, rfl⟩
      simpa only [← hg, inv_smul_smul] using hgz
    · exact subset_preimage_image q E
  have hTm : MeasurableSet T :=
    ((continuous_torusOrbitProjection G basis).measurable.measurableSet_preimage_iff_of_surjective
      Quotient.mk''_surjective).mp (hSat.symm ▸ hEm)
  refine ⟨E, T, hEm, hTm, hTregular, hSat.symm, hES, hEAE, ?_, hStable⟩
  exact (measure_mono hES).trans_lt hSfinite

/-- The saturated representative can be cut by one global regular Borel sheet;
the resulting Borel subset of the original carrier projects bijectively onto
the quotient carrier and has exactly its Hausdorff length. -/
theorem exists_oneSheet_saturated_regularCarrier
    (S : Set (Torus basis)) (hSm : MeasurableSet S)
    (hSregular : letI := A.torusMulAction
      letI := A.orbitMetric
      S ⊆ torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus)
    (hSfinite : (μH[1] : Measure (Torus basis)) S < ⊤)
    (hInvariant : ∀ g : G,
      ((μH[1] : Measure (Torus basis)).restrict S).map (A.smulHomeomorph g) =
        (μH[1] : Measure (Torus basis)).restrict S) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ T : Set (TorusOrbit G basis), ∃ V : Set (Torus basis),
      MeasurableSet T ∧
      T ⊆ A.regularOrbitLocus ∧
      MeasurableSet V ∧
      V ⊆ S ∧
      Set.InjOn (torusOrbitProjection G basis) V ∧
      torusOrbitProjection G basis '' V = T ∧
      torusOrbitProjection G basis ⁻¹' T ⊆ S ∧
      torusOrbitProjection G basis ⁻¹' T =ᵐ[(μH[1] : Measure (Torus basis))] S ∧
      (μH[1] : Measure (Torus basis)) V =
        (μH[1] : Measure (TorusOrbit G basis)) T := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  let q := torusOrbitProjection G basis
  obtain ⟨E, T, hEm, hTm, hTregular, hE, hES, hEAE, _, _⟩ :=
    A.exists_saturated_regularCarrier S hSm hSregular hSfinite hInvariant
  obtain ⟨F, hFm, hFInj, hFImage, hFmass⟩ :=
    A.exists_borel_regularOrbit_sheet
  let V := E ∩ F
  have hVm : MeasurableSet V := hEm.inter hFm
  have hVS : V ⊆ S := inter_subset_left.trans hES
  have hVInj : Set.InjOn q V := hFInj.mono inter_subset_right
  have hVImage : q '' V = T := by
    apply subset_antisymm
    · rintro y ⟨x, ⟨hxE, _⟩, rfl⟩
      rw [hE] at hxE
      exact hxE
    · intro y hy
      have hyR : y ∈ A.regularOrbitLocus := hTregular hy
      rw [← hFImage] at hyR
      obtain ⟨x, hxF, hxy⟩ := hyR
      refine ⟨x, ⟨?_, hxF⟩, hxy⟩
      rw [hE]
      change torusOrbitProjection G basis x ∈ T
      rw [hxy]
      exact hy
  refine ⟨T, V, hTm, hTregular, hVm, hVS, hVInj, hVImage,
    hE ▸ hES, hE ▸ hEAE, ?_⟩
  change (μH[1] : Measure (Torus basis)) (E ∩ F) = _
  rw [hE]
  exact hFmass T hTm hTregular

end MinMax.FlatTorus.AffineTorusAction
