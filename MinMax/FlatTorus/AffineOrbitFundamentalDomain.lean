import MinMax.FlatTorus.LocalSingularLines
import MinMax.FlatTorus.PlanarLinearStrips
import MinMax.FlatTorus.QuotientFilling
import MinMax.FlatTorus.TorusPlanarDensityCharts
import MinMax.VolumeSpectrum.FiniteOrbitFundamentalDomain

/-!
# A measurable fundamental domain for an affine torus action

Local singular-line descriptions imply that almost every point has
trivial stabilizer. The finite-orbit selector then gives a domain whose
translates cover the torus and are disjoint almost everywhere.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Metric Set

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- An effective affine action is free at almost every torus point for flat area. -/
theorem ae_free_latticeArea
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∀ᵐ x ∂latticeArea basis, ∀ g : G, g • x = x → g = 1 := by
  classical
  let _ := A.torusMulAction
  let π (p : Plane) := (p : Torus basis)
  let S : Set (Torus basis) := {q | ∃ g : G, g ≠ 1 ∧ g • q = q}
  have hS : MeasurableSet S := by
    have hEq : S = ⋃ g : G, ⋃ _ : g ≠ 1, {q : Torus basis | g • q = q} := by
      ext q
      simp [S]
    rw [hEq]
    exact MeasurableSet.iUnion fun g => MeasurableSet.iUnion fun _ =>
      measurableSet_eq_fun (A.isometry_smul g).continuous.measurable measurable_id
  obtain ⟨R, hR, hInj⟩ := exists_uniform_torusProjection_injOn_ball basis
  have hLocal (q : Torus basis) : ∃ O : Set (Torus basis), IsOpen O ∧ q ∈ O ∧ (latticeArea basis) (S ∩ O) = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨r, n, ξ, hr, hξ, hFree⟩ := A.exists_local_singularLines hEffective x
    let D := ball x (min r R)
    let O := π '' D
    have hD : MeasurableSet D := measurableSet_ball
    have hQ : IsOpen O := QuotientAddGroup.isOpenMap_coe _ isOpen_ball
    refine ⟨O, hQ, mem_image_of_mem π (mem_ball_self (lt_min hr hR)), ?_⟩
    have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
    have hMap := map_volume_restrict_torusProjection_of_injOn D hD measure_ball_lt_top.ne
      ((hInj x).mono (ball_subset_ball (min_le_right _ _)))
    change (volume.restrict D).map π = (latticeArea basis).restrict O at hMap
    rw [← Measure.restrict_apply hS, ← hMap, Measure.map_apply hπ hS,
      Measure.restrict_apply (hS.preimage hπ)]
    have hSub : π ⁻¹' S ∩ D ⊆ ⋃ i, {p : Plane | ξ i p = ξ i x} := by
      intro p hp
      by_contra h
      obtain ⟨g, hne, hFix⟩ := hp.1
      apply hne
      apply hFree p (ball_subset_ball (min_le_left _ _) hp.2)
        (fun i hi => h (mem_iUnion.mpr ⟨i, hi⟩))
      exact hFix
    exact measure_mono_null hSub (measure_iUnion_null fun i => volume_planar_linearLevel_eq_zero (ξ i) (hξ i) _)
  choose O hO hContains hNull using hLocal
  have hCover : (univ : Set (Torus basis)) ⊆ ⋃ q, O q := fun q _ => mem_iUnion.mpr ⟨q, hContains q⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hO hCover
  have hTotal : S ⊆ ⋃ q ∈ s, S ∩ O q := by
    intro p hp
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hs (mem_univ p))
    obtain ⟨hqs, hqp⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hqs, hp, hqp⟩⟩
  have hμ : (latticeArea basis) S = 0 := measure_mono_null hTotal
    ((measure_biUnion_null_iff s.countable_toSet).mpr (fun q _ => hNull q))
  have hEq : {q : Torus basis | ¬∀ g : G, g • q = q → g = 1} = S := by
    ext q
    simp [S, not_forall, not_imp, and_comm]
  exact ae_iff.mpr (hEq.symm ▸ hμ)

/-- The translates of a measurable affine fundamental domain cover the
torus and are pairwise disjoint up to flat-area null sets. -/
theorem exists_measurable_affineFundamentalDomain
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∃ S : Set (Torus basis), MeasurableSet S ∧ IsFundamentalDomain G S (latticeArea basis) ∧
      ∀ x : Torus basis, ∃ g : G, g • x ∈ S := by
  let _ := A.torusMulAction
  exact exists_measurable_fundamentalDomain_of_finite_ae_free (latticeArea basis)
    (fun g => (A.measurePreserving_flatArea_torusMulAction g).quasiMeasurePreserving) (A.ae_free_latticeArea hEffective)

end MinMax.FlatTorus.AffineTorusAction
