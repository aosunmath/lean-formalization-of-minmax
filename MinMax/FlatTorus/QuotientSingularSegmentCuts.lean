import MinMax.FlatTorus.AffineBoundarySingularSets
import MinMax.FlatTorus.QuotientRegularCovering
import MinMax.FlatTorus.TorusPolyhedralCollinearRefinement

/-!
# Singular times of strongly short quotient segments

A strongly short straight segment cannot meet the fixed locus of one affine
element twice unless that element fixes the whole segment.  For an effective
finite action this makes the nonregular parameter set finite unless the
segment lies pointwise on a mirror.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Set
open scoped ENNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Regularity of an orbit can be checked at any one chosen lift. -/
theorem mem_regularOrbitLocus_torusOrbitProjection_iff (x : Torus basis) :
    letI := A.torusMulAction
    torusOrbitProjection G basis x ∈ A.regularOrbitLocus ↔
      ∀ g : G, A.smulHomeomorph g x = x → g = 1 := by
  let _ := A.torusMulAction
  constructor
  · intro hx g hg
    have hm : g ∈ MulAction.stabilizer G x := hg
    rwa [A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus x hx, Subgroup.mem_bot] at hm
  · intro h
    apply mem_image_of_mem _
    apply le_antisymm _ bot_le
    intro g hg
    exact Subgroup.mem_bot.mpr (h g hg)

/-- If one affine element fixes a strongly short segment at two distinct
parameters, it fixes the projected segment at every parameter. -/
theorem fixes_torusSegmentPath_of_two_parameters
    (P : ShortTorusSegment basis) (hP : P.StronglyShort) (g : G)
    (u v : unitInterval) (huv : u ≠ v)
    (hu : A.smulHomeomorph g (torusSegmentPath basis P.start P.finish u) =
      torusSegmentPath basis P.start P.finish u)
    (hv : A.smulHomeomorph g (torusSegmentPath basis P.start P.finish v) =
      torusSegmentPath basis P.start P.finish v) :
    ∀ r : unitInterval,
      A.smulHomeomorph g (torusSegmentPath basis P.start P.finish r) =
        torusSegmentPath basis P.start P.finish r := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  change A.smulHomeomorph g
      ((AffineMap.lineMap P.start P.finish (u : ℝ) : Plane) : Torus basis) =
        ((AffineMap.lineMap P.start P.finish (u : ℝ) : Plane) : Torus basis) at hu
  change A.smulHomeomorph g
      ((AffineMap.lineMap P.start P.finish (v : ℝ) : Plane) : Torus basis) =
        ((AffineMap.lineMap P.start P.finish (v : ℝ) : Plane) : Torus basis) at hv
  rw [A.smul_homeomorph_lift g t ht] at hu hv
  let zu : lattice basis :=
    ⟨A.linear g (AffineMap.lineMap P.start P.finish (u : ℝ)) + t -
        AffineMap.lineMap P.start P.finish (u : ℝ),
      QuotientAddGroup.eq_iff_sub_mem.mp hu⟩
  let zv : lattice basis :=
    ⟨A.linear g (AffineMap.lineMap P.start P.finish (v : ℝ)) + t -
        AffineMap.lineMap P.start P.finish (v : ℝ),
      QuotientAddGroup.eq_iff_sub_mem.mp hv⟩
  let w := zu - zv
  have hNorm : ‖(w : Plane)‖ ≤ 2 * ‖P.finish - P.start‖ := by
    change ‖(zu : Plane) - (zv : Plane)‖ ≤ _
    calc
      _ = ‖A.linear g
            (AffineMap.lineMap P.start P.finish (u : ℝ) -
              AffineMap.lineMap P.start P.finish (v : ℝ)) -
            (AffineMap.lineMap P.start P.finish (u : ℝ) -
              AffineMap.lineMap P.start P.finish (v : ℝ))‖ := by
          change ‖(A.linear g _ + t - _) - (A.linear g _ + t - _)‖ = _
          rw [map_sub]
          congr 1
          abel
      _ ≤ ‖A.linear g
              (AffineMap.lineMap P.start P.finish (u : ℝ) -
                AffineMap.lineMap P.start P.finish (v : ℝ))‖ +
            ‖AffineMap.lineMap P.start P.finish (u : ℝ) -
              AffineMap.lineMap P.start P.finish (v : ℝ)‖ := norm_sub_le _ _
      _ = 2 * ‖AffineMap.lineMap P.start P.finish (u : ℝ) -
              AffineMap.lineMap P.start P.finish (v : ℝ)‖ := by
          rw [(A.linear g).norm_map, two_mul]
      _ ≤ 2 * ‖P.finish - P.start‖ :=
        mul_le_mul_of_nonneg_left (norm_lineMap_sub_le P.start P.finish u v) (by norm_num)
  have hw : w = 0 := by
    by_contra hw
    exact (not_le_of_gt hP)
      ((latticeSystole_le_norm hw).trans (ENNReal.ofReal_le_ofReal hNorm))
  have huvLattice : zu = zv := sub_eq_zero.mp hw
  have hCoe := congrArg (fun z : lattice basis => (z : Plane)) huvLattice
  have hDiff : A.linear g
        (AffineMap.lineMap P.start P.finish (u : ℝ) -
          AffineMap.lineMap P.start P.finish (v : ℝ)) -
      (AffineMap.lineMap P.start P.finish (u : ℝ) -
        AffineMap.lineMap P.start P.finish (v : ℝ)) = 0 := by
    change A.linear g (AffineMap.lineMap P.start P.finish (u : ℝ)) + t -
        AffineMap.lineMap P.start P.finish (u : ℝ) =
      A.linear g (AffineMap.lineMap P.start P.finish (v : ℝ)) + t -
        AffineMap.lineMap P.start P.finish (v : ℝ) at hCoe
    calc
      _ = (A.linear g (AffineMap.lineMap P.start P.finish (u : ℝ)) + t -
            AffineMap.lineMap P.start P.finish (u : ℝ)) -
          (A.linear g (AffineMap.lineMap P.start P.finish (v : ℝ)) + t -
            AffineMap.lineMap P.start P.finish (v : ℝ)) := by
          rw [map_sub]
          abel
      _ = 0 := sub_eq_zero.mpr hCoe
  have hLine : AffineMap.lineMap P.start P.finish (u : ℝ) -
      AffineMap.lineMap P.start P.finish (v : ℝ) =
        ((u : ℝ) - (v : ℝ)) • (P.finish - P.start) := by
    simp only [AffineMap.lineMap_apply_module']
    module
  have hScaled : ((u : ℝ) - (v : ℝ)) •
      (A.linear g (P.finish - P.start) - (P.finish - P.start)) = 0 := by
    calc
      _ = ((u : ℝ) - (v : ℝ)) • A.linear g (P.finish - P.start) -
          ((u : ℝ) - (v : ℝ)) • (P.finish - P.start) := by rw [smul_sub]
      _ = A.linear g (((u : ℝ) - (v : ℝ)) • (P.finish - P.start)) -
          ((u : ℝ) - (v : ℝ)) • (P.finish - P.start) := by rw [map_smul]
      _ = A.linear g
          (AffineMap.lineMap P.start P.finish (u : ℝ) -
            AffineMap.lineMap P.start P.finish (v : ℝ)) -
          (AffineMap.lineMap P.start P.finish (u : ℝ) -
            AffineMap.lineMap P.start P.finish (v : ℝ)) := by rw [hLine]
      _ = 0 := hDiff
  have huvReal : (u : ℝ) - (v : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Subtype.coe_injective.ne huv)
  have hDirection : A.linear g (P.finish - P.start) - (P.finish - P.start) = 0 :=
    (smul_eq_zero.mp hScaled).resolve_left huvReal
  have hDirection' : A.linear g (P.finish - P.start) = P.finish - P.start :=
    sub_eq_zero.mp hDirection
  have hMapLine (s : ℝ) :
      A.linear g (AffineMap.lineMap P.start P.finish s) -
          AffineMap.lineMap P.start P.finish s =
        A.linear g P.start - P.start := by
    simp only [AffineMap.lineMap_apply_module', map_add, map_smul]
    rw [hDirection']
    module
  intro r
  change A.smulHomeomorph g
      ((AffineMap.lineMap P.start P.finish (r : ℝ) : Plane) : Torus basis) =
    ((AffineMap.lineMap P.start P.finish (r : ℝ) : Plane) : Torus basis)
  rw [A.smul_homeomorph_lift g t ht]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have hConst : A.linear g (AffineMap.lineMap P.start P.finish (r : ℝ)) + t -
      AffineMap.lineMap P.start P.finish (r : ℝ) = (zu : Plane) := by
    change A.linear g (AffineMap.lineMap P.start P.finish (r : ℝ)) + t -
        AffineMap.lineMap P.start P.finish (r : ℝ) =
      A.linear g (AffineMap.lineMap P.start P.finish (u : ℝ)) + t -
        AffineMap.lineMap P.start P.finish (u : ℝ)
    calc
      _ = (A.linear g (AffineMap.lineMap P.start P.finish (r : ℝ)) -
          AffineMap.lineMap P.start P.finish (r : ℝ)) + t := by abel
      _ = (A.linear g (AffineMap.lineMap P.start P.finish (u : ℝ)) -
          AffineMap.lineMap P.start P.finish (u : ℝ)) + t := by
        rw [hMapLine, hMapLine]
      _ = _ := by abel
  rw [hConst]
  exact zu.property

/-- A strongly short segment either lies pointwise in one reversing fixed
locus or has only finitely many nonregular quotient parameters. -/
theorem mirror_or_finite_nonregular_segmentParameters [Finite G]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (P : ShortTorusSegment basis) (hP : P.StronglyShort) :
    letI := A.torusMulAction
    (∃ g : G, LinearMap.det (A.linear g).toLinearMap < 0 ∧
        ∀ r : unitInterval,
          A.smulHomeomorph g (torusSegmentPath basis P.start P.finish r) =
            torusSegmentPath basis P.start P.finish r) ∨
      {r : unitInterval |
        torusOrbitProjection G basis (torusSegmentPath basis P.start P.finish r) ∉
          A.regularOrbitLocus}.Finite := by
  classical
  let _ := A.torusMulAction
  by_cases hMirror : ∃ g : G, LinearMap.det (A.linear g).toLinearMap < 0 ∧
      ∀ r : unitInterval,
        A.smulHomeomorph g (torusSegmentPath basis P.start P.finish r) =
          torusSegmentPath basis P.start P.finish r
  · exact Or.inl hMirror
  · right
    let fixedParameters (g : G) : Set unitInterval :=
      {r | g ≠ 1 ∧
        A.smulHomeomorph g (torusSegmentPath basis P.start P.finish r) =
          torusSegmentPath basis P.start P.finish r}
    have hInjective : Injective (torusSegmentPath basis P.start P.finish) :=
      injective_torusSegmentPath_of_length_lt_systole
        P.start P.finish P.start_ne_finish P.short
    have hFinite (g : G) : (fixedParameters g).Finite := by
      by_cases hg : g = 1
      · have hEmpty : fixedParameters g = ∅ := by
          ext r
          simp [fixedParameters, hg]
        rw [hEmpty]
        exact Set.finite_empty
      · rcases det_isometry_eq_one_or_neg_one (A.linear g) with hdet | hdet
        · have hpos : 0 < LinearMap.det (A.linear g).toLinearMap := by rw [hdet]; norm_num
          have hFixed := A.finite_fixedSet_of_det_pos_of_effective hEffective g hg hpos
          apply (hFixed.preimage hInjective.injOn).subset
          intro r hr
          exact hr.2
        · have hneg : LinearMap.det (A.linear g).toLinearMap < 0 := by rw [hdet]; norm_num
          exact Set.Subsingleton.finite fun u hu v hv => by
            by_contra huv
            have hAll := A.fixes_torusSegmentPath_of_two_parameters
              P hP g u v huv hu.2 hv.2
            exact hMirror ⟨g, hneg, hAll⟩
    have hUnion :
        {r : unitInterval |
          torusOrbitProjection G basis (torusSegmentPath basis P.start P.finish r) ∉
            A.regularOrbitLocus} = ⋃ g : G, fixedParameters g := by
      ext r
      change (torusOrbitProjection G basis (torusSegmentPath basis P.start P.finish r) ∉
        A.regularOrbitLocus) ↔ _
      rw [A.mem_regularOrbitLocus_torusOrbitProjection_iff]
      simp only [fixedParameters, mem_iUnion, mem_ofPred_eq]
      constructor
      · intro h
        push Not at h
        obtain ⟨g, hg⟩ := h
        exact ⟨g, hg.2, hg.1⟩
      · rintro ⟨g, hg, hFix⟩ hFree
        exact hg (hFree g hFix)
    rw [hUnion]
    exact Set.finite_iUnion hFinite

/-- In the absence of a pointwise mirror, cutting at exactly the nonregular
times and the two endpoints makes every atomic interior quotient-regular. -/
theorem exists_subdivision_pieceInterior_regular_of_no_mirror [Finite G]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (P : ShortTorusSegment basis) (hP : P.StronglyShort)
    (hNoMirror : ¬ ∃ g : G, LinearMap.det (A.linear g).toLinearMap < 0 ∧
      ∀ r : unitInterval,
        A.smulHomeomorph g (torusSegmentPath basis P.start P.finish r) =
          torusSegmentPath basis P.start P.finish r) :
    letI := A.torusMulAction
    ∃ D : P.Subdivision,
      (∀ r : unitInterval,
        (∃ i, D.parameter i = r) ↔
          r = 0 ∨ r = 1 ∨
            torusOrbitProjection G basis (torusSegmentPath basis P.start P.finish r) ∉
              A.regularOrbitLocus) ∧
      ∀ (i : Fin D.pieceCount) (q : Torus basis), q ∈ D.pieceInterior i →
        torusOrbitProjection G basis q ∈ A.regularOrbitLocus := by
  classical
  let _ := A.torusMulAction
  let singular : Set unitInterval :=
    {r | torusOrbitProjection G basis (torusSegmentPath basis P.start P.finish r) ∉
      A.regularOrbitLocus}
  have hSingular : singular.Finite := by
    exact (A.mirror_or_finite_nonregular_segmentParameters hEffective P hP).resolve_left hNoMirror
  let cuts : Finset unitInterval := hSingular.toFinset ∪ {0, 1}
  have h0 : (0 : unitInterval) ∈ cuts := by simp [cuts]
  have h1 : (1 : unitInterval) ∈ cuts := by simp [cuts]
  obtain ⟨D, hCapture, hExact⟩ := P.exists_subdivision_exactly_finset cuts h0 h1
  refine ⟨D, ?_, ?_⟩
  · intro r
    constructor
    · rintro ⟨i, rfl⟩
      have hi := hExact i
      change D.parameter i ∈ hSingular.toFinset ∪ {0, 1} at hi
      rw [Finset.mem_union, Set.Finite.mem_toFinset,
        Finset.mem_insert, Finset.mem_singleton] at hi
      change (torusOrbitProjection G basis
          (torusSegmentPath basis P.start P.finish (D.parameter i)) ∉
            A.regularOrbitLocus) ∨ D.parameter i = 0 ∨ D.parameter i = 1 at hi
      tauto
    · intro hr
      apply hCapture r
      change r ∈ hSingular.toFinset ∪ {0, 1}
      rw [Finset.mem_union, Set.Finite.mem_toFinset,
        Finset.mem_insert, Finset.mem_singleton]
      change (torusOrbitProjection G basis
          (torusSegmentPath basis P.start P.finish r) ∉ A.regularOrbitLocus) ∨
        r = 0 ∨ r = 1
      tauto
  · intro i q hq
    obtain ⟨r, hr, rfl⟩ := hq
    by_contra hRegular
    have hrCut : r ∈ cuts := by
      change r ∈ hSingular.toFinset ∪ {0, 1}
      rw [Finset.mem_union, Set.Finite.mem_toFinset]
      exact Or.inl hRegular
    obtain ⟨k, hk⟩ := hCapture r hrCut
    have hloValue : D.parameter i.castSucc < D.parameter k := by
      simpa only [hk] using hr.1
    have hhiValue : D.parameter k < D.parameter i.succ := by
      simpa only [hk] using hr.2
    have hlo : i.castSucc < k := D.parameter.lt_iff_lt.mp hloValue
    have hhi : k < i.succ := D.parameter.lt_iff_lt.mp hhiValue
    change i.val < k.val at hlo
    change k.val < i.val + 1 at hhi
    omega

end MinMax.FlatTorus.AffineTorusAction
