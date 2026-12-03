import MinMax.FlatTorus.QuotientRegularIsometricCover

/-!
# A length-preserving Borel sheet over the regular quotient locus

A countable isometric atlas of the regular locus is disjointified in order.
Pulling each resulting Borel piece into its chosen torus ball gives one global
Borel sheet.  The quotient projection is injective on this sheet and preserves
one-dimensional Hausdorff measure on every Borel subset of the regular locus.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

/-- The regular locus of a finite affine torus quotient has a Borel lift which
contains exactly one point of every regular orbit and preserves one-dimensional
Hausdorff measure on all Borel subsets. -/
theorem exists_borel_regularOrbit_sheet :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ F : Set (Torus basis),
      MeasurableSet F ∧
      Set.InjOn (torusOrbitProjection G basis) F ∧
      torusOrbitProjection G basis '' F = A.regularOrbitLocus ∧
      ∀ E : Set (TorusOrbit G basis), MeasurableSet E →
        E ⊆ A.regularOrbitLocus →
        (μH[1] : Measure (Torus basis))
            (torusOrbitProjection G basis ⁻¹' E ∩ F) =
          (μH[1] : Measure (TorusOrbit G basis)) E := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  let q := torusOrbitProjection G basis
  by_cases hR : A.regularOrbitLocus = ∅
  · refine ⟨∅, MeasurableSet.empty, Set.injOn_empty q,
      by simpa only [image_empty] using hR.symm, ?_⟩
    intro E _ hE
    have hEempty : E = ∅ := by
      apply subset_antisymm
      · intro y hy
        exact hR ▸ hE hy
      · exact empty_subset E
    subst E
    simp
  obtain ⟨c, rad, J, hJ, hData, hCover⟩ :=
    A.exists_countable_isometric_regularOrbit_cover
  have hJne : J.Nonempty := by
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hR
    have hy' : y ∈ ⋃ z ∈ J, ball z.val (rad z) := hCover ▸ hy
    obtain ⟨z, hz⟩ := mem_iUnion.mp hy'
    obtain ⟨hzJ, _⟩ := mem_iUnion.mp hz
    exact ⟨z, hzJ⟩
  obtain ⟨select, hSelect⟩ := (Set.countable_iff_exists_surjective hJne).mp hJ
  let center (n : ℕ) : A.regularOrbitLocus := (select n).val
  let x (n : ℕ) : Torus basis := c (center n)
  let r (n : ℕ) : ℝ := rad (center n)
  let U (n : ℕ) : Set (TorusOrbit G basis) := ball (center n).val (r n)
  let piece : ℕ → Set (TorusOrbit G basis) := disjointed U
  let sheet (n : ℕ) : Set (Torus basis) := q ⁻¹' piece n ∩ ball (x n) (r n)
  let F : Set (Torus basis) := ⋃ n, sheet n
  have hCenter (n : ℕ) : q (x n) = (center n).val := (hData (center n)).1
  have hr (n : ℕ) : 0 < r n := (hData (center n)).2.1
  have hIso (n : ℕ) : Isometry (fun z : ball (x n) (r n) => q z.val) :=
    (hData (center n)).2.2.1
  have hUSub (n : ℕ) : U n ⊆ A.regularOrbitLocus :=
    (hData (center n)).2.2.2
  have hUmeas (n : ℕ) : MeasurableSet (U n) := measurableSet_ball
  have hPieceMeas (n : ℕ) : MeasurableSet (piece n) :=
    MeasurableSet.disjointed hUmeas n
  have hPieceSub (n : ℕ) : piece n ⊆ U n := disjointed_le U n
  have hPieceDisjoint : Pairwise (Disjoint on piece) := disjoint_disjointed U
  have hUUnion : ⋃ n, U n = A.regularOrbitLocus := by
    apply subset_antisymm
    · exact iUnion_subset hUSub
    · intro y hy
      have hy' : y ∈ ⋃ z ∈ J, ball z.val (rad z) := hCover ▸ hy
      obtain ⟨z, hz⟩ := mem_iUnion.mp hy'
      obtain ⟨hzJ, hyz⟩ := mem_iUnion.mp hz
      obtain ⟨n, hn⟩ := hSelect ⟨z, hzJ⟩
      refine mem_iUnion.mpr ⟨n, ?_⟩
      simpa only [U, center, r, hn] using hyz
  have hPieceUnion : ⋃ n, piece n = A.regularOrbitLocus := by
    rw [iUnion_disjointed, hUUnion]
  have hSheetMeas (n : ℕ) : MeasurableSet (sheet n) :=
    ((hPieceMeas n).preimage (continuous_torusOrbitProjection G basis).measurable).inter
      measurableSet_ball
  have hSheetDisjoint : Pairwise (Disjoint on sheet) := by
    intro i j hij
    refine disjoint_left.mpr fun z hzi hzj => ?_
    exact (disjoint_left.mp (hPieceDisjoint hij)) hzi.1 hzj.1
  have hImageBall (n : ℕ) : q '' ball (x n) (r n) = U n := by
    have hCenter' : orbitQuotientProjection G (Torus basis) (x n) = (center n).val := by
      change Quotient.mk'' (x n) = (center n).val
      exact hCenter n
    change orbitQuotientProjection G (Torus basis) '' ball (x n) (r n) = U n
    rw [image_ball_orbitQuotientProjection G (Torus basis) A.isometry_smul,
      hCenter']
  have hImageSheet (n : ℕ) : q '' sheet n = piece n := by
    apply subset_antisymm
    · rintro y ⟨z, hz, rfl⟩
      exact hz.1
    · intro y hy
      have hyU : y ∈ U n := hPieceSub n hy
      rw [← hImageBall n] at hyU
      obtain ⟨z, hzBall, hz⟩ := hyU
      have hzPiece : q z ∈ piece n := by rw [hz]; exact hy
      exact ⟨z, ⟨hzPiece, hzBall⟩, hz⟩
  have hFMeas : MeasurableSet F := MeasurableSet.iUnion hSheetMeas
  have hFImage : q '' F = A.regularOrbitLocus := by
    change q '' (⋃ n, sheet n) = A.regularOrbitLocus
    rw [image_iUnion]
    simp_rw [hImageSheet]
    exact hPieceUnion
  have hFInj : Set.InjOn q F := by
    intro a ha b hb hab
    obtain ⟨i, hai⟩ := mem_iUnion.mp ha
    obtain ⟨j, hbj⟩ := mem_iUnion.mp hb
    have hij : i = j := by
      by_contra hij
      exact (disjoint_left.mp (hPieceDisjoint hij)) hai.1 (hab ▸ hbj.1)
    subst j
    have hSubtype : (⟨a, hai.2⟩ : ball (x i) (r i)) = ⟨b, hbj.2⟩ :=
      (hIso i).injective hab
    exact congrArg Subtype.val hSubtype
  refine ⟨F, hFMeas, hFInj, hFImage, ?_⟩
  intro E hEmeas hER
  let localSet (n : ℕ) : Set (ball (x n) (r n)) :=
    {z | q z.val ∈ E ∩ piece n}
  have hValImage (n : ℕ) :
      Subtype.val '' localSet n = q ⁻¹' E ∩ sheet n := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw.1, hw.2, w.property⟩
    · rintro ⟨hzE, hzPiece, hzBall⟩
      exact ⟨⟨z, hzBall⟩, ⟨hzE, hzPiece⟩, rfl⟩
  have hQuotientImage (n : ℕ) :
      (fun z : ball (x n) (r n) => q z.val) '' localSet n = E ∩ piece n := by
    apply subset_antisymm
    · rintro y ⟨z, hz, rfl⟩
      exact hz
    · intro y hy
      have hyU : y ∈ U n := hPieceSub n hy.2
      rw [← hImageBall n] at hyU
      obtain ⟨z, hzBall, hz⟩ := hyU
      have hzLocal : q z ∈ E ∩ piece n := by rw [hz]; exact hy
      exact ⟨⟨z, hzBall⟩, hzLocal, hz⟩
  have hLocalMass (n : ℕ) :
      (μH[1] : Measure (Torus basis)) (q ⁻¹' E ∩ sheet n) =
        (μH[1] : Measure (TorusOrbit G basis)) (E ∩ piece n) := by
    rw [← hValImage n, ← hQuotientImage n,
      isometry_subtype_coe.hausdorffMeasure_image (d := 1) (Or.inl zero_le_one),
      (hIso n).hausdorffMeasure_image (d := 1) (Or.inl zero_le_one)]
  let upstairs (n : ℕ) : Set (Torus basis) := q ⁻¹' E ∩ sheet n
  let downstairs (n : ℕ) : Set (TorusOrbit G basis) := E ∩ piece n
  have hUpstairsMeas (n : ℕ) : MeasurableSet (upstairs n) :=
    (hEmeas.preimage (continuous_torusOrbitProjection G basis).measurable).inter
      (hSheetMeas n)
  have hDownstairsMeas (n : ℕ) : MeasurableSet (downstairs n) :=
    hEmeas.inter (hPieceMeas n)
  have hUpstairsDisjoint : Pairwise (Disjoint on upstairs) :=
    hSheetDisjoint.mono fun _ _ h => h.mono inter_subset_right inter_subset_right
  have hDownstairsDisjoint : Pairwise (Disjoint on downstairs) :=
    hPieceDisjoint.mono fun _ _ h => h.mono inter_subset_right inter_subset_right
  have hUpstairsUnion : ⋃ n, upstairs n = q ⁻¹' E ∩ F := by
    change (⋃ n, q ⁻¹' E ∩ sheet n) = q ⁻¹' E ∩ ⋃ n, sheet n
    rw [inter_iUnion]
  have hDownstairsUnion : ⋃ n, downstairs n = E := by
    change (⋃ n, E ∩ piece n) = E
    rw [← inter_iUnion, hPieceUnion, inter_eq_left.mpr hER]
  calc
    (μH[1] : Measure (Torus basis)) (q ⁻¹' E ∩ F) =
        ∑' n, (μH[1] : Measure (Torus basis)) (upstairs n) := by
          rw [← hUpstairsUnion, measure_iUnion hUpstairsDisjoint hUpstairsMeas]
    _ = ∑' n, (μH[1] : Measure (TorusOrbit G basis)) (downstairs n) := by
      apply tsum_congr
      intro n
      exact hLocalMass n
    _ = (μH[1] : Measure (TorusOrbit G basis)) E := by
      rw [← measure_iUnion hDownstairsDisjoint hDownstairsMeas, hDownstairsUnion]

end MinMax.FlatTorus.AffineTorusAction
