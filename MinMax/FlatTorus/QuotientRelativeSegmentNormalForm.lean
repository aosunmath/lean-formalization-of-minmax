import MinMax.FlatTorus.QuotientRelativeSegmentReduction

/-! # Regular representatives on a common affine-closed segment refinement -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem exists_shortCoefficients_relativePolyhedralOne
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains) :
    ∃ c : ShortTorusSegment basis →₀ ℤ,
      (∀ P ∈ c.support, P.StronglyShort ∧ A.regularSegmentInterior P) ∧
      x = c.sum fun P n => n • A.relativeShortSegmentChain P := by
  classical
  obtain ⟨c, hc⟩ := A.exists_regularSegment_coefficients hEffective x
  refine ⟨c.mapDomain Subtype.val, ?_, ?_⟩
  · intro P hP
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hP)
    exact Q.property
  · rw [Finsupp.sum_mapDomain_index (h := fun P (n : ℤ) => n • A.relativeShortSegmentChain P)
      (fun _ => zero_zsmul _) (fun P n m => add_zsmul (A.relativeShortSegmentChain P) n m)]
    exact hc

omit [Fintype G] in
private theorem regularSegmentInterior_pieceSegment {P : ShortTorusSegment basis}
    (D : P.Subdivision) (i : Fin D.pieceCount) (h : A.regularSegmentInterior P) :
    A.regularSegmentInterior (D.pieceSegment i) := by
  let _ := A.torusMulAction
  intro t ht
  obtain ⟨u, hu, he⟩ := D.torusSegmentPath_pieceSegment_mem_pieceInterior i t ht
  rw [← he]
  exact h u ⟨bot_le.trans_lt hu.1, hu.2.trans_le le_top⟩

/-- Every relative polyhedral one-chain admits a finite representative of
strongly short regular pieces, with at most one piece per carrier orbit.
Among all affine translates, two carriers are equal or meet in a set of
Hausdorff length zero. -/
theorem exists_relativePolyhedralOne_regular_normalForm
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains) :
    ∃ t : Finset (ShortTorusSegment basis),
      (∀ P ∈ t, P.StronglyShort ∧ A.regularSegmentInterior P) ∧
      ((t : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
        ∀ g : G, (A.smulHomeomorph g) '' P.carrier ≠ Q.carrier) ∧
      (∀ P ∈ t, ∀ Q ∈ t, ∀ g k : G,
        (A.smulHomeomorph g) '' P.carrier = (A.smulHomeomorph k) '' Q.carrier ∨
          AEDisjoint (μH[1] : Measure (Torus basis))
            ((A.smulHomeomorph g) '' P.carrier) ((A.smulHomeomorph k) '' Q.carrier)) ∧
      x = ∑ P ∈ t, A.relativeShortSegmentChain P := by
  classical
  obtain ⟨c, hC, hx⟩ := A.exists_shortCoefficients_relativePolyhedralOne hEffective x
  let s := c.support
  let S := A.affineClosedShortSegmentFamily s
  have hSS : ∀ P ∈ S, P.StronglyShort := by
    intro P hP
    rcases Finset.mem_union.mp hP with hP | hP
    · exact (hC P hP).1
    · obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hg
      exact A.stronglyShort_mappedShortTorusSegment g (hC Q hQ).1
  obtain ⟨R, _⟩ := A.exists_orbitClosedExactGlobalCutRefinement_regular_or_mirror hEffective S hSS
  let sourceMem (P : s) := A.subset_affineClosedShortSegmentFamily s P.property
  let D (P : s) := R.subdivision P.val (sourceMem P)
  let ι := Σ P : s, Fin (D P).pieceCount
  let atom (i : ι) := (D i.1).pieceSegment i.2
  let weights : ι →₀ ℤ := Finsupp.equivFunOnFinite.symm fun i : ι => c i.1.val
  let a := weights.mapDomain atom
  let chain := A.relativeShortSegmentChain
  have hRecon : x = a.sum fun P n => n • chain P := by
    calc
      x = ∑ P : s, c P.val • chain P.val := by
        rw [Finset.sum_coe_sort s (fun P => c P • chain P)]
        exact hx
      _ = ∑ P : s, ∑ j : Fin (D P).pieceCount, c P.val • chain ((D P).pieceSegment j) := by
        apply Finset.sum_congr rfl
        intro P _
        let F := A.projectRelativePolyhedralOne.comp (torusPolyhedralOneChainModTwo basis)
        have hRepl := congrArg F (D P).chain_eq_sum_pieceSegment
        have hPiece : chain P.val = ∑ j : Fin (D P).pieceCount, chain ((D P).pieceSegment j) := by
          unfold chain relativeShortSegmentChain
          simpa only [F, map_sum, AddMonoidHom.comp_apply] using hRepl
        calc
          _ = c P.val • ∑ j : Fin (D P).pieceCount, chain ((D P).pieceSegment j) :=
            congrArg (fun z : A.RelativePolyhedralOneChains => c P.val • z) hPiece
          _ = _ := (Finset.sum_zsmul (fun j : Fin (D P).pieceCount => chain ((D P).pieceSegment j))
            Finset.univ (c P.val)).symm
      _ = ∑ i : ι, c i.1.val • chain (atom i) := by
        rw [Finset.sum_sigma', Finset.univ_sigma_univ]
      _ = a.sum (fun P n => n • chain P) := by
        rw [show a = weights.mapDomain atom from rfl,
          Finsupp.sum_mapDomain_index (h := fun P (n : ℤ) => n • chain P)
            (fun _ => zero_zsmul _) (fun P n m => add_zsmul (chain P) n m),
          Finsupp.sum_fintype _ (fun i (n : ℤ) => n • chain (atom i)) (fun _ => zero_zsmul _)]
        rfl
  obtain ⟨t, hSub, hDistinct, hSum⟩ := A.exists_reduced_relativeShortSegment_family a.support a
  have hIndex (P : ShortTorusSegment basis) (hP : P ∈ t) : ∃ i : ι, atom i = P := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (hSub hP))
    exact ⟨i, hi⟩
  refine ⟨t, ?_, hDistinct, ?_, hRecon.trans hSum.symm⟩
  · intro P hP
    obtain ⟨i, rfl⟩ := hIndex P hP
    refine ⟨?_, A.regularSegmentInterior_pieceSegment (D i.1) i.2 (hC _ i.1.property).2⟩
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((D i.1).norm_pieceSegment_le i.2)
      (by norm_num : (0 : ℝ) ≤ 2))).trans_lt (hC _ i.1.property).1
  · intro P hP Q hQ g k
    obtain ⟨i, rfl⟩ := hIndex P hP
    obtain ⟨j, rfl⟩ := hIndex Q hQ
    obtain ⟨P', hP', hPathP⟩ := A.exists_affineClosedShortSegmentFamily_mapped_path s
      i.1.val (sourceMem i.1) g
    obtain ⟨Q', hQ', hPathQ⟩ := A.exists_affineClosedShortSegmentFamily_mapped_path s
      j.1.val (sourceMem j.1) k
    obtain ⟨i', hi'⟩ := A.exists_pieceCarrier_eq_image_of_equivariant_refinement R g
      i.1.val P' (sourceMem i.1) hP' hPathP i.2
    obtain ⟨j', hj'⟩ := A.exists_pieceCarrier_eq_image_of_equivariant_refinement R k
      j.1.val Q' (sourceMem j.1) hQ' hPathQ j.2
    have hi : (A.smulHomeomorph g) '' (atom i).carrier = (R.subdivision P' hP').pieceCarrier i' := by
      rw [show (atom i).carrier = (D i.1).pieceCarrier i.2 from (D i.1).carrier_pieceSegment i.2]
      exact hi'.symm
    have hj : (A.smulHomeomorph k) '' (atom j).carrier = (R.subdivision Q' hQ').pieceCarrier j' := by
      rw [show (atom j).carrier = (D j.1).pieceCarrier j.2 from (D j.1).carrier_pieceSegment j.2]
      exact hj'.symm
    rw [hi, hj]
    exact R.pieceCarrier_eq_or_hausdorffMeasure_inter_eq_zero P' hP' (hSS P' hP') Q' hQ' (hSS Q' hQ') i' j'

end MinMax.FlatTorus.AffineTorusAction
