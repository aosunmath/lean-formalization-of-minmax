import MinMax.FlatTorus.TorusCollinearAtomRigidity
import MinMax.FlatTorus.TorusFinePolyhedralChains
import MinMax.FlatTorus.TorusPolyhedralMultiplicityOne

/-! # Least-variation representatives of all mod-two polyhedral torus chains -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

theorem exists_stronglyShort_coefficients (U : torusPolyhedralOneChains basis) :
    ∃ c : ShortTorusSegment basis →₀ ℤ,
      (∀ P ∈ c.support, P.StronglyShort) ∧
      U = c.sum fun P n => n • (⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩ :
        torusPolyhedralOneChains basis) := by
  classical
  obtain ⟨z, hz, hS⟩ := exists_latticeSystole_eq basis
  have hZ : 0 < ‖(z : Plane)‖ := norm_pos_iff.mpr fun he => hz (Subtype.ext he)
  obtain ⟨coeff, hCoeff⟩ := exists_fineShortTorusSegment_coefficients U (half_pos hZ)
  let c := coeff.mapDomain Subtype.val
  refine ⟨c, ?_, ?_⟩
  · intro P hP
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hP)
    unfold ShortTorusSegment.StronglyShort
    rw [hS]
    exact (ENNReal.ofReal_lt_ofReal_iff hZ).mpr (by linarith [Q.property])
  · apply Subtype.ext
    rw [show (↑(c.sum fun P n => n • (⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩ :
        torusPolyhedralOneChains basis)) : VectorMeasure (Torus basis) Plane) =
        c.sum (fun P n => n • P.vectorMeasure) from by
      change (torusPolyhedralOneChains basis).subtype (∑ P ∈ c.support, c P •
        (⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩ : torusPolyhedralOneChains basis)) =
          ∑ P ∈ c.support, c P • P.vectorMeasure
      simp only [map_sum, map_zsmul, AddSubgroup.subtype_apply]]
    rw [show c = coeff.mapDomain Subtype.val from rfl,
      Finsupp.sum_mapDomain_index (h := fun (P : ShortTorusSegment basis) (n : ℤ) => n • P.vectorMeasure)
        (fun _ => zero_zsmul _) (fun P n m => add_zsmul P.vectorMeasure n m)]
    exact hCoeff

theorem ShortTorusSegment.Subdivision.chain_eq_sum_pieceSegment
    {P : ShortTorusSegment basis} (D : P.Subdivision) :
    (⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩ : torusPolyhedralOneChains basis) =
      ∑ j : Fin D.pieceCount,
        ⟨(D.pieceSegment j).vectorMeasure, (D.pieceSegment j).vectorMeasure_mem_polyhedral⟩ := by
  apply Subtype.ext
  change P.vectorMeasure = (torusPolyhedralOneChains basis).subtype _
  simp only [map_sum, AddSubgroup.subtype_apply]
  exact D.vectorMeasure_eq_sum_pieceSegment

/-- Refine an oriented polyhedral chain into short segments so that any two
distinct pieces have identical carriers or length-null overlap. -/
theorem exists_refined_polyhedral_shortTorusSegment_coefficients (U : torusPolyhedralOneChains basis) :
    ∃ a : ShortTorusSegment basis →₀ ℤ,
      ((a.support : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
        P.carrier = Q.carrier ∨ AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier) ∧
      U = a.sum fun P n => n • (⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩ :
        torusPolyhedralOneChains basis) := by
  classical
  obtain ⟨c, hShort, hU⟩ := exists_stronglyShort_coefficients U
  let s := c.support
  obtain ⟨R⟩ := ExactGlobalCutRefinement.exists_canonical s
  let D (P : s) := R.subdivision P.val P.property
  let ι := Σ P : s, Fin (D P).pieceCount
  let atom (i : ι) := (D i.1).pieceSegment i.2
  let weights : ι →₀ ℤ := Finsupp.equivFunOnFinite.symm fun i : ι => c i.1.val
  let a := weights.mapDomain atom
  let chain (P : ShortTorusSegment basis) : torusPolyhedralOneChains basis :=
    ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩
  have hRecon : U = a.sum fun P n => n • chain P := by
    calc
      U = ∑ P : s, c P.val • chain P.val := by
        rw [Finset.sum_coe_sort s (fun P => c P • chain P)]
        exact hU
      _ = ∑ P : s, ∑ j : Fin (D P).pieceCount, c P.val • chain ((D P).pieceSegment j) := by
        apply Finset.sum_congr rfl
        intro P _
        have hPiece : chain P.val = ∑ j : Fin (D P).pieceCount, chain ((D P).pieceSegment j) :=
          (D P).chain_eq_sum_pieceSegment
        rw [Finset.sum_zsmul, ← hPiece]
      _ = ∑ i : ι, c i.1.val • chain (atom i) := by
        rw [Finset.sum_sigma', Finset.univ_sigma_univ]
      _ = a.sum (fun P n => n • chain P) := by
        rw [show a = weights.mapDomain atom from rfl,
          Finsupp.sum_mapDomain_index (h := fun P (n : ℤ) => n • chain P)
            (fun _ => zero_zsmul _) (fun P n m => add_zsmul (chain P) n m),
          Finsupp.sum_fintype _ (fun i (n : ℤ) => n • chain (atom i)) (fun _ => zero_zsmul _)]
        rfl
  have hOverlap : (a.support : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      P.carrier = Q.carrier ∨ AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier := by
    intro P hP Q hQ _
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hP)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hQ)
    simpa only [atom, D, ShortTorusSegment.Subdivision.carrier_pieceSegment, AEDisjoint] using
      R.pieceCarrier_eq_or_hausdorffMeasure_inter_eq_zero
        i.1.val i.1.property (hShort _ i.1.property)
        j.1.val j.1.property (hShort _ j.1.property) i.2 j.2
  exact ⟨a, hOverlap, hRecon⟩

/-- Every mod-two polyhedral torus chain is represented by a finite union of
short segments with pairwise length-null overlap, counted once. -/
theorem exists_reduced_polyhedral_shortTorusSegment_family (x : TorusPolyhedralOneChainsModTwo basis) :
    ∃ t : Finset (ShortTorusSegment basis),
      ((t : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
        AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier) ∧
      x = ∑ P ∈ t, torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩ := by
  classical
  obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ∃ t, _ ∧ torusPolyhedralOneChainModTwo basis U = _
  obtain ⟨a, hOverlap, hRecon⟩ := exists_refined_polyhedral_shortTorusSegment_coefficients U
  obtain ⟨t, _, hNull, hSum⟩ := exists_reduced_shortTorusSegment_family a.support a hOverlap
  refine ⟨t, hNull, ?_⟩
  rw [hSum, hRecon]
  simp only [Finsupp.sum, map_sum, map_zsmul]

/-- Every mod-two polyhedral chain has a least-variation representative. Its
variation measure is Hausdorff length on a finite union of short segments. -/
theorem exists_polyhedralOneChain_leastVariation (x : TorusPolyhedralOneChainsModTwo basis) :
    ∃ (U : torusPolyhedralOneChains basis) (t : Finset (ShortTorusSegment basis)),
      torusPolyhedralOneChainModTwo basis U = x ∧
      U.val.variation = shortTorusSegmentCarrierMeasure t ∧
      ∀ V : torusPolyhedralOneChains basis, torusPolyhedralOneChainModTwo basis V = x →
        U.val.variation ≤ V.val.variation := by
  obtain ⟨t, hNull, hEq⟩ := exists_reduced_polyhedral_shortTorusSegment_family x
  let U : torusPolyhedralOneChains basis := ∑ P ∈ t, ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩
  have hU : U.val.variation = shortTorusSegmentCarrierMeasure t := by
    change ((torusPolyhedralOneChains basis).subtype U).variation = _
    simpa only [U, map_sum, AddSubgroup.subtype_apply] using
      variation_sum_aeDisjoint_shortTorusSegments t hNull
  refine ⟨U, t, ?_, hU, fun V hV => ?_⟩
  · rw [hEq]
    exact map_sum _ _ _
  · rw [hU]
    exact variation_le_of_reduced_shortTorusSegment_family t hNull V (hV.trans hEq)

end MinMax.FlatTorus
