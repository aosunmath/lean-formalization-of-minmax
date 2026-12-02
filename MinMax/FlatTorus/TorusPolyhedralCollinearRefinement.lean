import MinMax.FlatTorus.TorusPolyhedralCommonSegmentRefinement

/-!
# Common refinements with collinear projected edges

This file replaces pair-dependent breakpoint sets by one finite set of points
on the torus.  Every short source segment pulls the same global set back to its
injective parameter interval.  This gives a common finite refinement for an
arbitrary finite family, without a nonparallelism hypothesis, and retains the
exact oriented vector-measure additivity of each source.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A short segment is strongly short when twice its covering-plane length is
still below the lattice systole. -/
def ShortTorusSegment.StronglyShort (P : ShortTorusSegment basis) : Prop :=
  ENNReal.ofReal (2 * ‖P.finish - P.start‖) < latticeSystole basis

/-- Two strongly short source lengths have sum strictly below the systole. -/
theorem ShortTorusSegment.sum_length_lt_systole_of_stronglyShort
    (P Q : ShortTorusSegment basis) (hP : P.StronglyShort) (hQ : Q.StronglyShort) :
    ENNReal.ofReal (‖P.finish - P.start‖ + ‖Q.finish - Q.start‖) <
      latticeSystole basis := by
  by_cases hle : ‖P.finish - P.start‖ ≤ ‖Q.finish - Q.start‖
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hQ
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hP

theorem norm_lineMap_sub_le (a b : Plane) (u v : unitInterval) :
    ‖AffineMap.lineMap a b (u : ℝ) - AffineMap.lineMap a b (v : ℝ)‖ ≤ ‖b - a‖ := by
  have huv : |(u : ℝ) - (v : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [u.property.1, v.property.2],
      by linarith [u.property.2, v.property.1]⟩
  rw [show AffineMap.lineMap a b (u : ℝ) - AffineMap.lineMap a b (v : ℝ) =
      ((u : ℝ) - (v : ℝ)) • (b - a) by
    simp only [AffineMap.lineMap_apply_module']
    module]
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) huv

/-- Under the sum-of-lengths systolic bound, two common projected points of a
pair of source segments must be represented by the same lattice translate. -/
theorem lattice_shifts_eq_of_short_segment_parameters
    (P Q : ShortTorusSegment basis)
    (hshort : ENNReal.ofReal
      (‖P.finish - P.start‖ + ‖Q.finish - Q.start‖) < latticeSystole basis)
    (u₁ u₂ v₁ v₂ : unitInterval) (z₁ z₂ : lattice basis)
    (h₁ : (z₁ : Plane) + AffineMap.lineMap Q.start Q.finish (v₁ : ℝ) =
      AffineMap.lineMap P.start P.finish (u₁ : ℝ))
    (h₂ : (z₂ : Plane) + AffineMap.lineMap Q.start Q.finish (v₂ : ℝ) =
      AffineMap.lineMap P.start P.finish (u₂ : ℝ)) :
    z₁ = z₂ := by
  have hPdist :
      ‖AffineMap.lineMap P.start P.finish (u₁ : ℝ) -
        AffineMap.lineMap P.start P.finish (u₂ : ℝ)‖ ≤ ‖P.finish - P.start‖ := by
    exact norm_lineMap_sub_le P.start P.finish u₁ u₂
  have hQdist :
      ‖AffineMap.lineMap Q.start Q.finish (v₁ : ℝ) -
        AffineMap.lineMap Q.start Q.finish (v₂ : ℝ)‖ ≤ ‖Q.finish - Q.start‖ := by
    exact norm_lineMap_sub_le Q.start Q.finish v₁ v₂
  have hz₁ : (z₁ : Plane) =
      AffineMap.lineMap P.start P.finish (u₁ : ℝ) -
        AffineMap.lineMap Q.start Q.finish (v₁ : ℝ) := by
    exact eq_sub_of_add_eq h₁
  have hz₂ : (z₂ : Plane) =
      AffineMap.lineMap P.start P.finish (u₂ : ℝ) -
        AffineMap.lineMap Q.start Q.finish (v₂ : ℝ) := by
    exact eq_sub_of_add_eq h₂
  by_contra hne
  have hneSub : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
  have hNorm : ‖((z₁ - z₂ : lattice basis) : Plane)‖ ≤
      ‖P.finish - P.start‖ + ‖Q.finish - Q.start‖ := by
    change ‖(z₁ : Plane) - (z₂ : Plane)‖ ≤ _
    rw [hz₁, hz₂]
    calc
      ‖(AffineMap.lineMap P.start P.finish (u₁ : ℝ) -
            AffineMap.lineMap Q.start Q.finish (v₁ : ℝ)) -
          (AffineMap.lineMap P.start P.finish (u₂ : ℝ) -
            AffineMap.lineMap Q.start Q.finish (v₂ : ℝ))‖ =
          ‖(AffineMap.lineMap P.start P.finish (u₁ : ℝ) -
              AffineMap.lineMap P.start P.finish (u₂ : ℝ)) -
            (AffineMap.lineMap Q.start Q.finish (v₁ : ℝ) -
              AffineMap.lineMap Q.start Q.finish (v₂ : ℝ))‖ := by congr 1; abel
      _ ≤ ‖AffineMap.lineMap P.start P.finish (u₁ : ℝ) -
              AffineMap.lineMap P.start P.finish (u₂ : ℝ)‖ +
            ‖AffineMap.lineMap Q.start Q.finish (v₁ : ℝ) -
              AffineMap.lineMap Q.start Q.finish (v₂ : ℝ)‖ := norm_sub_le _ _
      _ ≤ ‖P.finish - P.start‖ + ‖Q.finish - Q.start‖ :=
        add_le_add hPdist hQdist
  exact (not_le_of_gt hshort)
    ((latticeSystole_le_norm hneSub).trans (ENNReal.ofReal_le_ofReal hNorm))

/-- The projected endpoints of every source segment in a finite family. -/
noncomputable def shortTorusSegmentEndpointCutSet
    (s : Finset (ShortTorusSegment basis)) : Finset (Torus basis) := by
  classical
  exact s.biUnion fun P => {(P.start : Torus basis), (P.finish : Torus basis)}

/-- All intersection points of source pairs with nonparallel covering-plane
directions.  Parallel pairs are handled by endpoint cuts. -/
noncomputable def shortTorusSegmentNonparallelCutSet
    (s : Finset (ShortTorusSegment basis)) : Finset (Torus basis) := by
  classical
  exact s.biUnion fun P => s.biUnion fun Q =>
    if hdet : parallelogramDet (P.finish - P.start) (Q.finish - Q.start) ≠ 0 then
      (finite_inter_range_torusSegmentPath_of_det_ne_zero
        P.start P.finish Q.start Q.finish hdet).toFinset
    else ∅

/-- The common finite cut set: every source endpoint and every nonparallel
pairwise intersection point. -/
noncomputable def shortTorusSegmentGlobalCutSet
    (s : Finset (ShortTorusSegment basis)) : Finset (Torus basis) := by
  classical
  exact shortTorusSegmentEndpointCutSet s ∪ shortTorusSegmentNonparallelCutSet s

theorem start_mem_shortTorusSegmentGlobalCutSet
    (s : Finset (ShortTorusSegment basis)) (P : ShortTorusSegment basis) (hP : P ∈ s) :
    (P.start : Torus basis) ∈ shortTorusSegmentGlobalCutSet s := by
  classical
  rw [shortTorusSegmentGlobalCutSet, Finset.mem_union]
  left
  apply Finset.mem_biUnion.mpr
  exact ⟨P, hP, by simp⟩

theorem finish_mem_shortTorusSegmentGlobalCutSet
    (s : Finset (ShortTorusSegment basis)) (P : ShortTorusSegment basis) (hP : P ∈ s) :
    (P.finish : Torus basis) ∈ shortTorusSegmentGlobalCutSet s := by
  classical
  rw [shortTorusSegmentGlobalCutSet, Finset.mem_union]
  left
  apply Finset.mem_biUnion.mpr
  exact ⟨P, hP, by simp⟩

theorem nonparallel_inter_mem_shortTorusSegmentGlobalCutSet
    (s : Finset (ShortTorusSegment basis))
    (P Q : ShortTorusSegment basis) (hP : P ∈ s) (hQ : Q ∈ s)
    (hdet : parallelogramDet (P.finish - P.start) (Q.finish - Q.start) ≠ 0)
    {q : Torus basis} (hq : q ∈ P.carrier ∩ Q.carrier) :
    q ∈ shortTorusSegmentGlobalCutSet s := by
  classical
  rw [shortTorusSegmentGlobalCutSet, Finset.mem_union]
  right
  apply Finset.mem_biUnion.mpr
  refine ⟨P, hP, ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨Q, hQ, ?_⟩
  rw [dite_eq_left hdet, Set.Finite.mem_toFinset]
  exact hq

/-- Parameters on a short segment whose projected points belong to a prescribed
finite global cut set. -/
noncomputable def shortTorusSegmentCutParameterFinset
    (P : ShortTorusSegment basis) (cuts : Finset (Torus basis)) : Finset unitInterval := by
  classical
  let f := torusSegmentPath basis P.start P.finish
  have hf : Injective f :=
    injective_torusSegmentPath_of_length_lt_systole
      P.start P.finish P.start_ne_finish P.short
  exact (cuts.finite_toSet.preimage hf.injOn).toFinset

@[simp] theorem mem_shortTorusSegmentCutParameterFinset
    (P : ShortTorusSegment basis) (cuts : Finset (Torus basis)) (t : unitInterval) :
    t ∈ shortTorusSegmentCutParameterFinset P cuts ↔
      torusSegmentPath basis P.start P.finish t ∈ cuts := by
  classical
  simp [shortTorusSegmentCutParameterFinset]

namespace ShortTorusSegment

/-- A finite parameter set already containing both endpoints is exactly the
range of an ordered subdivision; no auxiliary breakpoints are introduced. -/
theorem exists_subdivision_exactly_finset (P : ShortTorusSegment basis)
    (cuts : Finset unitInterval) (h0 : (0 : unitInterval) ∈ cuts)
    (h1 : (1 : unitInterval) ∈ cuts) :
    ∃ D : P.Subdivision,
      (∀ t ∈ cuts, ∃ i, D.parameter i = t) ∧
      (∀ i, D.parameter i ∈ cuts) := by
  classical
  have hc : cuts.Nontrivial := ⟨0, h0, 1, h1, zero_ne_one⟩
  let n := cuts.card - 1
  have hn : 0 < n := by
    change 0 < cuts.card - 1
    exact Nat.sub_pos_of_lt hc.one_lt_card
  have hcard : cuts.card = n + 1 := by
    change cuts.card = (cuts.card - 1) + 1
    exact (Nat.sub_add_cancel hc.nonempty.card_pos).symm
  let e : Fin (n + 1) ↪o unitInterval := cuts.orderEmbOfFin hcard
  have hmin : cuts.min' hc.nonempty = 0 := by
    apply le_antisymm
    · exact cuts.min'_le _ h0
    · exact bot_le
  have hmax : cuts.max' hc.nonempty = 1 := by
    apply le_antisymm
    · exact le_top
    · exact cuts.le_max' _ h1
  have he0 : e 0 = 0 := by
    change cuts.orderEmbOfFin hcard 0 = 0
    have hi : (0 : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := by ext; rfl
    calc
      cuts.orderEmbOfFin hcard 0 =
          cuts.orderEmbOfFin hcard ⟨0, Nat.succ_pos n⟩ :=
        congrArg (cuts.orderEmbOfFin hcard) hi
      _ = cuts.min' hc.nonempty :=
        Finset.orderEmbOfFin_zero (s := cuts) hcard (Nat.succ_pos n)
      _ = 0 := hmin
  have he1 : e (Fin.last n) = 1 := by
    change cuts.orderEmbOfFin hcard (Fin.last n) = 1
    let i : Fin (n + 1) := ⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) (Nat.succ_pos 0)⟩
    have hi : Fin.last n = i := by ext; simp [i]
    calc
      cuts.orderEmbOfFin hcard (Fin.last n) = cuts.orderEmbOfFin hcard i :=
        congrArg (cuts.orderEmbOfFin hcard) hi
      _ = cuts.max' hc.nonempty :=
        Finset.orderEmbOfFin_last (s := cuts) hcard (Nat.succ_pos n)
      _ = 1 := hmax
  let D : P.Subdivision := ⟨n, hn, e, he0, he1⟩
  have hRange : Set.range e = (cuts : Set unitInterval) := by
    change Set.range (cuts.orderEmbOfFin hcard) = (cuts : Set unitInterval)
    exact Finset.range_orderEmbOfFin cuts hcard
  refine ⟨D, ?_, ?_⟩
  · intro t ht
    have htRange : t ∈ Set.range e := by rw [hRange]; exact ht
    obtain ⟨i, hi⟩ := htRange
    exact ⟨i, hi⟩
  · intro i
    have hiRange : e i ∈ Set.range e := mem_range_self i
    rw [hRange] at hiRange
    exact hiRange

end ShortTorusSegment

/-- Ordered subdivisions of a finite source family obtained by pulling one
finite set of torus points back along every source parameterization. -/
structure GlobalCutRefinement (s : Finset (ShortTorusSegment basis))
    (cuts : Finset (Torus basis)) where
  subdivision : ∀ P, P ∈ s → P.Subdivision
  captures_cuts : ∀ P (hP : P ∈ s) t,
    torusSegmentPath basis P.start P.finish t ∈ cuts →
      ∃ i, (subdivision P hP).parameter i = t

/-- A global-cut refinement with no breakpoints beyond the pullback of the
global set. -/
structure ExactGlobalCutRefinement (s : Finset (ShortTorusSegment basis))
    (cuts : Finset (Torus basis)) extends GlobalCutRefinement s cuts where
  parameters_mem_cuts : ∀ P (hP : P ∈ s) i,
    torusSegmentPath basis P.start P.finish ((subdivision P hP).parameter i) ∈ cuts

namespace GlobalCutRefinement

variable {s : Finset (ShortTorusSegment basis)} {cuts : Finset (Torus basis)}

/-- Every finite family and every finite global point set admit compatible
pullback subdivisions. -/
theorem exists_refinement (s : Finset (ShortTorusSegment basis))
    (cuts : Finset (Torus basis)) :
    Nonempty (GlobalCutRefinement s cuts) := by
  classical
  have hExists (P : ShortTorusSegment basis) (hP : P ∈ s) :
      ∃ D : P.Subdivision,
        ∀ t ∈ shortTorusSegmentCutParameterFinset P cuts, ∃ i, D.parameter i = t :=
    P.exists_subdivision_containing_finset (shortTorusSegmentCutParameterFinset P cuts)
  choose D hD using hExists
  refine ⟨⟨D, fun P hP t ht => ?_⟩⟩
  exact hD P hP t ((mem_shortTorusSegmentCutParameterFinset P cuts t).mpr ht)

/-- Each source vector measure is exactly the sum of its consecutive refined
piece measures. -/
theorem vectorMeasure_eq_sum (R : GlobalCutRefinement s cuts)
    (P : ShortTorusSegment basis) (hP : P ∈ s) :
    P.vectorMeasure = (R.subdivision P hP).vectorMeasureSum :=
  (R.subdivision P hP).vectorMeasure_eq_sum

/-- Distinct atoms of one source have disjoint relative interiors. -/
theorem disjoint_pieceInterior_same_source (R : GlobalCutRefinement s cuts)
    (P : ShortTorusSegment basis) (hP : P ∈ s)
    {i j : Fin (R.subdivision P hP).pieceCount} (hij : i ≠ j) :
    Disjoint ((R.subdivision P hP).pieceInterior i)
      ((R.subdivision P hP).pieceInterior j) :=
  (R.subdivision P hP).disjoint_pieceInterior hij

/-- A canonical arbitrary-family refinement using all source endpoints and all
nonparallel pairwise intersections as global cuts. -/
theorem exists_canonical (s : Finset (ShortTorusSegment basis)) :
    Nonempty (GlobalCutRefinement s (shortTorusSegmentGlobalCutSet s)) :=
  exists_refinement s (shortTorusSegmentGlobalCutSet s)

/-- Canonical global cuts capture every parameter at which two nonparallel
source carriers meet. -/
theorem captures_nonparallel_intersections
    (R : GlobalCutRefinement s (shortTorusSegmentGlobalCutSet s))
    (P : ShortTorusSegment basis) (hP : P ∈ s)
    (Q : ShortTorusSegment basis) (hQ : Q ∈ s)
    (hdet : parallelogramDet (P.finish - P.start) (Q.finish - Q.start) ≠ 0)
    (t : unitInterval) (ht : t ∈ shortTorusSegmentIntersectionParameters P Q) :
    ∃ i, (R.subdivision P hP).parameter i = t := by
  apply R.captures_cuts P hP t
  apply nonparallel_inter_mem_shortTorusSegmentGlobalCutSet s P Q hP hQ hdet
  exact ⟨mem_range_self t, ht⟩

/-- Atoms from nonparallel sources in the arbitrary-family refinement have
disjoint relative interiors. -/
theorem disjoint_pieceInterior_of_det_ne_zero
    (R : GlobalCutRefinement s (shortTorusSegmentGlobalCutSet s))
    (P : ShortTorusSegment basis) (hP : P ∈ s)
    (Q : ShortTorusSegment basis) (hQ : Q ∈ s)
    (hdet : parallelogramDet (P.finish - P.start) (Q.finish - Q.start) ≠ 0)
    (i : Fin (R.subdivision P hP).pieceCount)
    (j : Fin (R.subdivision Q hQ).pieceCount) :
    Disjoint ((R.subdivision P hP).pieceInterior i)
      ((R.subdivision Q hQ).pieceInterior j) := by
  rw [Set.disjoint_left]
  rintro q ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
  have huQ : u ∈ shortTorusSegmentIntersectionParameters P Q := by
    change torusSegmentPath basis P.start P.finish u ∈ Q.carrier
    exact ⟨v, hvu⟩
  obtain ⟨k, hk⟩ := R.captures_nonparallel_intersections P hP Q hQ hdet u huQ
  have hloValue : (R.subdivision P hP).parameter i.castSucc <
      (R.subdivision P hP).parameter k := by simpa only [hk] using hu.1
  have hhiValue : (R.subdivision P hP).parameter k <
      (R.subdivision P hP).parameter i.succ := by simpa only [hk] using hu.2
  have hlo : i.castSucc < k := (R.subdivision P hP).parameter.lt_iff_lt.mp hloValue
  have hhi : k < i.succ := (R.subdivision P hP).parameter.lt_iff_lt.mp hhiValue
  change i.val < k.val at hlo
  change k.val < i.val + 1 at hhi
  omega

/-- Closed atoms from nonparallel sources meet only at the two endpoints of
the first atom. -/
theorem finite_inter_pieceCarrier_of_det_ne_zero
    (R : GlobalCutRefinement s (shortTorusSegmentGlobalCutSet s))
    (P : ShortTorusSegment basis) (hP : P ∈ s)
    (Q : ShortTorusSegment basis) (hQ : Q ∈ s)
    (hdet : parallelogramDet (P.finish - P.start) (Q.finish - Q.start) ≠ 0)
    (i : Fin (R.subdivision P hP).pieceCount)
    (j : Fin (R.subdivision Q hQ).pieceCount) :
    ((R.subdivision P hP).pieceCarrier i ∩
      (R.subdivision Q hQ).pieceCarrier j).Finite := by
  let a := torusSegmentPath basis P.start P.finish
    ((R.subdivision P hP).parameter i.castSucc)
  let b := torusSegmentPath basis P.start P.finish
    ((R.subdivision P hP).parameter i.succ)
  apply ((Set.finite_singleton b).insert a).subset
  intro q hq
  obtain ⟨u, hu, huq⟩ := hq.1
  obtain ⟨v, _, hvq⟩ := hq.2
  have huQ : u ∈ shortTorusSegmentIntersectionParameters P Q := by
    change torusSegmentPath basis P.start P.finish u ∈ Q.carrier
    exact ⟨v, hvq.trans huq.symm⟩
  obtain ⟨k, hk⟩ := R.captures_nonparallel_intersections P hP Q hQ hdet u huQ
  have hloValue : (R.subdivision P hP).parameter i.castSucc ≤
      (R.subdivision P hP).parameter k := by simpa only [hk] using hu.1
  have hhiValue : (R.subdivision P hP).parameter k ≤
      (R.subdivision P hP).parameter i.succ := by simpa only [hk] using hu.2
  have hlo : i.castSucc ≤ k := (R.subdivision P hP).parameter.le_iff_le.mp hloValue
  have hhi : k ≤ i.succ := (R.subdivision P hP).parameter.le_iff_le.mp hhiValue
  have hkEnds : k = i.castSucc ∨ k = i.succ := by
    change i.val ≤ k.val at hlo
    change k.val ≤ i.val + 1 at hhi
    have hkVal : k.val = i.val ∨ k.val = i.val + 1 := by omega
    rcases hkVal with hkVal | hkVal
    · exact Or.inl (Fin.ext hkVal)
    · exact Or.inr (Fin.ext hkVal)
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases hkEnds with hk0 | hk1
  · left
    calc
      q = torusSegmentPath basis P.start P.finish u := huq.symm
      _ = torusSegmentPath basis P.start P.finish
          ((R.subdivision P hP).parameter k) :=
        congrArg (torusSegmentPath basis P.start P.finish) hk.symm
      _ = a := by rw [hk0]
  · right
    calc
      q = torusSegmentPath basis P.start P.finish u := huq.symm
      _ = torusSegmentPath basis P.start P.finish
          ((R.subdivision P hP).parameter k) :=
        congrArg (torusSegmentPath basis P.start P.finish) hk.symm
      _ = b := by rw [hk1]

/-- Hence nonparallel closed atoms have zero one-dimensional Hausdorff measure
of overlap even when the ambient family contains parallel sources. -/
theorem hausdorffMeasure_inter_pieceCarrier_of_det_ne_zero
    (R : GlobalCutRefinement s (shortTorusSegmentGlobalCutSet s))
    (P : ShortTorusSegment basis) (hP : P ∈ s)
    (Q : ShortTorusSegment basis) (hQ : Q ∈ s)
    (hdet : parallelogramDet (P.finish - P.start) (Q.finish - Q.start) ≠ 0)
    (i : Fin (R.subdivision P hP).pieceCount)
    (j : Fin (R.subdivision Q hQ).pieceCount) :
    (μH[1] : Measure (Torus basis))
      ((R.subdivision P hP).pieceCarrier i ∩
        (R.subdivision Q hQ).pieceCarrier j) = 0 := by
  let _ : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
    Measure.nullSingletonClass_hausdorff _ (by norm_num)
  exact (R.finite_inter_pieceCarrier_of_det_ne_zero
    P hP Q hQ hdet i j).countable.measure_zero _

end GlobalCutRefinement

namespace ExactGlobalCutRefinement

variable {s : Finset (ShortTorusSegment basis)} {cuts : Finset (Torus basis)}

/-- A shared cut set containing the endpoints gives exact pullback
subdivisions for every source in the family. -/
theorem exists_refinement (s : Finset (ShortTorusSegment basis)) (cuts : Finset (Torus basis))
    (hStart : ∀ P ∈ s, (P.start : Torus basis) ∈ cuts)
    (hFinish : ∀ P ∈ s, (P.finish : Torus basis) ∈ cuts) :
    Nonempty (ExactGlobalCutRefinement s cuts) := by
  classical
  let parameters (P : ShortTorusSegment basis) := shortTorusSegmentCutParameterFinset P cuts
  have h0 (P : ShortTorusSegment basis) (hP : P ∈ s) : (0 : unitInterval) ∈ parameters P := by
    apply (mem_shortTorusSegmentCutParameterFinset _ _ _).mpr
    simpa [torusSegmentPath] using hStart P hP
  have h1 (P : ShortTorusSegment basis) (hP : P ∈ s) : (1 : unitInterval) ∈ parameters P := by
    apply (mem_shortTorusSegmentCutParameterFinset _ _ _).mpr
    simpa [torusSegmentPath] using hFinish P hP
  have hExists (P : ShortTorusSegment basis) (hP : P ∈ s) :
      ∃ D : P.Subdivision,
        (∀ t ∈ parameters P, ∃ i, D.parameter i = t) ∧
        (∀ i, D.parameter i ∈ parameters P) :=
    P.exists_subdivision_exactly_finset (parameters P) (h0 P hP) (h1 P hP)
  choose D hCapture hExact using hExists
  refine ⟨⟨⟨D, fun P hP t ht => ?_⟩, fun P hP i => ?_⟩⟩
  · exact hCapture P hP t
      ((mem_shortTorusSegmentCutParameterFinset P _ t).mpr ht)
  · exact (mem_shortTorusSegmentCutParameterFinset P _ _).mp (hExact P hP i)

/-- The canonical global cut set gives exact pullback subdivisions. -/
theorem exists_canonical (s : Finset (ShortTorusSegment basis)) :
    Nonempty (ExactGlobalCutRefinement s (shortTorusSegmentGlobalCutSet s)) :=
  exists_refinement s _ (start_mem_shortTorusSegmentGlobalCutSet s) (finish_mem_shortTorusSegmentGlobalCutSet s)

/-- Exact refinements retain sourcewise oriented vector-measure additivity. -/
theorem vectorMeasure_eq_sum
    (R : ExactGlobalCutRefinement s cuts)
    (P : ShortTorusSegment basis) (hP : P ∈ s) :
    P.vectorMeasure = (R.subdivision P hP).vectorMeasureSum :=
  (R.subdivision P hP).vectorMeasure_eq_sum

end ExactGlobalCutRefinement

namespace AffineTorusAction

variable {G : Type*} [Group G] (A : AffineTorusAction G basis)

/-- The image of a finite global cut set under an affine torus action. -/
noncomputable def mappedCutSet (g : G) (cuts : Finset (Torus basis)) :
    Finset (Torus basis) := by
  classical
  exact cuts.image (A.smulHomeomorph g)

@[simp] theorem mem_mappedCutSet (g : G) (cuts : Finset (Torus basis))
    (q : Torus basis) :
    q ∈ A.mappedCutSet g cuts ↔ (A.smulHomeomorph g).symm q ∈ cuts := by
  classical
  constructor
  · rintro hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    simpa using hp
  · intro hq
    apply Finset.mem_image.mpr
    refine ⟨(A.smulHomeomorph g).symm q, hq, ?_⟩
    simp

/-- Pullback cuts are affine-compatible: the same ordered parameters refine a
transported segment when the global cut set is transported simultaneously. -/
theorem mappedSubdivision_captures_cutSet (g : G)
    (P : ShortTorusSegment basis) (D : P.Subdivision)
    (cuts : Finset (Torus basis))
    (hD : ∀ t, torusSegmentPath basis P.start P.finish t ∈ cuts →
      ∃ i, D.parameter i = t) :
    ∀ t, torusSegmentPath basis (A.mappedShortTorusSegment g P).start
        (A.mappedShortTorusSegment g P).finish t ∈ A.mappedCutSet g cuts →
      ∃ i, (A.mappedSubdivision g P D).parameter i = t := by
  intro t ht
  rw [A.torusSegmentPath_mappedShortTorusSegment,
    A.mem_mappedCutSet] at ht
  obtain ⟨i, hi⟩ := hD t (by simpa using ht)
  exact ⟨i, hi⟩

end AffineTorusAction

end MinMax.FlatTorus
