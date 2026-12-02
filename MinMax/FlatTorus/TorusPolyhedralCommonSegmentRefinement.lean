import MinMax.FlatTorus.AffineQuotientSegmentTransfer
import MinMax.FlatTorus.QuotientRelativeSimplicialTransfer

/-!
# Common finite refinements of projected polyhedral edges

This file orders finite parameter sets on short projected segments.  The
resulting consecutive pieces preserve the oriented vector measure, while
including every pairwise intersection parameter separates the relative
interiors of pieces coming from distinct nonparallel source edges.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem det_lineMap_sub_lineMap (a b : Plane) (r s t : ℝ) :
    parallelogramDet
        (AffineMap.lineMap a b s - AffineMap.lineMap a b r)
        (AffineMap.lineMap a b t - AffineMap.lineMap a b s) = 0 := by
  simp only [AffineMap.lineMap_apply_module', parallelogramDet, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The vector measure of a segment telescopes along any finite sequence of
affine parameters.  The parameters need not be ordered. -/
theorem torusSegmentVectorMeasure_eq_sum_lineMap (a b : Plane) (t : ℕ → ℝ) (n : ℕ) :
    torusSegmentVectorMeasure basis (AffineMap.lineMap a b (t 0))
        (AffineMap.lineMap a b (t n)) =
      ∑ j ∈ Finset.range n,
        torusSegmentVectorMeasure basis (AffineMap.lineMap a b (t j))
          (AffineMap.lineMap a b (t (j + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (torusSegmentVectorMeasure_add_of_det_eq_zero
        (AffineMap.lineMap a b (t 0)) (AffineMap.lineMap a b (t n))
        (AffineMap.lineMap a b (t (n + 1)))
        (det_lineMap_sub_lineMap a b (t 0) (t n) (t (n + 1)))).symm

namespace ShortTorusSegment

/-- A finite increasing list of parameters on a short segment, including both
endpoints.  `pieceCount` is the number of consecutive subsegments. -/
structure Subdivision (P : ShortTorusSegment basis) where
  pieceCount : ℕ
  pieceCount_pos : 0 < pieceCount
  parameter : Fin (pieceCount + 1) ↪o unitInterval
  parameter_zero : parameter 0 = 0
  parameter_last : parameter (Fin.last pieceCount) = 1

namespace Subdivision

variable {P : ShortTorusSegment basis}

/-- Extend the finite parameter sequence to natural indices by zero.  Only
indices at most `pieceCount` occur in subdivision formulas. -/
noncomputable def parameterNat (D : Subdivision P) (j : ℕ) : ℝ :=
  if h : j < D.pieceCount + 1 then (D.parameter ⟨j, h⟩ : ℝ) else 0

@[simp] theorem parameterNat_zero (D : Subdivision P) : D.parameterNat 0 = 0 := by
  simp [parameterNat, D.parameter_zero]

@[simp] theorem parameterNat_pieceCount (D : Subdivision P) :
    D.parameterNat D.pieceCount = 1 := by
  rw [parameterNat, dite_eq_left (Nat.lt_succ_self D.pieceCount)]
  have hi : (⟨D.pieceCount, Nat.lt_succ_self D.pieceCount⟩ : Fin (D.pieceCount + 1)) =
      Fin.last D.pieceCount := by
    apply Fin.ext
    rfl
  rw [hi, D.parameter_last]
  rfl

/-- The covering-plane point at the `j`-th subdivision parameter. -/
noncomputable def pointNat (D : Subdivision P) (j : ℕ) : Plane :=
  AffineMap.lineMap P.start P.finish (D.parameterNat j)

@[simp] theorem pointNat_zero (D : Subdivision P) : D.pointNat 0 = P.start := by
  simp [pointNat]

@[simp] theorem pointNat_pieceCount (D : Subdivision P) :
    D.pointNat D.pieceCount = P.finish := by
  simp [pointNat]

/-- The sum of the oriented vector measures of all consecutive pieces. -/
noncomputable def vectorMeasureSum (D : Subdivision P) : VectorMeasure (Torus basis) Plane :=
  ∑ j ∈ Finset.range D.pieceCount,
    torusSegmentVectorMeasure basis (D.pointNat j) (D.pointNat (j + 1))

/-- Subdivision at finitely many ordered parameters preserves the oriented
vector measure exactly. -/
theorem vectorMeasure_eq_sum (D : Subdivision P) : P.vectorMeasure = D.vectorMeasureSum := by
  change torusSegmentVectorMeasure basis P.start P.finish = _
  rw [← D.pointNat_zero, ← D.pointNat_pieceCount]
  exact torusSegmentVectorMeasure_eq_sum_lineMap P.start P.finish D.parameterNat D.pieceCount

/-- The relative interior of one consecutive projected piece. -/
def pieceInterior (D : Subdivision P) (j : Fin D.pieceCount) : Set (Torus basis) :=
  torusSegmentPath basis P.start P.finish ''
    Ioo (D.parameter j.castSucc) (D.parameter j.succ)

/-- The closed carrier of one consecutive projected piece. -/
def pieceCarrier (D : Subdivision P) (j : Fin D.pieceCount) : Set (Torus basis) :=
  torusSegmentPath basis P.start P.finish ''
    Icc (D.parameter j.castSucc) (D.parameter j.succ)

/-- Distinct consecutive pieces of one short source segment have disjoint
relative interiors. -/
theorem disjoint_pieceInterior (D : Subdivision P)
    {i j : Fin D.pieceCount} (hij : i ≠ j) :
    Disjoint (D.pieceInterior i) (D.pieceInterior j) := by
  rw [Set.disjoint_left]
  rintro q ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
  have hinj := injective_torusSegmentPath_of_length_lt_systole
    P.start P.finish P.start_ne_finish P.short
  have huv : v = u := hinj hvu
  subst v
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hindex : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      omega
    have hparam := D.parameter.monotone hindex
    exact (not_lt_of_ge hparam) (hv.1.trans hu.2)
  · have hindex : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      omega
    have hparam := D.parameter.monotone hindex
    exact (not_lt_of_ge hparam) (hu.1.trans hv.2)

end Subdivision

/-- Every prescribed finite parameter set is contained in a finite ordered
subdivision of a short segment. -/
theorem exists_subdivision_containing_finset (P : ShortTorusSegment basis)
    (cuts : Finset unitInterval) :
    ∃ D : Subdivision P, ∀ t ∈ cuts, ∃ i, D.parameter i = t := by
  classical
  let c : Finset unitInterval := insert 0 (insert 1 cuts)
  have h0 : (0 : unitInterval) ∈ c := by simp [c]
  have h1 : (1 : unitInterval) ∈ c := by simp [c]
  have hc : c.Nontrivial := ⟨0, h0, 1, h1, zero_ne_one⟩
  let n := c.card - 1
  have hn : 0 < n := by
    change 0 < c.card - 1
    exact Nat.sub_pos_of_lt hc.one_lt_card
  have hcard : c.card = n + 1 := by
    change c.card = (c.card - 1) + 1
    exact (Nat.sub_add_cancel hc.nonempty.card_pos).symm
  let e : Fin (n + 1) ↪o unitInterval := c.orderEmbOfFin hcard
  have hmin : c.min' hc.nonempty = 0 := by
    apply le_antisymm
    · exact c.min'_le _ h0
    · exact bot_le
  have hmax : c.max' hc.nonempty = 1 := by
    apply le_antisymm
    · exact le_top
    · exact c.le_max' _ h1
  have he0 : e 0 = 0 := by
    change c.orderEmbOfFin hcard 0 = 0
    have hi : (0 : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := by
      apply Fin.ext
      rfl
    calc
      c.orderEmbOfFin hcard 0 = c.orderEmbOfFin hcard ⟨0, Nat.succ_pos n⟩ :=
        congrArg (c.orderEmbOfFin hcard) hi
      _ = c.min' hc.nonempty := Finset.orderEmbOfFin_zero (s := c) hcard (Nat.succ_pos n)
      _ = 0 := hmin
  have he1 : e (Fin.last n) = 1 := by
    change c.orderEmbOfFin hcard (Fin.last n) = 1
    let i : Fin (n + 1) := ⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) (Nat.succ_pos 0)⟩
    have hi : Fin.last n = i := by
      apply Fin.ext
      simp [i]
    calc
      c.orderEmbOfFin hcard (Fin.last n) = c.orderEmbOfFin hcard i :=
        congrArg (c.orderEmbOfFin hcard) hi
      _ = c.max' hc.nonempty := Finset.orderEmbOfFin_last (s := c) hcard (Nat.succ_pos n)
      _ = 1 := hmax
  let D : Subdivision P := ⟨n, hn, e, he0, he1⟩
  refine ⟨D, fun t ht => ?_⟩
  have htc : t ∈ c := by simp [c, ht]
  have hRange : t ∈ Set.range e := by
    rw [show Set.range e = (c : Set unitInterval) by
      change Set.range (c.orderEmbOfFin hcard) = (c : Set unitInterval)
      exact Finset.range_orderEmbOfFin c hcard]
    exact htc
  obtain ⟨i, hi⟩ := hRange
  exact ⟨i, hi⟩

end ShortTorusSegment

/-- Parameters on `P` whose projected points lie on the carrier of `Q`. -/
def shortTorusSegmentIntersectionParameters (P Q : ShortTorusSegment basis) : Set unitInterval :=
  (torusSegmentPath basis P.start P.finish) ⁻¹' Q.carrier

@[simp] theorem mem_shortTorusSegmentIntersectionParameters
    (P Q : ShortTorusSegment basis) (t : unitInterval) :
    t ∈ shortTorusSegmentIntersectionParameters P Q ↔
      torusSegmentPath basis P.start P.finish t ∈ Q.carrier :=
  Iff.rfl

/-- For nonparallel short segments, the set of intersection parameters on
either source interval is finite. -/
theorem finite_shortTorusSegmentIntersectionParameters (P Q : ShortTorusSegment basis)
    (hdet : parallelogramDet (P.finish - P.start) (Q.finish - Q.start) ≠ 0) :
    (shortTorusSegmentIntersectionParameters P Q).Finite := by
  let f := torusSegmentPath basis P.start P.finish
  have hf : Injective f :=
    injective_torusSegmentPath_of_length_lt_systole P.start P.finish P.start_ne_finish P.short
  have hfinite : (P.carrier ∩ Q.carrier).Finite :=
    finite_inter_range_torusSegmentPath_of_det_ne_zero P.start P.finish Q.start Q.finish hdet
  have hpre : shortTorusSegmentIntersectionParameters P Q = f ⁻¹' (P.carrier ∩ Q.carrier) := by
    ext t
    change f t ∈ Q.carrier ↔ f t ∈ P.carrier ∩ Q.carrier
    constructor
    · intro ht
      exact ⟨mem_range_self t, ht⟩
    · exact fun ht => ht.2
  rw [hpre]
  exact hfinite.preimage hf.injOn

/-- The finite set of intersection parameters for a nonparallel pair. -/
noncomputable def shortTorusSegmentIntersectionParameterFinset
    (P Q : ShortTorusSegment basis)
    (hdet : parallelogramDet (P.finish - P.start) (Q.finish - Q.start) ≠ 0) :
    Finset unitInterval :=
  (finite_shortTorusSegmentIntersectionParameters P Q hdet).toFinset

@[simp] theorem mem_shortTorusSegmentIntersectionParameterFinset
    (P Q : ShortTorusSegment basis)
    (hdet : parallelogramDet (P.finish - P.start) (Q.finish - Q.start) ≠ 0)
    (t : unitInterval) :
    t ∈ shortTorusSegmentIntersectionParameterFinset P Q hdet ↔
      t ∈ shortTorusSegmentIntersectionParameters P Q := by
  simp [shortTorusSegmentIntersectionParameterFinset]

/-- Ordered subdivisions of a finite segment family which contain every
parameter at which two distinct source carriers meet. -/
structure CommonSegmentRefinement (s : Finset (ShortTorusSegment basis)) where
  subdivision : ∀ P, P ∈ s → P.Subdivision
  captures_intersections : ∀ P (hP : P ∈ s) Q (_hQ : Q ∈ s), P ≠ Q →
    ∀ t ∈ shortTorusSegmentIntersectionParameters P Q,
      ∃ i, (subdivision P hP).parameter i = t

namespace CommonSegmentRefinement

variable {s : Finset (ShortTorusSegment basis)}

/-- Each source vector measure is the exact sum of the measures of the pieces
in a common refinement. -/
theorem vectorMeasure_eq_sum (R : CommonSegmentRefinement s) (P : ShortTorusSegment basis)
    (hP : P ∈ s) : P.vectorMeasure = (R.subdivision P hP).vectorMeasureSum :=
  (R.subdivision P hP).vectorMeasure_eq_sum

/-- Relative interiors of pieces from distinct source segments in a common
refinement are disjoint. -/
theorem disjoint_pieceInterior_of_ne_source (R : CommonSegmentRefinement s)
    (P : ShortTorusSegment basis) (hP : P ∈ s) (Q : ShortTorusSegment basis)
    (hQ : Q ∈ s) (hPQ : P ≠ Q)
    (i : Fin (R.subdivision P hP).pieceCount)
    (j : Fin (R.subdivision Q hQ).pieceCount) :
    Disjoint ((R.subdivision P hP).pieceInterior i)
      ((R.subdivision Q hQ).pieceInterior j) := by
  rw [Set.disjoint_left]
  rintro q ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
  have huQ : u ∈ shortTorusSegmentIntersectionParameters P Q := by
    change torusSegmentPath basis P.start P.finish u ∈ Q.carrier
    exact ⟨v, hvu⟩
  obtain ⟨k, hk⟩ := R.captures_intersections P hP Q hQ hPQ u huQ
  have hloValue : (R.subdivision P hP).parameter i.castSucc <
      (R.subdivision P hP).parameter k := by
    simpa only [hk] using hu.1
  have hhiValue : (R.subdivision P hP).parameter k <
      (R.subdivision P hP).parameter i.succ := by
    simpa only [hk] using hu.2
  have hlo : i.castSucc < k := (R.subdivision P hP).parameter.lt_iff_lt.mp hloValue
  have hhi : k < i.succ := (R.subdivision P hP).parameter.lt_iff_lt.mp hhiValue
  change i.val < k.val at hlo
  change k.val < i.val + 1 at hhi
  omega

/-- Closed carriers of pieces from distinct source edges meet in only finitely
many points (in fact, only at subdivision endpoints of either source). -/
theorem finite_inter_pieceCarrier_of_ne_source (R : CommonSegmentRefinement s)
    (P : ShortTorusSegment basis) (hP : P ∈ s) (Q : ShortTorusSegment basis)
    (hQ : Q ∈ s) (hPQ : P ≠ Q)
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
  obtain ⟨k, hk⟩ := R.captures_intersections P hP Q hQ hPQ u huQ
  have hloValue : (R.subdivision P hP).parameter i.castSucc ≤
      (R.subdivision P hP).parameter k := by
    simpa only [hk] using hu.1
  have hhiValue : (R.subdivision P hP).parameter k ≤
      (R.subdivision P hP).parameter i.succ := by
    simpa only [hk] using hu.2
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

/-- Hence distinct-source closed piece carriers have zero one-dimensional
Hausdorff measure of overlap. -/
theorem hausdorffMeasure_inter_pieceCarrier_of_ne_source (R : CommonSegmentRefinement s)
    (P : ShortTorusSegment basis) (hP : P ∈ s) (Q : ShortTorusSegment basis)
    (hQ : Q ∈ s) (hPQ : P ≠ Q)
    (i : Fin (R.subdivision P hP).pieceCount)
    (j : Fin (R.subdivision Q hQ).pieceCount) :
    (μH[1] : Measure (Torus basis))
      ((R.subdivision P hP).pieceCarrier i ∩
        (R.subdivision Q hQ).pieceCarrier j) = 0 := by
  let _ : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
    Measure.nullSingletonClass_hausdorff _ (by norm_num)
  exact (R.finite_inter_pieceCarrier_of_ne_source P hP Q hQ hPQ i j).countable.measure_zero _

end CommonSegmentRefinement

/-- A finite pairwise-nonparallel family of short projected segments admits a
common finite refinement containing every pairwise intersection parameter. -/
theorem exists_commonSegmentRefinement (s : Finset (ShortTorusSegment basis))
    (hparallel : ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q →
      parallelogramDet (P.finish - P.start) (Q.finish - Q.start) ≠ 0) :
    Nonempty (CommonSegmentRefinement s) := by
  classical
  let cuts (P : ShortTorusSegment basis) (hP : P ∈ s) : Finset unitInterval :=
    s.biUnion fun Q =>
      if hQ : Q ∈ s then
        if hPQ : P = Q then ∅
        else shortTorusSegmentIntersectionParameterFinset P Q (hparallel P hP Q hQ hPQ)
      else ∅
  have hExists (P : ShortTorusSegment basis) (hP : P ∈ s) :
      ∃ D : P.Subdivision, ∀ t ∈ cuts P hP, ∃ i, D.parameter i = t :=
    P.exists_subdivision_containing_finset (cuts P hP)
  choose D hD using hExists
  refine ⟨⟨D, fun P hP Q hQ hPQ t ht => ?_⟩⟩
  apply hD P hP t
  apply Finset.mem_biUnion.mpr
  refine ⟨Q, hQ, ?_⟩
  simp only [hQ, hPQ, ↓reduceDIte]
  exact (mem_shortTorusSegmentIntersectionParameterFinset
    P Q (hparallel P hP Q hQ hPQ) t).mpr ht

namespace AffineTorusAction

variable {G : Type*} [Group G] (A : AffineTorusAction G basis)

/-- The short segment obtained by applying an affine torus action to a chosen
covering-plane lift. -/
noncomputable def mappedShortTorusSegment (g : G) (P : ShortTorusSegment basis) :
    ShortTorusSegment basis := by
  let t := (QuotientAddGroup.mk_surjective (A.translation g)).choose
  let a := A.linear g P.start + t
  let b := A.linear g P.finish + t
  have hNorm : ‖b - a‖ = ‖P.finish - P.start‖ := by
    rw [show b - a = A.linear g (P.finish - P.start) by
      dsimp [a, b]
      rw [map_sub]
      abel]
    exact (A.linear g).norm_map _
  refine ⟨a, b, ?_, by rw [hNorm]; exact P.short⟩
  intro hab
  have hne : ‖P.finish - P.start‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr P.start_ne_finish.symm)
  rw [← hNorm, hab, sub_self, norm_zero] at hne
  exact hne rfl

/-- Affine transport of a short segment transports its oriented vector
measure. -/
theorem vectorMeasure_mappedShortTorusSegment (g : G) (P : ShortTorusSegment basis) :
    (A.mappedShortTorusSegment g P).vectorMeasure = A.pushVectorMeasure g P.vectorMeasure := by
  exact (A.pushVectorMeasure_torusSegment g _
    (QuotientAddGroup.mk_surjective (A.translation g)).choose_spec P.start P.finish).symm

/-- The affine action carries the projected parameterization to the mapped
short segment without changing its parameter. -/
theorem torusSegmentPath_mappedShortTorusSegment (g : G) (P : ShortTorusSegment basis)
    (r : unitInterval) :
    torusSegmentPath basis (A.mappedShortTorusSegment g P).start
        (A.mappedShortTorusSegment g P).finish r =
      A.smulHomeomorph g (torusSegmentPath basis P.start P.finish r) := by
  let t := (QuotientAddGroup.mk_surjective (A.translation g)).choose
  have ht : (t : Torus basis) = A.translation g :=
    (QuotientAddGroup.mk_surjective _).choose_spec
  change ((Path.segment (A.linear g P.start + t) (A.linear g P.finish + t) r : Plane) :
      Torus basis) = A.smulHomeomorph g ((Path.segment P.start P.finish r : Plane) : Torus basis)
  rw [A.smul_homeomorph_lift g t ht]
  apply congrArg (fun x : Plane => (x : Torus basis))
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module', map_add, map_smul, map_sub]
  rw [show A.linear g P.finish + t - (A.linear g P.start + t) =
      A.linear g P.finish - A.linear g P.start by abel]
  abel

/-- The affine action carries the whole closed carrier of a short segment to
the closed carrier of its chosen affine lift. -/
theorem carrier_mappedShortTorusSegment (g : G) (P : ShortTorusSegment basis) :
    (A.mappedShortTorusSegment g P).carrier =
      (A.smulHomeomorph g) '' P.carrier := by
  change Set.range (torusSegmentPath basis (A.mappedShortTorusSegment g P).start
      (A.mappedShortTorusSegment g P).finish) =
    (A.smulHomeomorph g) '' Set.range (torusSegmentPath basis P.start P.finish)
  rw [← Set.range_comp]
  exact congrArg Set.range (funext (A.torusSegmentPath_mappedShortTorusSegment g P))

/-- Pairwise intersection parameters are unchanged when both short segments
are transported by the same affine torus action. -/
theorem shortTorusSegmentIntersectionParameters_mapped (g : G)
    (P Q : ShortTorusSegment basis) :
    shortTorusSegmentIntersectionParameters (A.mappedShortTorusSegment g P)
        (A.mappedShortTorusSegment g Q) =
      shortTorusSegmentIntersectionParameters P Q := by
  ext r
  change torusSegmentPath basis (A.mappedShortTorusSegment g P).start
      (A.mappedShortTorusSegment g P).finish r ∈
        (A.mappedShortTorusSegment g Q).carrier ↔
    torusSegmentPath basis P.start P.finish r ∈ Q.carrier
  rw [A.torusSegmentPath_mappedShortTorusSegment,
    A.carrier_mappedShortTorusSegment]
  constructor
  · rintro ⟨q, hq, hEq⟩
    have hrq := (A.smulHomeomorph g).injective hEq
    simpa [hrq] using hq
  · intro hr
    exact ⟨torusSegmentPath basis P.start P.finish r, hr, rfl⟩

/-- Transport a subdivision by retaining exactly the same ordered parameter
sequence on the affine image segment. -/
noncomputable def mappedSubdivision (g : G) (P : ShortTorusSegment basis)
    (D : P.Subdivision) : (A.mappedShortTorusSegment g P).Subdivision :=
  ⟨D.pieceCount, D.pieceCount_pos, D.parameter, D.parameter_zero, D.parameter_last⟩

@[simp] theorem mappedSubdivision_parameter (g : G) (P : ShortTorusSegment basis)
    (D : P.Subdivision) (i : Fin (D.pieceCount + 1)) :
    (A.mappedSubdivision g P D).parameter i = D.parameter i :=
  rfl

/-- Relative interiors of subdivision pieces are carried to the corresponding
relative interiors on the affine image segment. -/
theorem pieceInterior_mappedSubdivision (g : G) (P : ShortTorusSegment basis)
    (D : P.Subdivision) (j : Fin D.pieceCount) :
    (A.mappedSubdivision g P D).pieceInterior j =
      (A.smulHomeomorph g) '' D.pieceInterior j := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨torusSegmentPath basis P.start P.finish r, ⟨r, hr, rfl⟩, ?_⟩
    exact (A.torusSegmentPath_mappedShortTorusSegment g P r).symm
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, A.torusSegmentPath_mappedShortTorusSegment g P r⟩

/-- A subdivision which contains all intersection parameters for a pair keeps
that property after the pair and subdivision are transported by the same
affine action. -/
theorem mappedSubdivision_captures_intersections (g : G)
    (P Q : ShortTorusSegment basis) (D : P.Subdivision)
    (hD : ∀ t ∈ shortTorusSegmentIntersectionParameters P Q,
      ∃ i, D.parameter i = t) :
    ∀ t ∈ shortTorusSegmentIntersectionParameters
        (A.mappedShortTorusSegment g P) (A.mappedShortTorusSegment g Q),
      ∃ i, (A.mappedSubdivision g P D).parameter i = t := by
  intro t ht
  rw [A.shortTorusSegmentIntersectionParameters_mapped] at ht
  obtain ⟨i, hi⟩ := hD t ht
  exact ⟨i, hi⟩

end AffineTorusAction

end MinMax.FlatTorus
