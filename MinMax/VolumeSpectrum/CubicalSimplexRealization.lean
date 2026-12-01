import MinMax.VolumeSpectrum.UnitGridComplexSubdivision

/-!
# Cubical realization of finite simplicial parameters

A downward-closed collection of finite supports determines a finite unit-grid
complex on the boundary of the coordinate cube.  Its carrier is the radial
cubical realization of the corresponding abstract simplicial complex.
-/

namespace MinMax

open Set
open scoped BigOperators

namespace CubicalSimplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite support of a coordinate vector. -/
noncomputable def nonzeroSupport (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => x i ≠ 0

omit [DecidableEq ι] in
@[simp] theorem mem_nonzeroSupport {x : ι → ℝ} {i : ι} :
    i ∈ nonzeroSupport x ↔ x i ≠ 0 := by
  simp [nonzeroSupport]

/-- The unit face with active coordinates `A`, coordinates in `B` fixed to
one, and all other coordinates fixed to zero. -/
def simplexFace (A B : Finset ι) : UnitGridFace ι where
  lower i := if i ∈ B then 1 else 0
  active := A

/-- Downward closure of a collection of finite supports. -/
def IsDownwardClosed (K : Set (Finset ι)) : Prop :=
  ∀ ⦃s t : Finset ι⦄, t ⊆ s → s ∈ K → t ∈ K

/-- The finite unit-grid complex formed by the faces `Q(A,B)` with disjoint
active and fixed-one coordinates, nonempty `B`, and allowed possible support
`A ∪ B`. -/
def simplexCubicalComplex (K : Set (Finset ι)) (hK : IsDownwardClosed K) :
    UnitGridComplex ι where
  faces := {f | ∃ A B : Finset ι,
    Disjoint A B ∧ B.Nonempty ∧ A ∪ B ∈ K ∧ f = simplexFace A B}
  finite_faces := by
    apply (Set.finite_range fun p : Finset ι × Finset ι =>
      simplexFace p.1 p.2).subset
    rintro f ⟨A, B, _, _, _, rfl⟩
    exact ⟨(A, B), rfl⟩
  fix_mem := by
    rintro f i ⟨A, B, hAB, hB, hAllowed, rfl⟩ hi upper
    have hiB : i ∉ B := Finset.disjoint_left.mp hAB hi
    cases upper with
    | false =>
        refine ⟨A.erase i, B,
          hAB.mono (Finset.erase_subset _ _) (fun _ h => h), hB,
          hK (Finset.union_subset_union (Finset.erase_subset _ _) (fun _ h => h)) hAllowed,
          ?_⟩
        simp [simplexFace, UnitGridFace.fixCoordinate]
    | true =>
        have hDisjoint : Disjoint (A.erase i) (insert i B) := by
          rw [Finset.disjoint_left]
          intro j hjA hjB
          rw [Finset.mem_insert] at hjB
          rcases hjB with rfl | hjB
          · exact (Finset.mem_erase.mp hjA).1 rfl
          · exact (Finset.disjoint_left.mp hAB (Finset.mem_of_mem_erase hjA)) hjB
        have hUnion : A.erase i ∪ insert i B = A ∪ B := by
          ext j
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro (⟨_, hjA⟩ | rfl | hjB)
            · exact Or.inl hjA
            · exact Or.inl hi
            · exact Or.inr hjB
          · rintro (hjA | hjB)
            · by_cases hji : j = i
              · exact Or.inr (Or.inl hji)
              · exact Or.inl ⟨hji, hjA⟩
            · exact Or.inr (Or.inr hjB)
        refine ⟨A.erase i, insert i B, hDisjoint, ⟨i, Finset.mem_insert_self i B⟩,
          hUnion ▸ hAllowed, ?_⟩
        apply UnitGridFace.ext
        · funext j
          by_cases hji : j = i
          · subst j
            simp [simplexFace, UnitGridFace.fixCoordinate, hiB]
          · simp [simplexFace, UnitGridFace.fixCoordinate, hji]
        · simp [simplexFace, UnitGridFace.fixCoordinate]

/-- The exact boundary-cube carrier of the cubical realization. -/
theorem geometricCarrier_simplexCubicalComplex (K : Set (Finset ι))
    (hK : IsDownwardClosed K) :
    (simplexCubicalComplex K hK).geometricCarrier =
      {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
        (∃ i, x i = 1) ∧ nonzeroSupport x ∈ K} := by
  ext x
  constructor
  · intro hx
    obtain ⟨f, ⟨A, B, hAB, hB, hAllowed, rfl⟩, hxf⟩ :=
      UnitGridComplex.mem_geometricCarrier_iff.mp hx
    have hCoord (i : ι) :
        if i ∈ B then x i = 1
        else if i ∈ A then 0 ≤ x i ∧ x i ≤ 1 else x i = 0 := by
      have hi := hxf i
      by_cases hiB : i ∈ B
      · have hiA : i ∉ A := fun hiA => Finset.disjoint_left.mp hAB hiA hiB
        simp [simplexFace, hiB, hiA] at hi ⊢
        exact le_antisymm hi.2 hi.1
      · by_cases hiA : i ∈ A
        · simpa [simplexFace, hiB, hiA] using hi
        · simp [simplexFace, hiB, hiA] at hi ⊢
          exact le_antisymm hi.2 hi.1
    refine ⟨fun i => ?_, ?_, ?_⟩
    · by_cases hiB : i ∈ B
      · have hci := hCoord i
        simp [hiB] at hci
        rw [hci]
        exact ⟨zero_le_one, le_rfl⟩
      · by_cases hiA : i ∈ A
        · simpa [hiB, hiA] using hCoord i
        · have hci := hCoord i
          simp [hiB, hiA] at hci
          rw [hci]
          exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨i, hiB⟩ := hB
      exact ⟨i, by simpa [hiB] using hCoord i⟩
    · apply hK (s := A ∪ B) (t := nonzeroSupport x) ?_ hAllowed
      intro i hi
      by_contra hiAB
      have hiA : i ∉ A := fun h => hiAB (Finset.mem_union_left B h)
      have hiB : i ∉ B := fun h => hiAB (Finset.mem_union_right A h)
      exact (mem_nonzeroSupport.mp hi) (by simpa [hiA, hiB] using hCoord i)
  · rintro ⟨hBox, ⟨i, hi⟩, hAllowed⟩
    let A := (nonzeroSupport x).erase i
    have hiSupport : i ∈ nonzeroSupport x := mem_nonzeroSupport.mpr (by
      rw [hi]
      exact one_ne_zero)
    have hUnion : A ∪ {i} = nonzeroSupport x := by
      ext j
      simp only [A, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (⟨_, hj⟩ | rfl)
        · exact hj
        · exact hiSupport
      · intro hj
        by_cases hji : j = i
        · exact Or.inr hji
        · exact Or.inl ⟨hji, hj⟩
    apply UnitGridComplex.mem_geometricCarrier_iff.mpr
    refine ⟨simplexFace A {i}, ?_, ?_⟩
    · exact ⟨A, {i}, by simp [A], ⟨i, Finset.mem_singleton_self i⟩,
        hUnion ▸ hAllowed, rfl⟩
    · intro j
      by_cases hji : j = i
      · subst j
        simp [simplexFace, A, hi]
      · by_cases hxj : x j = 0
        · simp [simplexFace, A, hji, hxj]
        · have hjSupport : j ∈ nonzeroSupport x := mem_nonzeroSupport.mpr hxj
          have hjA : j ∈ A := Finset.mem_erase.mpr ⟨hji, hjSupport⟩
          simpa [simplexFace, hji, hjA] using hBox j

/-- Sum of all coordinates of a finite coordinate vector. -/
def coordinateSum (x : ι → ℝ) : ℝ :=
  ∑ i, x i

/-- Maximum of all coordinates of a nonempty finite coordinate vector. -/
noncomputable def coordinateMax [Nonempty ι] (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

/-- The usual nonnegative, sum-one realization with allowed support. -/
def simplexRealization (K : Set (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ coordinateSum x = 1 ∧ nonzeroSupport x ∈ K}

/-- Coordinatewise normalization by the total sum. -/
noncomputable def sumNormalize (x : ι → ℝ) : ι → ℝ :=
  fun i => x i / coordinateSum x

/-- Coordinatewise normalization by the finite maximum. -/
noncomputable def maxNormalize [Nonempty ι] (x : ι → ℝ) : ι → ℝ :=
  fun i => x i / coordinateMax x

omit [DecidableEq ι] in
theorem continuous_coordinateSum : Continuous (coordinateSum : (ι → ℝ) → ℝ) := by
  apply continuous_finsetSum Finset.univ
  intro i _
  exact continuous_apply i

omit [DecidableEq ι] in
theorem continuous_coordinateMax [Nonempty ι] :
    Continuous (coordinateMax : (ι → ℝ) → ℝ) := by
  change Continuous (fun x : ι → ℝ =>
    Finset.univ.sup' Finset.univ_nonempty (fun i => x i))
  convert (Continuous.finset_sup' (L := ℝ) (X := ι → ℝ) (s := Finset.univ)
    (f := fun i x => x i) Finset.univ_nonempty
    (fun i _ => continuous_apply i)) using 1
  funext x
  exact (Finset.sup'_apply Finset.univ_nonempty (fun i (x : ι → ℝ) => x i) x).symm

omit [DecidableEq ι] in
theorem coordinate_le_max [Nonempty ι] (x : ι → ℝ) (i : ι) :
    x i ≤ coordinateMax x :=
  Finset.le_sup' x (Finset.mem_univ i)

omit [DecidableEq ι] in
theorem exists_coordinate_eq_max [Nonempty ι] (x : ι → ℝ) :
    ∃ i, coordinateMax x = x i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨i, hi⟩

omit [DecidableEq ι] in
theorem nonzeroSupport_div (x : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    nonzeroSupport (fun i => x i / c) = nonzeroSupport x := by
  ext i
  simp [hc]

private theorem coordinateSum_pos_of_mem_cubical (K : Set (Finset ι))
    (hK : IsDownwardClosed K)
    (x : (simplexCubicalComplex K hK).geometricCarrier) :
    0 < coordinateSum x.val := by
  have hx := (Set.ext_iff.mp (geometricCarrier_simplexCubicalComplex K hK) x.val).mp
    x.property
  obtain ⟨i, hi⟩ := hx.2.1
  have hOneLe : (1 : ℝ) ≤ coordinateSum x.val := by
    rw [coordinateSum]
    calc
      1 = x.val i := hi.symm
      _ ≤ ∑ j ∈ Finset.univ, x.val j :=
        Finset.single_le_sum (fun j _ => (hx.1 j).1) (Finset.mem_univ i)
      _ = ∑ j, x.val j := by simp
  linarith

omit [DecidableEq ι] in
private theorem coordinateMax_pos_of_mem_simplex [Nonempty ι]
    (K : Set (Finset ι)) (x : simplexRealization K) :
    0 < coordinateMax x.val := by
  have hSumEq : (∑ i, x.val i) = 1 := x.property.2.1
  have hSumNe : (∑ i, x.val i) ≠ 0 := by
    rw [hSumEq]
    exact one_ne_zero
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSumNe
  have hiPos : 0 < x.val i := lt_of_le_of_ne (x.property.1 i) (Ne.symm hi)
  exact hiPos.trans_le (coordinate_le_max x.val i)

/-- Sum normalization sends the cubical carrier to the usual simplex
realization and preserves support. -/
noncomputable def cubicalToSimplex (K : Set (Finset ι)) (hK : IsDownwardClosed K) :
    (simplexCubicalComplex K hK).geometricCarrier → simplexRealization K :=
  fun x => by
    have hx := (Set.ext_iff.mp (geometricCarrier_simplexCubicalComplex K hK) x.val).mp
      x.property
    have hs : 0 < coordinateSum x.val := coordinateSum_pos_of_mem_cubical K hK x
    refine ⟨sumNormalize x.val, ?_, ?_, ?_⟩
    · exact fun i => div_nonneg (hx.1 i).1 hs.le
    · rw [coordinateSum]
      simp only [sumNormalize, div_eq_mul_inv, ← Finset.sum_mul]
      exact div_self hs.ne'
    · change nonzeroSupport (fun i => x.val i / coordinateSum x.val) ∈ K
      rw [nonzeroSupport_div x.val hs.ne']
      exact hx.2.2

@[simp] theorem cubicalToSimplex_apply (K : Set (Finset ι)) (hK : IsDownwardClosed K)
    (x : (simplexCubicalComplex K hK).geometricCarrier) (i : ι) :
    (cubicalToSimplex K hK x).val i = x.val i / coordinateSum x.val :=
  rfl

/-- Maximum rescaling sends the usual simplex realization to the cubical
carrier and preserves support. -/
noncomputable def simplexToCubical [Nonempty ι] (K : Set (Finset ι))
    (hK : IsDownwardClosed K) :
    simplexRealization K → (simplexCubicalComplex K hK).geometricCarrier :=
  fun x => by
    have hm : 0 < coordinateMax x.val := coordinateMax_pos_of_mem_simplex K x
    refine ⟨maxNormalize x.val, ?_⟩
    apply (Set.ext_iff.mp (geometricCarrier_simplexCubicalComplex K hK) _).mpr
    refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · exact div_nonneg (x.property.1 i) hm.le
    · change x.val i / coordinateMax x.val ≤ 1
      rw [div_le_one hm]
      exact coordinate_le_max x.val i
    · obtain ⟨i, hi⟩ := exists_coordinate_eq_max x.val
      refine ⟨i, ?_⟩
      change x.val i / coordinateMax x.val = 1
      rw [← hi, div_self hm.ne']
    · change nonzeroSupport (fun i => x.val i / coordinateMax x.val) ∈ K
      rw [nonzeroSupport_div x.val hm.ne']
      exact x.property.2.2

@[simp] theorem simplexToCubical_apply [Nonempty ι]
    (K : Set (Finset ι)) (hK : IsDownwardClosed K)
    (x : simplexRealization K) (i : ι) :
    (simplexToCubical K hK x).val i = x.val i / coordinateMax x.val :=
  rfl

private theorem coordinateMax_cubicalToSimplex [Nonempty ι]
    (K : Set (Finset ι)) (hK : IsDownwardClosed K)
    (x : (simplexCubicalComplex K hK).geometricCarrier) :
    coordinateMax (cubicalToSimplex K hK x).val =
      1 / coordinateSum x.val := by
  have hx := (Set.ext_iff.mp (geometricCarrier_simplexCubicalComplex K hK) x.val).mp
    x.property
  have hs : 0 < coordinateSum x.val := coordinateSum_pos_of_mem_cubical K hK x
  apply le_antisymm
  · rw [coordinateMax, Finset.sup'_le_iff]
    intro i _
    exact div_le_div_of_nonneg_right (hx.1 i).2 hs.le
  · obtain ⟨i, hi⟩ := hx.2.1
    calc
      1 / coordinateSum x.val = x.val i / coordinateSum x.val := by rw [hi]
      _ ≤ coordinateMax (cubicalToSimplex K hK x).val :=
        coordinate_le_max (cubicalToSimplex K hK x).val i

private theorem simplexToCubical_cubicalToSimplex [Nonempty ι]
    (K : Set (Finset ι)) (hK : IsDownwardClosed K)
    (x : (simplexCubicalComplex K hK).geometricCarrier) :
    simplexToCubical K hK (cubicalToSimplex K hK x) = x := by
  apply Subtype.ext
  funext i
  have hmax := coordinateMax_cubicalToSimplex K hK x
  simp only [simplexToCubical_apply, cubicalToSimplex_apply]
  rw [hmax]
  have hs := (coordinateSum_pos_of_mem_cubical K hK x).ne'
  change (x.val i / coordinateSum x.val) / (1 / coordinateSum x.val) = x.val i
  field_simp

private theorem cubicalToSimplex_simplexToCubical [Nonempty ι]
    (K : Set (Finset ι)) (hK : IsDownwardClosed K)
    (x : simplexRealization K) :
    cubicalToSimplex K hK (simplexToCubical K hK x) = x := by
  apply Subtype.ext
  funext i
  have hm := (coordinateMax_pos_of_mem_simplex K x).ne'
  have hSum : coordinateSum (simplexToCubical K hK x).val =
      1 / coordinateMax x.val := by
    change coordinateSum (maxNormalize x.val) = 1 / coordinateMax x.val
    rw [coordinateSum]
    simp only [maxNormalize, div_eq_mul_inv, ← Finset.sum_mul]
    rw [show (∑ j, x.val j) = 1 from x.property.2.1]
  simp only [cubicalToSimplex_apply, simplexToCubical_apply]
  rw [hSum]
  change (x.val i / coordinateMax x.val) / (1 / coordinateMax x.val) = x.val i
  field_simp

/-- Sum normalization and maximum rescaling are inverse homeomorphisms between
the cubical and simplex realizations. -/
noncomputable def cubicalSimplexHomeomorph [Nonempty ι]
    (K : Set (Finset ι)) (hK : IsDownwardClosed K) :
    (simplexCubicalComplex K hK).geometricCarrier ≃ₜ simplexRealization K := by
  refine Homeomorph.mk
    { toFun := cubicalToSimplex K hK
      invFun := simplexToCubical K hK
      left_inv := simplexToCubical_cubicalToSimplex K hK
      right_inv := cubicalToSimplex_simplexToCubical K hK } ?_ ?_
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_subtype_val).div
      (continuous_coordinateSum.comp continuous_subtype_val)
      (fun x => (coordinateSum_pos_of_mem_cubical K hK x).ne')
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_subtype_val).div
      (continuous_coordinateMax.comp continuous_subtype_val)
      (fun x => (coordinateMax_pos_of_mem_simplex K x).ne')

end CubicalSimplex

end MinMax
