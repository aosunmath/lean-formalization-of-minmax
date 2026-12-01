import MinMax.VolumeSpectrum.CubicalSimplexRealization
import MinMax.VolumeSpectrum.FiniteLevelSetLayers
import MinMax.VolumeSpectrum.ProjectiveChambers
import MinMax.VolumeSpectrum.UnitGridComplexExtension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite signed-simplex realization of projective Fourier parameters

Antipodal orbits of nonempty signed faces are the vertices of a finite
simplicial model.  A collection of orbit vertices is legal when it admits a
coherent chain of oriented representatives.
-/

namespace MinMax.ProjectiveSignedSimplex

open EquivariantSphere Set
open scoped BigOperators NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coordinate together with one of its two signs. -/
abbrev SignedCoordinate (ι : Type*) := ι × Bool

/-- A nonempty set of signed coordinates containing at most one sign over
each underlying coordinate. -/
def IsSignedFace (S : Finset (SignedCoordinate ι)) : Prop :=
  S.Nonempty ∧ ∀ i, ¬ ((i, false) ∈ S ∧ (i, true) ∈ S)

/-- Nonempty faces of the cross-polytope boundary. -/
abbrev SignedFace (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  {S : Finset (SignedCoordinate ι) // IsSignedFace S}

noncomputable instance : Fintype (SignedFace ι) := Fintype.ofFinite _
noncomputable instance : DecidableEq (SignedFace ι) := Classical.decEq _

/-- Reverse every sign in a finite signed set. -/
def oppositeSet (S : Finset (SignedCoordinate ι)) : Finset (SignedCoordinate ι) :=
  S.image fun p => (p.1, !p.2)

omit [Fintype ι] in
@[simp] theorem mem_oppositeSet {S : Finset (SignedCoordinate ι)} {i : ι} {b : Bool} :
    (i, b) ∈ oppositeSet S ↔ (i, !b) ∈ S := by
  classical
  simp only [oppositeSet, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, c⟩, hjc, h⟩
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    subst b
    simpa using hjc
  · intro h
    refine ⟨(i, !b), h, ?_⟩
    simp

omit [Fintype ι] in
@[simp] theorem oppositeSet_nonempty {S : Finset (SignedCoordinate ι)} :
    (oppositeSet S).Nonempty ↔ S.Nonempty := by
  classical
  constructor
  · rintro ⟨⟨i, b⟩, h⟩
    exact ⟨(i, !b), mem_oppositeSet.mp h⟩
  · rintro ⟨⟨i, b⟩, h⟩
    exact ⟨(i, !b), mem_oppositeSet.mpr (by simpa using h)⟩

omit [Fintype ι] in
@[simp] theorem oppositeSet_oppositeSet (S : Finset (SignedCoordinate ι)) :
    oppositeSet (oppositeSet S) = S := by
  classical
  ext p
  rcases p with ⟨i, b⟩
  simp

/-- The antipodal signed face. -/
def opposite (S : SignedFace ι) : SignedFace ι := by
  refine ⟨oppositeSet S.1, oppositeSet_nonempty.mpr S.2.1, ?_⟩
  intro i h
  exact S.2.2 i ⟨mem_oppositeSet.mp h.2, mem_oppositeSet.mp h.1⟩

@[simp] theorem opposite_val (S : SignedFace ι) :
    (opposite S).1 = oppositeSet S.1 := rfl

@[simp] theorem opposite_opposite (S : SignedFace ι) : opposite (opposite S) = S := by
  apply Subtype.ext
  exact oppositeSet_oppositeSet S.1

theorem opposite_ne (S : SignedFace ι) : opposite S ≠ S := by
  intro h
  obtain ⟨⟨i, b⟩, hib⟩ := S.2.1
  have hop : (i, !b) ∈ S.1 := by
    have : (i, b) ∈ (opposite S).1 := h.symm ▸ hib
    exact mem_oppositeSet.mp this
  cases b with
  | false => exact S.2.2 i ⟨hib, by simpa using hop⟩
  | true => exact S.2.2 i ⟨by simpa using hop, hib⟩

/-- The equivalence relation identifying a signed face with its antipode. -/
def orbitSetoid (ι : Type*) [Fintype ι] [DecidableEq ι] : Setoid (SignedFace ι) where
  r S T := S = T ∨ S = opposite T
  iseqv := by
    refine ⟨fun S => Or.inl rfl, ?_, ?_⟩
    · intro S T h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by rw [h, opposite_opposite])
    · intro S T U hST hTU
      rcases hST with rfl | hST
      · exact hTU
      · rcases hTU with rfl | hTU
        · exact Or.inr hST
        · exact Or.inl (hST.trans (by rw [hTU, opposite_opposite]))

/-- Vertices of the projective signed-face complex. -/
abbrev ProjectiveFace (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  Quotient (orbitSetoid ι)

noncomputable instance : Fintype (ProjectiveFace ι) := Fintype.ofFinite _
noncomputable instance : DecidableEq (ProjectiveFace ι) := Classical.decEq _

/-- The antipodal orbit of a signed face. -/
def orbit (S : SignedFace ι) : ProjectiveFace ι := Quotient.mk'' S

@[simp] theorem orbit_opposite (S : SignedFace ι) : orbit (opposite S) = orbit S := by
  exact Quotient.sound (Or.inr rfl)

theorem orbit_eq_iff {S T : SignedFace ι} :
    orbit S = orbit T ↔ S = T ∨ S = opposite T :=
  Quotient.eq''

/-- A support of projective faces is legal when its orbit vertices admit
oriented representatives which form a chain under inclusion. -/
def IsLegalSupport (A : Finset (ProjectiveFace ι)) : Prop :=
  ∃ lift : ProjectiveFace ι → SignedFace ι,
    (∀ q ∈ A, orbit (lift q) = q) ∧
      ∀ q ∈ A, ∀ r ∈ A, (lift q).1 ⊆ (lift r).1 ∨ (lift r).1 ⊆ (lift q).1

/-- The abstract projective signed-face complex. -/
def legalComplex : Set (Finset (ProjectiveFace ι)) :=
  {A | IsLegalSupport A}

theorem legalComplex_downward : CubicalSimplex.IsDownwardClosed (legalComplex (ι := ι)) := by
  intro A B hBA hA
  obtain ⟨lift, horbit, hchain⟩ := hA
  exact ⟨lift, fun q hq => horbit q (hBA hq), fun q hq r hr =>
    hchain q (hBA hq) r (hBA hr)⟩

theorem signedFace_not_mem_flip (S : SignedFace ι) (p : SignedCoordinate ι) :
    ¬ (p ∈ S.1 ∧ (p.1, !p.2) ∈ S.1) := by
  rcases p with ⟨i, b⟩
  cases b
  · exact S.2.2 i
  · intro h
    exact S.2.2 i ⟨by simpa using h.2, h.1⟩

theorem not_comparable_with_face_and_opposite (S T : SignedFace ι)
    (hST : S.1 ⊆ T.1 ∨ T.1 ⊆ S.1)
    (hSnegT : S.1 ⊆ (opposite T).1 ∨ (opposite T).1 ⊆ S.1) : False := by
  rcases hST with hST | hTS <;> rcases hSnegT with hSnegT | hnegTS
  · obtain ⟨p, hp⟩ := S.2.1
    exact signedFace_not_mem_flip T p ⟨hST hp, mem_oppositeSet.mp (hSnegT hp)⟩
  · obtain ⟨p, hp⟩ := T.2.1
    have hop : (p.1, !p.2) ∈ (opposite T).1 := mem_oppositeSet.mpr (by simpa using hp)
    exact signedFace_not_mem_flip T p ⟨hp, hST (hnegTS hop)⟩
  · obtain ⟨p, hp⟩ := T.2.1
    exact signedFace_not_mem_flip T p ⟨hp, mem_oppositeSet.mp (hSnegT (hTS hp))⟩
  · obtain ⟨p, hp⟩ := T.2.1
    have hop : (p.1, !p.2) ∈ (opposite T).1 := mem_oppositeSet.mpr (by simpa using hp)
    exact signedFace_not_mem_flip S p ⟨hTS hp, hnegTS hop⟩

/-- Coherent orientations of a nonempty projective face chain are unique up
to one simultaneous reversal. -/
theorem coherent_lifts_eq_or_opposite {A : Finset (ProjectiveFace ι)}
    (hA : A.Nonempty) {L M : ProjectiveFace ι → SignedFace ι}
    (hLorbit : ∀ q ∈ A, orbit (L q) = q)
    (hMorbit : ∀ q ∈ A, orbit (M q) = q)
    (hLchain : ∀ q ∈ A, ∀ r ∈ A, (L q).1 ⊆ (L r).1 ∨ (L r).1 ⊆ (L q).1)
    (hMchain : ∀ q ∈ A, ∀ r ∈ A, (M q).1 ⊆ (M r).1 ∨ (M r).1 ⊆ (M q).1) :
    (∀ q ∈ A, L q = M q) ∨ (∀ q ∈ A, L q = opposite (M q)) := by
  classical
  obtain ⟨q0, hq0⟩ := hA
  have horbit (q : ProjectiveFace ι) (hq : q ∈ A) :
      L q = M q ∨ L q = opposite (M q) :=
    orbit_eq_iff.mp ((hLorbit q hq).trans (hMorbit q hq).symm)
  have same_of_base {N : ProjectiveFace ι → SignedFace ι}
      (hNorbit : ∀ q ∈ A, orbit (N q) = q)
      (hNchain : ∀ q ∈ A, ∀ r ∈ A,
        (N q).1 ⊆ (N r).1 ∨ (N r).1 ⊆ (N q).1)
      (hbase : L q0 = N q0) : ∀ q ∈ A, L q = N q := by
    intro q hq
    rcases orbit_eq_iff.mp ((hLorbit q hq).trans (hNorbit q hq).symm) with heq | hopp
    · exact heq
    · exfalso
      apply not_comparable_with_face_and_opposite (L q0) (L q)
        (hLchain q0 hq0 q hq)
      simpa only [hbase, hopp, opposite_opposite] using hNchain q0 hq0 q hq
  rcases horbit q0 hq0 with hsame | hopp
  · exact Or.inl (same_of_base hMorbit hMchain hsame)
  · right
    let N : ProjectiveFace ι → SignedFace ι := fun q => opposite (M q)
    have hNorbit : ∀ q ∈ A, orbit (N q) = q := by
      intro q hq
      exact (orbit_opposite (M q)).trans (hMorbit q hq)
    have hNchain : ∀ q ∈ A, ∀ r ∈ A,
        (N q).1 ⊆ (N r).1 ∨ (N r).1 ⊆ (N q).1 := by
      intro q hq r hr
      rcases hMchain q hq r hr with h | h
      · left
        intro p hp
        change p ∈ (opposite (M q)).1 at hp
        change p ∈ (opposite (M r)).1
        exact mem_oppositeSet.mpr (h (mem_oppositeSet.mp hp))
      · right
        intro p hp
        change p ∈ (opposite (M r)).1 at hp
        change p ∈ (opposite (M q)).1
        exact mem_oppositeSet.mpr (h (mem_oppositeSet.mp hp))
    exact same_of_base hNorbit hNchain hopp

noncomputable instance [Nonempty ι] : Nonempty (ProjectiveFace ι) := by
  classical
  let i : ι := Classical.choice inferInstance
  let S : SignedFace ι := ⟨{(i, false)}, by simp [IsSignedFace]⟩
  exact ⟨orbit S⟩

/-- Positive and negative coordinate heights, placed on the two signed copies
of the coordinate set. -/
noncomputable def signedHeight (x : ι → ℝ) : SignedCoordinate ι → ℝ≥0
  | (i, false) => Real.toNNReal (x i)
  | (i, true) => Real.toNNReal (-x i)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem signedHeight_false (x : ι → ℝ) (i : ι) :
    signedHeight x (i, false) = Real.toNNReal (x i) := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem signedHeight_true (x : ι → ℝ) (i : ι) :
    signedHeight x (i, true) = Real.toNNReal (-x i) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem not_both_signedHeight_pos (x : ι → ℝ) (i : ι) :
    ¬ (0 < signedHeight x (i, false) ∧ 0 < signedHeight x (i, true)) := by
  rintro ⟨hpos, hneg⟩
  have hxpos : 0 < x i := Real.toNNReal_pos.mp hpos
  have hxneg : 0 < -x i := Real.toNNReal_pos.mp hneg
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_signedHeight : Continuous (signedHeight : (ι → ℝ) → SignedCoordinate ι → ℝ≥0) := by
  apply continuous_pi
  rintro ⟨i, b⟩
  cases b
  · exact continuous_real_toNNReal.comp (continuous_apply i)
  · exact continuous_real_toNNReal.comp (continuous_neg.comp (continuous_apply i))

/-- The total unsigned coordinate height. -/
def l1Height (x : ι → ℝ) : ℝ := ∑ i, |x i|

omit [DecidableEq ι] in
theorem continuous_l1Height : Continuous (l1Height : (ι → ℝ) → ℝ) := by
  apply continuous_finsetSum Finset.univ
  intro i _
  exact (continuous_apply i).abs

omit [DecidableEq ι] in
theorem l1Height_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < l1Height x := by
  have hex : ∃ i, x i ≠ 0 := by
    by_contra h
    apply hx
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  calc
    0 < |x i| := abs_pos.mpr hi
    _ ≤ ∑ j ∈ Finset.univ, |x j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    _ = l1Height x := by simp [l1Height]

omit [DecidableEq ι] in
theorem sum_signedHeight (x : ι → ℝ) :
    ∑ p : SignedCoordinate ι, (signedHeight x p : ℝ) = l1Height x := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [signedHeight_false, signedHeight_true, Real.coe_toNNReal']
  rcases le_total 0 (x i) with hi | hi
  · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), zero_add, abs_of_nonneg hi]
  · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), add_zero, abs_of_nonpos hi]

/-- A subset which is not a signed cross-polytope face has zero layer length
for the positive/negative height vector. -/
theorem layerLength_eq_zero_of_not_signedFace (x : ι → ℝ)
    (S : Finset (SignedCoordinate ι)) (hS : ¬ IsSignedFace S) :
    FiniteLevelSetLayers.length (signedHeight x) S = 0 := by
  classical
  by_cases hne : S.Nonempty
  · have hbad : ¬ ∀ i, ¬ ((i, false) ∈ S ∧ (i, true) ∈ S) :=
      fun h => hS ⟨hne, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    have hiboth : (i, false) ∈ S ∧ (i, true) ∈ S := not_not.mp hi
    by_contra hlen
    have hpos : 0 < FiniteLevelSetLayers.length (signedHeight x) S :=
      lt_of_le_of_ne (FiniteLevelSetLayers.length_nonneg _ _) (Ne.symm hlen)
    obtain ⟨t, ht⟩ := FiniteLevelSetLayers.interval_nonempty_of_length_pos _ hpos
    obtain ⟨ht0, heq⟩ := (FiniteLevelSetLayers.mem_interval_iff _ hne).mp ht
    have hfalse : t < (signedHeight x (i, false) : ℝ) := by
      have : (i, false) ∈ FiniteLevelSetLayers.levelSet (signedHeight x) t :=
        heq.symm ▸ hiboth.1
      simpa [FiniteLevelSetLayers.levelSet] using this
    have htrue : t < (signedHeight x (i, true) : ℝ) := by
      have : (i, true) ∈ FiniteLevelSetLayers.levelSet (signedHeight x) t :=
        heq.symm ▸ hiboth.2
      simpa [FiniteLevelSetLayers.levelSet] using this
    apply not_both_signedHeight_pos x i
    exact ⟨NNReal.coe_pos.mp (ht0.trans_lt hfalse),
      NNReal.coe_pos.mp (ht0.trans_lt htrue)⟩
  · simp [FiniteLevelSetLayers.length, hne]

/-- The cardinality-weighted layer mass of a finite signed set. -/
noncomputable def faceMass (x : ι → ℝ) (S : Finset (SignedCoordinate ι)) : ℝ :=
  (S.card : ℝ) * FiniteLevelSetLayers.length (signedHeight x) S

/-- The total layer mass carried by one antipodal orbit of signed faces. -/
noncomputable def orbitMass (x : ι → ℝ) (q : ProjectiveFace ι) : ℝ :=
  by
    classical
    exact ∑ S : Finset (SignedCoordinate ι),
      if hS : IsSignedFace S then if orbit ⟨S, hS⟩ = q then faceMass x S else 0 else 0

theorem faceMass_nonneg (x : ι → ℝ) (S : Finset (SignedCoordinate ι)) :
    0 ≤ faceMass x S :=
  mul_nonneg (Nat.cast_nonneg _) (FiniteLevelSetLayers.length_nonneg _ _)

theorem orbitMass_nonneg (x : ι → ℝ) (q : ProjectiveFace ι) : 0 ≤ orbitMass x q := by
  classical
  apply Finset.sum_nonneg
  intro S _
  split <;> rename_i hS
  · split <;> simp_all [faceMass_nonneg]
  · simp

/-- The orbit masses sum to the unsigned coordinate height. -/
theorem sum_orbitMass (x : ι → ℝ) :
    ∑ q : ProjectiveFace ι, orbitMass x q = l1Height x := by
  classical
  calc
    ∑ q : ProjectiveFace ι, orbitMass x q =
        ∑ S : Finset (SignedCoordinate ι), if hS : IsSignedFace S then faceMass x S else 0 := by
      simp only [orbitMass]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hS : IsSignedFace S
      · simp [hS]
      · simp [hS]
    _ = ∑ S : Finset (SignedCoordinate ι), faceMass x S := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hS : IsSignedFace S
      · simp [hS]
      · simp [hS, faceMass, layerLength_eq_zero_of_not_signedFace x S hS]
    _ = ∑ p : SignedCoordinate ι, (signedHeight x p : ℝ) :=
      FiniteLevelSetLayers.sum_card_mul_length (signedHeight x)
    _ = l1Height x := sum_signedHeight x

theorem exists_face_of_orbitMass_pos (x : ι → ℝ) {q : ProjectiveFace ι}
    (hq : 0 < orbitMass x q) :
    ∃ S : SignedFace ι, orbit S = q ∧
      0 < FiniteLevelSetLayers.length (signedHeight x) S.1 := by
  classical
  have hnonneg : ∀ S ∈ (Finset.univ : Finset (Finset (SignedCoordinate ι))),
      0 ≤ if hS : IsSignedFace S then
        if orbit ⟨S, hS⟩ = q then faceMass x S else 0 else 0 := by
    intro S _
    split <;> rename_i hS
    · split <;> simp_all [faceMass_nonneg]
    · simp
  have hsum : 0 < ∑ S : Finset (SignedCoordinate ι),
      if hS : IsSignedFace S then
        if orbit ⟨S, hS⟩ = q then faceMass x S else 0 else 0 := by
    simpa [orbitMass] using hq
  obtain ⟨S, _, hSpos⟩ := (Finset.sum_pos_iff_of_nonneg hnonneg).mp hsum
  by_cases hS : IsSignedFace S
  · by_cases horbit : orbit (⟨S, hS⟩ : SignedFace ι) = q
    · have hmass : 0 < faceMass x S := by simpa [hS, horbit] using hSpos
      have hcard : 0 < (S.card : ℝ) := by exact_mod_cast hS.1.card_pos
      refine ⟨⟨S, hS⟩, horbit, ?_⟩
      have hlen := FiniteLevelSetLayers.length_nonneg (signedHeight x) S
      simp only [faceMass] at hmass
      nlinarith
    · simp [hS, horbit] at hSpos
  · simp [hS] at hSpos

/-- Normalized projective barycentric coordinates of a nonzero vector. -/
noncomputable def projectiveWeights (x : ι → ℝ) (q : ProjectiveFace ι) : ℝ :=
  orbitMass x q / l1Height x

theorem projectiveWeights_nonneg (x : ι → ℝ) (q : ProjectiveFace ι) :
    0 ≤ projectiveWeights x q := by
  by_cases hx : x = 0
  · simp [projectiveWeights, hx, orbitMass, faceMass, l1Height,
      FiniteLevelSetLayers.length]
  · exact div_nonneg (orbitMass_nonneg x q) (l1Height_pos hx).le

theorem sum_projectiveWeights {x : ι → ℝ} (hx : x ≠ 0) :
    ∑ q : ProjectiveFace ι, projectiveWeights x q = 1 := by
  simp only [projectiveWeights, div_eq_mul_inv, ← Finset.sum_mul, sum_orbitMass]
  exact mul_inv_cancel₀ (l1Height_pos hx).ne'

theorem projectiveWeights_support_legal {x : ι → ℝ} (hx : x ≠ 0) :
    IsLegalSupport (CubicalSimplex.nonzeroSupport (projectiveWeights x)) := by
  classical
  have hpos (q : ProjectiveFace ι)
      (hq : q ∈ CubicalSimplex.nonzeroSupport (projectiveWeights x)) :
      0 < orbitMass x q := by
    have hw : projectiveWeights x q ≠ 0 := CubicalSimplex.mem_nonzeroSupport.mp hq
    have hwp : 0 < projectiveWeights x q :=
      lt_of_le_of_ne (projectiveWeights_nonneg x q) (Ne.symm hw)
    rcases (div_pos_iff.mp (by simpa [projectiveWeights] using hwp)) with h | h
    · exact h.1
    · exact (not_lt_of_ge (l1Height_pos hx).le h.2).elim
  let lift (q : ProjectiveFace ι) : SignedFace ι :=
    if hq : 0 < orbitMass x q then Classical.choose (exists_face_of_orbitMass_pos x hq)
    else q.out
  have hlift (q : ProjectiveFace ι) (hq : 0 < orbitMass x q) :
      orbit (lift q) = q ∧ 0 < FiniteLevelSetLayers.length (signedHeight x) (lift q).1 := by
    simpa [lift, hq] using Classical.choose_spec (exists_face_of_orbitMass_pos x hq)
  refine ⟨lift, fun q hq => (hlift q (hpos q hq)).1, ?_⟩
  intro q hq r hr
  exact FiniteLevelSetLayers.subset_or_subset_of_length_pos (signedHeight x)
    (lift q).2.1 (lift r).2.1 (hlift q (hpos q hq)).2 (hlift r (hpos r hr)).2

/-- The signed layer coordinates as a point of the finite legal simplex. -/
noncomputable def projectiveSimplexPoint {x : ι → ℝ} (hx : x ≠ 0) :
    CubicalSimplex.simplexRealization (legalComplex (ι := ι)) :=
  ⟨projectiveWeights x, projectiveWeights_nonneg x, sum_projectiveWeights hx,
    projectiveWeights_support_legal hx⟩

omit [Fintype ι] in
theorem isSignedFace_oppositeSet {S : Finset (SignedCoordinate ι)}
    (hS : IsSignedFace S) : IsSignedFace (oppositeSet S) := by
  refine ⟨oppositeSet_nonempty.mpr hS.1, ?_⟩
  intro i hi
  exact hS.2 i ⟨mem_oppositeSet.mp hi.2, mem_oppositeSet.mp hi.1⟩

omit [Fintype ι] in
theorem isSignedFace_oppositeSet_iff {S : Finset (SignedCoordinate ι)} :
    IsSignedFace (oppositeSet S) ↔ IsSignedFace S := by
  constructor
  · intro h
    simpa only [oppositeSet_oppositeSet] using isSignedFace_oppositeSet h
  · exact isSignedFace_oppositeSet

/-- Reversing every sign is an involutive equivalence on finite signed sets. -/
def oppositeSetEquiv : Finset (SignedCoordinate ι) ≃ Finset (SignedCoordinate ι) where
  toFun := oppositeSet
  invFun := oppositeSet
  left_inv := oppositeSet_oppositeSet
  right_inv := oppositeSet_oppositeSet

omit [Fintype ι] [DecidableEq ι] in
theorem signedHeight_neg (x : ι → ℝ) (p : SignedCoordinate ι) :
    signedHeight (-x) p = signedHeight x (p.1, !p.2) := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [signedHeight]

theorem levelSet_signedHeight_neg (x : ι → ℝ) (t : ℝ) :
    FiniteLevelSetLayers.levelSet (signedHeight (-x)) t =
      oppositeSet (FiniteLevelSetLayers.levelSet (signedHeight x) t) := by
  classical
  ext p
  rcases p with ⟨i, b⟩
  simp only [FiniteLevelSetLayers.levelSet, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_oppositeSet]
  rw [signedHeight_neg]

theorem layerLength_neg (x : ι → ℝ) (S : Finset (SignedCoordinate ι)) :
    FiniteLevelSetLayers.length (signedHeight (-x)) S =
      FiniteLevelSetLayers.length (signedHeight x) (oppositeSet S) := by
  classical
  by_cases hS : S.Nonempty
  · have hop : (oppositeSet S).Nonempty := oppositeSet_nonempty.mpr hS
    have hinterval : FiniteLevelSetLayers.interval (signedHeight (-x)) S =
        FiniteLevelSetLayers.interval (signedHeight x) (oppositeSet S) := by
      ext t
      rw [FiniteLevelSetLayers.mem_interval_iff _ hS,
        FiniteLevelSetLayers.mem_interval_iff _ hop]
      constructor
      · rintro ⟨ht, heq⟩
        refine ⟨ht, ?_⟩
        have := congrArg oppositeSet heq
        simpa only [levelSet_signedHeight_neg, oppositeSet_oppositeSet] using this
      · rintro ⟨ht, heq⟩
        refine ⟨ht, ?_⟩
        rw [levelSet_signedHeight_neg, heq, oppositeSet_oppositeSet]
    have hv := congrArg MeasureTheory.volume hinterval
    simp only [FiniteLevelSetLayers.volume_interval] at hv
    have ht := congrArg ENNReal.toReal hv
    simpa only [ENNReal.toReal_ofReal (FiniteLevelSetLayers.length_nonneg _ _)] using ht
  · have hop : ¬(oppositeSet S).Nonempty := by simpa using hS
    simp [FiniteLevelSetLayers.length, hS, hop]

omit [Fintype ι] in
theorem card_oppositeSet (S : Finset (SignedCoordinate ι)) :
    (oppositeSet S).card = S.card := by
  classical
  rw [oppositeSet, Finset.card_image_iff.mpr]
  intro a _ b _ h
  rcases a with ⟨i, c⟩
  rcases b with ⟨j, d⟩
  simp only [Prod.mk.injEq] at h ⊢
  refine ⟨h.1, ?_⟩
  cases c <;> cases d <;> simp_all

theorem faceMass_neg (x : ι → ℝ) (S : Finset (SignedCoordinate ι)) :
    faceMass (-x) S = faceMass x (oppositeSet S) := by
  simp [faceMass, card_oppositeSet, layerLength_neg]

theorem orbitMass_neg (x : ι → ℝ) (q : ProjectiveFace ι) :
    orbitMass (-x) q = orbitMass x q := by
  classical
  simp only [orbitMass]
  rw [← (oppositeSetEquiv (ι := ι)).sum_comp (fun S =>
    if hS : IsSignedFace S then if orbit ⟨S, hS⟩ = q then faceMass x S else 0 else 0)]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : IsSignedFace S
  · have hop : IsSignedFace (oppositeSet S) := isSignedFace_oppositeSet hS
    have horbit : orbit (⟨oppositeSet S, hop⟩ : SignedFace ι) = orbit ⟨S, hS⟩ := by
      change orbit (opposite (⟨S, hS⟩ : SignedFace ι)) = orbit ⟨S, hS⟩
      exact orbit_opposite _
    simp [oppositeSetEquiv, hS, hop, horbit, faceMass_neg]
  · have hop : ¬ IsSignedFace (oppositeSet S) := by
      simpa only [isSignedFace_oppositeSet_iff] using hS
    simp [oppositeSetEquiv, hS, hop]

omit [DecidableEq ι] in
theorem l1Height_neg (x : ι → ℝ) : l1Height (-x) = l1Height x := by
  simp [l1Height]

theorem projectiveWeights_neg (x : ι → ℝ) : projectiveWeights (-x) = projectiveWeights x := by
  funext q
  simp [projectiveWeights, orbitMass_neg, l1Height_neg]

theorem continuous_faceMass (S : Finset (SignedCoordinate ι)) :
    Continuous fun x : ι → ℝ => faceMass x S := by
  exact continuous_const.mul
    (FiniteLevelSetLayers.continuous_length S |>.comp continuous_signedHeight)

theorem continuous_orbitMass (q : ProjectiveFace ι) :
    Continuous fun x : ι → ℝ => orbitMass x q := by
  classical
  simp only [orbitMass]
  apply continuous_finsetSum Finset.univ
  intro S _
  by_cases hS : IsSignedFace S
  · by_cases hq : orbit (⟨S, hS⟩ : SignedFace ι) = q
    · simpa [hS, hq] using continuous_faceMass S
    · simp only [hS, dite_true, hq, ite_false]
      exact continuous_const
  · simp only [hS, dite_false]
    exact continuous_const

/-- The normalized weights vary continuously on the space of nonzero vectors. -/
theorem continuous_projectiveWeights_nonzero :
    Continuous fun x : {x : ι → ℝ // x ≠ 0} => projectiveWeights x.1 := by
  apply continuous_pi
  intro q
  exact ((continuous_orbitMass q).comp continuous_subtype_val).div
    (continuous_l1Height.comp continuous_subtype_val)
    (fun x => (l1Height_pos x.2).ne')

/-- The signed layer construction as a continuous map on nonzero vectors. -/
noncomputable def nonzeroProjectiveSimplexMap :
    {x : ι → ℝ // x ≠ 0} →
      CubicalSimplex.simplexRealization (legalComplex (ι := ι)) :=
  fun x => projectiveSimplexPoint x.2

theorem continuous_nonzeroProjectiveSimplexMap :
    Continuous (nonzeroProjectiveSimplexMap (ι := ι)) := by
  apply Continuous.subtype_mk
  exact continuous_projectiveWeights_nonzero

/-- The Euclidean Fourier parameter space with `n + 1` coordinates. -/
abbrev FourierParameterSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- Regard a point of the Euclidean unit sphere as a nonzero coordinate
function. -/
noncomputable def sphereNonzeroFunction {n : ℕ} :
    UnitSphere (FourierParameterSpace n) → {x : Fin (n + 1) → ℝ // x ≠ 0} :=
  fun v => ⟨fun i => v.1 i, by
    intro h
    have hv : v.1 = 0 := by
      ext i
      exact congrFun h i
    have := v.2
    rw [hv, norm_zero] at this
    exact zero_ne_one this⟩

theorem continuous_sphereNonzeroFunction {n : ℕ} :
    Continuous (sphereNonzeroFunction (n := n)) := by
  apply Continuous.subtype_mk
  exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous.comp
    continuous_subtype_val

/-- The signed layer map on the Fourier unit sphere. -/
noncomputable def projectiveSphereMap {n : ℕ} :
    UnitSphere (FourierParameterSpace n) →
      CubicalSimplex.simplexRealization (legalComplex (ι := Fin (n + 1))) :=
  nonzeroProjectiveSimplexMap ∘ sphereNonzeroFunction

theorem continuous_projectiveSphereMap {n : ℕ} :
    Continuous (projectiveSphereMap (n := n)) :=
  continuous_nonzeroProjectiveSimplexMap.comp continuous_sphereNonzeroFunction

theorem projectiveSphereMap_antipode {n : ℕ} (v : UnitSphere (FourierParameterSpace n)) :
    projectiveSphereMap (antipode v) = projectiveSphereMap v := by
  apply Subtype.ext
  change projectiveWeights (fun i => (-v.1) i) = projectiveWeights (fun i => v.1 i)
  simp only [PiLp.neg_apply]
  change projectiveWeights (-(fun i => v.1 i)) = projectiveWeights (fun i => v.1 i)
  exact projectiveWeights_neg (fun i => v.1 i)

/-- The continuous signed-simplex coordinate map on the antipodal quotient. -/
noncomputable def projectiveSimplexMap (n : ℕ) :
    AntipodalQuotient (FourierParameterSpace n) →
      CubicalSimplex.simplexRealization (legalComplex (ι := Fin (n + 1))) :=
  Quotient.lift projectiveSphereMap fun v w h => by
    rcases h with rfl | h
    · rfl
    · rw [h]
      exact projectiveSphereMap_antipode w

theorem continuous_projectiveSimplexMap (n : ℕ) :
    Continuous (projectiveSimplexMap n) := by
  apply Continuous.quotient_lift continuous_projectiveSphereMap

section Reconstruction

variable (y : CubicalSimplex.simplexRealization (legalComplex (ι := ι)))

/-- A coherent oriented lift of the nonzero support of a legal simplex point. -/
noncomputable def supportLift : ProjectiveFace ι → SignedFace ι :=
  Classical.choose y.2.2.2

theorem supportLift_orbit {q : ProjectiveFace ι}
    (hq : q ∈ CubicalSimplex.nonzeroSupport y.1) : orbit (supportLift y q) = q :=
  (Classical.choose_spec y.2.2.2).1 q hq

theorem supportLift_chain {q r : ProjectiveFace ι}
    (hq : q ∈ CubicalSimplex.nonzeroSupport y.1)
    (hr : r ∈ CubicalSimplex.nonzeroSupport y.1) :
    (supportLift y q).1 ⊆ (supportLift y r).1 ∨
      (supportLift y r).1 ⊆ (supportLift y q).1 :=
  (Classical.choose_spec y.2.2.2).2 q hq r hr

theorem supportLift_injOn :
    Set.InjOn (supportLift y) (CubicalSimplex.nonzeroSupport y.1 : Set (ProjectiveFace ι)) := by
  intro q hq r hr heq
  rw [← supportLift_orbit y hq, ← supportLift_orbit y hr, heq]

/-- The finite chain of oriented faces supporting a legal simplex point. -/
noncomputable def liftedSupport : Finset (Finset (SignedCoordinate ι)) :=
  (CubicalSimplex.nonzeroSupport y.1).image fun q => (supportLift y q).1

theorem liftedSupport_chain {S T : Finset (SignedCoordinate ι)}
    (hS : S ∈ liftedSupport y) (hT : T ∈ liftedSupport y) : S ⊆ T ∨ T ⊆ S := by
  classical
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hT
  exact supportLift_chain y hq hr

theorem liftedSupport_nonempty_faces {S : Finset (SignedCoordinate ι)}
    (hS : S ∈ liftedSupport y) : S.Nonempty := by
  classical
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hS
  exact (supportLift y q).2.1

/-- The gap assigned to an oriented face: its projective barycentric weight
divided by the number of signed coordinates in the face. -/
noncomputable def chainWeight (S : Finset (SignedCoordinate ι)) : ℝ≥0 :=
  by
    classical
    exact if hS : IsSignedFace S then
      Real.toNNReal (y.1 (orbit ⟨S, hS⟩) / S.card)
    else 0

theorem chainWeight_supportLift {q : ProjectiveFace ι}
    (hq : q ∈ CubicalSimplex.nonzeroSupport y.1) :
    (chainWeight y (supportLift y q).1 : ℝ) =
      y.1 q / (supportLift y q).1.card := by
  classical
  have hface := (supportLift y q).2
  have hcard : 0 ≤ ((supportLift y q).1.card : ℝ) := Nat.cast_nonneg _
  rw [chainWeight, dite_eq_left hface, Real.coe_toNNReal]
  · rw [supportLift_orbit y hq]
  · exact div_nonneg (y.2.1 _) hcard

/-- Heights reconstructed from the divided weights on the coherent face chain. -/
noncomputable def reconstructedHeight (p : SignedCoordinate ι) : ℝ≥0 :=
  ∑ S ∈ (liftedSupport y).filter (p ∈ ·), chainWeight y S

theorem reconstructedHeight_eq_sum_supportLift (p : SignedCoordinate ι) :
    (reconstructedHeight y p : ℝ) =
      ∑ q ∈ (CubicalSimplex.nonzeroSupport y.1).filter
        (fun q => p ∈ (supportLift y q).1),
        y.1 q / (supportLift y q).1.card := by
  classical
  let A := (CubicalSimplex.nonzeroSupport y.1).filter
    (fun q => p ∈ (supportLift y q).1)
  let B := (liftedSupport y).filter (p ∈ ·)
  have hsum : ∑ q ∈ A, y.1 q / (supportLift y q).1.card =
      ∑ S ∈ B, (chainWeight y S : ℝ) := by
    apply Finset.sum_bij (fun q _ => (supportLift y q).1)
    · intro q hq
      obtain ⟨hqA, hp⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q, hqA, rfl⟩, hp⟩
    · intro q hq r hr heq
      apply supportLift_injOn y (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hr).1
      exact Subtype.ext heq
    · intro S hS
      obtain ⟨hSB, hp⟩ := Finset.mem_filter.mp hS
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hSB
      refine ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩, heq⟩
      simpa [heq] using hp
    · intro q hq
      exact (chainWeight_supportLift y (Finset.mem_filter.mp hq).1).symm
  simpa [reconstructedHeight, A, B] using hsum.symm

theorem length_reconstructedHeight (S : Finset (SignedCoordinate ι)) :
    FiniteLevelSetLayers.length (reconstructedHeight y) S =
      if S ∈ liftedSupport y then (chainWeight y S : ℝ) else 0 := by
  change FiniteLevelSetLayers.length
    (fun p => ∑ T ∈ (liftedSupport y).filter (p ∈ ·), chainWeight y T) S = _
  exact FiniteLevelSetLayers.length_of_chain_weights (liftedSupport y)
    (fun hS hT => liftedSupport_chain y hS hT)
    (fun T hT => liftedSupport_nonempty_faces y hT) (chainWeight y) S

theorem liftedSupport_signedFace {S : Finset (SignedCoordinate ι)}
    (hS : S ∈ liftedSupport y) : IsSignedFace S := by
  classical
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hS
  exact (supportLift y q).2

theorem not_both_reconstructedHeight_pos (i : ι) :
    ¬ (0 < reconstructedHeight y (i, false) ∧
      0 < reconstructedHeight y (i, true)) := by
  classical
  rintro ⟨hfalse, htrue⟩
  rw [reconstructedHeight, Finset.sum_pos_iff] at hfalse htrue
  obtain ⟨S, hS, hSw⟩ := hfalse
  obtain ⟨T, hT, hTw⟩ := htrue
  obtain ⟨hSF, hiS⟩ := Finset.mem_filter.mp hS
  obtain ⟨hTF, hiT⟩ := Finset.mem_filter.mp hT
  rcases liftedSupport_chain y hSF hTF with hST | hTS
  · exact (liftedSupport_signedFace y hTF).2 i ⟨hST hiS, hiT⟩
  · exact (liftedSupport_signedFace y hSF).2 i ⟨hiS, hTS hiT⟩

/-- The real coordinate vector obtained by subtracting the negative height
from the positive height at every coordinate. -/
noncomputable def reconstructedVector (i : ι) : ℝ :=
  (reconstructedHeight y (i, false) : ℝ) - (reconstructedHeight y (i, true) : ℝ)

theorem signedHeight_reconstructedVector :
    signedHeight (reconstructedVector y) = reconstructedHeight y := by
  funext p
  rcases p with ⟨i, b⟩
  have hcompat := not_both_reconstructedHeight_pos y i
  rcases eq_zero_or_pos (reconstructedHeight y (i, false)) with hf | hf
  · cases b
    · simp [signedHeight, reconstructedVector, hf]
    · simp [signedHeight, reconstructedVector, hf]
  · have ht : reconstructedHeight y (i, true) = 0 := by
      by_contra ht
      exact hcompat ⟨hf, (pos_iff_ne_zero.mpr ht)⟩
    cases b
    · simp [signedHeight, reconstructedVector, ht, Real.toNNReal_of_nonneg]
    · simp [signedHeight, reconstructedVector, ht]

theorem reconstructedVector_ne_zero : reconstructedVector y ≠ 0 := by
  classical
  have hsum : ∑ q, y.1 q = 1 := y.2.2.1
  have hsumne : (∑ q, y.1 q) ≠ 0 := by rw [hsum]; exact one_ne_zero
  obtain ⟨q, _, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumne
  have hqpos : 0 < y.1 q := lt_of_le_of_ne (y.2.1 q) (Ne.symm hqne)
  have hq : q ∈ CubicalSimplex.nonzeroSupport y.1 :=
    CubicalSimplex.mem_nonzeroSupport.mpr hqne
  obtain ⟨p, hp⟩ := (supportLift y q).2.1
  have hface : (supportLift y q).1 ∈ liftedSupport y := by
    exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
  have hweight : 0 < chainWeight y (supportLift y q).1 := by
    rw [← NNReal.coe_pos, chainWeight_supportLift y hq]
    exact div_pos hqpos (by exact_mod_cast (supportLift y q).2.1.card_pos)
  have hheight : 0 < reconstructedHeight y p := by
    rw [reconstructedHeight, Finset.sum_pos_iff]
    exact ⟨(supportLift y q).1, Finset.mem_filter.mpr ⟨hface, hp⟩, hweight⟩
  intro hzero
  have hsigned := congrFun (signedHeight_reconstructedVector y) p
  rw [hzero] at hsigned
  have : signedHeight (0 : ι → ℝ) p = 0 := by
    rcases p with ⟨i, b⟩
    cases b <;> simp [signedHeight]
  rw [this] at hsigned
  exact (ne_of_gt hheight) hsigned.symm

theorem faceMass_reconstructed (S : Finset (SignedCoordinate ι)) :
    faceMass (reconstructedVector y) S =
      if hS : S ∈ liftedSupport y then
        y.1 (orbit ⟨S, liftedSupport_signedFace y hS⟩)
      else 0 := by
  classical
  rw [faceMass, signedHeight_reconstructedVector y, length_reconstructedHeight y S]
  by_cases hS : S ∈ liftedSupport y
  · simp only [hS, ite_eq_left, dite_eq_left]
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hS
    subst S
    rw [chainWeight_supportLift y hq, supportLift_orbit y hq]
    have hcard : ((supportLift y q).1.card : ℝ) ≠ 0 := by
      exact_mod_cast (supportLift y q).2.1.card_ne_zero
    field_simp
  · simp [hS]

theorem eq_supportLift_of_mem_liftedSupport {S : Finset (SignedCoordinate ι)}
    (hS : S ∈ liftedSupport y) {q : ProjectiveFace ι}
    (horbit : orbit ⟨S, liftedSupport_signedFace y hS⟩ = q) :
    q ∈ CubicalSimplex.nonzeroSupport y.1 ∧ S = (supportLift y q).1 := by
  classical
  obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hS
  have hrq : r = q := by
    rw [← supportLift_orbit y hr]
    subst S
    exact horbit
  subst r
  exact ⟨hr, heq.symm⟩

theorem orbitMass_reconstructed (q : ProjectiveFace ι) :
    orbitMass (reconstructedVector y) q = y.1 q := by
  classical
  by_cases hq : q ∈ CubicalSimplex.nonzeroSupport y.1
  · let S0 := (supportLift y q).1
    have hS0 : S0 ∈ liftedSupport y :=
      Finset.mem_image.mpr ⟨q, hq, rfl⟩
    have hface0 : IsSignedFace S0 := liftedSupport_signedFace y hS0
    rw [orbitMass, Finset.sum_eq_single S0]
    · simp only [hface0, dite_true]
      have horbit0 : orbit (⟨S0, hface0⟩ : SignedFace ι) = q := by
        simpa [S0] using supportLift_orbit y hq
      rw [ite_eq_left horbit0, faceMass_reconstructed y S0, dite_eq_left hS0]
      exact congrArg y.1 horbit0
    · intro S _ hne
      by_cases hface : IsSignedFace S
      · simp only [hface, dite_true]
        by_cases horbit : orbit (⟨S, hface⟩ : SignedFace ι) = q
        · rw [ite_eq_left horbit, faceMass_reconstructed y S]
          by_cases hS : S ∈ liftedSupport y
          · have heq := (eq_supportLift_of_mem_liftedSupport y hS horbit).2
            exact (hne (heq.trans (by rfl))).elim
          · simp [hS]
        · simp [horbit]
      · simp [hface]
    · intro hnot
      exact (hnot (Finset.mem_univ S0)).elim
  · have hyq : y.1 q = 0 := by
      exact not_ne_iff.mp (fun hne => hq (CubicalSimplex.mem_nonzeroSupport.mpr hne))
    rw [hyq]
    apply Finset.sum_eq_zero
    intro S _
    by_cases hface : IsSignedFace S
    · simp only [hface, dite_true]
      by_cases horbit : orbit (⟨S, hface⟩ : SignedFace ι) = q
      · rw [ite_eq_left horbit, faceMass_reconstructed y S]
        by_cases hS : S ∈ liftedSupport y
        · exact (hq (eq_supportLift_of_mem_liftedSupport y hS horbit).1).elim
        · simp [hS]
      · simp [horbit]
    · simp [hface]

theorem l1Height_reconstructed : l1Height (reconstructedVector y) = 1 := by
  rw [← sum_orbitMass (reconstructedVector y)]
  calc
    ∑ q, orbitMass (reconstructedVector y) q = ∑ q, y.1 q := by
      apply Finset.sum_congr rfl
      intro q _
      exact orbitMass_reconstructed y q
    _ = 1 := by simpa [CubicalSimplex.coordinateSum] using y.2.2.1

theorem projectiveWeights_reconstructed :
    projectiveWeights (reconstructedVector y) = y.1 := by
  funext q
  rw [projectiveWeights, orbitMass_reconstructed y q, l1Height_reconstructed y, div_one]

/-- A positive rescaling of the reconstructed coordinate vector. -/
noncomputable def scaledReconstructedVector (c : ℝ≥0) (i : ι) : ℝ :=
  (c : ℝ) * reconstructedVector y i

theorem signedHeight_scaledReconstructedVector (c : ℝ≥0) :
    signedHeight (scaledReconstructedVector y c) =
      fun p => c * reconstructedHeight y p := by
  funext p
  rcases p with ⟨i, b⟩
  cases b
  · change Real.toNNReal ((c : ℝ) * reconstructedVector y i) =
      c * reconstructedHeight y (i, false)
    rw [Real.toNNReal_mul (NNReal.coe_nonneg c)]
    simp only [Real.toNNReal_coe]
    exact congrArg (c * ·) (congrFun (signedHeight_reconstructedVector y) (i, false))
  · change Real.toNNReal (-((c : ℝ) * reconstructedVector y i)) =
      c * reconstructedHeight y (i, true)
    rw [show -((c : ℝ) * reconstructedVector y i) =
      (c : ℝ) * (-reconstructedVector y i) by ring,
      Real.toNNReal_mul (NNReal.coe_nonneg c)]
    simp only [Real.toNNReal_coe]
    exact congrArg (c * ·) (congrFun (signedHeight_reconstructedVector y) (i, true))

theorem length_scaledReconstructedHeight (c : ℝ≥0)
    (S : Finset (SignedCoordinate ι)) :
    FiniteLevelSetLayers.length (fun p => c * reconstructedHeight y p) S =
      if S ∈ liftedSupport y then (c : ℝ) * (chainWeight y S : ℝ) else 0 := by
  let w : Finset (SignedCoordinate ι) → ℝ≥0 := fun T => c * chainWeight y T
  have hlength := FiniteLevelSetLayers.length_of_chain_weights (liftedSupport y)
    (fun hS hT => liftedSupport_chain y hS hT)
    (fun T hT => liftedSupport_nonempty_faces y hT) w S
  have hheight : (fun p => ∑ T ∈ (liftedSupport y).filter (p ∈ ·), w T) =
      fun p => c * reconstructedHeight y p := by
    funext p
    simp only [w, reconstructedHeight]
    rw [Finset.mul_sum]
  rw [hheight] at hlength
  simpa [w] using hlength

theorem faceMass_scaledReconstructed (c : ℝ≥0)
    (S : Finset (SignedCoordinate ι)) :
    faceMass (scaledReconstructedVector y c) S =
      if hS : S ∈ liftedSupport y then
        (c : ℝ) * y.1 (orbit ⟨S, liftedSupport_signedFace y hS⟩)
      else 0 := by
  classical
  rw [faceMass, signedHeight_scaledReconstructedVector y c,
    length_scaledReconstructedHeight y c S]
  by_cases hS : S ∈ liftedSupport y
  · simp only [hS, ite_eq_left, dite_eq_left]
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hS
    subst S
    rw [chainWeight_supportLift y hq, supportLift_orbit y hq]
    have hcard : ((supportLift y q).1.card : ℝ) ≠ 0 := by
      exact_mod_cast (supportLift y q).2.1.card_ne_zero
    field_simp
  · simp [hS]

theorem orbitMass_scaledReconstructed (c : ℝ≥0) (q : ProjectiveFace ι) :
    orbitMass (scaledReconstructedVector y c) q = (c : ℝ) * y.1 q := by
  classical
  by_cases hq : q ∈ CubicalSimplex.nonzeroSupport y.1
  · let S0 := (supportLift y q).1
    have hS0 : S0 ∈ liftedSupport y :=
      Finset.mem_image.mpr ⟨q, hq, rfl⟩
    have hface0 : IsSignedFace S0 := liftedSupport_signedFace y hS0
    rw [orbitMass, Finset.sum_eq_single S0]
    · simp only [hface0, dite_true]
      have horbit0 : orbit (⟨S0, hface0⟩ : SignedFace ι) = q := by
        simpa [S0] using supportLift_orbit y hq
      rw [ite_eq_left horbit0, faceMass_scaledReconstructed y c S0,
        dite_eq_left hS0]
      exact congrArg ((c : ℝ) * ·) (congrArg y.1 horbit0)
    · intro S _ hne
      by_cases hface : IsSignedFace S
      · simp only [hface, dite_true]
        by_cases horbit : orbit (⟨S, hface⟩ : SignedFace ι) = q
        · rw [ite_eq_left horbit, faceMass_scaledReconstructed y c S]
          by_cases hS : S ∈ liftedSupport y
          · have heq := (eq_supportLift_of_mem_liftedSupport y hS horbit).2
            exact (hne (heq.trans (by rfl))).elim
          · simp [hS]
        · simp [horbit]
      · simp [hface]
    · intro hnot
      exact (hnot (Finset.mem_univ S0)).elim
  · have hyq : y.1 q = 0 := by
      exact not_ne_iff.mp (fun hne => hq (CubicalSimplex.mem_nonzeroSupport.mpr hne))
    rw [hyq, mul_zero]
    apply Finset.sum_eq_zero
    intro S _
    by_cases hface : IsSignedFace S
    · simp only [hface, dite_true]
      by_cases horbit : orbit (⟨S, hface⟩ : SignedFace ι) = q
      · rw [ite_eq_left horbit, faceMass_scaledReconstructed y c S]
        by_cases hS : S ∈ liftedSupport y
        · exact (hq (eq_supportLift_of_mem_liftedSupport y hS horbit).1).elim
        · simp [hS]
      · simp [horbit]
    · simp [hface]

theorem l1Height_scaledReconstructed (c : ℝ≥0) :
    l1Height (scaledReconstructedVector y c) = c := by
  rw [← sum_orbitMass (scaledReconstructedVector y c)]
  calc
    ∑ q, orbitMass (scaledReconstructedVector y c) q = ∑ q, (c : ℝ) * y.1 q := by
      apply Finset.sum_congr rfl
      intro q _
      exact orbitMass_scaledReconstructed y c q
    _ = (c : ℝ) * ∑ q, y.1 q := by rw [Finset.mul_sum]
    _ = c := by rw [show (∑ q, y.1 q) = 1 by
      simpa [CubicalSimplex.coordinateSum] using y.2.2.1, mul_one]

theorem projectiveWeights_scaledReconstructed {c : ℝ≥0} (hc : 0 < c) :
    projectiveWeights (scaledReconstructedVector y c) = y.1 := by
  funext q
  rw [projectiveWeights, orbitMass_scaledReconstructed y c q,
    l1Height_scaledReconstructed y c]
  exact mul_div_cancel_left₀ (y.1 q) (NNReal.coe_ne_zero.mpr hc.ne')

end Reconstruction

section FourierReconstruction

variable {n : ℕ}
variable (y : CubicalSimplex.simplexRealization
  (legalComplex (ι := Fin (n + 1))))

/-- The reconstructed coordinate function placed in Euclidean space. -/
noncomputable def reconstructedEuclidean : FourierParameterSpace n :=
  WithLp.toLp 2 (reconstructedVector y)

theorem reconstructedEuclidean_ne_zero : reconstructedEuclidean y ≠ 0 := by
  intro h
  apply reconstructedVector_ne_zero y
  funext i
  have hi := congrArg (fun v : FourierParameterSpace n => v i) h
  simpa [reconstructedEuclidean] using hi

/-- The positive scalar which normalizes the reconstructed Euclidean vector. -/
noncomputable def reconstructedScale : ℝ≥0 :=
  Real.toNNReal ‖reconstructedEuclidean y‖⁻¹

theorem reconstructedScale_pos : 0 < reconstructedScale y := by
  rw [reconstructedScale, Real.toNNReal_pos]
  exact inv_pos.mpr (norm_pos_iff.mpr (reconstructedEuclidean_ne_zero y))

/-- The normalized reconstructed vector on the Fourier unit sphere. -/
noncomputable def reconstructedUnit : UnitSphere (FourierParameterSpace n) :=
  ⟨NormedSpace.normalize (reconstructedEuclidean y),
    NormedSpace.norm_normalize (reconstructedEuclidean_ne_zero y)⟩

theorem reconstructedUnit_coordinates :
    (fun i => (reconstructedUnit y).1 i) =
      scaledReconstructedVector y (reconstructedScale y) := by
  funext i
  change (NormedSpace.normalize (reconstructedEuclidean y)) i =
    (reconstructedScale y : ℝ) * reconstructedVector y i
  rw [NormedSpace.normalize, PiLp.smul_apply]
  change ‖reconstructedEuclidean y‖⁻¹ * (reconstructedEuclidean y) i = _
  rw [show (reconstructedScale y : ℝ) = ‖reconstructedEuclidean y‖⁻¹ by
    exact Real.coe_toNNReal _ (inv_nonneg.mpr (norm_nonneg _))]
  rfl

theorem projectiveSphereMap_reconstructedUnit :
    projectiveSphereMap (reconstructedUnit y) = y := by
  apply Subtype.ext
  change projectiveWeights (fun i => (reconstructedUnit y).1 i) = y.1
  rw [reconstructedUnit_coordinates y]
  exact projectiveWeights_scaledReconstructed y (reconstructedScale_pos y)

theorem projectiveSimplexMap_surjective (n : ℕ) :
    Function.Surjective (projectiveSimplexMap n) := by
  intro y
  refine ⟨projectivize (reconstructedUnit y), ?_⟩
  exact projectiveSphereMap_reconstructedUnit y

end FourierReconstruction

section VectorLayers

variable {x : ι → ℝ}

theorem orbitMass_pos_of_mem_projectiveSupport (hx : x ≠ 0) {q : ProjectiveFace ι}
    (hq : q ∈ CubicalSimplex.nonzeroSupport (projectiveWeights x)) :
    0 < orbitMass x q := by
  have hw : projectiveWeights x q ≠ 0 := CubicalSimplex.mem_nonzeroSupport.mp hq
  have hwp : 0 < projectiveWeights x q :=
    lt_of_le_of_ne (projectiveWeights_nonneg x q) (Ne.symm hw)
  rcases (div_pos_iff.mp (by simpa [projectiveWeights] using hwp)) with h | h
  · exact h.1
  · exact (not_lt_of_ge (l1Height_pos hx).le h.2).elim

/-- The unique positive oriented layer chosen over each nonzero projective
orbit weight. -/
noncomputable def positiveLayerLift (_hx : x ≠ 0) (q : ProjectiveFace ι) : SignedFace ι :=
  if hq : 0 < orbitMass x q then Classical.choose (exists_face_of_orbitMass_pos x hq)
  else q.out

theorem positiveLayerLift_spec (hx : x ≠ 0) {q : ProjectiveFace ι}
    (hq : q ∈ CubicalSimplex.nonzeroSupport (projectiveWeights x)) :
    orbit (positiveLayerLift hx q) = q ∧
      0 < FiniteLevelSetLayers.length (signedHeight x) (positiveLayerLift hx q).1 := by
  have hpos := orbitMass_pos_of_mem_projectiveSupport hx hq
  simpa [positiveLayerLift, hpos] using
    Classical.choose_spec (exists_face_of_orbitMass_pos x hpos)

theorem positiveLayerLift_chain (hx : x ≠ 0) {q r : ProjectiveFace ι}
    (hq : q ∈ CubicalSimplex.nonzeroSupport (projectiveWeights x))
    (hr : r ∈ CubicalSimplex.nonzeroSupport (projectiveWeights x)) :
    (positiveLayerLift hx q).1 ⊆ (positiveLayerLift hx r).1 ∨
      (positiveLayerLift hx r).1 ⊆ (positiveLayerLift hx q).1 :=
  FiniteLevelSetLayers.subset_or_subset_of_length_pos (signedHeight x)
    (positiveLayerLift hx q).2.1 (positiveLayerLift hx r).2.1
    (positiveLayerLift_spec hx hq).2 (positiveLayerLift_spec hx hr).2

theorem opposite_layerLength_eq_zero {S : SignedFace ι}
    (hS : 0 < FiniteLevelSetLayers.length (signedHeight x) S.1) :
    FiniteLevelSetLayers.length (signedHeight x) (opposite S).1 = 0 := by
  by_contra hne
  have hop : 0 < FiniteLevelSetLayers.length (signedHeight x) (opposite S).1 :=
    lt_of_le_of_ne (FiniteLevelSetLayers.length_nonneg _ _) (Ne.symm hne)
  have hcomp := FiniteLevelSetLayers.subset_or_subset_of_length_pos (signedHeight x)
    S.2.1 (opposite S).2.1 hS hop
  exact not_comparable_with_face_and_opposite S S (Or.inl (fun _ h => h)) hcomp

theorem orbitMass_eq_faceMass_positive {S : SignedFace ι}
    (hS : 0 < FiniteLevelSetLayers.length (signedHeight x) S.1) :
    orbitMass x (orbit S) = faceMass x S.1 := by
  classical
  rw [orbitMass, Finset.sum_eq_single S.1]
  · simp [S.2]
  · intro T _ hne
    by_cases hT : IsSignedFace T
    · simp only [hT, dite_true]
      by_cases horbit : orbit (⟨T, hT⟩ : SignedFace ι) = orbit S
      · rw [ite_eq_left horbit]
        rcases orbit_eq_iff.mp horbit with heq | hopp
        · exact (hne (congrArg Subtype.val heq)).elim
        · have hval : T = (opposite S).1 := congrArg Subtype.val hopp
          rw [hval, faceMass, opposite_layerLength_eq_zero hS, mul_zero]
      · simp [horbit]
    · simp [hT]
  · intro hnot
    exact (hnot (Finset.mem_univ S.1)).elim

theorem projectiveWeight_div_card_eq_layerLength (hx : x ≠ 0) {q : ProjectiveFace ι}
    (hq : q ∈ CubicalSimplex.nonzeroSupport (projectiveWeights x)) :
    projectiveWeights x q / (positiveLayerLift hx q).1.card =
      FiniteLevelSetLayers.length (signedHeight x) (positiveLayerLift hx q).1 /
        l1Height x := by
  have hs := positiveLayerLift_spec hx hq
  have hmass : orbitMass x q = faceMass x (positiveLayerLift hx q).1 := by
    exact (congrArg (orbitMass x) hs.1).symm.trans
      (orbitMass_eq_faceMass_positive hs.2)
  rw [projectiveWeights, hmass, faceMass]
  have hcard : (((positiveLayerLift hx q).1.card : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (positiveLayerLift hx q).2.1.card_ne_zero
  field_simp

/-- The finite collection of all positive oriented layers. -/
noncomputable def positiveFaces : Finset (Finset (SignedCoordinate ι)) :=
  Finset.univ.filter fun S => 0 < FiniteLevelSetLayers.length (signedHeight x) S

theorem mem_positiveFaces {S : Finset (SignedCoordinate ι)} :
    S ∈ positiveFaces (x := x) ↔ 0 < FiniteLevelSetLayers.length (signedHeight x) S := by
  simp [positiveFaces]

theorem signedFace_of_mem_positiveFaces {S : Finset (SignedCoordinate ι)}
    (hS : S ∈ positiveFaces (x := x)) : IsSignedFace S := by
  classical
  have hpos := mem_positiveFaces.mp hS
  by_contra hface
  rw [layerLength_eq_zero_of_not_signedFace x S hface] at hpos
  exact (lt_irrefl 0 hpos).elim

theorem orbit_mem_projectiveSupport_of_mem_positiveFaces
    (hx : x ≠ 0) {S : Finset (SignedCoordinate ι)}
    (hS : S ∈ positiveFaces (x := x)) :
    orbit (⟨S, signedFace_of_mem_positiveFaces hS⟩ : SignedFace ι) ∈
      CubicalSimplex.nonzeroSupport (projectiveWeights x) := by
  have hpos := mem_positiveFaces.mp hS
  have hmass : 0 < faceMass x S := by
    exact mul_pos (by exact_mod_cast (signedFace_of_mem_positiveFaces hS).1.card_pos) hpos
  have horbit : 0 < orbitMass x (orbit (⟨S, signedFace_of_mem_positiveFaces hS⟩ : SignedFace ι)) := by
    rw [orbitMass_eq_faceMass_positive hpos]
    exact hmass
  apply CubicalSimplex.mem_nonzeroSupport.mpr
  exact ne_of_gt (div_pos horbit (l1Height_pos hx))

theorem positiveLayerLift_orbit_face (hx : x ≠ 0)
    {S : Finset (SignedCoordinate ι)} (hS : S ∈ positiveFaces (x := x)) :
    (positiveLayerLift hx (orbit (⟨S, signedFace_of_mem_positiveFaces hS⟩ : SignedFace ι))).1 = S := by
  let F : SignedFace ι := ⟨S, signedFace_of_mem_positiveFaces hS⟩
  have hq := orbit_mem_projectiveSupport_of_mem_positiveFaces hx hS
  have hlift := positiveLayerLift_spec hx hq
  rcases orbit_eq_iff.mp hlift.1 with heq | hopp
  · exact congrArg Subtype.val heq
  · have hzero := opposite_layerLength_eq_zero (S := F) (mem_positiveFaces.mp hS)
    have hval : (positiveLayerLift hx (orbit F)).1 = (opposite F).1 :=
      congrArg Subtype.val hopp
    rw [hval, hzero] at hlift
    exact (lt_irrefl 0 hlift.2).elim

theorem sum_layerLength_positiveFaces_containing (p : SignedCoordinate ι) :
    ∑ S ∈ (positiveFaces (x := x)).filter (p ∈ ·),
        FiniteLevelSetLayers.length (signedHeight x) S = (signedHeight x p : ℝ) := by
  let allContaining := (Finset.univ : Finset (Finset (SignedCoordinate ι))).filter (p ∈ ·)
  have hsub : (positiveFaces (x := x)).filter (p ∈ ·) ⊆ allContaining := by
    intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2⟩
  calc
    ∑ S ∈ (positiveFaces (x := x)).filter (p ∈ ·),
        FiniteLevelSetLayers.length (signedHeight x) S =
        ∑ S ∈ allContaining, FiniteLevelSetLayers.length (signedHeight x) S := by
      apply Finset.sum_subset hsub
      intro S hSall hSpos
      have hnpos : ¬ 0 < FiniteLevelSetLayers.length (signedHeight x) S := by
        intro hp
        exact hSpos (Finset.mem_filter.mpr ⟨mem_positiveFaces.mpr hp,
          (Finset.mem_filter.mp hSall).2⟩)
      exact le_antisymm (le_of_not_gt hnpos) (FiniteLevelSetLayers.length_nonneg _ _)
    _ = (signedHeight x p : ℝ) := FiniteLevelSetLayers.sum_length_containing _ _

theorem sum_projectiveWeight_div_card_containing (hx : x ≠ 0)
    (p : SignedCoordinate ι) :
    ∑ q ∈ (CubicalSimplex.nonzeroSupport (projectiveWeights x)).filter
        (fun q => p ∈ (positiveLayerLift hx q).1),
        projectiveWeights x q / (positiveLayerLift hx q).1.card =
      (signedHeight x p : ℝ) / l1Height x := by
  classical
  let A := (CubicalSimplex.nonzeroSupport (projectiveWeights x)).filter
    (fun q => p ∈ (positiveLayerLift hx q).1)
  let B := (positiveFaces (x := x)).filter (p ∈ ·)
  have hsum : ∑ q ∈ A,
      FiniteLevelSetLayers.length (signedHeight x) (positiveLayerLift hx q).1 =
      ∑ S ∈ B, FiniteLevelSetLayers.length (signedHeight x) S := by
    apply Finset.sum_bij (fun q _ => (positiveLayerLift hx q).1)
    · intro q hq
      obtain ⟨hqA, hp⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨mem_positiveFaces.mpr (positiveLayerLift_spec hx hqA).2, hp⟩
    · intro q hq r hr heq
      obtain ⟨hqA, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hrA, _⟩ := Finset.mem_filter.mp hr
      rw [← (positiveLayerLift_spec hx hqA).1, ← (positiveLayerLift_spec hx hrA).1,
        congrArg orbit (Subtype.ext heq)]
    · intro S hS
      obtain ⟨hSpos, hp⟩ := Finset.mem_filter.mp hS
      let q := orbit (⟨S, signedFace_of_mem_positiveFaces hSpos⟩ : SignedFace ι)
      have hqA := orbit_mem_projectiveSupport_of_mem_positiveFaces hx hSpos
      refine ⟨q, Finset.mem_filter.mpr ⟨hqA, ?_⟩, ?_⟩
      · simpa [q, positiveLayerLift_orbit_face hx hSpos] using hp
      · exact positiveLayerLift_orbit_face hx hSpos
    · intro q hq
      rfl
  change (∑ q ∈ A, projectiveWeights x q / (positiveLayerLift hx q).1.card) = _
  calc
    ∑ q ∈ A, projectiveWeights x q / (positiveLayerLift hx q).1.card =
        ∑ q ∈ A, FiniteLevelSetLayers.length (signedHeight x)
          (positiveLayerLift hx q).1 / l1Height x := by
      apply Finset.sum_congr rfl
      intro q hq
      exact projectiveWeight_div_card_eq_layerLength hx (Finset.mem_filter.mp hq).1
    _ = (∑ q ∈ A, FiniteLevelSetLayers.length (signedHeight x)
          (positiveLayerLift hx q).1) / l1Height x := by rw [Finset.sum_div]
    _ = (∑ S ∈ B, FiniteLevelSetLayers.length (signedHeight x) S) / l1Height x := by
      rw [hsum]
    _ = (signedHeight x p : ℝ) / l1Height x := by
      rw [sum_layerLength_positiveFaces_containing]

end VectorLayers

section CanonicalReconstruction

variable {x : ι → ℝ}

theorem projectiveSupport_nonempty (hx : x ≠ 0) :
    (CubicalSimplex.nonzeroSupport (projectiveWeights x)).Nonempty := by
  have hsumne : (∑ q, projectiveWeights x q) ≠ 0 := by
    rw [sum_projectiveWeights hx]
    exact one_ne_zero
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumne
  exact ⟨q, CubicalSimplex.mem_nonzeroSupport.mpr hq⟩

/-- The reconstruction from projective weights recovers the normalized signed
heights, with the only ambiguity being simultaneous reversal of every sign. -/
theorem reconstructedHeight_projective_eq_or_flip (hx : x ≠ 0) :
    (∀ p, (reconstructedHeight (projectiveSimplexPoint hx) p : ℝ) =
      (signedHeight x p : ℝ) / l1Height x) ∨
    (∀ p, (reconstructedHeight (projectiveSimplexPoint hx) p : ℝ) =
      (signedHeight x (p.1, !p.2) : ℝ) / l1Height x) := by
  classical
  let A := CubicalSimplex.nonzeroSupport (projectiveWeights x)
  have hcoherent := coherent_lifts_eq_or_opposite (A := A)
    (projectiveSupport_nonempty hx)
    (L := supportLift (projectiveSimplexPoint hx)) (M := positiveLayerLift hx)
    (fun q hq => supportLift_orbit (projectiveSimplexPoint hx) hq)
    (fun q hq => (positiveLayerLift_spec hx hq).1)
    (fun q hq r hr => supportLift_chain (projectiveSimplexPoint hx) hq hr)
    (fun q hq r hr => positiveLayerLift_chain hx hq hr)
  rcases hcoherent with hsame | hopp
  · left
    intro p
    rw [reconstructedHeight_eq_sum_supportLift]
    have hfilter : A.filter (fun q => p ∈ (supportLift (projectiveSimplexPoint hx) q).1) =
        A.filter (fun q => p ∈ (positiveLayerLift hx q).1) := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hq, hp⟩
        exact ⟨hq, by simpa [hsame q hq] using hp⟩
      · rintro ⟨hq, hp⟩
        exact ⟨hq, by simpa [hsame q hq] using hp⟩
    change (∑ q ∈ A.filter (fun q => p ∈ (supportLift (projectiveSimplexPoint hx) q).1),
      projectiveWeights x q / (supportLift (projectiveSimplexPoint hx) q).1.card) = _
    rw [hfilter]
    calc
      ∑ q ∈ A.filter (fun q => p ∈ (positiveLayerLift hx q).1),
          projectiveWeights x q / (supportLift (projectiveSimplexPoint hx) q).1.card =
          ∑ q ∈ A.filter (fun q => p ∈ (positiveLayerLift hx q).1),
            projectiveWeights x q / (positiveLayerLift hx q).1.card := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [hsame q (Finset.mem_filter.mp hq).1]
      _ = (signedHeight x p : ℝ) / l1Height x :=
        sum_projectiveWeight_div_card_containing hx p
  · right
    intro p
    rw [reconstructedHeight_eq_sum_supportLift]
    have hfilter : A.filter (fun q => p ∈ (supportLift (projectiveSimplexPoint hx) q).1) =
        A.filter (fun q => (p.1, !p.2) ∈ (positiveLayerLift hx q).1) := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hq, hp⟩
        refine ⟨hq, ?_⟩
        rw [hopp q hq] at hp
        exact mem_oppositeSet.mp hp
      · rintro ⟨hq, hp⟩
        refine ⟨hq, ?_⟩
        rw [hopp q hq]
        exact mem_oppositeSet.mpr (by simpa using hp)
    change (∑ q ∈ A.filter (fun q => p ∈ (supportLift (projectiveSimplexPoint hx) q).1),
      projectiveWeights x q / (supportLift (projectiveSimplexPoint hx) q).1.card) = _
    rw [hfilter]
    calc
      ∑ q ∈ A.filter (fun q => (p.1, !p.2) ∈ (positiveLayerLift hx q).1),
          projectiveWeights x q / (supportLift (projectiveSimplexPoint hx) q).1.card =
          ∑ q ∈ A.filter (fun q => (p.1, !p.2) ∈ (positiveLayerLift hx q).1),
            projectiveWeights x q / (positiveLayerLift hx q).1.card := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [hopp q (Finset.mem_filter.mp hq).1]
        simp only [opposite, card_oppositeSet]
      _ = (signedHeight x (p.1, !p.2) : ℝ) / l1Height x :=
        sum_projectiveWeight_div_card_containing hx (p.1, !p.2)

omit [Fintype ι] [DecidableEq ι] in
theorem signedHeight_false_sub_true (x : ι → ℝ) (i : ι) :
    (signedHeight x (i, false) : ℝ) - (signedHeight x (i, true) : ℝ) = x i := by
  by_cases h : 0 ≤ x i
  · simp [signedHeight, Real.toNNReal_of_nonneg h,
      Real.toNNReal_of_nonpos (neg_nonpos.mpr h)]
  · have h' : x i ≤ 0 := le_of_not_ge h
    simp [signedHeight, Real.toNNReal_of_nonpos h',
      Real.toNNReal_of_nonneg (neg_nonneg.mpr h')]

/-- On vectors, canonical reconstruction is radial normalization, up to the
single antipodal ambiguity already present in projective space. -/
theorem reconstructedVector_projective_eq_or_neg (hx : x ≠ 0) :
    reconstructedVector (projectiveSimplexPoint hx) = (fun i => x i / l1Height x) ∨
    reconstructedVector (projectiveSimplexPoint hx) = (fun i => -(x i / l1Height x)) := by
  rcases reconstructedHeight_projective_eq_or_flip hx with hsame | hopp
  · left
    funext i
    rw [reconstructedVector, hsame (i, false), hsame (i, true)]
    rw [← sub_div, signedHeight_false_sub_true]
  · right
    funext i
    rw [reconstructedVector, hopp (i, false), hopp (i, true)]
    simp only [Bool.not_false, Bool.not_true]
    rw [← sub_div]
    have h := signedHeight_false_sub_true x i
    have hsub : (signedHeight x (i, true) : ℝ) -
        (signedHeight x (i, false) : ℝ) = -x i := by linarith
    rw [hsub]
    ring

end CanonicalReconstruction

section FourierInjectivity

variable {n : ℕ}

theorem projectivize_reconstructedUnit_projectiveSphereMap
    (v : UnitSphere (FourierParameterSpace n)) :
    projectivize (reconstructedUnit (projectiveSphereMap v)) = projectivize v := by
  let x : Fin (n + 1) → ℝ := fun i => v.1 i
  have hx : x ≠ 0 := (sphereNonzeroFunction v).2
  have ha : 0 < (l1Height x : ℝ)⁻¹ := inv_pos.mpr (l1Height_pos hx)
  apply projectivize_eq_iff.mpr
  rcases reconstructedVector_projective_eq_or_neg hx with hsame | hneg
  · left
    apply Subtype.ext
    change NormedSpace.normalize (reconstructedEuclidean (projectiveSphereMap v)) = v.1
    have heuc : reconstructedEuclidean (projectiveSphereMap v) =
        (l1Height x : ℝ)⁻¹ • v.1 := by
      ext i
      have hi := congrFun hsame i
      simpa [x, reconstructedEuclidean, projectiveSphereMap, nonzeroProjectiveSimplexMap,
        sphereNonzeroFunction, div_eq_inv_mul, PiLp.smul_apply] using hi
    rw [heuc, NormedSpace.normalize_smul,
      NormedSpace.normalize_eq_self_of_norm_eq_one v.2]
    rw [sign_pos ha]
    simp
  · right
    apply Subtype.ext
    change NormedSpace.normalize (reconstructedEuclidean (projectiveSphereMap v)) = -v.1
    have heuc : reconstructedEuclidean (projectiveSphereMap v) =
        (-(l1Height x : ℝ)⁻¹) • v.1 := by
      ext i
      have hi := congrFun hneg i
      simpa [x, reconstructedEuclidean, projectiveSphereMap, nonzeroProjectiveSimplexMap,
        sphereNonzeroFunction, div_eq_inv_mul, PiLp.smul_apply] using hi
    rw [heuc, NormedSpace.normalize_smul,
      NormedSpace.normalize_eq_self_of_norm_eq_one v.2]
    rw [sign_neg (neg_neg_of_pos ha)]
    simp

theorem projectiveSimplexMap_injective (n : ℕ) :
    Function.Injective (projectiveSimplexMap n) := by
  intro z w hzw
  refine Quotient.inductionOn₂ z w ?_ hzw
  intro v w hvw
  change projectiveSphereMap v = projectiveSphereMap w at hvw
  change projectivize v = projectivize w
  rw [← projectivize_reconstructedUnit_projectiveSphereMap v,
    ← projectivize_reconstructedUnit_projectiveSphereMap w, hvw]

end FourierInjectivity

section Homeomorphism

/-- The continuous bijective signed-layer map, upgraded using compactness of
projective space and the Hausdorff simplex realization. -/
noncomputable def projectiveSimplexHomeomorph (n : ℕ) :
    AntipodalQuotient (ProjectiveSignSimplices.ParameterSpace n) ≃ₜ
      CubicalSimplex.simplexRealization (legalComplex (ι := Fin (n + 1))) := by
  let E := ProjectiveSignSimplices.ParameterSpace n
  letI : ProperSpace E := FiniteDimensional.proper_real E
  letI : CompactSpace (UnitSphere E) := isCompact_iff_compactSpace.mp <| by
    apply (isCompact_closedBall (0 : E) 1).of_isClosed_subset
    · exact isClosed_eq continuous_norm continuous_const
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, hx]
  exact IsHomeomorph.homeomorph (projectiveSimplexMap n)
    (isHomeomorph_iff_continuous_bijective.mpr
      ⟨continuous_projectiveSimplexMap n,
        projectiveSimplexMap_injective n, projectiveSimplexMap_surjective n⟩)

/-- The finite unit-grid complex realizing the projective Fourier parameter
space. Its coordinates are antipodal orbits of signed cross-polytope faces. -/
noncomputable def parameterComplex (n : ℕ) :
    UnitGridComplex (ProjectiveFace (Fin (n + 1))) :=
  CubicalSimplex.simplexCubicalComplex
    (legalComplex (ι := Fin (n + 1))) legalComplex_downward

theorem skeleton_card_eq_geometricCarrier {J : Type*} [Fintype J] [DecidableEq J]
    (K : UnitGridComplex J) :
    K.skeleton (Fintype.card J) = K.geometricCarrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨f, hf, _, hxf⟩ := (UnitGridComplex.mem_skeleton_iff K).mp hx
    exact UnitGridComplex.mem_geometricCarrier_iff.mpr ⟨f, hf, hxf⟩
  · intro hx
    obtain ⟨f, hf, hxf⟩ := UnitGridComplex.mem_geometricCarrier_iff.mp hx
    apply (UnitGridComplex.mem_skeleton_iff K).mpr
    refine ⟨f, hf, ?_, hxf⟩
    simpa using Finset.card_le_card (Finset.subset_univ f.active)

/-- The requested full finite cubical realization. The full-cardinality
skeleton is the entire carrier because no face has more active coordinates
than the finite coordinate type. -/
noncomputable def parameterComplexHomeomorph (n : ℕ) :
    (parameterComplex n).skeleton
        (Fintype.card (ProjectiveFace (Fin (n + 1)))) ≃ₜ
      AntipodalQuotient (ProjectiveSignSimplices.ParameterSpace n) :=
  (Homeomorph.setCongr (skeleton_card_eq_geometricCarrier (parameterComplex n))).trans
    ((CubicalSimplex.cubicalSimplexHomeomorph
      (legalComplex (ι := Fin (n + 1))) legalComplex_downward).trans
        (projectiveSimplexHomeomorph n).symm)

end Homeomorphism

end MinMax.ProjectiveSignedSimplex
