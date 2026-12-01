import MinMax.VolumeSpectrum.UnitGridComplexExtension
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice

/-!
# Geometric subdivision of finite unit-grid complexes

A positive integer scale subdivides each face of a finite unit-grid complex
into the unit faces contained in its coordinatewise dilation.  The resulting
faces again form a finite complex.  The module also records a coarse parent
for every fine face and identifies the union of fine carriers.
-/

namespace MinMax

open Set

namespace UnitGridFace

variable {ι : Type*} [DecidableEq ι]

/-- The integer upper vertex of a unit grid face. -/
def upper (f : UnitGridFace ι) (i : ι) : ℤ :=
  f.lower i + if i ∈ f.active then 1 else 0

theorem lower_le_upper (f : UnitGridFace ι) (i : ι) : f.lower i ≤ f.upper i := by
  simp only [upper]
  split <;> omega

/-- A fine unit face is contained coordinatewise in the integer dilation of
a coarse unit face. -/
def IsSubfaceOfDilation (S : ℤ) (c f : UnitGridFace ι) : Prop :=
  ∀ i, S * f.lower i ≤ c.lower i ∧ c.upper i ≤ S * f.upper i

/-- Coordinatewise membership in the real dilation of a coarse face. -/
def ScaledContains (S : ℤ) (f : UnitGridFace ι) (y : ι → ℝ) : Prop :=
  ∀ i, (S : ℝ) * (f.lower i : ℝ) ≤ y i ∧
    y i ≤ (S : ℝ) * (f.upper i : ℝ)

/-- A canonical fine face containing a point of a dilated coarse face.  At an
upper endpoint the last unit interval is chosen; elsewhere the lower endpoint
is the coordinatewise floor. -/
noncomputable def containingSubface (S : ℤ) (f : UnitGridFace ι)
    (y : ι → ℝ) : UnitGridFace ι where
  lower := fun i => if i ∈ f.active then
    if y i = (S : ℝ) * (f.upper i : ℝ) then S * f.upper i - 1 else ⌊y i⌋
  else S * f.lower i
  active := f.active

theorem containingSubface_isSubfaceOfDilation {S : ℤ} (hS : 0 < S)
    (f : UnitGridFace ι) {y : ι → ℝ} (hy : ScaledContains S f y) :
    IsSubfaceOfDilation S (containingSubface S f y) f := by
  intro i
  by_cases hi : i ∈ f.active
  · by_cases htop : y i = (S : ℝ) * ((f.lower i + 1 : ℤ) : ℝ)
    · simp [containingSubface, upper, hi, htop]
      nlinarith
    · have hUpperReal : y i ≤ (S : ℝ) * ((f.lower i + 1 : ℤ) : ℝ) := by
        simpa [upper, hi] using (hy i).2
      have hLower : S * f.lower i ≤ ⌊y i⌋ := by
        rw [Int.le_floor]
        simpa using (hy i).1
      have hylt : y i < (S : ℝ) * ((f.lower i + 1 : ℤ) : ℝ) :=
        lt_of_le_of_ne hUpperReal htop
      have hUpper : ⌊y i⌋ < S * (f.lower i + 1) := by
        rw [Int.floor_lt]
        simpa using hylt
      simp [containingSubface, upper, hi]
      omega
  · simp [containingSubface, upper, hi]

theorem mem_carrier_containingSubface {S : ℤ} (f : UnitGridFace ι)
    {y : ι → ℝ} (hy : ScaledContains S f y) :
    y ∈ (containingSubface S f y).carrier := by
  intro i
  by_cases hi : i ∈ f.active
  · by_cases htop : y i = (S : ℝ) * ((f.lower i + 1 : ℤ) : ℝ)
    · simp [containingSubface, upper, hi, htop]
    · have htop' : y i ≠ (S : ℝ) * ((f.lower i : ℝ) + 1) := by
        simpa using htop
      simpa [containingSubface, upper, hi, htop'] using
        (show (⌊y i⌋ : ℝ) ≤ y i ∧ y i ≤ (⌊y i⌋ : ℝ) + 1 from
          ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩)
  · have hUpper : f.upper i = f.lower i := by simp [upper, hi]
    have hEq : y i = (S : ℝ) * (f.lower i : ℝ) :=
      le_antisymm (by simpa [hUpper] using (hy i).2) (hy i).1
    simp [containingSubface, hi, hEq]

theorem scaledContains_iff_div_mem_carrier {S : ℤ} (hS : 0 < S)
    (f : UnitGridFace ι) (y : ι → ℝ) :
    ScaledContains S f y ↔ (fun i => y i / (S : ℝ)) ∈ f.carrier := by
  have hSReal : (0 : ℝ) < S := by exact_mod_cast hS
  constructor
  · intro hy i
    constructor
    · rw [le_div_iff₀ hSReal]
      simpa [mul_comm] using (hy i).1
    · rw [div_le_iff₀ hSReal]
      simpa [upper, mul_comm] using (hy i).2
  · intro hy i
    constructor
    · have h := (le_div_iff₀ hSReal).mp (hy i).1
      simpa [mul_comm] using h
    · have h := (div_le_iff₀ hSReal).mp (hy i).2
      simpa [upper, mul_comm] using h

theorem isSubfaceOfDilation_fixCoordinate {S : ℤ} {c f : UnitGridFace ι}
    (h : IsSubfaceOfDilation S c f) {i : ι} (hi : i ∈ c.active) (atUpper : Bool) :
    IsSubfaceOfDilation S (c.fixCoordinate i atUpper) f := by
  intro j
  specialize h j
  by_cases hji : j = i
  · subst j
    cases atUpper <;>
      simp [UnitGridFace.upper, UnitGridFace.fixCoordinate, hi] at h ⊢ <;>
      omega
  · simpa [IsSubfaceOfDilation, UnitGridFace.upper, UnitGridFace.fixCoordinate, hji] using h

/-- Division by a positive refinement scale sends every point of a fine face
into the carrier of the same coarse parent. -/
theorem div_mem_carrier_of_isSubfaceOfDilation {S : ℤ} (hS : 0 < S)
    {c f : UnitGridFace ι} (hcf : IsSubfaceOfDilation S c f)
    {x : ι → ℝ} (hx : x ∈ c.carrier) :
    (fun i => x i / (S : ℝ)) ∈ f.carrier := by
  have hSReal : (0 : ℝ) < S := by exact_mod_cast hS
  intro i
  have hLower : (S : ℝ) * (f.lower i : ℝ) ≤ (c.lower i : ℝ) := by
    exact_mod_cast (hcf i).1
  have hUpper : (c.upper i : ℝ) ≤ (S : ℝ) * (f.upper i : ℝ) := by
    exact_mod_cast (hcf i).2
  have hxUpper : x i ≤ (c.upper i : ℝ) := by
    simpa [UnitGridFace.upper] using (hx i).2
  constructor
  · rw [le_div_iff₀ hSReal]
    exact (by simpa [mul_comm] using hLower.trans (hx i).1)
  · rw [div_le_iff₀ hSReal]
    simpa [UnitGridFace.upper, mul_comm] using hxUpper.trans hUpper

private theorem finite_isSubfaceOfDilation [Fintype ι]
    (S : ℤ) (f : UnitGridFace ι) :
    {c : UnitGridFace ι | IsSubfaceOfDilation S c f}.Finite := by
  classical
  let B : Set (ι → ℤ) :=
    {v | ∀ i, v i ∈ Set.Icc (S * f.lower i) (S * f.upper i)}
  have hB : B.Finite := by
    dsimp only [B]
    exact Set.Finite.pi' fun i => Set.finite_Icc _ _
  have hUniv : (Set.univ : Set (Finset ι)).Finite := Set.toFinite _
  have hProduct : (B ×ˢ (Set.univ : Set (Finset ι))).Finite :=
    hB.prod hUniv
  refine Set.Finite.of_finite_image
    (f := fun c : UnitGridFace ι => (c.lower, c.active)) ?_ ?_
  · apply hProduct.subset
    rintro p ⟨c, hc, rfl⟩
    constructor
    · intro i
      exact ⟨(hc i).1, (c.lower_le_upper i).trans (hc i).2⟩
    · trivial
  · intro c _ d _ hcd
    exact UnitGridFace.ext (congrArg Prod.fst hcd) (congrArg Prod.snd hcd)

end UnitGridFace

namespace UnitGridComplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Faces in the unit-grid subdivision at integer scale `S`. -/
def subdivisionFaces (K : UnitGridComplex ι) (S : ℤ) : Set (UnitGridFace ι) :=
  {c | ∃ f ∈ K.faces, c.IsSubfaceOfDilation S f}

/-- The geometric carrier of all faces in a unit-grid complex. -/
def geometricCarrier (K : UnitGridComplex ι) : Set (ι → ℝ) :=
  ⋃ f : {f : UnitGridFace ι // f ∈ K.faces}, f.val.carrier

omit [Fintype ι] in
theorem mem_geometricCarrier_iff {K : UnitGridComplex ι} {x : ι → ℝ} :
    x ∈ K.geometricCarrier ↔ ∃ f ∈ K.faces, x ∈ f.carrier := by
  constructor
  · intro hx
    obtain ⟨f, hxf⟩ := Set.mem_iUnion.mp hx
    exact ⟨f.val, f.property, hxf⟩
  · rintro ⟨f, hf, hxf⟩
    exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hxf⟩

private theorem finite_subdivisionFaces (K : UnitGridComplex ι) (S : ℤ) :
    (K.subdivisionFaces S).Finite := by
  classical
  have hFinite :
      (⋃ f ∈ K.faces, {c : UnitGridFace ι | c.IsSubfaceOfDilation S f}).Finite :=
    K.finite_faces.biUnion fun f _ => UnitGridFace.finite_isSubfaceOfDilation S f
  apply hFinite.subset
  rintro c ⟨f, hf, hcf⟩
  exact Set.mem_iUnion_of_mem f (Set.mem_iUnion_of_mem hf hcf)

/-- The finite unit-grid complex obtained by subdividing every coarse face at
the positive integer scale `S`.  The definition itself makes sense for every
integer; positivity is needed for its geometric properties. -/
def subdivision (K : UnitGridComplex ι) (S : ℤ) : UnitGridComplex ι where
  faces := K.subdivisionFaces S
  finite_faces := K.finite_subdivisionFaces S
  fix_mem := by
    rintro c i ⟨f, hf, hcf⟩ hi atUpper
    exact ⟨f, hf,
      UnitGridFace.isSubfaceOfDilation_fixCoordinate hcf hi atUpper⟩

theorem mem_subdivision_iff {K : UnitGridComplex ι} {S : ℤ} {c : UnitGridFace ι} :
    c ∈ (K.subdivision S).faces ↔
      ∃ f ∈ K.faces, c.IsSubfaceOfDilation S f :=
  Iff.rfl

/-- Every fine face has a coarse parent with explicit lower and upper integer
vertex bounds. -/
theorem exists_parent_of_mem_subdivision {K : UnitGridComplex ι} {S : ℤ}
    {c : UnitGridFace ι} (hc : c ∈ (K.subdivision S).faces) :
    ∃ f ∈ K.faces, ∀ i,
      S * f.lower i ≤ c.lower i ∧ c.upper i ≤ S * f.upper i :=
  hc

/-- A fine face admits one coarse parent that controls both its integer
vertices and every real point in its carrier. -/
theorem exists_parent_carrier_of_mem_subdivision {K : UnitGridComplex ι}
    {S : ℤ} (hS : 0 < S) {c : UnitGridFace ι}
    (hc : c ∈ (K.subdivision S).faces) :
    ∃ f ∈ K.faces,
      (∀ i, S * f.lower i ≤ c.lower i ∧ c.upper i ≤ S * f.upper i) ∧
      ∀ x ∈ c.carrier, (fun i => x i / (S : ℝ)) ∈ f.carrier := by
  obtain ⟨f, hf, hcf⟩ := K.mem_subdivision_iff.mp hc
  refine ⟨f, hf, hcf, fun _ hx => ?_⟩
  exact UnitGridFace.div_mem_carrier_of_isSubfaceOfDilation hS hcf hx

/-- Every point of a dilated coarse face lies in a canonical fine face with
the same active coordinates. -/
theorem exists_subdivision_face_of_div_mem_carrier {K : UnitGridComplex ι}
    {S : ℤ} (hS : 0 < S) {f : UnitGridFace ι} (hf : f ∈ K.faces)
    {y : ι → ℝ} (hy : (fun i => y i / (S : ℝ)) ∈ f.carrier) :
    ∃ c ∈ (K.subdivision S).faces,
      y ∈ c.carrier ∧ c.active = f.active ∧ c.active.card ≤ Fintype.card ι := by
  let c := UnitGridFace.containingSubface S f y
  have hScaled : f.ScaledContains S y :=
    (f.scaledContains_iff_div_mem_carrier hS y).mpr hy
  have hcf : c.IsSubfaceOfDilation S f :=
    UnitGridFace.containingSubface_isSubfaceOfDilation hS f hScaled
  refine ⟨c, ⟨f, hf, hcf⟩,
    UnitGridFace.mem_carrier_containingSubface f hScaled, rfl, ?_⟩
  calc
    c.active.card ≤ (Finset.univ : Finset ι).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card ι := Finset.card_univ

/-- Division by the positive scale identifies the carrier of the subdivision
with the carrier of the coarse complex. -/
theorem geometricCarrier_subdivision_eq_div_preimage (K : UnitGridComplex ι)
    {S : ℤ} (hS : 0 < S) :
    (K.subdivision S).geometricCarrier =
      {y | (fun i => y i / (S : ℝ)) ∈ K.geometricCarrier} := by
  ext y
  constructor
  · intro hy
    obtain ⟨c, hc, hyc⟩ := mem_geometricCarrier_iff.mp hy
    obtain ⟨f, hf, hcf⟩ := K.mem_subdivision_iff.mp hc
    exact mem_geometricCarrier_iff.mpr
      ⟨f, hf, UnitGridFace.div_mem_carrier_of_isSubfaceOfDilation hS hcf hyc⟩
  · intro hy
    obtain ⟨f, hf, hyf⟩ := mem_geometricCarrier_iff.mp hy
    obtain ⟨c, hc, hyc, _⟩ := K.exists_subdivision_face_of_div_mem_carrier hS hf hyf
    exact mem_geometricCarrier_iff.mpr ⟨c, hc, hyc⟩

/-- The union of fine carriers is exactly the coordinatewise integer dilation
of the union of coarse carriers. -/
theorem iUnion_carrier_subdivision (K : UnitGridComplex ι) {S : ℤ} (hS : 0 < S) :
    (K.subdivision S).geometricCarrier =
      (fun x i => (S : ℝ) * x i) '' K.geometricCarrier := by
  rw [K.geometricCarrier_subdivision_eq_div_preimage hS]
  have hS0 : (S : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hS)
  ext y
  constructor
  · intro hy
    refine ⟨fun i => y i / (S : ℝ), hy, ?_⟩
    funext i
    field_simp
  · rintro ⟨x, hx, rfl⟩
    simpa [hS0] using hx

end UnitGridComplex

end MinMax
