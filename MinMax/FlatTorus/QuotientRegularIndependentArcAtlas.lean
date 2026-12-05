import MinMax.FlatTorus.BoundedSubsetPlanePathCover
import MinMax.FlatTorus.QuotientRegularEmbeddedArcCover
import MinMax.FlatTorus.QuotientRegularPlanarIsometricCover
import MinMax.FlatTorus.TorusOpenEmbeddedArcCover

/-!
# An independent embedded-arc atlas on the regular affine quotient

Lipschitz images of bounded real-parameter pieces are first covered by
embedded torus arcs.  Rational subinterval localization keeps every arc in a
chosen regular ball, after which the local quotient isometry transports the
cover to embedded quotient arcs.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set unitInterval
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

/-- A bounded planar Lipschitz carrier lying in one regular chart has a
countable embedded Lipschitz quotient-arc cover contained in that chart. -/
theorem exists_countable_quotient_embeddedArc_cover_image_of_lipschitzOn_bounded
    (x : Plane) {r : ℝ} (hr : 0 < r)
    (hIso : letI := A.torusMulAction
      letI := A.orbitMetric
      Isometry (fun z : ball (x : Torus basis) r =>
        torusOrbitProjection G basis z.val))
    (f : ℝ → Plane) {S : Set ℝ} {a b : ℝ} {K : NNReal}
    (hS : S ⊆ Icc a b) (hab : a < b) (hf : LipschitzOnWith K f S)
    (hIn : f '' S ⊆ ball x r) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let P (p : Plane) := torusOrbitProjection G basis (p : Torus basis)
    ∃ (ι : Type) (_ : Countable ι) (γ : ι → C(I, TorusOrbit G basis)),
      (∀ i, ∃ L : NNReal, LipschitzWith L (γ i)) ∧
      (∀ i, Injective (γ i)) ∧
      (∀ i, range (γ i) ⊆ ball (P x) r) ∧
      (μH[1] : Measure (TorusOrbit G basis))
        (P '' (f '' S) \ ⋃ i, range (γ i)) = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  let P (p : Plane) := q (p : Torus basis)
  let T : Set (Torus basis) := (fun t => (f t : Torus basis)) '' S
  have hRect : TorusArcRectifiableCarrier T :=
    torusArcRectifiableCarrier_image_of_lipschitzOn_bounded basis f hS hab hf
  have hTIn : T ⊆ ball (x : Torus basis) r := by
    rintro _ ⟨t, ht, rfl⟩
    have hft : f t ∈ ball x r := hIn ⟨t, ht, rfl⟩
    have hπ := (lipschitzWith_torusProjection basis).dist_le_mul (f t) x
    calc
      dist (f t : Torus basis) (x : Torus basis) ≤ (1 : ℝ) * dist (f t) x := hπ
      _ = dist (f t) x := one_mul _
      _ < r := by simpa only [mem_ball] using hft
  obtain ⟨ι, hι, β, hβIn, hβNull⟩ :=
    exists_countable_embeddedTorusArc_cover_inter_open hRect
      (ball (x : Torus basis) r) isOpen_ball
  let _ : Countable ι := hι
  have hβNull' : (μH[1] : Measure (Torus basis))
      (T \ ⋃ i, range (β i).path) = 0 := by
    simpa only [inter_eq_left.mpr hTIn] using hβNull
  obtain ⟨γ, hγLip, hγInj, hγIn, hγNull⟩ :=
    A.exists_quotient_embeddedArc_cover_of_torus_arcs_in_ball
      (x : Torus basis) hr hIso T hTIn β hβIn hβNull'
  refine ⟨ι, hι, γ, fun i => ⟨(β i).lipConstant, hγLip i⟩,
    hγInj, ?_, ?_⟩
  · intro i
    simpa only [P] using hγIn i
  · simpa only [P, T, image_image] using hγNull

/-- An independently specified countably Lipschitz real-parameter carrier in
the regular affine quotient admits a countable atlas of embedded Lipschitz
quotient arcs.  Every arc lies in one regular isometric ball chart, and only a
Hausdorff-length-null subset of the carrier is omitted. -/
theorem exists_countable_regular_quotient_embeddedArc_atlas :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (E : Set (TorusOrbit G basis))
      (φ : ℕ → ℝ → TorusOrbit G basis) (D : ℕ → Set ℝ) (K : ℕ → NNReal),
    (∀ n, LipschitzOnWith (K n) (φ n) (D n)) →
    E ⊆ A.regularOrbitLocus →
    (μH[1] : Measure (TorusOrbit G basis))
      (E \ ⋃ n, φ n '' D n) = 0 →
    ∃ (ι : Type) (_ : Countable ι) (γ : ι → C(I, TorusOrbit G basis)),
      (∀ i, ∃ L : NNReal, LipschitzWith L (γ i)) ∧
      (∀ i, Injective (γ i)) ∧
      (∀ i, ∃ y : A.regularOrbitLocus, ∃ r : ℝ, 0 < r ∧
        range (γ i) ⊆ ball y.val r ∧ ball y.val r ⊆ A.regularOrbitLocus) ∧
      (μH[1] : Measure (TorusOrbit G basis))
        (E \ ⋃ i, range (γ i)) = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  intro E φ D K hφ hERegular hNull
  let P (p : Plane) := torusOrbitProjection G basis (p : Torus basis)
  obtain ⟨c, r, e, J, hJ, hChart, hCover⟩ :=
    A.exists_countable_isometric_planar_regularOrbit_cover
  let 𝒥 := {y : A.regularOrbitLocus // y ∈ J}
  let _ : Countable 𝒥 := hJ.to_subtype
  let Z := (ℕ × 𝒥) × ℕ
  let S (z : Z) : Set ℝ :=
    (D z.1.1 ∩ Icc (-((z.2 : ℝ) + 1)) ((z.2 : ℝ) + 1)) ∩
      φ z.1.1 ⁻¹' ball z.1.2.val.val (r z.1.2.val)
  let F (z : Z) (t : ℝ) : Plane :=
    if ht : φ z.1.1 t ∈ ball z.1.2.val.val (r z.1.2.val) then
      ((e z.1.2.val).symm ⟨φ z.1.1 t, ht⟩).val
    else c z.1.2.val
  have hF_eq (z : Z) (t : ℝ) (ht : t ∈ S z) :
      F z t = ((e z.1.2.val).symm ⟨φ z.1.1 t, ht.2⟩).val := by
    dsimp only [F]
    split
    · congr
    · rename_i h
      exact (h ht.2).elim
  have hPF (z : Z) (t : ℝ) (ht : t ∈ S z) : P (F z t) = φ z.1.1 t := by
    rw [hF_eq z t ht]
    have heq := (hChart z.1.2.val).2.2.1
      ((e z.1.2.val).symm ⟨φ z.1.1 t, ht.2⟩)
    calc
      P (((e z.1.2.val).symm ⟨φ z.1.1 t, ht.2⟩).val) =
          (e z.1.2.val ((e z.1.2.val).symm
            ⟨φ z.1.1 t, ht.2⟩)).val := heq.symm
      _ = φ z.1.1 t := congrArg Subtype.val
        ((e z.1.2.val).apply_symm_apply ⟨φ z.1.1 t, ht.2⟩)
  have hImage (z : Z) : P '' (F z '' S z) = φ z.1.1 '' S z := by
    ext p
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, (hPF z t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨F z t, ⟨t, ht, rfl⟩, hPF z t ht⟩
  have hPiece (z : Z) :
      ∃ (ι : Type) (_ : Countable ι) (γ : ι → C(I, TorusOrbit G basis)),
        (∀ i, ∃ L : NNReal, LipschitzWith L (γ i)) ∧
        (∀ i, Injective (γ i)) ∧
        (∀ i, range (γ i) ⊆ ball z.1.2.val.val (r z.1.2.val)) ∧
        (μH[1] : Measure (TorusOrbit G basis))
          (φ z.1.1 '' S z \ ⋃ i, range (γ i)) = 0 := by
    have hBound : S z ⊆ Icc (-((z.2 : ℝ) + 1)) ((z.2 : ℝ) + 1) :=
      fun _ ht => ht.1.2
    have hab : -((z.2 : ℝ) + 1) < (z.2 : ℝ) + 1 := by
      have hm : (0 : ℝ) ≤ z.2 := Nat.cast_nonneg z.2
      linarith
    have hFLip : LipschitzOnWith (K z.1.1) (F z) (S z) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs t ht
      rw [hF_eq z s hs, hF_eq z t ht]
      change dist ((e z.1.2.val).symm ⟨φ z.1.1 s, hs.2⟩)
          ((e z.1.2.val).symm ⟨φ z.1.1 t, ht.2⟩) ≤ _
      rw [(e z.1.2.val).symm.dist_eq]
      exact (hφ z.1.1).dist_le_mul s hs.1.1 t ht.1.1
    have hFIn : F z '' S z ⊆ ball (c z.1.2.val) (r z.1.2.val) := by
      rintro _ ⟨t, ht, rfl⟩
      rw [hF_eq z t ht]
      exact ((e z.1.2.val).symm ⟨φ z.1.1 t, ht.2⟩).property
    obtain ⟨ι, hι, γ, hLip, hInj, hIn, hMiss⟩ :=
      A.exists_countable_quotient_embeddedArc_cover_image_of_lipschitzOn_bounded
        (c z.1.2.val) (hChart z.1.2.val).2.1
        (hChart z.1.2.val).2.2.2.1 (F z) hBound hab hFLip hFIn
    refine ⟨ι, hι, γ, hLip, hInj, ?_, ?_⟩
    · intro i
      simpa only [P, (hChart z.1.2.val).1] using hIn i
    · rw [← hImage z]
      exact hMiss
  choose ι hι γ hLip hInj hIn hMiss using hPiece
  let _ (z : Z) : Countable (ι z) := hι z
  let Γ (i : Σ z, ι z) : C(I, TorusOrbit G basis) := γ i.1 i.2
  refine ⟨Σ z, ι z, inferInstance, Γ, fun i => hLip i.1 i.2,
    fun i => hInj i.1 i.2, ?_, ?_⟩
  · intro i
    let y := i.1.1.2.val
    exact ⟨y, r y, (hChart y).2.1, hIn i.1 i.2, (hChart y).2.2.2.2⟩
  · apply measure_mono_null _ (measure_union_null hNull (measure_iUnion_null hMiss))
    rintro p ⟨hpE, hpΓ⟩
    by_cases hpCarrier : p ∈ ⋃ n, φ n '' D n
    · right
      obtain ⟨n, t, htD, rfl⟩ := mem_iUnion.mp hpCarrier
      have htRegular : φ n t ∈ A.regularOrbitLocus := hERegular hpE
      have htCharts : φ n t ∈ ⋃ y ∈ J, ball y.val (r y) := by
        rw [← hCover]
        exact htRegular
      obtain ⟨y, hyJ, hty⟩ := mem_iUnion₂.mp htCharts
      obtain ⟨m, hm⟩ := exists_nat_ge |t|
      have htBound : t ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
        constructor <;> linarith [neg_abs_le t, le_abs_self t]
      let j : 𝒥 := ⟨y, hyJ⟩
      let z : Z := ((n, j), m)
      have htS : t ∈ S z := ⟨⟨htD, htBound⟩, hty⟩
      apply mem_iUnion.mpr
      refine ⟨z, ⟨⟨t, htS, rfl⟩, ?_⟩⟩
      intro htArc
      obtain ⟨i, hi⟩ := mem_iUnion.mp htArc
      apply hpΓ
      exact mem_iUnion.mpr ⟨⟨z, i⟩, by simpa only [Γ] using hi⟩
    · exact Or.inl ⟨hpE, hpCarrier⟩

end MinMax.FlatTorus.AffineTorusAction
