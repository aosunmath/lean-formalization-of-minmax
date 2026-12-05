import MinMax.FlatTorus.BoundedSubsetPlanePathCover
import MinMax.FlatTorus.QuotientRegularEmbeddedArcCover
import MinMax.FlatTorus.QuotientRegularPlanarIsometricCover
import MinMax.FlatTorus.TorusBiLipschitzArcPatches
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

/-- Compact bi-Lipschitz parameter patches on an embedded torus arc remain
compact bi-Lipschitz patches after transport through a regular quotient ball,
and their images cover the quotient arc up to Hausdorff length zero. -/
theorem exists_compact_biLipschitz_quotientArc_patches_of_torusArc_in_ball
    (x : Torus basis) {r : ℝ}
    (hIso : letI := A.torusMulAction
      letI := A.orbitMetric
      Isometry (fun z : ball x r => torusOrbitProjection G basis z.val))
    (β : EmbeddedTorusArc basis) (hβIn : range β.path ⊆ ball x r) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let q := torusOrbitProjection G basis
    let γ : C(I, TorusOrbit G basis) :=
      ⟨fun t => q (β.path t),
        A.lipschitzWith_orbitProjection.continuous.comp β.path.continuous⟩
    ∃ Q : ℕ → Set I,
      (∀ n, IsCompact (Q n)) ∧
      (μH[1] : Measure (TorusOrbit G basis))
        (range γ \ ⋃ n, γ '' Q n) = 0 ∧
      (∀ n, ∃ m : ℝ, 0 < m ∧ ∀ u ∈ Q n, ∀ v ∈ Q n,
        m * dist u v ≤ dist (γ u) (γ v)) ∧
      ∀ n, ∃ C : NNReal, LipschitzOnWith C (invFun γ) (γ '' Q n) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  let γ : C(I, TorusOrbit G basis) :=
    ⟨fun t => q (β.path t),
      A.lipschitzWith_orbitProjection.continuous.comp β.path.continuous⟩
  obtain ⟨Q, hQCompact, hQVariation, hQLower⟩ :=
    exists_compact_biLipschitz_torusArc_patches β.initialLift β.path β.projects
      β.lipschitz β.injective
  have hTorusNull : (μH[1] : Measure (Torus basis))
      (range β.path \ ⋃ n, β.path '' Q n) = 0 :=
    hausdorffMeasure_range_sdiff_iUnion_arcImages_eq_zero
      β.initialLift β.path β.projects β.lipschitz β.injective Q
      (fun n => (hQCompact n).isClosed.measurableSet) hQVariation
  let D := range β.path \ ⋃ n, β.path '' Q n
  have hqLip : LipschitzWith 1 q := A.lipschitzWith_orbitProjection
  have hqNull : (μH[1] : Measure (TorusOrbit G basis)) (q '' D) = 0 := by
    have h := hqLip.hausdorffMeasure_image_le (d := 1) zero_le_one D
    change (μH[1] : Measure (TorusOrbit G basis)) (q '' D) ≤ _ at h
    rw [hTorusNull, mul_zero] at h
    exact le_antisymm h bot_le
  have hγInj : Injective γ := by
    intro u v huv
    let u' : ball x r := ⟨β.path u, hβIn (mem_range_self u)⟩
    let v' : ball x r := ⟨β.path v, hβIn (mem_range_self v)⟩
    have huv' : (fun z : ball x r => q z.val) u' =
        (fun z : ball x r => q z.val) v' := huv
    exact β.injective (congrArg Subtype.val (hIso.injective huv'))
  have hQuotLower : ∀ n, ∃ m : ℝ, 0 < m ∧ ∀ u ∈ Q n, ∀ v ∈ Q n,
      m * dist u v ≤ dist (γ u) (γ v) := by
    intro n
    obtain ⟨m, hm, hLower⟩ := hQLower n
    refine ⟨m, hm, fun u hu v hv => ?_⟩
    let u' : ball x r := ⟨β.path u, hβIn (mem_range_self u)⟩
    let v' : ball x r := ⟨β.path v, hβIn (mem_range_self v)⟩
    calc
      m * dist u v ≤ dist (β.path u) (β.path v) := hLower u hu v hv
      _ = dist u' v' := rfl
      _ = dist (q (β.path u)) (q (β.path v)) := (hIso.dist_eq u' v').symm
      _ = dist (γ u) (γ v) := rfl
  refine ⟨Q, hQCompact, measure_mono_null ?_ hqNull, hQuotLower, ?_⟩
  · rintro y ⟨⟨t, rfl⟩, htNot⟩
    refine ⟨β.path t, ⟨⟨t, rfl⟩, ?_⟩, rfl⟩
    intro htSome
    obtain ⟨n, u, hu, hut⟩ := mem_iUnion.mp htSome
    apply htNot
    exact mem_iUnion.mpr ⟨n, u, hu, congrArg q hut⟩
  · intro n
    obtain ⟨m, hm, hLower⟩ := hQuotLower n
    let C : NNReal := ⟨m⁻¹, (inv_pos.mpr hm).le⟩
    refine ⟨C, LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨v, hv, rfl⟩ := hz
    rw [leftInverse_invFun hγInj u, leftInverse_invFun hγInj v]
    change dist u v ≤ m⁻¹ * dist (γ u) (γ v)
    calc
      dist u v = m⁻¹ * (m * dist u v) := by field_simp [ne_of_gt hm]
      _ ≤ m⁻¹ * dist (γ u) (γ v) :=
        mul_le_mul_of_nonneg_left (hLower u hu v hv) (inv_nonneg.mpr hm.le)

/-- A bounded planar Lipschitz carrier lying in one regular chart has a
countable embedded Lipschitz quotient-arc cover contained in that chart. -/
theorem exists_countable_quotient_arc_patch_cover_image_of_lipschitzOn_bounded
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
    ∃ (ι : Type) (_ : Countable ι) (β : ι → EmbeddedTorusArc basis)
      (γ : ι → C(I, TorusOrbit G basis)) (Q : ι → ℕ → Set I),
      (∀ i, range (β i).path ⊆ ball (x : Torus basis) r) ∧
      (∀ i t, γ i t = torusOrbitProjection G basis ((β i).path t)) ∧
      (∀ i, ∃ L : NNReal, LipschitzWith L (γ i)) ∧
      (∀ i, Injective (γ i)) ∧
      (∀ i, range (γ i) ⊆ ball (P x) r) ∧
      (∀ i n, IsCompact (Q i n)) ∧
      (∀ i, (μH[1] : Measure (TorusOrbit G basis))
        (range (γ i) \ ⋃ n, γ i '' Q i n) = 0) ∧
      (∀ i n, ∃ C : NNReal,
        LipschitzOnWith C (invFun (γ i)) (γ i '' Q i n)) ∧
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
  have hqLip : LipschitzWith 1 q := A.lipschitzWith_orbitProjection
  let γ (i : ι) : C(I, TorusOrbit G basis) :=
    ⟨fun t => q ((β i).path t),
      hqLip.continuous.comp (β i).path.continuous⟩
  have hγLip (i : ι) : LipschitzWith (β i).lipConstant (γ i) := by
    change LipschitzWith (β i).lipConstant (q ∘ (β i).path)
    simpa only [one_mul] using hqLip.comp (β i).lipschitz
  have hγInj (i : ι) : Injective (γ i) := by
    intro u v huv
    let u' : ball (x : Torus basis) r :=
      ⟨(β i).path u, hβIn i (mem_range_self u)⟩
    let v' : ball (x : Torus basis) r :=
      ⟨(β i).path v, hβIn i (mem_range_self v)⟩
    have huv' : (fun z : ball (x : Torus basis) r => q z.val) u' =
        (fun z : ball (x : Torus basis) r => q z.val) v' := huv
    exact (β i).injective (congrArg Subtype.val (hIso.injective huv'))
  have hγIn (i : ι) : range (γ i) ⊆ ball (P x) r := by
    rintro _ ⟨t, rfl⟩
    let u : ball (x : Torus basis) r :=
      ⟨(β i).path t, hβIn i (mem_range_self t)⟩
    let v : ball (x : Torus basis) r := ⟨x, mem_ball_self hr⟩
    change dist (q ((β i).path t)) (q (x : Torus basis)) < r
    rw [show dist (q ((β i).path t)) (q (x : Torus basis)) = dist u v from
      hIso.dist_eq u v]
    exact u.property
  let R := T \ ⋃ i, range (β i).path
  have hqR : (μH[1] : Measure (TorusOrbit G basis)) (q '' R) = 0 := by
    have h := hqLip.hausdorffMeasure_image_le (d := 1) zero_le_one R
    change (μH[1] : Measure (TorusOrbit G basis)) (q '' R) ≤ _ at h
    rw [hβNull', mul_zero] at h
    exact le_antisymm h bot_le
  have hγNull : (μH[1] : Measure (TorusOrbit G basis))
      (q '' T \ ⋃ i, range (γ i)) = 0 := by
    apply measure_mono_null _ hqR
    rintro y ⟨⟨z, hzT, rfl⟩, hzNot⟩
    refine ⟨z, ⟨hzT, ?_⟩, rfl⟩
    intro hzArc
    obtain ⟨i, t, ht⟩ := mem_iUnion.mp hzArc
    apply hzNot
    exact mem_iUnion.mpr ⟨i, t, congrArg q ht⟩
  have hPatch (i : ι) :
      ∃ Q : ℕ → Set I,
        (∀ n, IsCompact (Q n)) ∧
        (μH[1] : Measure (TorusOrbit G basis))
          (range (γ i) \ ⋃ n, γ i '' Q n) = 0 ∧
        (∀ n, ∃ m : ℝ, 0 < m ∧ ∀ u ∈ Q n, ∀ v ∈ Q n,
          m * dist u v ≤ dist (γ i u) (γ i v)) ∧
        ∀ n, ∃ C : NNReal,
          LipschitzOnWith C (invFun (γ i)) (γ i '' Q n) := by
    simpa only [γ] using
      A.exists_compact_biLipschitz_quotientArc_patches_of_torusArc_in_ball
        (x : Torus basis) hIso (β i) (hβIn i)
  choose Q hQCompact hQNull _hQLower hQInv using hPatch
  refine ⟨ι, hι, β, γ, Q, hβIn, fun _ _ => rfl,
    fun i => ⟨(β i).lipConstant, hγLip i⟩, hγInj, hγIn,
    hQCompact, hQNull, hQInv, ?_⟩
  simpa only [P, T, image_image] using hγNull

/-- An independently specified countably Lipschitz real-parameter carrier in
the regular affine quotient admits a countable atlas of embedded Lipschitz
quotient arcs.  The output retains each regular isometric ball chart, its
embedded torus lift, and compact parameter patches on which the quotient-arc
parameter inverse is Lipschitz.  Only Hausdorff-length-null subsets of the
carrier and of the individual patch decompositions are omitted. -/
theorem exists_countable_regular_quotient_arc_patch_atlas :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let P (p : Plane) := torusOrbitProjection G basis (p : Torus basis)
    ∀ (E : Set (TorusOrbit G basis))
      (φ : ℕ → ℝ → TorusOrbit G basis) (D : ℕ → Set ℝ) (K : ℕ → NNReal),
    (∀ n, LipschitzOnWith (K n) (φ n) (D n)) →
    E ⊆ A.regularOrbitLocus →
    (μH[1] : Measure (TorusOrbit G basis))
      (E \ ⋃ n, φ n '' D n) = 0 →
    ∃ (ι : Type) (_ : Countable ι) (x : ι → Plane)
      (y : ι → TorusOrbit G basis) (r : ι → ℝ)
      (e : ∀ i, ball (x i) (r i) ≃ᵢ ball (y i) (r i))
      (β : ι → EmbeddedTorusArc basis)
      (γ : ι → C(I, TorusOrbit G basis)) (Q : ι → ℕ → Set I),
      (∀ i, 0 < r i) ∧
      (∀ i, P (x i) = y i) ∧
      (∀ i z, (e i z).val = P z.val) ∧
      (∀ i, Isometry (fun z : ball ((x i : Plane) : Torus basis) (r i) =>
        torusOrbitProjection G basis z.val)) ∧
      (∀ i, range (β i).path ⊆ ball ((x i : Plane) : Torus basis) (r i)) ∧
      (∀ i t, γ i t = torusOrbitProjection G basis ((β i).path t)) ∧
      (∀ i, ∃ L : NNReal, LipschitzWith L (γ i)) ∧
      (∀ i, Injective (γ i)) ∧
      (∀ i, range (γ i) ⊆ ball (y i) (r i) ∧
        ball (y i) (r i) ⊆ A.regularOrbitLocus) ∧
      (∀ i n, IsCompact (Q i n)) ∧
      (∀ i, (μH[1] : Measure (TorusOrbit G basis))
        (range (γ i) \ ⋃ n, γ i '' Q i n) = 0) ∧
      (∀ i n, ∃ C : NNReal,
        LipschitzOnWith C (invFun (γ i)) (γ i '' Q i n)) ∧
      (μH[1] : Measure (TorusOrbit G basis))
        (E \ ⋃ i, range (γ i)) = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  dsimp only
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
      ∃ (ι : Type) (_ : Countable ι) (β : ι → EmbeddedTorusArc basis)
        (γ : ι → C(I, TorusOrbit G basis)) (Q : ι → ℕ → Set I),
        (∀ i, range (β i).path ⊆ ball ((c z.1.2.val : Plane) : Torus basis)
          (r z.1.2.val)) ∧
        (∀ i t, γ i t = torusOrbitProjection G basis ((β i).path t)) ∧
        (∀ i, ∃ L : NNReal, LipschitzWith L (γ i)) ∧
        (∀ i, Injective (γ i)) ∧
        (∀ i, range (γ i) ⊆ ball z.1.2.val.val (r z.1.2.val)) ∧
        (∀ i n, IsCompact (Q i n)) ∧
        (∀ i, (μH[1] : Measure (TorusOrbit G basis))
          (range (γ i) \ ⋃ n, γ i '' Q i n) = 0) ∧
        (∀ i n, ∃ C : NNReal,
          LipschitzOnWith C (invFun (γ i)) (γ i '' Q i n)) ∧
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
    obtain ⟨ι, hι, β, γ, Q, hβIn, hEq, hLip, hInj, hIn,
        hQCompact, hQNull, hQInv, hMiss⟩ :=
      A.exists_countable_quotient_arc_patch_cover_image_of_lipschitzOn_bounded
        (c z.1.2.val) (hChart z.1.2.val).2.1
        (hChart z.1.2.val).2.2.2.1 (F z) hBound hab hFLip hFIn
    refine ⟨ι, hι, β, γ, Q, hβIn, hEq, hLip, hInj, ?_,
      hQCompact, hQNull, hQInv, ?_⟩
    · intro i
      simpa only [P, (hChart z.1.2.val).1] using hIn i
    · rw [← hImage z]
      exact hMiss
  choose ι hι β γ Q hβIn hEq hLip hInj hIn hQCompact hQNull hQInv hMiss using hPiece
  let _ (z : Z) : Countable (ι z) := hι z
  let X (i : Σ z, ι z) : Plane := c i.1.1.2.val
  let Y (i : Σ z, ι z) : TorusOrbit G basis := i.1.1.2.val
  let R (i : Σ z, ι z) : ℝ := r i.1.1.2.val
  let E' (i : Σ z, ι z) : ball (X i) (R i) ≃ᵢ ball (Y i) (R i) :=
    e i.1.1.2.val
  let B (i : Σ z, ι z) : EmbeddedTorusArc basis := β i.1 i.2
  let Γ (i : Σ z, ι z) : C(I, TorusOrbit G basis) := γ i.1 i.2
  let Patch (i : Σ z, ι z) (n : ℕ) : Set I := Q i.1 i.2 n
  refine ⟨Σ z, ι z, inferInstance, X, Y, R, E', B, Γ, Patch,
    fun i => (hChart i.1.1.2.val).2.1, ?_, ?_, ?_, ?_, ?_,
    fun i => hLip i.1 i.2, fun i => hInj i.1 i.2, ?_,
    fun i n => hQCompact i.1 i.2 n, fun i => hQNull i.1 i.2,
    fun i n => hQInv i.1 i.2 n, ?_⟩
  · intro i
    simpa only [P, X, Y] using (hChart i.1.1.2.val).1
  · intro i z
    simpa only [E', X, Y, R] using (hChart i.1.1.2.val).2.2.1 z
  · intro i
    simpa only [X, R] using (hChart i.1.1.2.val).2.2.2.1
  · intro i
    simpa only [B, X, R] using hβIn i.1 i.2
  · intro i t
    simpa only [B, Γ] using hEq i.1 i.2 t
  · intro i
    constructor
    · simpa only [Γ, Y, R] using hIn i.1 i.2
    · simpa only [Y, R] using
        (hChart i.1.1.2.val).2.2.2.2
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


/-- Embedded arc coverage of a bounded planar carrier in a regular chart. -/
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
  obtain ⟨ι, hι, _, γ, _, _, _, hLip, hInj, hIn, _, _, _, hNull⟩ :=
    A.exists_countable_quotient_arc_patch_cover_image_of_lipschitzOn_bounded x hr hIso f hS hab hf hIn
  exact ⟨ι, hι, γ, hLip, hInj, hIn, hNull⟩

/-- An embedded arc atlas of the regular orbit locus, forgetting the compact patches. -/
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
  intro E φ D K hφ hRegular hMiss
  obtain ⟨ι, hι, _, y, r, _, _, γ, _, hr, _, _, _, _, _, hLip, hInj, hIn, _, _, _, hNull⟩ :=
    A.exists_countable_regular_quotient_arc_patch_atlas E φ D K hφ hRegular hMiss
  exact ⟨ι, hι, γ, hLip, hInj, fun i => ⟨⟨y i, (hIn i).2 (mem_ball_self (hr i))⟩,
    r i, hr i, (hIn i).1, (hIn i).2⟩, hNull⟩

end MinMax.FlatTorus.AffineTorusAction
