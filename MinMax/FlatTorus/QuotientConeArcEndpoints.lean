import MinMax.FlatTorus.QuotientConePoints
import MinMax.FlatTorus.QuotientRegularArcDecomposition

/-! # Adjacent regular pieces at a cone point of a quotient arc -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Metric Set Topology unitInterval

private theorem existsUnique_openInterval_ending_at {U : Set ℝ} {J : Set (ℝ × ℝ)}
    (hCover : U = ⋃ p ∈ J, Ioo p.1 p.2) (hDis : J.PairwiseDisjoint (fun p => Ioo p.1 p.2))
    (hNonempty : ∀ p ∈ J, p.1 < p.2) (hEnds : ∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U)
    {t δ : ℝ} (hδ : 0 < δ) (ht : t ∉ U)
    (hLeft : Ioo (t - δ) t ⊆ U) : ∃! p : J, p.val.2 = t := by
  have hIn (p : ℝ × ℝ) (hp : p ∈ J) : Ioo p.1 p.2 ⊆ U := by
    rw [hCover]
    exact fun _ ht => mem_iUnion₂.mpr ⟨p, hp, ht⟩
  have hL : t - δ / 2 ∈ U := hLeft ⟨by linarith, by linarith⟩
  rw [hCover] at hL
  obtain ⟨p, hp, hP⟩ := mem_iUnion₂.mp hL
  have h₁ : p.2 ≤ t := le_of_not_gt fun h => ht (hIn p hp ⟨by linarith [hP.1], h⟩)
  have h₂ : t ≤ p.2 := le_of_not_gt fun h => (hEnds p hp).2 (hLeft ⟨by linarith [hP.2], h⟩)
  have hP₂ : p.2 = t := le_antisymm h₁ h₂
  refine ⟨⟨p, hp⟩, hP₂, ?_⟩
  intro q hq
  by_contra hne
  have hD := hDis q.property hp (fun h => hne (Subtype.ext h))
  have hq₀ : q.val.1 < t := (hNonempty q.val q.property).trans_le hq.le
  have hp₀ : p.1 < t := (hNonempty p hp).trans_le hP₂.le
  let v := (max p.1 q.val.1 + t) / 2
  have hv : max p.1 q.val.1 < v ∧ v < t := by
    have hm := max_lt_iff.mpr ⟨hp₀, hq₀⟩
    dsimp [v]
    constructor <;> linarith
  have hvQ : v ∈ Ioo q.val.1 q.val.2 := ⟨(le_max_right _ _).trans_lt hv.1, hq.symm ▸ hv.2⟩
  have hvP : v ∈ Ioo p.1 p.2 := ⟨(le_max_left _ _).trans_lt hv.1, hP₂.symm ▸ hv.2⟩
  exact disjoint_left.mp hD hvQ hvP

private theorem existsUnique_openInterval_starting_at {U : Set ℝ} {J : Set (ℝ × ℝ)}
    (hCover : U = ⋃ p ∈ J, Ioo p.1 p.2) (hDis : J.PairwiseDisjoint (fun p => Ioo p.1 p.2))
    (hNonempty : ∀ p ∈ J, p.1 < p.2) (hEnds : ∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U)
    {t δ : ℝ} (hδ : 0 < δ) (ht : t ∉ U)
    (hRight : Ioo t (t + δ) ⊆ U) : ∃! p : J, p.val.1 = t := by
  have hIn (p : ℝ × ℝ) (hp : p ∈ J) : Ioo p.1 p.2 ⊆ U := by
    rw [hCover]
    exact fun _ ht => mem_iUnion₂.mpr ⟨p, hp, ht⟩
  have hR : t + δ / 2 ∈ U := hRight ⟨by linarith, by linarith⟩
  rw [hCover] at hR
  obtain ⟨p, hp, hP⟩ := mem_iUnion₂.mp hR
  have h₁ : t ≤ p.1 := le_of_not_gt fun h => ht (hIn p hp ⟨h, by linarith [hP.2]⟩)
  have h₂ : p.1 ≤ t := le_of_not_gt fun h => (hEnds p hp).1 (hRight ⟨h, by linarith [hP.1]⟩)
  have hP₁ : p.1 = t := le_antisymm h₂ h₁
  refine ⟨⟨p, hp⟩, hP₁, ?_⟩
  intro q hq
  by_contra hne
  have hD := hDis q.property hp (fun h => hne (Subtype.ext h))
  have hq₁ : t < q.val.2 := hq.ge.trans_lt (hNonempty q.val q.property)
  have hp₁ : t < p.2 := hP₁.ge.trans_lt (hNonempty p hp)
  let v := (t + min p.2 q.val.2) / 2
  have hv : t < v ∧ v < min p.2 q.val.2 := by
    have hm := lt_min hp₁ hq₁
    dsimp [v]
    constructor <;> linarith
  have hvQ : v ∈ Ioo q.val.1 q.val.2 := ⟨hq.symm ▸ hv.1, hv.2.trans_le (min_le_right _ _)⟩
  have hvP : v ∈ Ioo p.1 p.2 := ⟨hP₁.symm ▸ hv.1, hv.2.trans_le (min_le_left _ _)⟩
  exact disjoint_left.mp hD hvQ hvP

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem exists_regular_window_at_nonmirror_endpoint
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) : letI := A.torusMulAction
    ∀ (f : ℝ → TorusOrbit G basis), Continuous f → InjOn f (Ioo 0 1) →
      ∀ t, t ∉ Ioo (0 : ℝ) 1 → f t ∉ A.quotientMirrorLocus →
      ∃ r > 0, ∀ s ∈ Ioo (0 : ℝ) 1, |s - t| < r → f s ∈ A.regularOrbitLocus := by
  let _ := A.torusMulAction
  intro f hf hInj t ht hMir
  have hV : ∃ V : Set (TorusOrbit G basis), IsOpen V ∧ f t ∈ V ∧ V \ {f t} ⊆ A.regularOrbitLocus := by
    by_cases hReg : f t ∈ A.regularOrbitLocus
    · exact ⟨A.regularOrbitLocus, A.isOpen_regularOrbitLocus, hReg, sdiff_subset⟩
    · exact A.exists_regular_punctured_neighborhood_of_quotientConeLocus hEff (f t) ⟨hReg, hMir⟩
  obtain ⟨V, hVOpen, hVt, hVPunctured⟩ := hV
  let B := Ioo (0 : ℝ) 1 ∩ f ⁻¹' {f t}
  have hB : B.Subsingleton := fun s hs u hu =>
    hInj hs.1 hu.1 ((mem_singleton_iff.mp hs.2).trans (mem_singleton_iff.mp hu.2).symm)
  have hOpen : IsOpen ((f ⁻¹' V) \ B) := (hVOpen.preimage hf).sdiff hB.finite.isClosed
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpen t ⟨hVt, fun h => ht h.1⟩
  refine ⟨r, hr, fun s hs hAbs => ?_⟩
  have hS : s ∈ (f ⁻¹' V) \ B := hBall (by rwa [mem_ball, Real.dist_eq])
  exact hVPunctured ⟨hS.1, fun h => hS.2 ⟨hs, h⟩⟩

/-- At each original endpoint whose image is away from the mirrors,
exactly one regular interval is incident on the inward side. -/
theorem existsUnique_regularPieces_adjacent_of_nonmirror_ends
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∀ (γ : C(I, TorusOrbit G basis)), InjOn γ (Ioo (0 : I) 1) →
      let f := (γ : I → TorusOrbit G basis) ∘ projIcc 0 1 zero_le_one
      let U := Ioo (0 : ℝ) 1 ∩ f ⁻¹' A.regularOrbitLocus
      ∀ (J : Set (ℝ × ℝ)), U = (⋃ p ∈ J, Ioo p.1 p.2) →
        J.PairwiseDisjoint (fun p => Ioo p.1 p.2) →
        (∀ p ∈ J, p.1 < p.2) → (∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U) →
        (f 0 ∉ A.quotientMirrorLocus → ∃! p : J, p.val.1 = 0) ∧
        (f 1 ∉ A.quotientMirrorLocus → ∃! p : J, p.val.2 = 1) := by
  let _ := A.torusMulAction
  intro γ hInj f U J hCover hDis hNonempty hEnds
  have hF : Continuous f := γ.continuous.comp continuous_projIcc
  have hIF : InjOn f (Ioo 0 1) := injOn_clamped_unitInterval hInj
  constructor
  · intro hMir
    have hn : (0 : ℝ) ∉ Ioo 0 1 := fun h => (lt_irrefl _ h.1)
    obtain ⟨r, hr, hNear⟩ := A.exists_regular_window_at_nonmirror_endpoint hEff f hF hIF 0 hn hMir
    apply existsUnique_openInterval_starting_at hCover hDis hNonempty hEnds (lt_min hr zero_lt_one)
      (fun h => hn h.1)
    intro s hs
    have hLt : s < min r 1 := by simpa only [zero_add] using hs.2
    have hS : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hLt.trans_le (min_le_right _ _)⟩
    refine ⟨hS, hNear s hS ?_⟩
    rw [sub_zero, abs_of_pos hs.1]
    exact hLt.trans_le (min_le_left _ _)
  · intro hMir
    have hn : (1 : ℝ) ∉ Ioo 0 1 := fun h => (lt_irrefl _ h.2)
    obtain ⟨r, hr, hNear⟩ := A.exists_regular_window_at_nonmirror_endpoint hEff f hF hIF 1 hn hMir
    apply existsUnique_openInterval_ending_at hCover hDis hNonempty hEnds (lt_min hr zero_lt_one)
      (fun h => hn h.1)
    intro s hs
    have hS : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1, min_le_right r 1], hs.2⟩
    refine ⟨hS, hNear s hS ?_⟩
    rw [abs_of_neg (sub_neg.mpr hs.2)]
    linarith [hs.1, min_le_left r 1]

/-- An interior time at an interior cone orbit in a simple quotient arc
is the final time of exactly one regular piece and the initial time of
exactly one regular piece. -/
theorem existsUnique_regularPieces_adjacent_of_coneTime
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∀ (γ : C(I, TorusOrbit G basis)), InjOn γ (Ioo (0 : I) 1) →
      let f := (γ : I → TorusOrbit G basis) ∘ projIcc 0 1 zero_le_one
      let U := Ioo (0 : ℝ) 1 ∩ f ⁻¹' A.regularOrbitLocus
      ∀ (J : Set (ℝ × ℝ)), U = (⋃ p ∈ J, Ioo p.1 p.2) →
        J.PairwiseDisjoint (fun p => Ioo p.1 p.2) →
        (∀ p ∈ J, p.1 < p.2) → (∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U) →
        ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ A.quotientConeLocus →
          (∃! p : J, p.val.2 = t) ∧ (∃! p : J, p.val.1 = t) := by
  let _ := A.torusMulAction
  intro γ hInj f U J hCover hDis hNonempty hEnds t ht hCone
  have hF : Continuous f := γ.continuous.comp continuous_projIcc
  have hIF : InjOn f (Ioo 0 1) := injOn_clamped_unitInterval hInj
  have hnU : t ∉ U := fun h => hCone.1 h.2
  obtain ⟨V, hV, hFt, hPunctured⟩ :=
    A.exists_regular_punctured_neighborhood_of_quotientConeLocus hEff (f t) hCone
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp (hV.preimage hF) t hFt
  let δ := min r (min t (1 - t))
  have hδ : 0 < δ := lt_min hr (lt_min ht.1 (sub_pos.mpr ht.2))
  have hδr : δ ≤ r := min_le_left _ _
  have hδ₀ : δ ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁ : δ ≤ 1 - t := (min_le_right _ _).trans (min_le_right _ _)
  have hReg (s : ℝ) (hs : s ∈ Ioo (t - δ) (t + δ)) (hne : s ≠ t) : s ∈ U := by
    have hS : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hSv : f s ∈ V := hBall (by
      rw [Metric.mem_ball, Real.dist_eq]
      apply abs_lt.mpr
      constructor <;> linarith [hs.1, hs.2])
    exact ⟨hS, hPunctured ⟨hSv, fun h => hne (hIF hS ht (mem_singleton_iff.mp h))⟩⟩
  refine ⟨existsUnique_openInterval_ending_at hCover hDis hNonempty hEnds hδ hnU ?_,
    existsUnique_openInterval_starting_at hCover hDis hNonempty hEnds hδ hnU ?_⟩
  · intro s hs
    exact hReg s ⟨hs.1, by linarith [hs.2]⟩ hs.2.ne
  · intro s hs
    exact hReg s ⟨by linarith [hs.1], hs.2⟩ hs.1.ne'

/-- The two regular pieces incident at an interior cone time contribute
zero to its relative endpoint coefficient modulo two. -/
theorem regularPieces_endpointParity_of_coneTime
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∀ (γ : C(I, TorusOrbit G basis)), InjOn γ (Ioo (0 : I) 1) →
      let f := (γ : I → TorusOrbit G basis) ∘ projIcc 0 1 zero_le_one
      let U := Ioo (0 : ℝ) 1 ∩ f ⁻¹' A.regularOrbitLocus
      ∀ (J : Set (ℝ × ℝ)), U = (⋃ p ∈ J, Ioo p.1 p.2) →
        J.PairwiseDisjoint (fun p => Ioo p.1 p.2) →
        (∀ p ∈ J, p.1 < p.2) → (∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U) →
        ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ A.quotientConeLocus →
          (Nat.card {p : J // p.val.2 = t} : ZMod 2) + (Nat.card {p : J // p.val.1 = t} : ZMod 2) = 0 := by
  let _ := A.torusMulAction
  intro γ hInj f U J hCover hDis hNonempty hEnds t ht hCone
  obtain ⟨hLeft, hRight⟩ :=
    A.existsUnique_regularPieces_adjacent_of_coneTime hEff γ hInj J hCover hDis hNonempty hEnds t ht hCone
  have hCard {P : J → Prop} (h : ∃! p : J, P p) : Nat.card {p : J // P p} = 1 := by
    obtain ⟨p, hp, hu⟩ := h
    exact Nat.card_eq_one_iff_exists.mpr ⟨⟨p, hp⟩, fun q => Subtype.ext (hu q.val q.property)⟩
  rw [hCard hLeft, hCard hRight]
  decide

end MinMax.FlatTorus.AffineTorusAction
