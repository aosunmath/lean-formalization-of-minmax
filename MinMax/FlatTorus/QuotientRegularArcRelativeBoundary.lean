import MinMax.FlatTorus.QuotientConeArcEndpoints

/-! # Relative endpoint counts for the regular pieces of a simple arc -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Set Topology unitInterval

private theorem finite_endpoint_fiber_and_ncard {Q J : Type*} [DecidableEq Q] (f : ℝ → Q) (U : Set ℝ) (q : Q)
    (τ : J → ℝ) (e : ℝ) (he : e ∉ Ioo (0 : ℝ) 1)
    (hParam : ∀ p, τ p = e ∨ τ p ∈ Ioo (0 : ℝ) 1) (hOutside : ∀ p, τ p ∉ U)
    (hInj : InjOn f (Ioo 0 1))
    (hEnds : f e = q → ∃! p, τ p = e)
    (hInner : ∀ t ∈ Ioo (0 : ℝ) 1, f t = q → t ∉ U → ∃! p, τ p = t) :
    let S := {t ∈ Ioo (0 : ℝ) 1 | f t = q ∧ t ∉ U}
    let E := {p : J | f (τ p) = q}
    E.Finite ∧ E.ncard = (if f e = q then 1 else 0) + S.ncard := by
  classical
  intro S E
  let T := if f e = q then {e} ∪ S else S
  have hS : S.Subsingleton := fun x hx y hy => hInj hx.1 hy.1 (hx.2.1.trans hy.2.1.symm)
  have hFinite : T.Finite := by
    by_cases h : f e = q
    · simpa only [T, ite_eq_left h] using (finite_singleton e).union hS.finite
    · simpa only [T, ite_eq_right h] using hS.finite
  have hMap (p : E) : τ p.val ∈ T := by
    rcases hParam p.val with h | h
    · have hq : f e = q := by rw [← h]; exact p.property
      simp [T, hq, h]
    · have hp : τ p.val ∈ S := ⟨h, p.property, hOutside p.val⟩
      by_cases hq : f e = q <;> simp [T, hq, hp]
  have hLift (t : T) : f t.val = q ∧ ∃! p : J, τ p = t.val := by
    by_cases h : f e = q
    · have ht : t.val ∈ {e} ∪ S := by simpa only [T, ite_eq_left h] using t.property
      rcases ht with ht | ht
      · have ht' : t.val = e := mem_singleton_iff.mp ht
        rw [ht']
        exact ⟨h, hEnds h⟩
      · exact ⟨ht.2.1, hInner t.val ht.1 ht.2.1 ht.2.2⟩
    · have ht : t.val ∈ S := by simpa only [T, ite_eq_right h] using t.property
      exact ⟨ht.2.1, hInner t.val ht.1 ht.2.1 ht.2.2⟩
  let F (p : E) : T := ⟨τ p.val, hMap p⟩
  have hF : Function.Bijective F := by
    constructor
    · intro p p' h
      apply Subtype.ext
      exact (hLift (F p)).2.unique rfl (congrArg Subtype.val h).symm
    · intro t
      obtain ⟨p, hp, _⟩ := (hLift t).2
      refine ⟨⟨p, ?_⟩, Subtype.ext hp⟩
      change f (τ p) = q
      exact hp.symm ▸ (hLift t).1
  let _ : Finite T := hFinite.to_subtype
  let _ : Finite E := Finite.of_injective F hF.1
  refine ⟨Set.toFinite _, ?_⟩
  have hCard : E.ncard = T.ncard := Nat.card_congr (Equiv.ofBijective F hF)
  rw [hCard]
  by_cases h : f e = q
  · have hDis : Disjoint ({e} : Set ℝ) S := by
      rw [disjoint_left]
      rintro x hx hxS
      exact he ((mem_singleton_iff.mp hx) ▸ hxS.1)
    simp only [T, ite_eq_left h, ncard_union_eq hDis (finite_singleton e) hS.finite, ncard_singleton]
  · simp [T, h]

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- At each interior quotient orbit, only finitely many regular pieces
contribute an endpoint. Their relative mod-two boundary is the projected
boundary of the original simple arc. -/
theorem regularPieces_endpoint_count_eq_projected_boundary
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∀ (γ : C(I, TorusOrbit G basis)), InjOn γ (Ioo (0 : I) 1) →
      let f := (γ : I → TorusOrbit G basis) ∘ projIcc 0 1 zero_le_one
      let U := Ioo (0 : ℝ) 1 ∩ f ⁻¹' A.regularOrbitLocus
      ∀ (J : Set (ℝ × ℝ)), U = (⋃ p ∈ J, Ioo p.1 p.2) →
        J.PairwiseDisjoint (fun p => Ioo p.1 p.2) →
        (∀ p ∈ J, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) → (∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U) →
        ∀ q ∉ A.quotientMirrorLocus,
          let S := {p : J | f p.val.1 = q}
          let T := {p : J | f p.val.2 = q}
          S.Finite ∧ T.Finite ∧ (T.ncard : ZMod 2) - (S.ncard : ZMod 2) =
            (Finsupp.single (f 1) (1 : ZMod 2) - Finsupp.single (f 0) (1 : ZMod 2)) q := by
  classical
  let _ := A.torusMulAction
  intro γ hInj f U J hCover hDis hBounds hEnds q hMir S T
  have hNonempty (p) (hp : p ∈ J) : p.1 < p.2 := (hBounds p hp).2.1
  have hInjF : InjOn f (Ioo 0 1) := injOn_clamped_unitInterval hInj
  have hZero : (0 : ℝ) ∉ Ioo 0 1 := fun h => lt_irrefl _ h.1
  have hOne : (1 : ℝ) ∉ Ioo 0 1 := fun h => lt_irrefl _ h.2
  obtain ⟨hS₀, hT₁⟩ := A.existsUnique_regularPieces_adjacent_of_nonmirror_ends
    hEff γ hInj J hCover hDis hNonempty hEnds
  have hInner (t : ℝ) (ht : t ∈ Ioo 0 1) (hq : f t = q) (hn : t ∉ U) :
      (∃! p : J, p.val.2 = t) ∧ (∃! p : J, p.val.1 = t) := by
    have hCone : f t ∈ A.quotientConeLocus :=
      ⟨fun h => hn ⟨ht, h⟩, hq.symm ▸ hMir⟩
    exact A.existsUnique_regularPieces_adjacent_of_coneTime
      hEff γ hInj J hCover hDis hNonempty hEnds t ht hCone
  have hStart (p : J) : p.val.1 = 0 ∨ p.val.1 ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨h₀, h₁, h₂⟩ := hBounds p.val p.property
    rcases h₀.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, h₁.trans_le h₂⟩
  have hFinish (p : J) : p.val.2 = 1 ∨ p.val.2 ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨h₀, h₁, h₂⟩ := hBounds p.val p.property
    rcases h₂.eq_or_lt with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h₀.trans_lt h₁, h⟩
  obtain ⟨hSF, hSC⟩ := finite_endpoint_fiber_and_ncard f U q (fun p : J => p.val.1) 0 hZero
    hStart (fun p => (hEnds p.val p.property).1) hInjF (fun h => hS₀ (by
      change f 0 ∉ A.quotientMirrorLocus
      rwa [h]))
    (fun t ht hq hn => (hInner t ht hq hn).2)
  obtain ⟨hTF, hTC⟩ := finite_endpoint_fiber_and_ncard f U q (fun p : J => p.val.2) 1 hOne
    hFinish (fun p => (hEnds p.val p.property).2) hInjF (fun h => hT₁ (by
      change f 1 ∉ A.quotientMirrorLocus
      rwa [h]))
    (fun t ht hq hn => (hInner t ht hq hn).1)
  exact ⟨hSF, hTF, by
    change (({p : J | f p.val.2 = q} : Set J).ncard : ZMod 2) -
      (({p : J | f p.val.1 = q} : Set J).ncard : ZMod 2) = _
    rw [hSC, hTC, Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub, Finsupp.sub_apply]
    by_cases h₁ : f 1 = q <;> by_cases h₀ : f 0 = q <;> simp [h₁, h₀]⟩

end MinMax.FlatTorus.AffineTorusAction
