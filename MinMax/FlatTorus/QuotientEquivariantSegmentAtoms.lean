import MinMax.FlatTorus.QuotientEquivariantSegmentCuts

/-! # Consecutive atoms under affine transport of exact segment refinements -/

namespace MinMax.FlatTorus.ShortTorusSegment.Subdivision

open Set

variable {basis : LatticeBasis} {P Q : ShortTorusSegment basis}

/-- Ordered subdivisions with the same cut parameters have the same pairs
of consecutive parameters. -/
theorem exists_piece_of_range_parameter_eq (D : P.Subdivision) (E : Q.Subdivision)
    (hRange : range D.parameter = range E.parameter) (i : Fin D.pieceCount) :
    ∃ j : Fin E.pieceCount, E.parameter j.castSucc = D.parameter i.castSucc ∧
      E.parameter j.succ = D.parameter i.succ := by
  have hLeft : D.parameter i.castSucc ∈ range E.parameter := hRange ▸ mem_range_self _
  have hRight : D.parameter i.succ ∈ range E.parameter := hRange ▸ mem_range_self _
  obtain ⟨k, hk⟩ := hLeft
  obtain ⟨l, hl⟩ := hRight
  have hkl : k < l := E.parameter.lt_iff_lt.mp (by
    rw [hk, hl]
    exact D.parameter.strictMono Fin.castSucc_lt_succ)
  have hkBound : k.val < E.pieceCount := by
    have hlBound := l.isLt
    change k.val < l.val at hkl
    omega
  let j : Fin E.pieceCount := ⟨k.val, hkBound⟩
  have hj₀ : j.castSucc = k := Fin.ext rfl
  have hj₁ : j.succ = l := by
    apply Fin.ext
    change k.val + 1 = l.val
    by_contra hne
    have hjl : j.succ < l := by
      change k.val + 1 < l.val
      change k.val < l.val at hkl
      omega
    have hInside : E.parameter j.succ ∈ range D.parameter := hRange.symm ▸ mem_range_self _
    obtain ⟨m, hm⟩ := hInside
    have hStart : i.castSucc < m := D.parameter.lt_iff_lt.mp (by
      rw [hm, ← hk, ← hj₀]
      exact E.parameter.strictMono Fin.castSucc_lt_succ)
    have hFinish : m < i.succ := D.parameter.lt_iff_lt.mp (by
      rw [hm, ← hl]
      exact E.parameter.strictMono hjl)
    change i.val < m.val at hStart
    change m.val < i.val + 1 at hFinish
    omega
  exact ⟨j, hj₀ ▸ hk, hj₁ ▸ hl⟩

end MinMax.FlatTorus.ShortTorusSegment.Subdivision

namespace MinMax.FlatTorus.AffineTorusAction

open Set

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- When two sources have transported parametrizations, the shared exact
invariant cut set pairs their atoms by affine transport. -/
theorem exists_pieceCarrier_eq_image_of_equivariant_refinement
    {s : Finset (ShortTorusSegment basis)} {cuts : Finset (Torus basis)}
    (R : ExactGlobalCutRefinement s (A.orbitClosedCutSet cuts))
    (g : G) (P Q : ShortTorusSegment basis) (hP : P ∈ s) (hQ : Q ∈ s)
    (hPath : ∀ t : unitInterval, torusSegmentPath basis Q.start Q.finish t =
      A.smulHomeomorph g (torusSegmentPath basis P.start P.finish t))
    (i : Fin (R.subdivision P hP).pieceCount) :
    ∃ j : Fin (R.subdivision Q hQ).pieceCount,
      (R.subdivision Q hQ).pieceCarrier j = (A.smulHomeomorph g) '' (R.subdivision P hP).pieceCarrier i := by
  let D := R.subdivision P hP
  let E := R.subdivision Q hQ
  have hRange : range D.parameter = range E.parameter := by
    ext t
    constructor
    · rintro ⟨k, rfl⟩
      apply R.captures_cuts Q hQ
      rw [hPath, A.smulHomeomorph_mem_orbitClosedCutSet]
      exact R.parameters_mem_cuts P hP k
    · rintro ⟨k, rfl⟩
      apply R.captures_cuts P hP
      have hCut := R.parameters_mem_cuts Q hQ k
      rwa [hPath, A.smulHomeomorph_mem_orbitClosedCutSet] at hCut
  obtain ⟨j, hj₀, hj₁⟩ := D.exists_piece_of_range_parameter_eq E hRange i
  refine ⟨j, ?_⟩
  change E.pieceCarrier j = (A.smulHomeomorph g) '' D.pieceCarrier i
  unfold ShortTorusSegment.Subdivision.pieceCarrier
  rw [hj₀, hj₁, image_image]
  exact congrArg (fun f : unitInterval → Torus basis => f '' Icc (D.parameter i.castSucc) (D.parameter i.succ))
    (funext hPath)

end MinMax.FlatTorus.AffineTorusAction
