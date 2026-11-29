import MinMax.FlatTorus.LatticePolygonRemoveSegment

/-!
# Every centered lattice polygon is a zonotope

Remove a primitive segment from a symmetric lattice hull and induct on
its lattice-point count. The intermediate hulls may have nonintegral
centers, so the induction keeps twice the center as a lattice point.
-/

namespace MinMax.FlatTorus

open Set
open scoped Pointwise

variable {basis : LatticeBasis}

/-- A finite symmetric lattice hull admits a translated primitive zonotope
presentation, with twice its known center recovered from the generators. -/
theorem exists_zonotope_translate_of_symmetricHull (points : Finset (lattice basis))
    (hPoints : points.Nonempty) (d : lattice basis)
    (hSym : ∀ p ∈ latticeGeneratorHull points, (d : Plane) - p ∈ latticeGeneratorHull points) :
    ∃ r : List (lattice basis), ∃ a : lattice basis,
      (∀ e ∈ r, IsPrimitiveLatticeVector e) ∧
      latticeGeneratorHull points = zonotopeCarrier r + {(a : Plane)} ∧
      d = a + a + r.sum := by
  classical
  have hAll (n : ℕ) : ∀ (V : Finset (lattice basis)), V.Nonempty →
      (latticeGeneratorHullPoints V).ncard = n → ∀ (c : lattice basis),
      (∀ p ∈ latticeGeneratorHull V, (c : Plane) - p ∈ latticeGeneratorHull V) →
      ∃ r : List (lattice basis), ∃ a : lattice basis,
        (∀ e ∈ r, IsPrimitiveLatticeVector e) ∧
        latticeGeneratorHull V = zonotopeCarrier r + {(a : Plane)} ∧ c = a + a + r.sum := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V hV hCard c hC
      by_cases hTwo : ∃ a ∈ V, ∃ b ∈ V, a ≠ b
      · obtain ⟨e, U, he, hU, hSplit, hSym', hlt⟩ := exists_remove_primitiveSegment V c hC hTwo
        rw [hCard] at hlt
        obtain ⟨r, a, hPrimitive, hRest, hc⟩ := ih (latticeGeneratorHullPoints U).ncard hlt U hU rfl (c - e) hSym'
        refine ⟨e :: r, a, ?_, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact he
          · exact hPrimitive z hz
        · rw [hSplit, hRest, zonotopeCarrier_cons]
          ac_rfl
        · have h := congrArg (fun z : lattice basis => z + e) hc
          rw [sub_add_cancel] at h
          rw [List.sum_cons]
          exact h.trans (by abel)
      · obtain ⟨a, ha⟩ := hV
        have hSingleton : V = {a} := by
          ext b
          rw [Finset.mem_singleton]
          constructor
          · intro hb
            by_contra hne
            exact hTwo ⟨b, hb, a, ha, hne⟩
          · rintro rfl
            exact ha
        have hHull : latticeGeneratorHull V = {(a : Plane)} := by
          rw [latticeGeneratorHull, hSingleton]
          simp
        have hCenter := hC (a : Plane) (mem_latticeGeneratorHull ha)
        rw [hHull, mem_singleton_iff] at hCenter
        have heq : c - a = a := Subtype.ext hCenter
        have hTwice : c = a + a := sub_eq_iff_eq_add.mp heq
        exact ⟨[], a, by simp, by rw [hHull, zonotopeCarrier_nil, Set.singleton_add_singleton, zero_add], by simpa⟩
  exact hAll (latticeGeneratorHullPoints points).ncard points hPoints rfl d hSym

/-- The converse zonotope characterization for centrally symmetric lattice polygons. -/
theorem LatticePolygon.exists_centeredZonotope (P : LatticePolygon basis) :
    ∃ (r : List (lattice basis)) (c : lattice basis) (hc : c + c = r.sum),
      (∀ e ∈ r, IsPrimitiveLatticeVector e) ∧ P.carrier = (centeredZonotope r c hc).carrier := by
  have hSym : ∀ p ∈ latticeGeneratorHull P.generators, ((0 : lattice basis) : Plane) - p ∈
      latticeGeneratorHull P.generators := by
    intro p hp
    change ((0 : lattice basis) : Plane) - p ∈ P.carrier
    simpa only [Submodule.coe_zero, zero_sub] using P.neg_mem_carrier hp
  obtain ⟨r, a, hr, hHull, ha⟩ := exists_zonotope_translate_of_symmetricHull P.generators P.nonempty_generators 0 hSym
  have hc : -a + -a = r.sum := by
    have h : a + a + r.sum = 0 := ha.symm
    rw [add_eq_zero_iff_eq_neg] at h
    rw [← neg_add, h, neg_neg]
  refine ⟨r, -a, hc, hr, ?_⟩
  change latticeGeneratorHull P.generators = _
  rw [hHull, centeredZonotope_carrier_eq, Submodule.coe_neg, neg_neg]

end MinMax.FlatTorus
