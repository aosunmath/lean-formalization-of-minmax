import MinMax.FlatTorus.AffineTorusRestrictedFilling

/-!
# Finite partitions by bounded affine orbit patches

Disjoint the invariant open sets of a finite subcover before restricting
their fundamental patches. The cuts retain the fixed restriction bounds
needed to apply them jointly to a family of fillings.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 1300000 in
/-- A cover by small orbit patches with fixed restriction bounds gives a
finite family whose affine translates are pairwise disjoint and cover
the torus up to area zero. -/
theorem exists_finite_affineOrbitPartition_of_local_restriction_bounds (r : ℝ) :
    letI := A.torusMulAction
    (∀ q : Torus basis, ∃ (o : Plane) (S Q : Set (Torus basis)) (hS : MeasurableSet S),
      IsOpen Q ∧ q ∈ Q ∧ (∀ (g : G) (x : Torus basis), g • x ∈ Q ↔ x ∈ Q) ∧
      S ⊆ (fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o r ∧
      HasTorusIndicatorRestrictionBound S hS ∧ Pairwise (fun g h : G => Disjoint (g • S) (h • S)) ∧
      (⋃ g : G, g • S) =ᵐ[latticeArea basis] Q) →
    ∃ N > 0, ∃ (o : Fin N → Plane) (S : Fin N → Set (Torus basis)) (hS : ∀ i, MeasurableSet (S i)),
      (∀ i, S i ⊆ (fun p : Plane => (p : Torus basis)) '' planarDyadicSquare (o i) r ∧
        HasTorusIndicatorRestrictionBound (S i) (hS i)) ∧
      Pairwise (fun gh ij : Fin N × G => Disjoint (gh.2 • S gh.1) (ij.2 • S ij.1)) ∧
      (⋃ i, ⋃ g : G, g • S i) =ᵐ[latticeArea basis] univ := by
  classical
  let _ := A.torusMulAction
  let _ := Fintype.ofFinite G
  intro hLocal
  choose o S Q hS hOpen hMem hInv hSmall hBound hPair hCover using hLocal
  have hAll : (univ : Set (Torus basis)) ⊆ ⋃ q, Q q := fun q _ => mem_iUnion.mpr ⟨q, hMem q⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Q hOpen hAll
  have hsPos : 0 < s.card := by
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hs (mem_univ (0 : Torus basis)))
    obtain ⟨hqS, _⟩ := mem_iUnion.mp hq
    exact Finset.card_pos.mpr ⟨q, hqS⟩
  let e := s.equivFin.symm
  let c (i : Fin s.card) := (e i).val
  let V (i : Fin s.card) := Q (c i)
  let B := disjointed V
  let D (i : Fin s.card) := S (c i) ∩ B i
  have hV (i : Fin s.card) : MeasurableSet (V i) := (hOpen (c i)).measurableSet
  have hBEq (i : Fin s.card) : B i = V i \ (⋃ j ∈ Finset.Iio i, V j) := by
    change disjointed V i = _
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
  have hB (i : Fin s.card) : MeasurableSet (B i) := by
    rw [hBEq]
    exact (hV i).diff (MeasurableSet.biUnion (Finset.Iio i).countable_toSet (fun j _ => hV j))
  have hD (i : Fin s.card) : MeasurableSet (D i) := (hS (c i)).inter (hB i)
  have hInvB (i : Fin s.card) (g : G) (x : Torus basis) : g • x ∈ B i ↔ x ∈ B i := by
    rw [hBEq]
    simp only [Set.mem_sdiff, mem_iUnion, V, hInv]
  have hCutV (i : Fin s.card) : HasTorusIndicatorRestrictionBound (V i) (hV i) := by
    let T (g : G) := g • S (c i)
    have hT (g : G) : MeasurableSet (T g) := A.measurableSet_smul_torus (hS (c i)) g
    have h := HasTorusIndicatorRestrictionBound.biUnion_finset Finset.univ T hT
      (fun g _ => A.hasTorusIndicatorRestrictionBound_smul g (hBound (c i)))
    apply h.congr_ae
    simpa only [Finset.mem_univ, iUnion_true] using hCover (c i)
  have hCutB (i : Fin s.card) : HasTorusIndicatorRestrictionBound (B i) (hB i) :=
    ((hCutV i).diff (HasTorusIndicatorRestrictionBound.biUnion_finset (Finset.Iio i) V hV
      (fun j _ => hCutV j))).congr (hBEq i).symm
  have hTrans (i : Fin s.card) (g : G) : g • D i = (g • S (c i)) ∩ B i := by
    ext x
    simp only [mem_smul_set_iff_inv_smul_mem, D, mem_inter_iff, hInvB]
  have hBV (i : Fin s.card) : B i ⊆ V i := disjointed_subset V i
  have hPatch (i : Fin s.card) : (⋃ g : G, g • D i) =ᵐ[latticeArea basis] B i := by
    simp_rw [hTrans]
    rw [← iUnion_inter]
    have h := ae_eq_set_inter (hCover (c i)) (show B i =ᵐ[latticeArea basis] B i from EventuallyEq.rfl)
    change _ =ᵐ[latticeArea basis] V i ∩ B i at h
    rwa [inter_eq_right.mpr (hBV i)] at h
  have hVAll : (⋃ i, V i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨hqS, hqx⟩ := mem_iUnion.mp hq
    obtain ⟨i, hi⟩ := e.surjective ⟨q, hqS⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change x ∈ Q (e i).val
    rw [hi]
    exact hqx
  refine ⟨s.card, hsPos, o ∘ c, D, hD, fun i => ⟨inter_subset_left.trans (hSmall (c i)),
    (hBound (c i)).inter (hCutB i)⟩, ?_, ?_⟩
  · rintro ⟨i, g⟩ ⟨j, h⟩ hij
    change Disjoint (g • D i) (h • D j)
    rw [hTrans, hTrans]
    by_cases hIndex : i = j
    · subst j
      have hGroup : g ≠ h := fun e => hij (congrArg (i, ·) e)
      exact (hPair (c i) hGroup).mono inter_subset_left inter_subset_left
    · exact (disjoint_disjointed V hIndex).mono inter_subset_right inter_subset_right
  · rw [← hVAll, ← iUnion_disjointed (f := V)]
    exact EventuallyEqSet.countable_iUnion hPatch

end MinMax.FlatTorus.AffineTorusAction
