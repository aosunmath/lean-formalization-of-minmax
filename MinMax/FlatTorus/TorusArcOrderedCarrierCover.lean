import MinMax.FlatTorus.TorusOrderedArcPatchTransfer

/-! # Merging countable ordered refinements of two arc covers -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Ordered refinements of the pairwise intersections of two full-length
arc covers give a full-length ordered cover of their common trace. -/
theorem exists_ordered_carrier_cover_of_refined_intersections
    {a b c d : Torus basis} {γ : Path a b} {η : Path c d}
    (A B : ℕ → Set (Torus basis))
    (hA : (μH[1] : Measure (Torus basis)) (range γ \ ⋃ i, A i) = 0)
    (hB : (μH[1] : Measure (Torus basis)) (range η \ ⋃ i, B i) = 0)
    (hRefine : ∀ i j : ℕ, ∃ Q : ℕ → Set (Torus basis), (∀ n, IsCompact (Q n)) ∧
      (μH[1] : Measure (Torus basis)) ((A i ∩ B j) \ ⋃ n, Q n) = 0 ∧
      ∀ n, StrictMonoOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' Q n) ∨
        StrictAntiOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' Q n)) :
    ∃ P : ℕ → Set (Torus basis), (∀ n, IsCompact (P n)) ∧
      (μH[1] : Measure (Torus basis)) ((range γ ∩ range η) \ ⋃ n, P n) = 0 ∧
      ∀ n, StrictMonoOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' P n) ∨
        StrictAntiOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' P n) := by
  classical
  let μ := (μH[1] : Measure (Torus basis))
  let S := range γ ∩ range η
  let T (ij : ℕ × ℕ) := A ij.1 ∩ B ij.2
  choose Q hQm hQcov hQo using fun ij : ℕ × ℕ => hRefine ij.1 ij.2
  obtain ⟨e, he⟩ := exists_surjective_nat ((ℕ × ℕ) × ℕ)
  let P (n : ℕ) := Q (e n).1 (e n).2
  refine ⟨P, fun n => hQm (e n).1 (e n).2, ?_, fun n => hQo (e n).1 (e n).2⟩
  have hEnum : (⋃ n, P n) = ⋃ k : (ℕ × ℕ) × ℕ, Q k.1 k.2 :=
    he.iUnion_comp (fun k => Q k.1 k.2)
  have hOuter : μ (S \ ⋃ ij, T ij) = 0 := by
    apply measure_mono_null _ (measure_union_null hA hB)
    intro t ht
    by_cases ha : t ∈ ⋃ n, A n
    · right
      refine ⟨ht.1.2, ?_⟩
      intro hb
      obtain ⟨i, hi⟩ := mem_iUnion.mp ha
      obtain ⟨j, hj⟩ := mem_iUnion.mp hb
      exact ht.2 (mem_iUnion.mpr ⟨(i, j), hi, hj⟩)
    · exact Or.inl ⟨ht.1.1, ha⟩
  have hInner : μ (⋃ ij, T ij \ ⋃ n, Q ij n) = 0 := measure_iUnion_null hQcov
  change μ (S \ ⋃ n, P n) = 0
  apply measure_mono_null _ (measure_union_null hOuter hInner)
  intro t ht
  by_cases hT : t ∈ ⋃ ij, T ij
  · right
    obtain ⟨ij, hij⟩ := mem_iUnion.mp hT
    refine mem_iUnion.mpr ⟨ij, hij, ?_⟩
    intro hSome
    obtain ⟨n, hn⟩ := mem_iUnion.mp hSome
    exact ht.2 (hEnum.symm ▸ mem_iUnion.mpr ⟨(ij, n), hn⟩)
  · exact Or.inl ⟨ht.1, hT⟩

end MinMax.FlatTorus
