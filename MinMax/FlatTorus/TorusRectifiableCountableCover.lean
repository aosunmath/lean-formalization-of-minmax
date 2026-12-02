import MinMax.FlatTorus.TorusRectifiableCarrierChains

/-! # Closure of embedded-arc rectifiability under countable covers -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- An almost-everywhere countable cover by arc-rectifiable sets gives
arc rectifiability of the covered set. -/
theorem TorusArcRectifiableCarrier.of_ae_countable_cover {S : Set (Torus basis)}
    (A : ℕ → Set (Torus basis)) (hA : ∀ n, TorusArcRectifiableCarrier (A n))
    (hMiss : (μH[1] : Measure (Torus basis)) (S \ ⋃ n, A n) = 0) : TorusArcRectifiableCarrier S := by
  let μ := (μH[1] : Measure (Torus basis))
  choose γ hγ using hA
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ)
  let α n := γ (e n).1 (e n).2
  refine ⟨α, ?_⟩
  have hU : (⋃ n, range (α n).path) = ⋃ ij : ℕ × ℕ, range (γ ij.1 ij.2).path :=
    he.iUnion_comp (fun ij => range (γ ij.1 ij.2).path)
  have hRest : μ (⋃ i, A i \ (⋃ j, range (γ i j).path)) = 0 := measure_iUnion_null hγ
  apply measure_mono_null _ (measure_union_null hMiss hRest)
  intro p hp
  by_cases h : p ∈ ⋃ i, A i
  · right
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨i, hi, ?_⟩
    intro hSome
    obtain ⟨j, hj⟩ := mem_iUnion.mp hSome
    exact hp.2 (hU.symm ▸ mem_iUnion.mpr ⟨(i, j), hj⟩)
  · exact Or.inl ⟨hp.1, h⟩

end MinMax.FlatTorus
