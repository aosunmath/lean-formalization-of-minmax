import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Ranking a summable family of positive lengths

List the longer lengths before the shorter ones, breaking ties with an
injection into the naturals. The rank bound then controls all short terms
uniformly when the total length is bounded.
-/

namespace MinMax

open Filter Function Set Topology

/-- Positive summable lengths can be indexed injectively by naturals so
that the term with index `r` is at most the total divided by `r + 1`. -/
theorem exists_summable_length_rank {J : Type*} [Countable J] (L : J → ℝ)
    (hpos : ∀ j, 0 < L j) (hSum : Summable L) :
    ∃ r : J → ℕ, Injective r ∧ ∀ j, L j ≤ (∑' i, L i) / (r j + 1 : ℝ) := by
  classical
  obtain ⟨c, hc⟩ := exists_injective_nat J
  let P (j : J) : Set J := {i | L j < L i ∨ (L j = L i ∧ c i < c j)}
  have hL (i j : J) (hi : i ∈ P j) : L j ≤ L i := hi.elim le_of_lt (fun he => he.1.le)
  have hFin (j : J) : (P j).Finite := by
    have he : ∀ᶠ i in cofinite, L i < L j := hSum.tendsto_cofinite_zero.eventually_lt_const (hpos j)
    have hF : {i | L j ≤ L i}.Finite := by
      simpa only [eventually_cofinite, not_lt] using he
    exact hF.subset fun i hi => hL i j hi
  let r (j : J) := (P j).ncard
  have hSelf (j : J) : j ∉ P j := by simp [P]
  have hRank {i j : J} (hij : i ∈ P j) : r i < r j := by
    have hSub : P i ⊆ P j := by
      intro k hk
      rcases hij with hij | ⟨hij, hcij⟩
      · exact Or.inl (hij.trans_le (hL k i hk))
      · rcases hk with hk | ⟨hk, hcki⟩
        · exact Or.inl (hij.trans_lt hk)
        · exact Or.inr ⟨hij.trans hk, hcki.trans hcij⟩
    exact ncard_lt_ncard (hSub.ssubset_of_mem_notMem hij (hSelf i)) (hFin j)
  have hInj : Injective r := by
    intro i j hij
    rcases lt_trichotomy (L i) (L j) with h | h | h
    · exact False.elim ((hRank (i := j) (j := i) (Or.inl h)).ne hij.symm)
    · rcases lt_trichotomy (c i) (c j) with h' | h' | h'
      · exact False.elim ((hRank (Or.inr ⟨h.symm, h'⟩)).ne hij)
      · exact hc h'
      · exact False.elim ((hRank (Or.inr ⟨h, h'⟩)).ne hij.symm)
    · exact False.elim ((hRank (Or.inl h)).ne hij)
  refine ⟨r, hInj, fun j => ?_⟩
  let s := insert j (hFin j).toFinset
  have hCard : s.card = r j + 1 := by
    rw [Finset.card_insert_of_notMem (by simpa only [(hFin j).mem_toFinset] using hSelf j)]
    rw [← ncard_eq_toFinset_card _ (hFin j)]
  have hTerm (i : J) (hi : i ∈ s) : L j ≤ L i := by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact le_rfl
    · exact hL i j ((hFin j).mem_toFinset.mp hi)
  apply (le_div_iff₀ (by positivity : 0 < (r j + 1 : ℝ))).2
  calc
    L j * (r j + 1 : ℝ) = ∑ _i ∈ s, L j := by simp [hCard, mul_comm]
    _ ≤ ∑ i ∈ s, L i := Finset.sum_le_sum hTerm
    _ ≤ ∑' i, L i := hSum.sum_le_tsum s (fun i _ => (hpos i).le)

end MinMax
