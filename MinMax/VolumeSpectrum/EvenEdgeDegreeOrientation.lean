import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

/-!
# Balanced orientations of finite even-degree multigraphs

This module uses the finite Hall marriage theorem to choose one endpoint of every edge of a
finite labeled multigraph.  Parallel edges and self-loops are allowed.  When every vertex has
even incidence degree, the chosen endpoint occurs exactly half as often as the total incidence
degree at that vertex.
-/

namespace MinMax

/-- The incidence degree of a vertex in a finite edge-labeled multigraph.  A self-loop is counted
twice, once for each endpoint map. -/
def edgeDegree {E V : Type*} [Fintype E] [DecidableEq V]
    (a b : E → V) (v : V) : ℕ :=
  (Finset.univ.filter fun e => a e = v).card +
    (Finset.univ.filter fun e => b e = v).card

private abbrev Slot {E V : Type*} [Fintype E] [DecidableEq V] (a b : E → V) :=
  Σ v : V, Fin (edgeDegree a b v / 2)

private noncomputable def slotsOver {E V : Type*} [Fintype E] [DecidableEq V]
    (a b : E → V) (W : Finset V) : Finset (Slot a b) := by
  classical
  exact W.sigma fun v => Finset.univ

private theorem card_slotsOver {E V : Type*} [Fintype E] [DecidableEq V]
    (a b : E → V) (W : Finset V) :
    (slotsOver a b W).card = ∑ v ∈ W, edgeDegree a b v / 2 := by
  classical
  simp [slotsOver, Finset.card_sigma]

private theorem twice_card_le_sum_edgeDegree {E V : Type*} [Fintype E]
    [DecidableEq V] (a b : E → V) (s : Finset E) :
    2 * s.card ≤ ∑ v ∈ s.image a ∪ s.image b, edgeDegree a b v := by
  classical
  let W := s.image a ∪ s.image b
  let incidence : Sum s s →
      Σ v : W, Sum {e : E // a e = v} {e : E // b e = v} := fun x =>
    match x with
    | Sum.inl e =>
        ⟨⟨a e, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, e.property, rfl⟩)⟩,
          Sum.inl ⟨e, rfl⟩⟩
    | Sum.inr e =>
        ⟨⟨b e, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, e.property, rfl⟩)⟩,
          Sum.inr ⟨e, rfl⟩⟩
  let edge : (Σ v : W, Sum {e : E // a e = v} {e : E // b e = v}) → E :=
    fun z => match z.2 with
      | Sum.inl e => e
      | Sum.inr e => e
  let side : (Σ v : W, Sum {e : E // a e = v} {e : E // b e = v}) → Bool :=
    fun z => match z.2 with
      | Sum.inl _ => false
      | Sum.inr _ => true
  have hinj : Function.Injective incidence := by
    intro x y hxy
    rcases x with x | x <;> rcases y with y | y
    · congr 1
      apply Subtype.ext
      exact congrArg edge hxy
    · have hfalse := congrArg side hxy
      simp [side, incidence] at hfalse
    · have hfalse := congrArg side hxy
      simp [side, incidence] at hfalse
    · congr 1
      apply Subtype.ext
      exact congrArg edge hxy
  have hcard := Fintype.card_le_of_injective incidence hinj
  have hcod :
      Fintype.card (Σ v : W, Sum {e : E // a e = v} {e : E // b e = v}) =
        ∑ v ∈ W, edgeDegree a b v := by
    simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_subtype, edgeDegree]
    simpa [edgeDegree] using Finset.sum_attach W (fun v => edgeDegree a b v)
  rw [Fintype.card_sum, Fintype.card_coe] at hcard
  rw [hcod] at hcard
  simpa only [two_mul] using hcard

private theorem sum_edgeDegree {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (a b : E → V) :
    ∑ v, edgeDegree a b v = 2 * Fintype.card E := by
  classical
  have ha := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset E) (Finset.univ : Finset V) a
  have hb := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset E) (Finset.univ : Finset V) b
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at ha hb
  simp only [edgeDegree, Finset.sum_add_distrib]
  omega

/-- Every finite multigraph of even incidence degree admits a balanced orientation.  The function
`t` chooses one of the two endpoints of each labeled edge, and every vertex is chosen exactly half
as many times as its incidence degree.  Parallel edges and self-loops require no extra hypotheses. -/
theorem exists_balanced_orientation {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (a b : E → V)
    (hEven : ∀ v, Even (edgeDegree a b v)) :
    ∃ t : E → V, (∀ e, t e = a e ∨ t e = b e) ∧
      ∀ v, (Finset.univ.filter fun e => t e = v).card = edgeDegree a b v / 2 := by
  classical
  let neighbors : E → Finset (Slot a b) := fun e => slotsOver a b {a e, b e}
  have hUnion (s : Finset E) :
      s.biUnion neighbors = slotsOver a b (s.image a ∪ s.image b) := by
    ext x
    simp [neighbors, slotsOver]
    aesop
  have hhalf (v : V) : edgeDegree a b v = 2 * (edgeDegree a b v / 2) := by
    obtain ⟨k, hk⟩ := hEven v
    omega
  have hHall (s : Finset E) : s.card ≤ (s.biUnion neighbors).card := by
    have hinc := twice_card_le_sum_edgeDegree a b s
    rw [hUnion, card_slotsOver]
    let W := s.image a ∪ s.image b
    change s.card ≤ ∑ v ∈ W, edgeDegree a b v / 2
    have hsum :
        ∑ v ∈ W, edgeDegree a b v =
          2 * ∑ v ∈ W, edgeDegree a b v / 2 := by
      calc
        ∑ v ∈ W, edgeDegree a b v =
            ∑ v ∈ W, 2 * (edgeDegree a b v / 2) := by
              apply Finset.sum_congr rfl
              intro v _
              exact hhalf v
        _ = 2 * ∑ v ∈ W, edgeDegree a b v / 2 := by
          rw [Finset.mul_sum]
    change 2 * s.card ≤ ∑ v ∈ W, edgeDegree a b v at hinc
    rw [hsum] at hinc
    omega
  obtain ⟨m, hm_inj, hm_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' neighbors).mp hHall
  have hm_endpoint (e : E) : (m e).1 = a e ∨ (m e).1 = b e := by
    simpa [neighbors, slotsOver] using hm_mem e
  have hhalf_total : ∑ v, edgeDegree a b v / 2 = Fintype.card E := by
    have htotal := sum_edgeDegree a b
    have hsum :
        ∑ v, edgeDegree a b v = 2 * ∑ v, edgeDegree a b v / 2 := by
      calc
        ∑ v, edgeDegree a b v = ∑ v, 2 * (edgeDegree a b v / 2) := by
          apply Finset.sum_congr rfl
          intro v _
          exact hhalf v
        _ = 2 * ∑ v, edgeDegree a b v / 2 := by
          rw [Finset.mul_sum]
    omega
  have hcardSlot : Fintype.card (Slot a b) = Fintype.card E := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact hhalf_total
  have hm_surj : Function.Surjective m :=
    ((Fintype.bijective_iff_injective_and_card m).2 ⟨hm_inj, hcardSlot.symm⟩).2
  refine ⟨fun e => (m e).1, hm_endpoint, ?_⟩
  intro v
  have himage :
      (Finset.univ.filter fun e => (m e).1 = v).image m = slotsOver a b {v} := by
    ext x
    constructor
    · intro hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simpa [slotsOver] using he
    · intro hx
      have hxv : x.1 = v := by simpa [slotsOver] using hx
      obtain ⟨e, rfl⟩ := hm_surj x
      apply Finset.mem_image.mpr
      exact ⟨e, by simpa using hxv, rfl⟩
  calc
    (Finset.univ.filter fun e => (m e).1 = v).card =
        ((Finset.univ.filter fun e => (m e).1 = v).image m).card :=
      (Finset.card_image_of_injective _ hm_inj).symm
    _ = (slotsOver a b {v}).card := congrArg Finset.card himage
    _ = edgeDegree a b v / 2 := by simpa using card_slotsOver a b {v}

end MinMax
