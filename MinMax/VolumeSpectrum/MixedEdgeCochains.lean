import MinMax.VolumeSpectrum.SingularCoverCocycle

/-!
# Mixed products of singular cover cochains

Each edge factor of an Alexander–Whitney product can use a different
choice of vertex lifts. Such choices change the product by a coboundary.
-/

namespace MinMax.SingularCoverCocycle

open Function Topology

variable {X : Type*} [TopologicalSpace X]

abbrev Cochain (X : Type*) [TopologicalSpace X] (n : ℕ) := C(Simplex n, X) → ZMod 2

/-- The edge identity on every triangle of a singular simplex. -/
def IsEdgeCocycle (c : Cochain X 1) : Prop :=
  ∀ {n : ℕ} (σ : C(Simplex n, X)) (i j k : Fin (n + 1)),
    c (σ.comp (simplexEdge i j)) + c (σ.comp (simplexEdge j k)) = c (σ.comp (simplexEdge i k))

private theorem add_self_modTwo (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- The Alexander–Whitney product with a one-cochain on the left. -/
noncomputable def prependEdge {n : ℕ} (c : Cochain X 1) (q : Cochain X n) : Cochain X (n + 1) :=
  fun σ => c (σ.comp (simplexEdge 0 1)) * q (σ.comp (simplexFace 0))

theorem coboundary_prependEdge {n : ℕ} {c : Cochain X 1} (hc : IsEdgeCocycle c)
    (q : Cochain X n) (σ : C(Simplex (n + 2), X)) :
    coboundary (prependEdge c q) σ = prependEdge c (coboundary q) σ := by
  rw [coboundary, Fin.sum_univ_succ, Fin.sum_univ_succ]
  let d (i j : Fin (n + 3)) := c (σ.comp (simplexEdge i j))
  let u (i : Fin (n + 2)) := q ((σ.comp (simplexFace 0)).comp (simplexFace i))
  have hTail (i : Fin (n + 2)) : q ((σ.comp (simplexFace i.succ)).comp (simplexFace 0)) = u i := by
    rw [ContinuousMap.comp_assoc, simplexFace_succ_comp_zero]
    rfl
  have h₀ : prependEdge c q (σ.comp (simplexFace 0)) = d 1 2 * u 0 := by
    rw [prependEdge, ContinuousMap.comp_assoc σ (simplexFace 0) (simplexEdge 0 1), simplexFace_comp_edge,
      Fin.zero_succAbove, Fin.zero_succAbove]
    rfl
  have h₁ : prependEdge c q (σ.comp (simplexFace (0 : Fin (n + 2)).succ)) = d 0 2 * u 0 := by
    rw [prependEdge, hTail, ContinuousMap.comp_assoc σ (simplexFace _) (simplexEdge 0 1), simplexFace_comp_edge]
    rfl
  have hRest (i : Fin (n + 1)) : prependEdge c q (σ.comp (simplexFace i.succ.succ)) = d 0 1 * u i.succ := by
    rw [prependEdge, hTail, ContinuousMap.comp_assoc σ (simplexFace _) (simplexEdge 0 1),
      simplexFace_comp_edge, Fin.succ_succAbove_zero]
    change d 0 (i.succ.succ.succAbove (0 : Fin (n + 1)).succ) * u i.succ = _
    rw [Fin.succ_succAbove_succ, Fin.succ_succAbove_zero]
    rfl
  have hTriangle : d 1 2 + d 0 2 = d 0 1 := by
    have ht := hc σ 0 1 2
    change d 0 1 + d 1 2 = d 0 2 at ht
    rw [← ht, add_comm (d 0 1), ← add_assoc, add_self_modTwo, zero_add]
  rw [h₀, h₁]
  simp_rw [hRest]
  rw [← add_assoc, ← add_mul, hTriangle, ← Finset.mul_sum, ← mul_add, ← Fin.sum_univ_succ]
  rfl

/-- The coboundary of a function on vertices, evaluated on an edge. -/
noncomputable def edgeDifference (b : X → ZMod 2) : Cochain X 1 :=
  fun σ => b (σ (.single 0)) + b (σ (.single 1))

/-- Multiplication by a function on the first vertex. -/
noncomputable def vertexMul {n : ℕ} (b : X → ZMod 2) (q : Cochain X n) : Cochain X n :=
  fun σ => b (σ (.single 0)) * q σ

theorem coboundary_vertexMul_of_closed {n : ℕ} (b : X → ZMod 2) (q : Cochain X n)
    (hq : ∀ σ, coboundary q σ = 0) (σ : C(Simplex (n + 1), X)) :
    coboundary (vertexMul b q) σ = prependEdge (edgeDifference b) q σ := by
  have htail : (∑ i : Fin (n + 1), q (σ.comp (simplexFace i.succ))) = q (σ.comp (simplexFace 0)) := by
    have hs := hq σ
    rw [coboundary, Fin.sum_univ_succ] at hs
    calc
      _ = (∑ i : Fin (n + 1), q (σ.comp (simplexFace i.succ))) +
          (q (σ.comp (simplexFace 0)) + q (σ.comp (simplexFace 0))) := by rw [add_self_modTwo, add_zero]
      _ = (q (σ.comp (simplexFace 0)) + ∑ i : Fin (n + 1), q (σ.comp (simplexFace i.succ))) +
          q (σ.comp (simplexFace 0)) := by abel
      _ = _ := by rw [hs, zero_add]
  rw [coboundary, Fin.sum_univ_succ]
  simp only [vertexMul, ContinuousMap.comp_apply, simplexFace_single, Fin.zero_succAbove,
    Fin.succ_succAbove_zero, ← Finset.mul_sum, htail, prependEdge, edgeDifference,
    simplexEdge_zero, simplexEdge_one, add_mul]
  rw [add_comm]
  rfl

/-- The product of a sequence of one-cochains, in consecutive-edge order. -/
noncomputable def mixedEdgePower (n : ℕ) : (Fin n → Cochain X 1) → Cochain X n :=
  match n with
  | 0 => fun _ _ => 1
  | n + 1 => fun c => prependEdge (c 0) (mixedEdgePower n fun i => c i.succ)

theorem mixedEdgePower_eq_prod (n : ℕ) (c : Fin n → Cochain X 1) (σ : C(Simplex n, X)) :
    mixedEdgePower n c σ = ∏ j : Fin n, c j (σ.comp (simplexEdge j.castSucc j.succ)) := by
  induction n with
  | zero => simp [mixedEdgePower]
  | succ n ih =>
    change prependEdge (c 0) (mixedEdgePower n fun j => c j.succ) σ = _
    rw [prependEdge, ih, Fin.prod_univ_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [ContinuousMap.comp_assoc, simplexFace_comp_edge]
    simp only [Fin.zero_succAbove, Fin.succ_castSucc]

private theorem coboundary_const_one_zero (σ : C(Simplex 1, X)) :
    coboundary (fun _ : C(Simplex 0, X) => 1) σ = 0 := by
  change (∑ _ : Fin 2, (1 : ZMod 2)) = 0
  decide

theorem coboundary_mixedEdgePower_eq_zero (n : ℕ) (c : Fin n → Cochain X 1)
    (hc : ∀ j, IsEdgeCocycle (c j)) (σ : C(Simplex (n + 1), X)) :
    coboundary (mixedEdgePower n c) σ = 0 := by
  induction n with
  | zero => exact coboundary_const_one_zero σ
  | succ n ih =>
    rw [mixedEdgePower, coboundary_prependEdge (hc 0), prependEdge, ih _ (fun j => hc j.succ), mul_zero]

/-- Changing any factors by vertex coboundaries changes the product by a
singular coboundary. -/
theorem exists_coboundary_of_mixedEdgePower_change (n : ℕ)
    (c d : Fin (n + 1) → Cochain X 1) (b : Fin (n + 1) → X → ZMod 2)
    (hc : ∀ j, IsEdgeCocycle (c j)) (hd : ∀ j, IsEdgeCocycle (d j))
    (hCd : ∀ j τ, c j τ + d j τ = edgeDifference (b j) τ) :
    ∃ q : Cochain X n, ∀ σ, mixedEdgePower (n + 1) c σ + mixedEdgePower (n + 1) d σ = coboundary q σ := by
  induction n with
  | zero =>
    refine ⟨vertexMul (b 0) (fun _ => 1), fun σ => ?_⟩
    rw [coboundary_vertexMul_of_closed _ _ coboundary_const_one_zero]
    simp only [mixedEdgePower, prependEdge, mul_one, hCd]
  | succ n ih =>
    let c' (i : Fin (n + 1)) := c i.succ
    let d' (i : Fin (n + 1)) := d i.succ
    let b' (i : Fin (n + 1)) := b i.succ
    obtain ⟨r, hr⟩ := ih c' d' b' (fun i => hc i.succ) (fun i => hd i.succ) (fun i => hCd i.succ)
    let p := mixedEdgePower (n + 1) c'
    let q := mixedEdgePower (n + 1) d'
    refine ⟨fun σ => vertexMul (b 0) p σ + prependEdge (d 0) r σ, fun σ => ?_⟩
    have hAdd : coboundary (fun σ => vertexMul (b 0) p σ + prependEdge (d 0) r σ) σ =
        coboundary (vertexMul (b 0) p) σ + coboundary (prependEdge (d 0) r) σ := by
      simp only [coboundary, Finset.sum_add_distrib]
    rw [hAdd, coboundary_vertexMul_of_closed _ _ (coboundary_mixedEdgePower_eq_zero _ c' (fun j => hc j.succ)),
      coboundary_prependEdge (hd 0), prependEdge, prependEdge, ← hr, ← hCd]
    change c 0 (σ.comp (simplexEdge 0 1)) * p (σ.comp (simplexFace 0)) +
        d 0 (σ.comp (simplexEdge 0 1)) * q (σ.comp (simplexFace 0)) = _
    let a := c 0 (σ.comp (simplexEdge 0 1))
    let e := d 0 (σ.comp (simplexEdge 0 1))
    let u := p (σ.comp (simplexFace 0))
    let v := q (σ.comp (simplexFace 0))
    change a * u + e * v = (a + e) * u + e * (u + v)
    rw [add_mul, mul_add, show (a * u + e * u) + (e * u + e * v) =
      a * u + ((e * u + e * u) + e * v) by abel, add_self_modTwo, zero_add]

section Cover

variable {E : Type*} [TopologicalSpace E] [AddAction (ZMod 2) E]
    {π : E → X} (hπ : IsAddQuotientCoveringMap π (ZMod 2))

private theorem exists_edgeDifference_of_lift_change (s t : X → E)
    (hs : ∀ x, π (s x) = x) (ht : ∀ x, π (t x) = x) :
    ∃ b : X → ZMod 2, ∀ σ : C(Simplex 1, X),
      edgeCochain hπ s hs σ + edgeCochain hπ t ht σ = edgeDifference b σ := by
  have h (x : X) : ∃ b : ZMod 2, b +ᵥ s x = t x := hπ.apply_eq_iff_mem_orbit.mp ((ht x).trans (hs x).symm)
  choose b hb using h
  refine ⟨b, fun σ => ?_⟩
  obtain ⟨f, ⟨hf₀, hproj⟩, _⟩ := existsUnique_simplexLift hπ.isCoveringMap σ 0 (s (σ (.single 0))) (hs _)
  let x₀ := σ (.single 0)
  let x₁ := σ (.single 1)
  have he : π (f (.single 1)) = π (s x₁) := (congrFun hproj _).trans (hs x₁).symm
  obtain ⟨a, ha⟩ := hπ.apply_eq_iff_mem_orbit.mp he
  have hc := edgeCochain_eq_of_lift hπ s hs σ f hproj 0 a (by simpa using hf₀.symm) ha
  have ht₀ : b x₀ +ᵥ t x₀ = f (.single 0) := by
    rw [← hb, ← add_vadd, add_self_modTwo, zero_vadd]
    exact hf₀.symm
  have ht₁ : (a + b x₁) +ᵥ t x₁ = f (.single 1) := by
    rw [← hb, ← add_vadd, add_assoc, add_self_modTwo, add_zero]
    exact ha
  have hd := edgeCochain_eq_of_lift hπ t ht σ f hproj (b x₀) (a + b x₁) ht₀ ht₁
  rw [hc, hd, zero_add, edgeDifference]
  change a + (b x₀ + (a + b x₁)) = b x₀ + b x₁
  rw [show a + (b x₀ + (a + b x₁)) = (a + a) + (b x₀ + b x₁) by abel, add_self_modTwo, zero_add]

/-- The mixed product for separate choices of vertex lifts is cohomologous
to the power computed from one choice of lifts. -/
theorem exists_coboundary_of_mixed_section_choices (n : ℕ) (s : X → E) (hs : ∀ x, π (s x) = x)
    (t : Fin (n + 1) → X → E) (ht : ∀ j x, π (t j x) = x) :
    ∃ q : Cochain X n, ∀ σ,
      edgePower hπ s hs σ + mixedEdgePower (n + 1) (fun j => edgeCochain hπ (t j) (ht j)) σ =
        coboundary q σ := by
  have h (j : Fin (n + 1)) := exists_edgeDifference_of_lift_change hπ s (t j) hs (ht j)
  choose b hb using h
  obtain ⟨q, hq⟩ := exists_coboundary_of_mixedEdgePower_change n
    (fun _ => edgeCochain hπ s hs) (fun j => edgeCochain hπ (t j) (ht j)) b
    (fun _ => by intro m σ i j k; exact edgeCochain_add hπ s hs σ i j k)
    (fun j => by intro m σ a b c; exact edgeCochain_add hπ (t j) (ht j) σ a b c) hb
  refine ⟨q, fun σ => ?_⟩
  simpa only [mixedEdgePower_eq_prod, edgePower] using hq σ

end Cover
end MinMax.SingularCoverCocycle
