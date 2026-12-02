import MinMax.VolumeSpectrum.SimplexChains

/-!
# Relative simplicial transfer across mirrors and cones

This file isolates the finite algebra needed after an equivariant triangulation
has been supplied.  The structure below does not assert that a geometric
orbifold triangulation exists: it records its actual face maps, equivariance,
and mirror-subcomplex closure.  From those hypotheses we prove the relative
chain identity and the weighted group transfer identities over `ZMod 2`.
-/

namespace MinMax.FlatTorus

open Function
open MinMax.SimplexChains

variable {G V Q R : Type*} [Group G] [MulAction G V]

/-- Translate every vertex of an ordered simplex by the same group element. -/
def simplexTranslate {n : ℕ} (g : G) (σ : Fin (n + 1) → V) : Fin (n + 1) → V :=
  fun i => g • σ i

@[simp] theorem simplexTranslate_one {n : ℕ} (σ : Fin (n + 1) → V) :
    simplexTranslate (1 : G) σ = σ := by
  funext i
  simp [simplexTranslate]

@[simp] theorem simplexTranslate_mul {n : ℕ} (g h : G) (σ : Fin (n + 1) → V) :
    simplexTranslate (g * h) σ = simplexTranslate g (simplexTranslate h σ) := by
  funext i
  simp [simplexTranslate, mul_smul]

/-- Finite equivariant simplicial data with a mirror subcomplex.

Finiteness is supplied by finite types of vertices and group elements at the
theorems that use it.  `simplex` selects the actual ordered simplices.  The
face fields use vertex deletion through `Fin.succAbove`; there is no abstract
incidence matrix or assumed chain-complex identity. -/
structure RelativeSimplicialData (G V : Type*) [Group G] [MulAction G V] where
  finite_vertex : Finite V
  simplex : (n : ℕ) → (Fin (n + 1) → V) → Prop
  mirror : (n : ℕ) → (Fin (n + 1) → V) → Prop
  face_mem : ∀ {n : ℕ} {σ : Fin (n + 2) → V}, simplex (n + 1) σ →
    ∀ i : Fin (n + 2), simplex n (σ ∘ i.succAbove)
  mirror_mem : ∀ {n : ℕ} {σ : Fin (n + 1) → V}, mirror n σ → simplex n σ
  mirror_face_mem : ∀ {n : ℕ} {σ : Fin (n + 2) → V}, mirror (n + 1) σ →
    ∀ i : Fin (n + 2), mirror n (σ ∘ i.succAbove)
  simplex_translate_iff : ∀ {n : ℕ} (g : G) (σ : Fin (n + 1) → V),
    simplex n (simplexTranslate g σ) ↔ simplex n σ
  mirror_translate_iff : ∀ {n : ℕ} (g : G) (σ : Fin (n + 1) → V),
    mirror n (simplexTranslate g σ) ↔ mirror n σ

namespace RelativeSimplicialData

variable (K : RelativeSimplicialData G V)

/-- A simplex is retained precisely when it belongs to the complex and not to
the mirror subcomplex. -/
def kept (n : ℕ) (σ : Fin (n + 1) → V) : Prop := K.simplex n σ ∧ ¬K.mirror n σ

noncomputable instance decidableKept (n : ℕ) (σ : Fin (n + 1) → V) :
    Decidable (kept K n σ) := Classical.propDecidable _

@[simp] theorem kept_simplexTranslate_iff {n : ℕ} (g : G) (σ : Fin (n + 1) → V) :
    kept K n (simplexTranslate g σ) ↔ kept K n σ := by
  simp only [kept, K.simplex_translate_iff, K.mirror_translate_iff]

/-- The basis chain of a nonmirror simplex, and zero for a mirror simplex or
a tuple outside the supplied complex. -/
noncomputable def relativeGenerator {n : ℕ} (σ : Fin (n + 1) → V) : Chain V n :=
  by
    classical
    exact if kept K n σ then generator σ else 0

@[simp] theorem relativeGenerator_eq_zero_of_not_kept {n : ℕ} {σ : Fin (n + 1) → V}
    (hσ : ¬kept K n σ) : relativeGenerator K σ = 0 := by
  simp [relativeGenerator, hσ]

/-- Relative boundary using the actual vertex-deletion face maps.  Mirror
faces are discarded, as are inputs outside the supplied complex. -/
noncomputable def relativeBoundary (n : ℕ) : Chain V (n + 1) →ₗ[ZMod 2] Chain V n :=
  by
    classical
    exact Finsupp.linearCombination (ZMod 2) fun σ =>
      if kept K (n + 1) σ then
        ∑ i : Fin (n + 2), relativeGenerator K (σ ∘ i.succAbove)
      else 0

@[simp] theorem relativeBoundary_generator (n : ℕ) (σ : Fin (n + 2) → V) :
    relativeBoundary K n (generator σ) =
      if kept K (n + 1) σ then
        ∑ i : Fin (n + 2), relativeGenerator K (σ ∘ i.succAbove)
      else 0 := by
  simp only [relativeBoundary, generator, Finsupp.linearCombination_single, one_smul]

@[simp] theorem relativeBoundary_relativeGenerator (n : ℕ) (σ : Fin (n + 2) → V) :
    relativeBoundary K n (relativeGenerator K σ) =
      if kept K (n + 1) σ then
        ∑ i : Fin (n + 2), relativeGenerator K (σ ∘ i.succAbove)
      else 0 := by
  by_cases hσ : kept K (n + 1) σ
  · simp [relativeGenerator, hσ]
  · simp [relativeGenerator, hσ]

/-- The relative boundary squares to zero.  The proof pairs the two orders of
deleting a pair of vertices.  If one intermediate face is a mirror face,
mirror-subcomplex closure makes the common final face vanish in both terms. -/
theorem relativeBoundary_comp_relativeBoundary (n : ℕ) :
    (relativeBoundary K n).comp (relativeBoundary K (n + 1)) = 0 := by
  apply linearMap_ext_on_generators
  intro σ
  simp only [LinearMap.comp_apply, relativeBoundary_generator, LinearMap.zero_apply]
  by_cases hσ : kept K (n + 2) σ
  · simp [hσ]
    let swap (p : Fin (n + 3) × Fin (n + 2)) : Fin (n + 3) × Fin (n + 2) :=
      (p.1.succAbove p.2, p.2.predAbove p.1)
    let term (p : Fin (n + 3) × Fin (n + 2)) : Chain V n :=
      if kept K (n + 1) (σ ∘ p.1.succAbove) then
        relativeGenerator K ((σ ∘ p.1.succAbove) ∘ p.2.succAbove)
      else 0
    rw [show
      (∑ i : Fin (n + 3), if kept K (n + 1) (σ ∘ i.succAbove) then
        ∑ j : Fin (n + 2), relativeGenerator K ((σ ∘ i.succAbove) ∘ j.succAbove)
        else 0) = ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), term (i, j) by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : kept K (n + 1) (σ ∘ i.succAbove) <;> simp [term, hi]]
    rw [← Fintype.sum_prod_type term]
    refine Finset.sum_ninvolution swap (fun p => ?_) (fun p _ => ?_)
      (fun p => Finset.mem_univ (swap p)) (fun p => ?_)
    · have hfinal :
          ((σ ∘ (swap p).1.succAbove) ∘ (swap p).2.succAbove) =
            ((σ ∘ p.1.succAbove) ∘ p.2.succAbove) := by
        funext j
        exact congrArg σ (Fin.succAbove_succAbove_succAbove_predAbove p.1 p.2 j)
      have hmid (i : Fin (n + 3)) : K.simplex (n + 1) (σ ∘ i.succAbove) :=
        K.face_mem hσ.1 i
      have hterm : term (swap p) = term p := by
        by_cases hp : K.mirror (n + 1) (σ ∘ p.1.succAbove)
        · have hpKeep : ¬kept K (n + 1) (σ ∘ p.1.succAbove) := fun h => h.2 hp
          have hpLow : K.mirror n ((σ ∘ p.1.succAbove) ∘ p.2.succAbove) :=
            K.mirror_face_mem hp p.2
          have hpLowSwap :
              K.mirror n ((σ ∘ (swap p).1.succAbove) ∘ (swap p).2.succAbove) := by
            rw [hfinal]
            exact hpLow
          by_cases hs : kept K (n + 1) (σ ∘ (swap p).1.succAbove)
          · simp [term, relativeGenerator, kept, hs.1, hs.2, hmid, hp, hpLowSwap]
          · simp [term, hs, hpKeep]
        · have hpKeep : kept K (n + 1) (σ ∘ p.1.succAbove) := ⟨hmid p.1, hp⟩
          by_cases hs : K.mirror (n + 1) (σ ∘ (swap p).1.succAbove)
          · have hsKeep : ¬kept K (n + 1) (σ ∘ (swap p).1.succAbove) := fun h => h.2 hs
            have hsLow :
                K.mirror n ((σ ∘ (swap p).1.succAbove) ∘ (swap p).2.succAbove) :=
              K.mirror_face_mem hs (swap p).2
            have hsLow' : K.mirror n ((σ ∘ p.1.succAbove) ∘ p.2.succAbove) := by
              rw [← hfinal]
              exact hsLow
            simp [term, relativeGenerator, kept, hmid, hp, hs, hsLow']
          · have hsKeep : kept K (n + 1) (σ ∘ (swap p).1.succAbove) :=
              ⟨hmid (swap p).1, hs⟩
            simp [term, hsKeep, hpKeep, hfinal]
      rw [hterm, add_self_chain]
    · exact fun h => Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst h)
    · exact Prod.ext (Fin.succAbove_succAbove_predAbove p.1 p.2)
        (Fin.predAbove_predAbove_succAbove p.1 p.2)
  · simp [hσ]

variable [Fintype G]

/-- Transfer a relative simplex by summing all of its group translates.
Stabilizers are intentionally counted with multiplicity. -/
noncomputable def orbitTransfer {n : ℕ} (σ : Fin (n + 1) → V) : Chain V n :=
  ∑ g : G, relativeGenerator K (simplexTranslate g σ)

/-- The transfer depends only on the simplex orbit, not on its representative. -/
theorem orbitTransfer_smul {n : ℕ} (h : G) (σ : Fin (n + 1) → V) :
    orbitTransfer K (simplexTranslate h σ) = orbitTransfer K σ := by
  unfold orbitTransfer
  calc
    (∑ g : G, relativeGenerator K (simplexTranslate g (simplexTranslate h σ))) =
        ∑ g : G, relativeGenerator K (simplexTranslate (g * h) σ) := by
          apply Finset.sum_congr rfl
          intro g _
          rw [simplexTranslate_mul]
    _ = _ := Equiv.sum_comp (Equiv.mulRight h)
      (fun g : G => relativeGenerator K (simplexTranslate g σ))

/-- Transfer commutes with the actual relative face boundary. -/
theorem relativeBoundary_orbitTransfer (n : ℕ) (σ : Fin (n + 2) → V) :
    relativeBoundary K n (orbitTransfer K σ) =
      if kept K (n + 1) σ then
        ∑ i : Fin (n + 2), orbitTransfer K (σ ∘ i.succAbove)
      else 0 := by
  classical
  rw [orbitTransfer, map_sum]
  by_cases hσ : kept K (n + 1) σ
  · have hg (g : G) : kept K (n + 1) (simplexTranslate g σ) :=
      (kept_simplexTranslate_iff K g σ).2 hσ
    simp [hσ, hg]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    unfold orbitTransfer
    apply Finset.sum_congr rfl
    intro g _
    apply congrArg (relativeGenerator K)
    rfl
  · have hg (g : G) : ¬kept K (n + 1) (simplexTranslate g σ) := by
      simpa only [kept_simplexTranslate_iff K g σ] using hσ
    simp [hσ, hg]

/-- A fixed nonidentity involution pairs equal transfer summands, so the
transfer vanishes modulo two. -/
theorem orbitTransfer_eq_zero_of_fixed_involution {n : ℕ} (h : G) (hNe : h ≠ 1)
    (hh : h * h = 1) (σ : Fin (n + 1) → V) (hσ : simplexTranslate h σ = σ) :
    orbitTransfer K σ = 0 := by
  classical
  unfold orbitTransfer
  apply Finset.sum_ninvolution (s := Finset.univ)
    (f := fun g : G => relativeGenerator K (simplexTranslate g σ)) (fun g => g * h)
  · intro g
    have he : simplexTranslate (g * h) σ = simplexTranslate g σ := by
      rw [simplexTranslate_mul, hσ]
    rw [he, add_self_chain]
  · intro g _ he
    exact hNe (mul_left_cancel (he.trans (mul_one g).symm))
  · exact fun _ => Finset.mem_univ _
  · intro g
    rw [mul_assoc, hh, mul_one]

/-- A mirror simplex fixed by its mirror involution has zero relative
transfer.  The involution pairing is stated explicitly even though mirror
basis simplices are already zero in the relative chain group. -/
theorem orbitTransfer_mirror_eq_zero {n : ℕ} (h : G) (hNe : h ≠ 1)
    (hh : h * h = 1) (σ : Fin (n + 1) → V) (_ : K.mirror n σ)
    (hσ : simplexTranslate h σ = σ) : orbitTransfer K σ = 0 :=
  orbitTransfer_eq_zero_of_fixed_involution K h hNe hh σ hσ

end RelativeSimplicialData

/-- The lifted endpoint sum.  Unlike a quotient endpoint, it retains the
multiplicity of every element in the stabilizer of the chosen lift. -/
noncomputable def liftedEndpointTransfer [Fintype G] (x : V) : V →₀ ZMod 2 :=
  ∑ g : G, Finsupp.single (g • x) 1

/-- The mod-two stabilizer weight of a lifted endpoint. -/
noncomputable def stabilizerWeight [Fintype G] (x : V) : ZMod 2 := by
  classical
  exact ∑ g : G, if g • x = x then 1 else 0

/-- The coefficient at the chosen lift is exactly its stabilizer order modulo
two, expressed as the finite stabilizer indicator sum. -/
theorem liftedEndpointTransfer_apply [Fintype G] (x : V) :
    liftedEndpointTransfer (G := G) x x = stabilizerWeight (G := G) x := by
  classical
  simp [liftedEndpointTransfer, stabilizerWeight, Finsupp.single_apply]

/-- An involution in the endpoint stabilizer cancels the full lifted endpoint
sum modulo two. -/
theorem liftedEndpointTransfer_eq_zero_of_fixed_involution [Fintype G]
    (h : G) (hNe : h ≠ 1) (hh : h * h = 1) (x : V) (hx : h • x = x) :
    liftedEndpointTransfer (G := G) x = 0 := by
  classical
  unfold liftedEndpointTransfer
  apply Finset.sum_ninvolution (s := Finset.univ)
    (f := fun g : G => Finsupp.single (g • x) (1 : ZMod 2)) (fun g => g * h)
  · intro g
    rw [mul_smul, hx, ← Finsupp.single_add, show (1 + 1 : ZMod 2) = 0 by decide,
      Finsupp.single_zero]
  · intro g _ he
    exact hNe (mul_left_cancel (he.trans (mul_one g).symm))
  · exact fun _ => Finset.mem_univ _
  · intro g
    rw [mul_assoc, hh, mul_one]

/-- The quotient endpoint is a basis vector in the quotient vertex type.  It
is deliberately not defined by the lifted endpoint sum. -/
noncomputable def quotientEndpoint (q : Q) : Q →₀ ZMod 2 := Finsupp.single q 1

theorem quotientEndpoint_ne_zero (q : Q) : quotientEndpoint q ≠ 0 := by
  classical
  unfold quotientEndpoint
  exact Finsupp.single_ne_zero.mpr one_ne_zero

/-- At an even cone stabilizer the lifted endpoint can vanish while the
quotient endpoint remains nonzero; the two operators have different codomains. -/
theorem interiorCone_endpoint_separation [Fintype G]
    (h : G) (hNe : h ≠ 1) (hh : h * h = 1) (x : V) (hx : h • x = x) (q : Q) :
    liftedEndpointTransfer (G := G) x = 0 ∧ quotientEndpoint q ≠ 0 :=
  ⟨liftedEndpointTransfer_eq_zero_of_fixed_involution h hNe hh x hx,
    quotientEndpoint_ne_zero q⟩

/-- A simplex with trivial stabilizer has distinct translates. -/
theorem simplexTranslate_injective_of_trivialStabilizer {n : ℕ}
    (σ : Fin (n + 1) → V) (htriv : ∀ g : G, simplexTranslate g σ = σ → g = 1) :
    Injective (fun g : G => simplexTranslate g σ) := by
  intro g h hgh
  change simplexTranslate g σ = simplexTranslate h σ at hgh
  have hfix : simplexTranslate (h⁻¹ * g) σ = σ := by
    rw [simplexTranslate_mul, hgh]
    funext i
    simp [simplexTranslate]
  exact (inv_mul_eq_one.mp (htriv (h⁻¹ * g) hfix)).symm

/-- The finite set of distinct translates of a simplex. -/
noncomputable def regularSimplexOrbit [Fintype G] {n : ℕ} (σ : Fin (n + 1) → V) :
    Finset (Fin (n + 1) → V) := by
  classical
  exact Finset.univ.image fun g : G => simplexTranslate g σ

/-- A regular simplex orbit has one distinct sheet for every group element. -/
theorem card_regularSimplexOrbit [Fintype G] {n : ℕ}
    (σ : Fin (n + 1) → V) (htriv : ∀ g : G, simplexTranslate g σ = σ → g = 1) :
    (regularSimplexOrbit (G := G) σ).card = Fintype.card G := by
  classical
  rw [regularSimplexOrbit,
    Finset.card_image_of_injective _ (simplexTranslate_injective_of_trivialStabilizer σ htriv),
    Finset.card_univ]

/-- Total weight of the group-indexed lift of a simplex. -/
def orbitWeight [Fintype G] [AddCommMonoid R] {n : ℕ}
    (w : (Fin (n + 1) → V) → R) (σ : Fin (n + 1) → V) : R :=
  ∑ g : G, w (simplexTranslate g σ)

/-- An invariant simplex weight is multiplied by the covering degree in the
group-indexed transfer. -/
theorem orbitWeight_eq_card_nsmul [Fintype G] [AddCommMonoid R] {n : ℕ}
    (w : (Fin (n + 1) → V) → R) (σ : Fin (n + 1) → V)
    (hw : ∀ g : G, w (simplexTranslate g σ) = w σ) :
    orbitWeight (G := G) w σ = Fintype.card G • w σ := by
  simp [orbitWeight, hw]

end MinMax.FlatTorus
