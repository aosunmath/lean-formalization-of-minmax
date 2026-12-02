import MinMax.FlatTorus.QuotientRelativeSimplicialTransfer

/-! # Relative chain groups of simplex orbits -/

namespace MinMax.FlatTorus.RelativeSimplicialData

open Function MinMax.SimplexChains

variable {G V : Type*} [Group G] [MulAction G V] (K : RelativeSimplicialData G V)

/-- The ordered simplices outside the mirror subcomplex. -/
abbrev KeptSimplex (n : ℕ) := {σ : Fin (n + 1) → V // kept K n σ}

instance keptSimplexMulAction (n : ℕ) : MulAction G (KeptSimplex K n) where
  smul g σ := ⟨simplexTranslate g σ.val, (kept_simplexTranslate_iff K g σ.val).mpr σ.property⟩
  one_smul σ := Subtype.ext (simplexTranslate_one σ.val)
  mul_smul g h σ := Subtype.ext (simplexTranslate_mul g h σ.val)

/-- Relative quotient simplices are orbits of the retained ordered simplices. -/
abbrev QuotientSimplex (n : ℕ) := MulAction.orbitRel.Quotient G (KeptSimplex K n)

/-- Finite mod-two chains on relative quotient simplices. -/
abbrev QuotientChain (n : ℕ) := QuotientSimplex K n →₀ ZMod 2

private theorem quotientSimplex_mk_smul {n : ℕ} (g : G) (σ : KeptSimplex K n) :
    (Quotient.mk'' (g • σ) : QuotientSimplex K n) = Quotient.mk'' σ :=
  Quotient.sound' (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))

private def descendSimplexValue {n : ℕ} {W : Type*} (f : (Fin (n + 1) → V) → W)
    (h : ∀ (g : G) σ, f (simplexTranslate g σ) = f σ) (q : QuotientSimplex K n) : W := by
  refine Quotient.liftOn' q (fun σ : KeptSimplex K n => f σ.val) ?_
  intro a b hab
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab)
  rw [← hg]
  exact h g b.val

/-- The image of an ordered simplex downstairs, with mirror simplices set to zero. -/
noncomputable def projectSimplex {n : ℕ} (σ : Fin (n + 1) → V) : QuotientChain K n :=
  if h : kept K n σ then Finsupp.single (Quotient.mk'' ⟨σ, h⟩) 1 else 0

@[simp] theorem projectSimplex_mk {n : ℕ} (σ : KeptSimplex K n) :
    projectSimplex K σ.val = Finsupp.single (Quotient.mk'' σ) 1 := by
  simp only [projectSimplex, dite_eq_left σ.property]

theorem projectSimplex_simplexTranslate {n : ℕ} (g : G) (σ : Fin (n + 1) → V) :
    projectSimplex K (simplexTranslate g σ) = projectSimplex K σ := by
  by_cases h : kept K n σ
  · have h' := (kept_simplexTranslate_iff K g σ).mpr h
    rw [projectSimplex, dite_eq_left h', projectSimplex, dite_eq_left h]
    exact congrArg (fun q : QuotientSimplex K n => Finsupp.single q (1 : ZMod 2))
      (quotientSimplex_mk_smul K g ⟨σ, h⟩)
  · have h' : ¬kept K n (simplexTranslate g σ) := fun hg => h ((kept_simplexTranslate_iff K g σ).mp hg)
    simp [projectSimplex, h, h']

/-- Project a finite relative chain to its simplex orbits. -/
noncomputable def projectRelativeChain (n : ℕ) : Chain V n →ₗ[ZMod 2] QuotientChain K n :=
  Finsupp.linearCombination (ZMod 2) (projectSimplex K)

@[simp] theorem projectRelativeChain_generator {n : ℕ} (σ : Fin (n + 1) → V) :
    projectRelativeChain K n (generator σ) = projectSimplex K σ := by
  simp [projectRelativeChain, generator]

@[simp] theorem projectRelativeChain_relativeGenerator {n : ℕ} (σ : Fin (n + 1) → V) :
    projectRelativeChain K n (relativeGenerator K σ) = projectSimplex K σ := by
  by_cases h : kept K n σ <;> simp [relativeGenerator, projectSimplex, h]

private theorem faceOrbitSum_invariant (n : ℕ) (g : G) (σ : Fin (n + 2) → V) :
    (∑ i : Fin (n + 2), projectSimplex K (simplexTranslate g σ ∘ i.succAbove)) =
      ∑ i : Fin (n + 2), projectSimplex K (σ ∘ i.succAbove) := by
  apply Finset.sum_congr rfl
  intro i _
  exact projectSimplex_simplexTranslate K g (σ ∘ i.succAbove)

/-- The quotient boundary takes face orbits and discards the mirror faces. -/
noncomputable def quotientRelativeBoundary (n : ℕ) : QuotientChain K (n + 1) →ₗ[ZMod 2] QuotientChain K n :=
  Finsupp.linearCombination (ZMod 2) (descendSimplexValue K
    (fun σ => ∑ i : Fin (n + 2), projectSimplex K (σ ∘ i.succAbove)) (faceOrbitSum_invariant K n))

@[simp] theorem quotientRelativeBoundary_single (n : ℕ) (σ : KeptSimplex K (n + 1)) :
    quotientRelativeBoundary K n (Finsupp.single (Quotient.mk'' σ) 1) =
      ∑ i : Fin (n + 2), projectSimplex K (σ.val ∘ i.succAbove) := by
  simp only [quotientRelativeBoundary, Finsupp.linearCombination_single, one_smul]
  rfl

/-- Projection to simplex orbits commutes with the relative boundary. -/
theorem quotientRelativeBoundary_comp_projectRelativeChain (n : ℕ) :
    (quotientRelativeBoundary K n).comp (projectRelativeChain K (n + 1)) =
      (projectRelativeChain K n).comp (relativeBoundary K n) := by
  apply linearMap_ext_on_generators
  intro σ
  simp only [LinearMap.comp_apply, projectRelativeChain_generator, relativeBoundary_generator]
  by_cases h : kept K (n + 1) σ
  · rw [ite_eq_left h, show projectSimplex K σ = Finsupp.single (Quotient.mk'' ⟨σ, h⟩) 1 by simp [projectSimplex, h],
      quotientRelativeBoundary_single, map_sum]
    simp only [projectRelativeChain_relativeGenerator]
  · simp [projectSimplex, h]

/-- The actual relative quotient boundary squares to zero. -/
theorem quotientRelativeBoundary_comp_quotientRelativeBoundary (n : ℕ) :
    (quotientRelativeBoundary K n).comp (quotientRelativeBoundary K (n + 1)) = 0 := by
  apply Finsupp.lhom_ext
  intro q a
  obtain ⟨σ, rfl⟩ := Quotient.mk''_surjective q
  have hP : projectRelativeChain K (n + 2) (a • generator σ.val) = Finsupp.single (Quotient.mk'' σ) a := by
    rw [map_smul, projectRelativeChain_generator, projectSimplex_mk, Finsupp.smul_single', mul_one]
  rw [← hP, LinearMap.comp_apply, ← LinearMap.comp_apply (quotientRelativeBoundary K (n + 1)),
    quotientRelativeBoundary_comp_projectRelativeChain, LinearMap.comp_apply,
    ← LinearMap.comp_apply (quotientRelativeBoundary K n), quotientRelativeBoundary_comp_projectRelativeChain,
    LinearMap.comp_apply, ← LinearMap.comp_apply (relativeBoundary K n), relativeBoundary_comp_relativeBoundary]
  simp only [LinearMap.zero_apply, map_zero]

variable [Fintype G]

/-- Transfer each relative quotient simplex using all group translates. -/
noncomputable def quotientRelativeTransfer (n : ℕ) : QuotientChain K n →ₗ[ZMod 2] Chain V n :=
  Finsupp.linearCombination (ZMod 2) (descendSimplexValue K
    (orbitTransfer K) (orbitTransfer_smul K))

@[simp] theorem quotientRelativeTransfer_single {n : ℕ} (σ : KeptSimplex K n) :
    quotientRelativeTransfer K n (Finsupp.single (Quotient.mk'' σ) 1) = orbitTransfer K σ.val := by
  simp only [quotientRelativeTransfer, Finsupp.linearCombination_single, one_smul]
  rfl

@[simp] theorem quotientRelativeTransfer_projectSimplex {n : ℕ} (σ : Fin (n + 1) → V) :
    quotientRelativeTransfer K n (projectSimplex K σ) = orbitTransfer K σ := by
  by_cases h : kept K n σ
  · rw [projectSimplex, dite_eq_left h, quotientRelativeTransfer_single]
  · rw [projectSimplex, dite_eq_right h, map_zero, orbitTransfer]
    have hZero (g : G) : relativeGenerator K (simplexTranslate g σ) = 0 :=
      relativeGenerator_eq_zero_of_not_kept K (fun hg => h ((kept_simplexTranslate_iff K g σ).mp hg))
    simp only [hZero, Finset.sum_const_zero]

/-- Transfer is a chain map from the relative quotient simplex chains. -/
theorem relativeBoundary_comp_quotientRelativeTransfer (n : ℕ) :
    (relativeBoundary K n).comp (quotientRelativeTransfer K (n + 1)) =
      (quotientRelativeTransfer K n).comp (quotientRelativeBoundary K n) := by
  apply Finsupp.lhom_ext
  intro q a
  obtain ⟨σ, rfl⟩ := Quotient.mk''_surjective q
  rw [show Finsupp.single (Quotient.mk'' σ) a = a • Finsupp.single (Quotient.mk'' σ) (1 : ZMod 2) by
    rw [Finsupp.smul_single', mul_one]]
  simp only [map_smul, LinearMap.comp_apply, quotientRelativeTransfer_single,
    quotientRelativeBoundary_single, map_sum, quotientRelativeTransfer_projectSimplex,
    relativeBoundary_orbitTransfer, σ.property, ite_true]

end MinMax.FlatTorus.RelativeSimplicialData
