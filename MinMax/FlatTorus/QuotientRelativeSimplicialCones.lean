import MinMax.FlatTorus.QuotientRelativeSimplicialChains

/-! # Coning in relative simplicial neighborhoods -/

namespace MinMax.FlatTorus.RelativeSimplicialData

open Function MinMax.SimplexChains

variable {G V : Type*} [Group G] [MulAction G V] (K : RelativeSimplicialData G V)

private theorem cone_firstFace (a : V) {n : ℕ} (σ : Fin (n + 1) → V) :
    Fin.cons a σ ∘ (0 : Fin (n + 2)).succAbove = σ := by
  funext j
  simp only [comp_apply, Fin.zero_succAbove, Fin.cons_succ]

private theorem cone_otherFace (a : V) {n : ℕ} (σ : Fin (n + 2) → V) (i : Fin (n + 2)) :
    Fin.cons a σ ∘ i.succ.succAbove = Fin.cons a (σ ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [comp_apply, Fin.succ_succAbove_zero, Fin.cons_zero]
  · simp only [comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]

/-- Discard every generator outside the complex or on its mirror subcomplex. -/
noncomputable def relativeProjection (n : ℕ) : Chain V n →ₗ[ZMod 2] Chain V n :=
  Finsupp.linearCombination (ZMod 2) (relativeGenerator K)

@[simp] theorem relativeProjection_generator {n : ℕ} (σ : Fin (n + 1) → V) :
    relativeProjection K n (generator σ) = relativeGenerator K σ := by
  simp [relativeProjection, generator]

/-- Prepend a cone apex to the retained simplex generators. -/
noncomputable def relativeCone (a : V) (n : ℕ) : Chain V n →ₗ[ZMod 2] Chain V (n + 1) :=
  Finsupp.linearCombination (ZMod 2) fun σ =>
    if kept K n σ then relativeGenerator K (Fin.cons a σ) else 0

@[simp] theorem relativeCone_generator (a : V) {n : ℕ} (σ : Fin (n + 1) → V) :
    relativeCone K a n (generator σ) =
      if kept K n σ then relativeGenerator K (Fin.cons a σ) else 0 := by
  simp [relativeCone, generator]

@[simp] theorem relativeCone_relativeGenerator (a : V) {n : ℕ} (σ : Fin (n + 1) → V) :
    relativeCone K a n (relativeGenerator K σ) =
      if kept K n σ then relativeGenerator K (Fin.cons a σ) else 0 := by
  by_cases h : kept K n σ <;> simp [relativeGenerator, h]

/-- Coning a relative chain gives a contracting identity when coning stays
inside the complex and carries mirror simplices into the mirror subcomplex. -/
theorem relativeBoundary_comp_relativeCone (a : V) (n : ℕ)
    (hCone : ∀ (k : ℕ) (σ : Fin (k + 1) → V), K.simplex k σ → K.simplex (k + 1) (Fin.cons a σ))
    (hMirror : ∀ (k : ℕ) (σ : Fin (k + 1) → V), K.mirror k σ → K.mirror (k + 1) (Fin.cons a σ)) :
    (relativeBoundary K (n + 1)).comp (relativeCone K a (n + 1)) =
      relativeProjection K (n + 1) + (relativeCone K a n).comp (relativeBoundary K n) := by
  have hKept (k : ℕ) (σ : Fin (k + 1) → V) (h : kept K k σ) : kept K (k + 1) (Fin.cons a σ) := by
    refine ⟨hCone k σ h.1, fun hM => h.2 ?_⟩
    simpa only [cone_firstFace] using K.mirror_face_mem hM 0
  apply linearMap_ext_on_generators
  intro σ
  simp only [LinearMap.comp_apply, LinearMap.add_apply, relativeCone_generator,
    relativeProjection_generator, relativeBoundary_generator]
  by_cases hσ : kept K (n + 1) σ
  · rw [ite_eq_left hσ, ite_eq_left hσ, relativeBoundary_relativeGenerator, ite_eq_left (hKept _ _ hσ),
      map_sum, Fin.sum_univ_succ, cone_firstFace]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [cone_otherFace, relativeCone_relativeGenerator]
    by_cases hi : kept K n (σ ∘ i.succAbove)
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi]
      have hFace := K.face_mem hσ.1 i
      have hM : K.mirror n (σ ∘ i.succAbove) := by
        by_contra hm
        exact hi ⟨hFace, hm⟩
      exact relativeGenerator_eq_zero_of_not_kept K (fun hk => hk.2 (hMirror n _ hM))
  · simp [hσ]

/-- In such a cone, every closed positive-degree relative chain is a boundary. -/
theorem exists_relativeFilling_of_conical_cycle (a : V) (n : ℕ)
    (hCone : ∀ (k : ℕ) (σ : Fin (k + 1) → V), K.simplex k σ → K.simplex (k + 1) (Fin.cons a σ))
    (hMirror : ∀ (k : ℕ) (σ : Fin (k + 1) → V), K.mirror k σ → K.mirror (k + 1) (Fin.cons a σ))
    (z : Chain V (n + 1)) (hZ : relativeProjection K (n + 1) z = z)
    (hCycle : relativeBoundary K n z = 0) : ∃ w, relativeBoundary K (n + 1) w = z := by
  refine ⟨relativeCone K a (n + 1) z, ?_⟩
  have h := LinearMap.congr_fun (relativeBoundary_comp_relativeCone K a n hCone hMirror) z
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, hZ, hCycle, map_zero, add_zero] using h

/-- Coning at a fixed apex is well defined on relative simplex orbits. -/
noncomputable def quotientRelativeCone (a : V) (ha : ∀ g : G, g • a = a) (n : ℕ) :
    QuotientChain K n →ₗ[ZMod 2] QuotientChain K (n + 1) :=
  Finsupp.linearCombination (ZMod 2) fun q =>
    Quotient.liftOn' q (fun σ : KeptSimplex K n => projectSimplex K (Fin.cons a σ.val)) (by
      intro σ τ h
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      have hCons : Fin.cons a σ.val = simplexTranslate g (Fin.cons a τ.val) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (ha g).symm
        · exact congrFun (congrArg Subtype.val hg).symm j
      rw [hCons, projectSimplex_simplexTranslate])

/-- Coning commutes with projecting to relative simplex orbits. -/
theorem quotientRelativeCone_comp_projectRelativeChain (a : V) (ha : ∀ g : G, g • a = a) (n : ℕ) :
    (quotientRelativeCone K a ha n).comp (projectRelativeChain K n) =
      (projectRelativeChain K (n + 1)).comp (relativeCone K a n) := by
  apply linearMap_ext_on_generators
  intro σ
  simp only [LinearMap.comp_apply, relativeCone_generator, projectRelativeChain_generator]
  by_cases h : kept K n σ
  · rw [ite_eq_left h, projectRelativeChain_relativeGenerator, projectSimplex, dite_eq_left h,
      quotientRelativeCone, Finsupp.linearCombination_single, one_smul]
    rfl
  · simp [projectSimplex, h]

/-- A fixed-apex cone that preserves the complex and mirrors contracts the
positive-degree relative quotient chain complex. -/
theorem quotientRelativeBoundary_comp_quotientRelativeCone (a : V) (ha : ∀ g : G, g • a = a) (n : ℕ)
    (hCone : ∀ (k : ℕ) (σ : Fin (k + 1) → V), K.simplex k σ → K.simplex (k + 1) (Fin.cons a σ))
    (hMirror : ∀ (k : ℕ) (σ : Fin (k + 1) → V), K.mirror k σ → K.mirror (k + 1) (Fin.cons a σ)) :
    (quotientRelativeBoundary K (n + 1)).comp (quotientRelativeCone K a ha (n + 1)) =
      LinearMap.id + (quotientRelativeCone K a ha n).comp (quotientRelativeBoundary K n) := by
  have hP (m : ℕ) :
      (projectRelativeChain K m).comp (relativeProjection K m) = projectRelativeChain K m := by
    apply linearMap_ext_on_generators
    intro σ
    simp only [LinearMap.comp_apply, relativeProjection_generator,
      projectRelativeChain_relativeGenerator, projectRelativeChain_generator]
  apply Finsupp.lhom_ext
  intro q c
  obtain ⟨σ, rfl⟩ := Quotient.mk''_surjective q
  have hσ : projectRelativeChain K (n + 1) (c • generator σ.val) = Finsupp.single (Quotient.mk'' σ) c := by
    rw [map_smul, projectRelativeChain_generator, projectSimplex_mk, Finsupp.smul_single', mul_one]
  rw [← hσ, LinearMap.comp_apply, ← LinearMap.comp_apply (quotientRelativeCone K a ha (n + 1)),
    quotientRelativeCone_comp_projectRelativeChain, LinearMap.comp_apply,
    ← LinearMap.comp_apply (quotientRelativeBoundary K (n + 1)), quotientRelativeBoundary_comp_projectRelativeChain,
    LinearMap.comp_apply, ← LinearMap.comp_apply (relativeBoundary K (n + 1)),
    relativeBoundary_comp_relativeCone K a n hCone hMirror]
  simp only [LinearMap.add_apply, LinearMap.id_apply, map_add, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (projectRelativeChain K (n + 1)) (relativeProjection K (n + 1)), hP,
    ← LinearMap.comp_apply (quotientRelativeBoundary K n), quotientRelativeBoundary_comp_projectRelativeChain,
    LinearMap.comp_apply, ← LinearMap.comp_apply (quotientRelativeCone K a ha n),
    quotientRelativeCone_comp_projectRelativeChain, LinearMap.comp_apply]

/-- Every positive-degree relative quotient cycle in such a cone bounds. -/
theorem exists_quotientRelativeFilling_of_conical_cycle (a : V) (ha : ∀ g : G, g • a = a) (n : ℕ)
    (hCone : ∀ (k : ℕ) (σ : Fin (k + 1) → V), K.simplex k σ → K.simplex (k + 1) (Fin.cons a σ))
    (hMirror : ∀ (k : ℕ) (σ : Fin (k + 1) → V), K.mirror k σ → K.mirror (k + 1) (Fin.cons a σ))
    (z : QuotientChain K (n + 1)) (hCycle : quotientRelativeBoundary K n z = 0) :
    ∃ w, quotientRelativeBoundary K (n + 1) w = z := by
  refine ⟨quotientRelativeCone K a ha (n + 1) z, ?_⟩
  have h := LinearMap.congr_fun (quotientRelativeBoundary_comp_quotientRelativeCone K a ha n hCone hMirror) z
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, hCycle, map_zero, add_zero] using h

end MinMax.FlatTorus.RelativeSimplicialData
