import MinMax.VolumeSpectrum.AntipodalCover
import MinMax.VolumeSpectrum.MixedEdgeCochains
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate sections of the antipodal double cover

The projective chart of a nonzero coordinate has a continuous section,
obtained by choosing the unit vector with that coordinate positive.
-/

namespace MinMax.EquivariantSphere

open Function Set Topology

variable {n : ℕ}

/-- The sheet where coordinate `i` is positive. -/
def positiveCoordinate (i : Fin n) : Set (UnitSphere (EuclideanSpace ℝ (Fin n))) :=
  {v | 0 < v.val i}

/-- The projective chart of coordinate `i`. -/
def projectiveCoordinateChart (i : Fin n) : Set (AntipodalQuotient (EuclideanSpace ℝ (Fin n))) :=
  projectivize '' positiveCoordinate i

theorem isOpen_positiveCoordinate (i : Fin n) : IsOpen (positiveCoordinate i) := by
  let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
  exact isOpen_lt continuous_const (p.continuous.comp continuous_subtype_val)

theorem isOpen_projectiveCoordinateChart (i : Fin n) : IsOpen (projectiveCoordinateChart i) :=
  isOpenQuotientMap_projectivize.isOpenMap _ (isOpen_positiveCoordinate i)

/-- The positive sheet projects homeomorphically onto its coordinate chart. -/
noncomputable def positiveCoordinateHomeomorph (i : Fin n) :
    positiveCoordinate i ≃ₜ projectiveCoordinateChart i := by
  let q (v : positiveCoordinate i) : projectiveCoordinateChart i :=
    ⟨projectivize v.val, mem_image_of_mem _ v.property⟩
  have hInj : Injective q := by
    intro v w hw
    have he := projectivize_eq_iff.mp (congrArg Subtype.val hw)
    rcases he with he | he
    · exact Subtype.ext he
    · have h₁ : 0 < v.val.val i := v.property
      have h₂ : 0 < w.val.val i := w.property
      have he' : v.val.val i = -w.val.val i := congrArg (fun z => z.val i) he
      linarith
  have hSurj : Surjective q := by
    intro z
    obtain ⟨v, hv, he⟩ := z.property
    exact ⟨⟨v, hv⟩, Subtype.ext he⟩
  have hCont : Continuous q :=
    (isOpenQuotientMap_projectivize.continuous.comp continuous_subtype_val).subtype_mk _
  have hOpen : IsOpenMap q :=
    (isOpenQuotientMap_projectivize.isOpenMap.comp
      (isOpen_positiveCoordinate i).isOpenEmbedding_subtypeVal.isOpenMap).codRestrict _
  exact (Equiv.ofBijective q ⟨hInj, hSurj⟩).toHomeomorphOfContinuousOpen hCont hOpen

/-- The coordinate section of the antipodal quotient. -/
noncomputable def projectiveCoordinateSection (i : Fin n) :
    C(projectiveCoordinateChart i, UnitSphere (EuclideanSpace ℝ (Fin n))) :=
  ⟨fun z => (positiveCoordinateHomeomorph i).symm z,
    continuous_subtype_val.comp (positiveCoordinateHomeomorph i).symm.continuous⟩

theorem projectivize_coordinateSection (i : Fin n) (z : projectiveCoordinateChart i) :
    projectivize (projectiveCoordinateSection i z) = z.val :=
  congrArg Subtype.val ((positiveCoordinateHomeomorph i).apply_symm_apply z)

/-- The coordinate charts give an open cover indexed by the coordinates. -/
theorem iUnion_projectiveCoordinateChart (n : ℕ) :
    ⋃ i : Fin n, projectiveCoordinateChart i = univ := by
  apply eq_univ_iff_forall.mpr
  intro x
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_projectivize.surjective x
  have h : ∃ i : Fin n, v.val i ≠ 0 := by
    by_contra! h
    have hv : v.val = 0 := by ext i; exact h i
    exact zero_ne_one (by simpa only [hv, norm_zero] using v.property)
  obtain ⟨i, hi⟩ := h
  rcases hi.lt_or_gt with hi | hi
  · have hp : antipode v ∈ positiveCoordinate i := by change 0 < -v.val i; linarith
    exact mem_iUnion.mpr ⟨i, ⟨antipode v, hp, projectivize_eq_iff.mpr (Or.inr rfl)⟩⟩
  · exact mem_iUnion.mpr ⟨i, ⟨v, hi, rfl⟩⟩

end MinMax.EquivariantSphere

namespace MinMax.SingularCoverCocycle

open Function Set Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
variable [AddAction (ZMod 2) E] {π : E → X} (hπ : IsAddQuotientCoveringMap π (ZMod 2))

/-- An edge contained in a set with a continuous section has zero
displacement when its two chosen lifts are the section values. -/
theorem edgeCochain_eq_zero_of_localSection {U : Set X} (s : C(U, E))
    (hs : ∀ x : U, π (s x) = x.val)
    (sectionLift : X → E) (hsection : ∀ x, π (sectionLift x) = x)
    (hagree : ∀ x : U, sectionLift x.val = s x)
    (σ : C(Simplex 1, X)) (hσ : ∀ t, σ t ∈ U) :
    edgeCochain hπ sectionLift hsection σ = 0 := by
  let f : C(Simplex 1, E) := s.comp ⟨fun t => ⟨σ t, hσ t⟩, σ.continuous.subtype_mk hσ⟩
  have hf : π ∘ f = σ := funext fun t => hs ⟨σ t, hσ t⟩
  have hV (i : Fin 2) : (0 : ZMod 2) +ᵥ sectionLift (σ (.single i)) = f (.single i) := by
    rw [zero_vadd]
    exact hagree ⟨σ (.single i), hσ _⟩
  simpa only [zero_add] using edgeCochain_eq_of_lift hπ sectionLift hsection σ f hf 0 0 (hV 0) (hV 1)

/-- The product of consecutive edge cochains for chosen lifts adapted to
individual charts vanishes on every simplex contained in one chart. -/
theorem prod_edgeCochains_eq_zero_of_localSection {n : ℕ}
    (sectionLift : Fin n → X → E) (hsection : ∀ i x, π (sectionLift i x) = x)
    (σ : C(Simplex n, X)) {U : Set X} (s : C(U, E))
    (hs : ∀ x : U, π (s x) = x.val) (hσ : ∀ t, σ t ∈ U)
    (i : Fin n) (hagree : ∀ x : U, sectionLift i x.val = s x) :
    (∏ j : Fin n, edgeCochain hπ (sectionLift j) (hsection j)
      (σ.comp (simplexEdge j.castSucc j.succ))) = 0 := by
  classical
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact edgeCochain_eq_zero_of_localSection hπ s hs (sectionLift i) (hsection i) hagree _
    (fun t => hσ (simplexEdge i.castSucc i.succ t))

end MinMax.SingularCoverCocycle

namespace MinMax.EquivariantSphere

open Set SingularCoverCocycle

variable {n : ℕ}

/-- A choice of lifts on all of projective space extending one coordinate section. -/
noncomputable def projectiveLiftExtendingCoordinate (i : Fin n)
    (x : AntipodalQuotient (EuclideanSpace ℝ (Fin n))) : UnitSphere (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact if hx : x ∈ projectiveCoordinateChart i then projectiveCoordinateSection i ⟨x, hx⟩
    else (isOpenQuotientMap_projectivize.surjective x).choose

theorem projectivize_liftExtendingCoordinate (i : Fin n)
    (x : AntipodalQuotient (EuclideanSpace ℝ (Fin n))) :
    projectivize (projectiveLiftExtendingCoordinate i x) = x := by
  classical
  unfold projectiveLiftExtendingCoordinate
  split_ifs with hx
  · exact projectivize_coordinateSection i ⟨x, hx⟩
  · exact (isOpenQuotientMap_projectivize.surjective x).choose_spec

theorem projectiveLiftExtendingCoordinate_restrict (i : Fin n) (x : projectiveCoordinateChart i) :
    projectiveLiftExtendingCoordinate i x.val = projectiveCoordinateSection i x := by
  classical
  exact dite_eq_left x.property

set_option maxHeartbeats 400000 in
/-- In degree `n + 1` the antipodal power is cohomologous to a cochain
that vanishes on singular simplices contained in any coordinate chart. -/
theorem exists_projective_power_representative_vanishing_in_charts (n : ℕ)
    (s : AntipodalQuotient (EuclideanSpace ℝ (Fin (n + 1))) → UnitSphere (EuclideanSpace ℝ (Fin (n + 1))))
    (hs : ∀ x, projectivize (s x) = x) :
    ∃ u : Cochain (AntipodalQuotient (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1),
      ∃ q : Cochain (AntipodalQuotient (EuclideanSpace ℝ (Fin (n + 1)))) n,
        (∀ σ, edgePower isAddQuotientCoveringMap_projectivize s hs σ + u σ = coboundary q σ) ∧
          ∀ σ, (∃ i : Fin (n + 1), ∀ t, σ t ∈ projectiveCoordinateChart i) → u σ = 0 := by
  let u := mixedEdgePower (n + 1) (fun j => edgeCochain isAddQuotientCoveringMap_projectivize
    (projectiveLiftExtendingCoordinate j) (projectivize_liftExtendingCoordinate j))
  obtain ⟨q, hq⟩ := exists_coboundary_of_mixed_section_choices
    isAddQuotientCoveringMap_projectivize n s hs projectiveLiftExtendingCoordinate
    projectivize_liftExtendingCoordinate
  refine ⟨u, q, hq, fun σ ⟨i, hi⟩ => ?_⟩
  simp only [u, mixedEdgePower_eq_prod]
  exact prod_edgeCochains_eq_zero_of_localSection isAddQuotientCoveringMap_projectivize
    projectiveLiftExtendingCoordinate projectivize_liftExtendingCoordinate σ (projectiveCoordinateSection i)
    (projectivize_coordinateSection i) hi i (projectiveLiftExtendingCoordinate_restrict i)

end MinMax.EquivariantSphere
