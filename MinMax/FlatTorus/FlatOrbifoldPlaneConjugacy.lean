import MinMax.FlatTorus.FlatOrbifoldConjugacy
import MinMax.FlatTorus.TorusQuotientPlaneLift
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Recovering plane groups and transporting them by affine conjugacy -/

namespace MinMax.FlatTorus

open Function

/-- An affine equivalence that carries the period lattices onto one another
induces a homeomorphism of the quotient tori. -/
noncomputable def torusHomeomorphOfAffineEquiv {a b : LatticeBasis}
    (E : Plane ≃ᵃ[ℝ] Plane) (hLat : ∀ v : Plane, v ∈ lattice a ↔ E.linear v ∈ lattice b) :
    Torus a ≃ₜ Torus b := by
  have hImage : E.linear '' (lattice a : Set Plane) = (lattice b : Set Plane) := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hLat v).mp hv
    · intro hp
      refine ⟨E.linear.symm p, (hLat _).mpr ?_, E.linear.apply_symm_apply p⟩
      rwa [E.linear.apply_symm_apply]
  let q : Torus a ≃+ Torus b := QuotientAddGroup.congr _ _ E.linear.toAddEquiv (SetLike.coe_injective hImage)
  have hForward (x : Plane) : q (x : Torus a) = (E.linear x : Torus b) := rfl
  have hBackward (x : Plane) : q.symm (x : Torus b) = (E.linear.symm x : Torus a) := by
    apply q.injective
    rw [q.apply_symm_apply, hForward, LinearEquiv.apply_symm_apply]
  let U : Torus a ≃ₜ Torus b :=
    { toEquiv := q.toEquiv
      continuous_toFun := (QuotientAddGroup.isQuotientMap_mk (lattice a).toAddSubgroup).continuous_iff.mpr
        (show Continuous ((q : Torus a → Torus b) ∘ (fun x : Plane => (x : Torus a))) from by
          simp only [comp_def, hForward]
          exact QuotientAddGroup.continuous_mk.comp E.linear.toLinearMap.continuous_of_finiteDimensional)
      continuous_invFun := (QuotientAddGroup.isQuotientMap_mk (lattice b).toAddSubgroup).continuous_iff.mpr
        (show Continuous ((q.symm : Torus b → Torus a) ∘ (fun x : Plane => (x : Torus b))) from by
          simp only [comp_def, hBackward]
          exact QuotientAddGroup.continuous_mk.comp E.linear.symm.toLinearMap.continuous_of_finiteDimensional) }
  exact U.trans (Homeomorph.addRight ((E 0 : Plane) : Torus b))

theorem torusHomeomorphOfAffineEquiv_apply_coe {a b : LatticeBasis}
    (E : Plane ≃ᵃ[ℝ] Plane) (hLat : ∀ v : Plane, v ∈ lattice a ↔ E.linear v ∈ lattice b) (x : Plane) :
    torusHomeomorphOfAffineEquiv E hLat (x : Torus a) = (E x : Torus b) := by
  change (E.linear x : Torus b) + (E 0 : Torus b) = (E x : Torus b)
  rw [← QuotientAddGroup.mk_add]
  exact congrArg (fun y : Plane => (y : Torus b)) (by simpa using (E.map_vadd (0 : Plane) x).symm)

/-- The translation-torus action recovers the original plane group exactly by taking all lifts. -/
theorem torusPlaneLiftGroup_euclideanPointGroupTorusAction
    (Γ : Subgroup EuclideanPlaneIsometry) {b : LatticeBasis}
    (hb : (lattice b).toAddSubgroup = euclideanTranslationVectors Γ) :
    letI := (euclideanPointGroupTorusAction Γ hb).torusMulAction
    torusPlaneLiftGroup (G := (euclideanLinearRepresentation Γ).range) (basis := b) = Γ := by
  let _ := (euclideanPointGroupTorusAction Γ hb).torusMulAction
  ext F
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨J, rfl⟩ := (euclideanLinearRepresentation Γ).rangeRestrict_surjective g
    let v := F 0 - J.val 0
    have hProj (x : Plane) : (F x : Torus b) = (J.val x : Torus b) :=
      (hg x).trans (euclideanPointGroupTorusAction_smul Γ hb J x)
    have hv : v ∈ (lattice b).toAddSubgroup := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change ((F 0 - J.val 0 : Plane) : Torus b) = 0
      rw [QuotientAddGroup.mk_sub, hProj, sub_self]
    have hTranslation : euclideanTranslation v ∈ Γ := by
      rwa [hb, mem_euclideanTranslationVectors] at hv
    let K := euclideanTranslation v * J.val
    have hK (x : Plane) : K x = v + J.val x := by
      change euclideanTranslation v (J.val x) = _
      rw [euclideanTranslation_apply]
    have hEqual : F = K := by
      apply AffineIsometryEquiv.ext
      apply congrFun ((torusProjection_isAddQuotientCoveringMap b).isCoveringMap.eq_of_comp_eq
        F.continuous K.continuous ?_ (0 : Plane) ?_)
      · funext x
        change (F x : Torus b) = (K x : Torus b)
        rw [hK, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr hv, zero_add, hProj]
      · rw [hK, sub_add_cancel]
    rw [hEqual]
    exact Γ.mul_mem hTranslation J.property
  · intro hF
    let J : Γ := ⟨F, hF⟩
    exact ⟨(euclideanLinearRepresentation Γ).rangeRestrict J, fun x =>
      (euclideanPointGroupTorusAction_smul Γ hb J x).symm⟩

section PlaneLift

variable {G : Type*} [Group G] {b : LatticeBasis} (A : AffineTorusAction G b)

private theorem AffineTorusAction.linearPart_eq_of_planeLift (g : G) (F : EuclideanPlaneIsometry)
    (hF : ∀ x : Plane, (F x : Torus b) = A.torusMulAction.smul g (x : Torus b)) :
    euclideanLinearPart F = A.linear g := by
  have hT : (F 0 : Torus b) = A.translation g := by
    have h := hF 0
    change (F 0 : Torus b) = A.linearTorus g 0 + A.translation g at h
    simpa only [map_zero, zero_add] using h
  have hEq (x : Plane) : (euclideanLinearPart F x : Torus b) = (A.linear g x : Torus b) := by
    have h := F.map_vadd (0 : Plane) x
    change F (x + 0) = euclideanLinearPart F x + F 0 at h
    rw [add_zero] at h
    have hp := hF x
    change (F x : Torus b) = A.linearTorus g (x : Torus b) + A.translation g at hp
    rw [h, QuotientAddGroup.mk_add, hT, AffineTorusAction.linearTorus, mapTorus_coe] at hp
    exact add_right_cancel hp
  have h := (torusProjection_isAddQuotientCoveringMap b).isCoveringMap.eq_of_comp_eq
    (euclideanLinearPart F).continuous (A.linear g).continuous (funext hEq) 0 (by simp)
  exact LinearIsometryEquiv.ext (congrFun h)

/-- A reduced affine torus action lifts to a plane group whose full translation
lattice is precisely the lattice of the given torus. -/
theorem AffineTorusAction.planeLift_translationVectors (hLin : Injective A.linear) :
    (lattice b).toAddSubgroup = euclideanTranslationVectors (@torusPlaneLiftGroup G _ b A.torusMulAction) := by
  ext v
  rw [mem_euclideanTranslationVectors]
  constructor
  · intro hv
    refine ⟨1, fun x => ?_⟩
    rw [euclideanTranslation_apply, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr hv, zero_add]
    exact (A.torusMulAction.one_smul (x : Torus b)).symm
  · rintro ⟨g, hg⟩
    have he : A.linear g = 1 := (A.linearPart_eq_of_planeLift g _ hg).symm.trans (euclideanLinearPart_translation v)
    have hg₁ : g = 1 := hLin (he.trans (map_one A.linear).symm)
    have h := hg 0
    rw [euclideanTranslation_apply, add_zero, hg₁, A.torusMulAction.one_smul] at h
    exact (QuotientAddGroup.eq_zero_iff _).mp h

/-- Passing to the plane lift group and then back to its translation torus
recovers the given reduced affine action by the identity on the torus. -/
noncomputable def AffineTorusAction.planeLiftTorusConjugacy (hLin : Injective A.linear) :
    let Γ := @torusPlaneLiftGroup G _ b A.torusMulAction
    AffineTorusConjugacy (euclideanPointGroupTorusAction Γ (A.planeLift_translationVectors hLin)) A := by
  let _ := A.torusMulAction
  let Γ := @torusPlaneLiftGroup G _ b A.torusMulAction
  let hLat := A.planeLift_translationVectors hLin
  let R := euclideanLinearRepresentation Γ
  have hRange : R.range = A.linear.range := by
    ext L
    constructor
    · rintro ⟨F, hF⟩
      obtain ⟨g, hg⟩ := F.property
      have he := A.linearPart_eq_of_planeLift g F.val hg
      exact ⟨g, he.symm.trans hF⟩
    · rintro ⟨g, rfl⟩
      let f : Torus b ≃ᵢ Torus b := ⟨MulAction.toPerm g, A.isometry_smul g⟩
      obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (f 0)
      obtain ⟨F, _, hF⟩ := exists_affineIsometry_lift_torusIsometry f 0 d hd
      exact ⟨⟨F, g, hF⟩, A.linearPart_eq_of_planeLift g F hF⟩
  let e₀ : G ≃* A.linear.range := MulEquiv.ofBijective A.linear.rangeRestrict
    ⟨fun _ _ h => hLin (congrArg Subtype.val h), A.linear.rangeRestrict_surjective⟩
  let e := (MulEquiv.subgroupCongr hRange).trans e₀.symm
  refine ⟨e, Homeomorph.refl _, LinearEquiv.refl ℝ _, 0, fun x => ?_, fun L q => ?_⟩
  · change (x : Torus b) = ((x + 0 : Plane) : Torus b)
    rw [add_zero]
  · obtain ⟨F, rfl⟩ := R.rangeRestrict_surjective L
    obtain ⟨g, hg⟩ := F.property
    have he : e (R.rangeRestrict F) = g := by
      apply e₀.injective
      rw [show e₀ (e (R.rangeRestrict F)) = (MulEquiv.subgroupCongr hRange) (R.rangeRestrict F) from
        e₀.apply_symm_apply _]
      exact Subtype.ext (A.linearPart_eq_of_planeLift g F.val hg)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    change (euclideanPointGroupTorusAction Γ hLat).torusMulAction.smul (R.rangeRestrict F) (x : Torus b) =
      A.torusMulAction.smul (e (R.rangeRestrict F)) (x : Torus b)
    rw [he]
    exact (euclideanPointGroupTorusAction_smul Γ hLat F x).trans (hg x)

end PlaneLift

namespace AffineTorusConjugacy

variable {G H : Type*} [Group G] [Group H] {a b : LatticeBasis}
  {A : AffineTorusAction G a} {B : AffineTorusAction H b} (C : AffineTorusConjugacy A B)

/-- The actual affine change of coordinates inducing the torus conjugacy. -/
noncomputable def planeEquiv : Plane ≃ᵃ[ℝ] Plane :=
  AffineEquiv.ofLinearEquiv C.linearChange 0 C.originImage

theorem planeEquiv_apply (x : Plane) : C.planeEquiv x = C.linearChange x + C.originImage := by
  simp [planeEquiv, AffineEquiv.ofLinearEquiv]

theorem planeEquiv_project (x : Plane) : (C.planeEquiv x : Torus b) = C.torusHomeomorph (x : Torus a) := by
  rw [C.planeEquiv_apply, C.apply_coe]

theorem planeEquiv_symm_project (x : Plane) : (C.planeEquiv.symm x : Torus a) = C.torusHomeomorph.symm (x : Torus b) := by
  apply C.torusHomeomorph.injective
  rw [← C.planeEquiv_project, C.planeEquiv.apply_symm_apply, C.torusHomeomorph.apply_symm_apply]

/-- The inverse affine torus conjugacy has the inverse affine change on the plane. -/
noncomputable def symm : AffineTorusConjugacy B A where
  groupEquiv := C.groupEquiv.symm
  torusHomeomorph := C.torusHomeomorph.symm
  linearChange := C.linearChange.symm
  originImage := -(C.linearChange.symm C.originImage)
  apply_coe x := by
    rw [← C.planeEquiv_symm_project]
    congr 1
    apply C.planeEquiv.injective
    rw [C.planeEquiv.apply_symm_apply, C.planeEquiv_apply]
    simp [map_add]
  equivariant h y := by
    apply C.torusHomeomorph.injective
    rw [C.torusHomeomorph.apply_symm_apply, C.equivariant, C.groupEquiv.apply_symm_apply,
      C.torusHomeomorph.apply_symm_apply]

theorem symm_planeEquiv : (C.symm).planeEquiv = C.planeEquiv.symm := by
  apply AffineEquiv.ext
  intro x
  apply C.planeEquiv.injective
  rw [C.planeEquiv.apply_symm_apply, C.planeEquiv_apply, C.symm.planeEquiv_apply]
  simp [symm, map_add]

/-- Conjugating a plane lift by the affine change of coordinates yields a plane
lift of the corresponding target action. -/
theorem conjugate_planeLift
    (F : EuclideanPlaneIsometry)
    (hF : F ∈ @torusPlaneLiftGroup G _ a A.torusMulAction) :
    ∃ K ∈ @torusPlaneLiftGroup H _ b B.torusMulAction,
      ∀ x : Plane, K (C.planeEquiv x) = C.planeEquiv (F x) := by
  obtain ⟨g, hg⟩ := hF
  let _ := B.torusMulAction
  let k := C.groupEquiv g
  let T : Torus b ≃ᵢ Torus b := ⟨MulAction.toPerm k, B.isometry_smul k⟩
  let D : Plane → Plane := fun x => C.planeEquiv (F (C.planeEquiv.symm x))
  have hD (x : Plane) : (D x : Torus b) = T (x : Torus b) := by
    change (C.planeEquiv (F (C.planeEquiv.symm x)) : Torus b) = _
    rw [C.planeEquiv_project, hg]
    change C.torusHomeomorph (A.torusMulAction.smul g (C.planeEquiv.symm x : Torus a)) = _
    rw [C.equivariant, C.planeEquiv_symm_project, C.torusHomeomorph.apply_symm_apply]
    rfl
  obtain ⟨K, hk₀, hK⟩ := exists_affineIsometry_lift_torusIsometry T 0 (D 0) (hD 0)
  have hCont : Continuous D := C.planeEquiv.continuous_of_finiteDimensional.comp
    (F.continuous.comp C.planeEquiv.symm.continuous_of_finiteDimensional)
  have hEq : K = D := (torusProjection_isAddQuotientCoveringMap b).isCoveringMap.eq_of_comp_eq
    K.continuous hCont (funext fun x => (hK x).trans (hD x).symm) 0 hk₀
  refine ⟨K, ⟨k, hK⟩, fun x => ?_⟩
  rw [congrFun hEq, show D (C.planeEquiv x) = C.planeEquiv (F x) by simp [D]]

/-- The target plane lift group consists exactly of the conjugates of the source group. -/
theorem mem_planeLift_iff_exists_conjugate (K : EuclideanPlaneIsometry) :
    K ∈ @torusPlaneLiftGroup H _ b B.torusMulAction ↔
      ∃ F ∈ @torusPlaneLiftGroup G _ a A.torusMulAction,
        ∀ x : Plane, K (C.planeEquiv x) = C.planeEquiv (F x) := by
  constructor
  · intro hK
    obtain ⟨F, hF, hEq⟩ := C.symm.conjugate_planeLift K hK
    refine ⟨F, hF, fun x => ?_⟩
    rw [C.symm_planeEquiv] at hEq
    have h := congrArg C.planeEquiv (hEq (C.planeEquiv x))
    simpa using h.symm
  · rintro ⟨F, hF, hEq⟩
    obtain ⟨J, hJ, hEq'⟩ := C.conjugate_planeLift F hF
    have hK : K = J := by
      apply AffineIsometryEquiv.ext
      intro y
      obtain ⟨x, rfl⟩ := C.planeEquiv.surjective y
      exact (hEq x).trans (hEq' x).symm
    rwa [hK]

end AffineTorusConjugacy

/-- The affine equivalence identifies both plane groups by conjugation. -/
def ConjugatesEuclideanPlaneGroups (E : Plane ≃ᵃ[ℝ] Plane)
    (Γ Δ : Subgroup EuclideanPlaneIsometry) : Prop :=
  (∀ F ∈ Γ, ∃ K ∈ Δ, ∀ x : Plane, K (E x) = E (F x)) ∧
  (∀ K ∈ Δ, ∃ F ∈ Γ, ∀ x : Plane, K (E x) = E (F x))

/-- Plane affine conjugacy carries the full translation lattice onto the other lattice. -/
theorem ConjugatesEuclideanPlaneGroups.translationVectors {E : Plane ≃ᵃ[ℝ] Plane}
    {Γ Δ : Subgroup EuclideanPlaneIsometry} (h : ConjugatesEuclideanPlaneGroups E Γ Δ) (v : Plane) :
    v ∈ euclideanTranslationVectors Γ ↔ E.linear v ∈ euclideanTranslationVectors Δ := by
  rw [mem_euclideanTranslationVectors, mem_euclideanTranslationVectors]
  have hAdd (w x : Plane) : E (w + x) = E.linear w + E x := E.map_vadd x w
  constructor
  · intro hv
    obtain ⟨K, hK, hEq⟩ := h.1 (euclideanTranslation v) hv
    have hk : K = euclideanTranslation (E.linear v) := by
      apply AffineIsometryEquiv.ext
      intro y
      obtain ⟨x, rfl⟩ := E.surjective y
      rw [hEq, euclideanTranslation_apply, euclideanTranslation_apply, hAdd]
    exact hk ▸ hK
  · intro hv
    obtain ⟨F, hF, hEq⟩ := h.2 (euclideanTranslation (E.linear v)) hv
    have hf : F = euclideanTranslation v := by
      apply AffineIsometryEquiv.ext
      intro x
      apply E.injective
      rw [← hEq, euclideanTranslation_apply, euclideanTranslation_apply, hAdd]
    exact hf ▸ hF

/-- Conjugation by an affine equivalence gives an isomorphism of the plane groups. -/
noncomputable def ConjugatesEuclideanPlaneGroups.groupEquiv {E : Plane ≃ᵃ[ℝ] Plane}
    {Γ Δ : Subgroup EuclideanPlaneIsometry} (h : ConjugatesEuclideanPlaneGroups E Γ Δ) : Γ ≃* Δ := by
  choose f hf using fun g : Γ => h.1 g.val g.property
  let F (g : Γ) : Δ := ⟨f g, (hf g).1⟩
  have hF (g : Γ) (x : Plane) : (F g).val (E x) = E (g.val x) := (hf g).2 x
  have unique {K L : Δ} (he : ∀ x : Plane, K.val (E x) = L.val (E x)) : K = L := by
    apply Subtype.ext
    apply AffineIsometryEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := E.surjective y
    exact he x
  let M : Γ →* Δ :=
    { toFun := F
      map_one' := unique (hF 1)
      map_mul' := fun g k => unique fun x => by
        change (F (g * k)).val (E x) = (F g).val ((F k).val (E x))
        rw [hF, hF, hF]
        rfl }
  refine MulEquiv.ofBijective M ⟨?_, ?_⟩
  · intro g k he
    apply Subtype.ext
    apply AffineIsometryEquiv.ext
    intro x
    apply E.injective
    rw [← hF g, ← hF k, show F g = F k from he]
  · intro K
    obtain ⟨F₀, hF₀, hEq⟩ := h.2 K.val K.property
    exact ⟨⟨F₀, hF₀⟩, unique fun x => (hF ⟨F₀, hF₀⟩ x).trans (hEq x).symm⟩

theorem ConjugatesEuclideanPlaneGroups.groupEquiv_apply {E : Plane ≃ᵃ[ℝ] Plane}
    {Γ Δ : Subgroup EuclideanPlaneIsometry} (h : ConjugatesEuclideanPlaneGroups E Γ Δ) (g : Γ) (x : Plane) :
    (h.groupEquiv g).val (E x) = E (g.val x) :=
  ((h.1 g.val g.property).choose_spec).2 x

private theorem ConjugatesEuclideanPlaneGroups.linearPart_apply {E : Plane ≃ᵃ[ℝ] Plane}
    {Γ Δ : Subgroup EuclideanPlaneIsometry} (h : ConjugatesEuclideanPlaneGroups E Γ Δ) (g : Γ) (x : Plane) :
    euclideanLinearRepresentation Δ (h.groupEquiv g) (E.linear x) =
      E.linear (euclideanLinearRepresentation Γ g x) := by
  let K := (h.groupEquiv g).val
  have hg : g.val x = euclideanLinearRepresentation Γ g x + g.val 0 := by
    have h := g.val.map_vadd (0 : Plane) x
    change g.val (x + 0) = euclideanLinearRepresentation Γ g x + g.val 0 at h
    rwa [add_zero] at h
  have hE : E x = E.linear x + E 0 := by
    simpa only [vadd_eq_add, add_zero] using E.map_vadd (0 : Plane) x
  have hK : K (E.linear x + E 0) = euclideanLinearRepresentation Δ (h.groupEquiv g) (E.linear x) + K (E 0) :=
    K.map_vadd (E 0) (E.linear x)
  have he := h.groupEquiv_apply g x
  change K (E x) = E (g.val x) at he
  rw [hE, hK, hg, show E (euclideanLinearRepresentation Γ g x + g.val 0) =
    E.linear (euclideanLinearRepresentation Γ g x) + E (g.val 0) from E.map_vadd (g.val 0) _,
    ← h.groupEquiv_apply g 0] at he
  exact add_right_cancel he

/-- Plane affine conjugacy descends to affine conjugacy on the translation tori. -/
noncomputable def ConjugatesEuclideanPlaneGroups.torusConjugacy {E : Plane ≃ᵃ[ℝ] Plane}
    {Γ Δ : Subgroup EuclideanPlaneIsometry} (h : ConjugatesEuclideanPlaneGroups E Γ Δ)
    {a b : LatticeBasis} (ha : (lattice a).toAddSubgroup = euclideanTranslationVectors Γ)
    (hb : (lattice b).toAddSubgroup = euclideanTranslationVectors Δ) :
    AffineTorusConjugacy (euclideanPointGroupTorusAction Γ ha) (euclideanPointGroupTorusAction Δ hb) := by
  let r := (euclideanLinearRepresentation Γ).rangeRestrict
  let s := (euclideanLinearRepresentation Δ).rangeRestrict
  let q := s.comp h.groupEquiv.toMonoidHom
  have hSurj : Surjective q := (euclideanLinearRepresentation Δ).rangeRestrict_surjective.comp h.groupEquiv.surjective
  have hLinear (i j : Γ) : r i = r j ↔ q i = q j := by
    constructor
    · intro he
      apply Subtype.ext
      apply LinearIsometryEquiv.ext
      intro y
      obtain ⟨x, rfl⟩ := E.linear.surjective y
      change euclideanLinearRepresentation Δ (h.groupEquiv i) (E.linear x) =
        euclideanLinearRepresentation Δ (h.groupEquiv j) (E.linear x)
      have he' : euclideanLinearRepresentation Γ i = euclideanLinearRepresentation Γ j := congrArg Subtype.val he
      rw [h.linearPart_apply, h.linearPart_apply, he']
    · intro he
      apply Subtype.ext
      apply LinearIsometryEquiv.ext
      intro x
      apply E.linear.injective
      change E.linear (euclideanLinearRepresentation Γ i x) = E.linear (euclideanLinearRepresentation Γ j x)
      have he' : euclideanLinearRepresentation Δ (h.groupEquiv i) =
        euclideanLinearRepresentation Δ (h.groupEquiv j) := congrArg Subtype.val he
      rw [← h.linearPart_apply, ← h.linearPart_apply, he']
  have hKer : r.ker ≤ q.ker := by
    intro i hi
    change r i = 1 at hi
    change q i = 1
    rw [← map_one q, ← hLinear, map_one, hi]
  let t := r.liftOfRightInverseAux (surjInv (euclideanLinearRepresentation Γ).rangeRestrict_surjective)
    (rightInverse_surjInv (euclideanLinearRepresentation Γ).rangeRestrict_surjective) q hKer
  have ht (g : Γ) : t (r g) = q g := MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _
  have hBij : Bijective t := by
    constructor
    · intro i j he
      obtain ⟨g, rfl⟩ := (euclideanLinearRepresentation Γ).rangeRestrict_surjective i
      obtain ⟨k, rfl⟩ := (euclideanLinearRepresentation Γ).rangeRestrict_surjective j
      exact (hLinear g k).mpr ((ht g).symm.trans (he.trans (ht k)))
    · intro i
      obtain ⟨g, rfl⟩ := hSurj i
      exact ⟨r g, ht g⟩
  have hLat (x : Plane) : x ∈ lattice a ↔ E.linear x ∈ lattice b := by
    change x ∈ (lattice a).toAddSubgroup ↔ E.linear x ∈ (lattice b).toAddSubgroup
    rw [ha, hb]
    exact h.translationVectors x
  refine ⟨MulEquiv.ofBijective t hBij, torusHomeomorphOfAffineEquiv E hLat, E.linear, E 0, ?_, ?_⟩
  · intro x
    rw [torusHomeomorphOfAffineEquiv_apply_coe]
    congr 1
    simpa only [vadd_eq_add, add_zero] using E.map_vadd (0 : Plane) x
  · intro g z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨F, rfl⟩ := (euclideanLinearRepresentation Γ).rangeRestrict_surjective g
    change torusHomeomorphOfAffineEquiv E hLat ((euclideanPointGroupTorusAction Γ ha).torusMulAction.smul
        ((euclideanLinearRepresentation Γ).rangeRestrict F) (x : Torus a)) =
      (euclideanPointGroupTorusAction Δ hb).torusMulAction.smul (t (r F))
        (torusHomeomorphOfAffineEquiv E hLat (x : Torus a))
    have hSource : (euclideanPointGroupTorusAction Γ ha).torusMulAction.smul
        ((euclideanLinearRepresentation Γ).rangeRestrict F) (x : Torus a) = (F.val x : Torus a) :=
      euclideanPointGroupTorusAction_smul Γ ha F x
    rw [ht, hSource, torusHomeomorphOfAffineEquiv_apply_coe,
      torusHomeomorphOfAffineEquiv_apply_coe]
    change ((E (F.val x) : Plane) : Torus b) =
      (euclideanPointGroupTorusAction Δ hb).torusMulAction.smul
        ((euclideanLinearRepresentation Δ).rangeRestrict (h.groupEquiv F)) (E x : Torus b)
    exact (congrArg (fun v : Plane => (v : Torus b)) (h.groupEquiv_apply F x).symm).trans
      (euclideanPointGroupTorusAction_smul Δ hb (h.groupEquiv F) (E x)).symm

/-- Affine conjugacy of the translation-torus actions gives affine conjugacy of
the original crystallographic plane groups. -/
theorem AffineTorusConjugacy.conjugates_originalPlaneGroups
    {Γ Δ : Subgroup EuclideanPlaneIsometry} {a b : LatticeBasis}
    {ha : (lattice a).toAddSubgroup = euclideanTranslationVectors Γ}
    {hb : (lattice b).toAddSubgroup = euclideanTranslationVectors Δ}
    (C : AffineTorusConjugacy (euclideanPointGroupTorusAction Γ ha) (euclideanPointGroupTorusAction Δ hb)) :
    ConjugatesEuclideanPlaneGroups C.planeEquiv Γ Δ := by
  have hΓ := torusPlaneLiftGroup_euclideanPointGroupTorusAction Γ ha
  have hΔ := torusPlaneLiftGroup_euclideanPointGroupTorusAction Δ hb
  constructor
  · intro F hF
    obtain ⟨K, hK, hEq⟩ := C.conjugate_planeLift F (hΓ.symm ▸ hF)
    exact ⟨K, hΔ ▸ hK, hEq⟩
  · intro K hK
    obtain ⟨F, hF, hEq⟩ := (C.mem_planeLift_iff_exists_conjugate K).mp (hΔ.symm ▸ hK)
    exact ⟨F, hΓ ▸ hF, hEq⟩

end MinMax.FlatTorus
