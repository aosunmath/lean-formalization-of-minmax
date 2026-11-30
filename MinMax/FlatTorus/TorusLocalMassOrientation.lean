import MinMax.FlatTorus.TorusControlledMassInterpolation

/-!
# Orientations for local families in the torus mass space

Close to a fixed filling, the complementary orientation is excluded by
the half-area separation. This local choice is continuous in `L¹`.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set Topology

variable {basis : LatticeBasis}

/-- On a flat neighborhood of an oriented anchor, choose continuous
representatives of a mass-continuous torus family. -/
theorem exists_continuous_torusOrientations_near
    {X : Type*} [TopologicalSpace X] (hμ : latticeArea basis univ ≠ 0)
    (f : IndicatorFilling (latticeArea basis)) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∀ b : C(X, FinitePerimeterIndicatorClass basis),
      (∀ x, torusIndicatorFlatDist (IndicatorFilling.project (latticeArea basis) f) (b x).val <
        (latticeArea basis).real univ / 2 / max 1 (torusFillingPoincareConstant basis)) →
      ∃ F : C(X, IndicatorFilling (latticeArea basis)),
        (∀ x, IndicatorFilling.project (latticeArea basis) (F x) = (b x).val) ∧
        ∀ x, dist f (F x) < (latticeArea basis).real univ / 2 := by
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  intro b hb
  let μ := latticeArea basis
  let π := IndicatorFilling.project μ
  let r := μ.real univ / 2
  let S := ball f r
  let T := π '' S
  let P (g : S) : T := ⟨π g.val, mem_image_of_mem π g.property⟩
  have hCover := IndicatorFilling.isAddQuotientCoveringMap_project μ hμ
  have hπ : Continuous π := hCover.isOpenQuotientMap.continuous
  have hP : Continuous P := (hπ.comp continuous_subtype_val).subtype_mk _
  have hOpen : IsOpenMap P := by
    intro u hu
    have h₁ := hCover.isOpenQuotientMap.isOpenMap _ (isOpen_ball.isOpenMap_subtype_val u hu)
    have h₂ : P '' u = Subtype.val ⁻¹' (π '' (Subtype.val '' u)) := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, mem_image_of_mem _ hx, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
        exact ⟨x, hx, Subtype.ext he⟩
    rw [h₂]
    exact h₁.preimage continuous_subtype_val
  have hInj : Injective P := by
    intro g h he
    have hProj : π g.val = π h.val := congrArg Subtype.val he
    apply Subtype.ext
    rcases (IndicatorFilling.project_eq_iff μ).mp hProj with same | opp
    · exact same
    · have hDist : dist g.val h.val = μ.real univ := by
        rw [opp, dist_comm, IndicatorFilling.dist_complement]
      have hG : dist g.val f < r := g.property
      have hH : dist h.val f < r := h.property
      have hTri := dist_triangle g.val f h.val
      rw [hDist, dist_comm f h.val] at hTri
      dsimp only [r] at hG hH
      linarith
  have hSurj : Surjective P := by
    rintro ⟨_, ⟨g, hg, rfl⟩⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  let H := (Equiv.ofBijective P ⟨hInj, hSurj⟩).toHomeomorphOfContinuousOpen hP hOpen
  have hT (x : X) : (b x).val ∈ T := by
    obtain ⟨g, hg⟩ := Quotient.mk''_surjective (b x).val
    change π g = (b x).val at hg
    have hFlat := hb x
    rw [← hg, torusIndicatorFlatDist_project] at hFlat
    let K := max 1 (torusFillingPoincareConstant basis)
    have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
    have hNear := (torusFillingFlatCost_comparison f g).2.trans_lt
      ((mul_comm K _).trans_lt ((lt_div_iff₀ hK).mp hFlat))
    rcases min_lt_iff.mp hNear with hn | hn
    · refine ⟨g, ?_, hg⟩
      change dist g f < r
      rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
      exact hn
    · refine ⟨IndicatorFilling.complement μ g, ?_, ?_⟩
      · change dist (IndicatorFilling.complement μ g) f < r
        rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
        exact hn
      · exact ((IndicatorFilling.project_eq_iff μ).mpr (Or.inr rfl)).trans hg
  let β (x : X) : T := ⟨(b x).val, hT x⟩
  have hβ : Continuous β := (torusMassClassToFlat.comp b).continuous.subtype_mk _
  let F : C(X, IndicatorFilling μ) := ⟨fun x => (H.symm (β x)).val,
    continuous_subtype_val.comp (H.symm.continuous.comp hβ)⟩
  refine ⟨F, fun x => congrArg Subtype.val (H.apply_symm_apply (β x)), fun x => ?_⟩
  change dist f (H.symm (β x)).val < r
  rw [dist_comm]
  exact (H.symm (β x)).property

end MinMax.FlatTorus
