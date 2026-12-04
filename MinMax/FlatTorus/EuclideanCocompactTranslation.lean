import MinMax.FlatTorus.EuclideanCrystallographicReduction
import Mathlib.Data.Finset.Max

/-!
# A nonzero translation in a cocompact planar Euclidean group

A proper, coarsely cocompact subgroup of the affine Euclidean isometry group
of the plane contains a nonzero translation.  Combined with discreteness of
the translation vectors, this supplies the finite point group and finite-index
translation subgroup from `EuclideanCrystallographicReduction`.
-/

namespace MinMax.FlatTorus

open Function Metric Set

/-- Positive-determinant linear isometries of the plane commute. -/
theorem commute_planar_linearIsometry_of_det_pos
    (L M : Plane ≃ₗᵢ[ℝ] Plane)
    (hL : 0 < LinearMap.det L.toLinearMap)
    (hM : 0 < LinearMap.det M.toLinearMap) : Commute L M := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  obtain ⟨θ, hθ⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos hL
  obtain ⟨ψ, hψ⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos hM
  rw [hθ, hψ]
  apply LinearIsometryEquiv.ext
  intro x
  change o.rotation θ (o.rotation ψ x) = o.rotation ψ (o.rotation θ x)
  rw [o.rotation_rotation, o.rotation_rotation, add_comm]

/-- An affine Euclidean isometry is its linear part followed by translation
by its value at the origin. -/
theorem euclidean_isometry_apply_eq_linearPart_add
    (g : EuclideanPlaneIsometry) (x : Plane) :
    g x = euclideanLinearPart g x + g 0 := by
  simpa [euclideanLinearPart] using g.map_vadd (0 : Plane) x

/-- A planar affine isometry with nontrivial positive-determinant linear part
has a unique fixed point. -/
theorem existsUnique_fixedPoint_of_linearPart_ne_one_det_pos
    (g : EuclideanPlaneIsometry)
    (hne : euclideanLinearPart g ≠ 1)
    (hpos : 0 < LinearMap.det (euclideanLinearPart g).toLinearMap) :
    ∃! p : Plane, g p = p := by
  let A : Plane →ₗ[ℝ] Plane :=
    (LinearMap.id : Plane →ₗ[ℝ] Plane) - (euclideanLinearPart g).toLinearMap
  have hAinj : Function.Injective A :=
    injective_id_sub_of_isometry_det_pos (euclideanLinearPart g) hne hpos
  have hAsurj : Function.Surjective A := LinearMap.surjective_of_injective hAinj
  obtain ⟨p, hp⟩ := hAsurj (g 0)
  have hfixed : g p = p := by
    rw [euclidean_isometry_apply_eq_linearPart_add]
    change p - euclideanLinearPart g p = g 0 at hp
    rw [sub_eq_iff_eq_add] at hp
    simpa [add_comm] using hp.symm
  refine ⟨p, hfixed, ?_⟩
  intro q hq
  apply hAinj
  have hqA : A q = g 0 := by
    change q - euclideanLinearPart g q = g 0
    rw [sub_eq_iff_eq_add]
    calc
      q = g q := hq.symm
      _ = euclideanLinearPart g q + g 0 :=
        euclidean_isometry_apply_eq_linearPart_add g q
      _ = g 0 + euclideanLinearPart g q := add_comm _ _
  rw [hqA, hp]

/-- The determinant character of the linear representation of an affine
Euclidean subgroup. -/
noncomputable def euclideanOrientationCharacter
    (Γ : Subgroup EuclideanPlaneIsometry) : Γ →* ℝˣ :=
  (determinantHom.comp (euclideanLinearRepresentation Γ)).toHomUnits

/-- The orientation character has finite image: every value is `1` or `-1`. -/
theorem finite_euclideanOrientationCharacter_range
    (Γ : Subgroup EuclideanPlaneIsometry) :
    Finite (euclideanOrientationCharacter Γ).range := by
  let D : Set ℝ := {d | d = 1 ∨ d = -1}
  have hDfinite : D.Finite := by
    convert (Set.finite_singleton (-1 : ℝ)).insert 1 using 1
    ext d
    simp [D]
  let _ : Finite D := hDfinite.to_subtype
  let encode : (euclideanOrientationCharacter Γ).range → D := fun d =>
    ⟨(d.val : ℝ), by
      rcases d.property with ⟨g, hg⟩
      have h : LinearMap.det (euclideanLinearRepresentation Γ g).toLinearMap = (d.val : ℝ) :=
        congrArg (fun z : ℝˣ => (z : ℝ)) hg
      rw [← h]
      exact det_isometry_eq_one_or_neg_one (euclideanLinearRepresentation Γ g)⟩
  exact Finite.of_injective encode fun a b hab =>
    Subtype.ext (Units.ext (congrArg (fun d : D => d.val) hab))

/-- A proper subgroup whose linear representation is faithful is finite. -/
theorem finite_of_injective_euclideanLinearRepresentation_of_proper
    (Γ : Subgroup EuclideanPlaneIsometry)
    (hproper : ∀ x : Plane, ∀ R : ℝ,
      {g : Γ | dist (g.val x) x ≤ R}.Finite)
    (hlinj : Function.Injective (euclideanLinearRepresentation Γ)) :
    Finite Γ := by
  let χ := euclideanOrientationCharacter Γ
  have hker : Finite χ.ker := by
    by_cases htriv : ∀ a : χ.ker, a = 1
    · let _ : Subsingleton χ.ker :=
        ⟨fun a b => (htriv a).trans (htriv b).symm⟩
      infer_instance
    · push Not at htriv
      obtain ⟨a, ha⟩ := htriv
      have haPos :
          0 < LinearMap.det (euclideanLinearRepresentation Γ a.val).toLinearMap := by
        have h := congrArg (fun d : ℝˣ => (d : ℝ)) a.property
        change LinearMap.det (euclideanLinearRepresentation Γ a.val).toLinearMap = 1 at h
        rw [h]
        norm_num
      have haLinNe : euclideanLinearRepresentation Γ a.val ≠ 1 := by
        intro hlinear
        apply ha
        apply Subtype.ext
        apply hlinj
        simp [hlinear]
      obtain ⟨p, hap, hauniq⟩ :=
        existsUnique_fixedPoint_of_linearPart_ne_one_det_pos
          a.val.val haLinNe haPos
      have hfix (b : χ.ker) : b.val.val p = p := by
        have hbPos :
            0 < LinearMap.det (euclideanLinearRepresentation Γ b.val).toLinearMap := by
          have h := congrArg (fun d : ℝˣ => (d : ℝ)) b.property
          change LinearMap.det (euclideanLinearRepresentation Γ b.val).toLinearMap = 1 at h
          rw [h]
          norm_num
        have hlinearComm : Commute
            (euclideanLinearRepresentation Γ a.val)
            (euclideanLinearRepresentation Γ b.val) :=
          commute_planar_linearIsometry_of_det_pos _ _ haPos hbPos
        have hab : a.val * b.val = b.val * a.val := by
          apply hlinj
          simpa only [map_mul] using hlinearComm.eq
        apply hauniq
        calc
          a.val.val (b.val.val p) = (a.val * b.val).val p := rfl
          _ = (b.val * a.val).val p := congrArg (fun c : Γ => c.val p) hab
          _ = b.val.val (a.val.val p) := rfl
          _ = b.val.val p := by rw [hap]
      let S : Set Γ := {g | dist (g.val p) p ≤ 0}
      have hSfinite : S.Finite := hproper p 0
      let _ : Finite S := hSfinite.to_subtype
      let encode : χ.ker → S := fun b =>
        ⟨b.val, by simp [S, hfix b]⟩
      exact Finite.of_injective encode fun b c hbc =>
        Subtype.ext (congrArg (fun g : S => g.val) hbc)
  have hrange : Finite χ.range := finite_euclideanOrientationCharacter_range Γ
  exact (MonoidHom.finite_iff_finite_ker_range χ).2 ⟨hker, hrange⟩

/-- A proper, coarsely cocompact planar Euclidean group contains translation
by a nonzero vector. -/
theorem exists_nonzero_euclideanTranslation_of_proper_cocompact
    (Γ : Subgroup EuclideanPlaneIsometry)
    (hproper : ∀ x : Plane, ∀ R : ℝ,
      {g : Γ | dist (g.val x) x ≤ R}.Finite)
    (hcocompact : ∃ R : ℝ, ∀ x : Plane, ∃ g : Γ,
      dist (g.val 0) x ≤ R) :
    ∃ v : Plane, v ≠ 0 ∧ v ∈ euclideanTranslationVectors Γ := by
  by_contra htranslation
  have hzero (v : Plane) (hv : v ∈ euclideanTranslationVectors Γ) : v = 0 := by
    by_contra hv0
    exact htranslation ⟨v, hv0, hv⟩
  have hlinj : Function.Injective (euclideanLinearRepresentation Γ) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    ext g
    constructor
    · intro hg
      have hgeq :=
        eq_euclideanTranslation_apply_zero_of_linearPart_eq_one g.val hg
      have hv : g.val 0 ∈ euclideanTranslationVectors Γ := by
        change euclideanTranslation (g.val 0) ∈ Γ
        rw [← hgeq]
        exact g.property
      have hg0 : g.val 0 = 0 := hzero _ hv
      change g = 1
      apply Subtype.ext
      rw [hgeq, hg0, euclideanTranslation_zero]
      rfl
    · intro hg
      change euclideanLinearRepresentation Γ g = 1
      change g = 1 at hg
      rw [hg, map_one]
  let _ : Finite Γ :=
    finite_of_injective_euclideanLinearRepresentation_of_proper Γ hproper hlinj
  let _ : Fintype Γ := Fintype.ofFinite Γ
  obtain ⟨g₀, _, hg₀⟩ := Finset.exists_max_image
    (Finset.univ : Finset Γ) (fun g : Γ => ‖g.val 0‖) Finset.univ_nonempty
  obtain ⟨R, hR⟩ := hcocompact
  obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ Plane (‖g₀.val 0‖ + R)
  obtain ⟨g, hg⟩ := hR x
  have hgle : ‖g.val 0‖ ≤ ‖g₀.val 0‖ := hg₀ g (by simp)
  have hxle : ‖x‖ ≤ ‖g₀.val 0‖ + R := by
    calc
      ‖x‖ = dist x 0 := by simp
      _ ≤ dist x (g.val 0) + dist (g.val 0) 0 := dist_triangle _ _ _
      _ = dist (g.val 0) x + ‖g.val 0‖ := by rw [dist_comm x, dist_zero_right]
      _ ≤ R + ‖g₀.val 0‖ := add_le_add hg hgle
      _ = ‖g₀.val 0‖ + R := add_comm _ _
  exact (not_lt_of_ge hxle) hx

/-- Proper cocompactness and discrete translation vectors give a finite point
group. -/
theorem finite_euclideanLinearRepresentation_range_of_proper_cocompact
    (Γ : Subgroup EuclideanPlaneIsometry)
    (hproper : ∀ x : Plane, ∀ R : ℝ,
      {g : Γ | dist (g.val x) x ≤ R}.Finite)
    (hcocompact : ∃ R : ℝ, ∀ x : Plane, ∃ g : Γ,
      dist (g.val 0) x ≤ R)
    (hdiscrete : IsDiscrete (euclideanTranslationVectors Γ : Set Plane)) :
    Finite (euclideanLinearRepresentation Γ).range := by
  obtain ⟨v, hv0, hv⟩ :=
    exists_nonzero_euclideanTranslation_of_proper_cocompact Γ hproper hcocompact
  exact finite_euclideanLinearRepresentation_range_of_nonzero_translation
    Γ hdiscrete hv0 hv

/-- Under the same hypotheses, the translation subgroup has finite index. -/
theorem finiteIndex_euclideanTranslationSubgroup_of_proper_cocompact
    (Γ : Subgroup EuclideanPlaneIsometry)
    (hproper : ∀ x : Plane, ∀ R : ℝ,
      {g : Γ | dist (g.val x) x ≤ R}.Finite)
    (hcocompact : ∃ R : ℝ, ∀ x : Plane, ∃ g : Γ,
      dist (g.val 0) x ≤ R)
    (hdiscrete : IsDiscrete (euclideanTranslationVectors Γ : Set Plane)) :
    (euclideanTranslationSubgroup Γ).FiniteIndex := by
  obtain ⟨v, hv0, hv⟩ :=
    exists_nonzero_euclideanTranslation_of_proper_cocompact Γ hproper hcocompact
  exact finiteIndex_euclideanTranslationSubgroup_of_nonzero_translation
    Γ hdiscrete hv0 hv

end MinMax.FlatTorus
