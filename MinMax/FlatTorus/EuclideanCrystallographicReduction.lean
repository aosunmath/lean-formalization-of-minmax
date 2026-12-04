import MinMax.FlatTorus.CrystallographicRestriction
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Translation reduction for planar Euclidean groups

This file models the Euclidean isometry group of `Plane` by Mathlib's affine
isometry equivalences.  It proves the finite-point-group step of the planar
crystallographic theorem: if a subgroup contains a nonzero translation and its
translation vectors form a discrete subset of the plane, then its linear image
is finite.  Consequently, its translation subgroup has finite index.
-/

namespace MinMax.FlatTorus

open Function Metric Set

/-- The group of affine Euclidean isometries of the plane. -/
abbrev EuclideanPlaneIsometry := Plane ≃ᵃⁱ[ℝ] Plane

/-- The linear part of an affine Euclidean isometry. -/
noncomputable def euclideanLinearPart :
    EuclideanPlaneIsometry →* (Plane ≃ₗᵢ[ℝ] Plane) where
  toFun g := g.linearIsometryEquiv
  map_one' := by
    ext x
    rfl
  map_mul' g h := by
    ext x
    rfl

/-- Translation by a vector, as an affine Euclidean isometry. -/
noncomputable def euclideanTranslation (v : Plane) : EuclideanPlaneIsometry :=
  AffineIsometryEquiv.constVAdd ℝ Plane v

@[simp] theorem euclideanTranslation_apply (v x : Plane) :
    euclideanTranslation v x = v + x :=
  rfl

@[simp] theorem euclideanTranslation_zero :
    euclideanTranslation 0 = 1 := by
  ext x
  simp

@[simp] theorem euclideanTranslation_add (v w : Plane) :
    euclideanTranslation (v + w) = euclideanTranslation v * euclideanTranslation w := by
  ext x
  simp [add_assoc]

@[simp] theorem euclideanTranslation_neg (v : Plane) :
    euclideanTranslation (-v) = (euclideanTranslation v)⁻¹ := by
  ext x
  rfl

@[simp] theorem euclideanLinearPart_translation (v : Plane) :
    euclideanLinearPart (euclideanTranslation v) = 1 := by
  ext x
  rfl

/-- The linear representation of a subgroup of planar affine isometries. -/
noncomputable def euclideanLinearRepresentation
    (Γ : Subgroup EuclideanPlaneIsometry) : Γ →* (Plane ≃ₗᵢ[ℝ] Plane) :=
  euclideanLinearPart.comp Γ.subtype

/-- The subgroup of vectors whose translations belong to `Γ`. -/
noncomputable def euclideanTranslationVectors
    (Γ : Subgroup EuclideanPlaneIsometry) : AddSubgroup Plane where
  carrier := {v | euclideanTranslation v ∈ Γ}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    simpa using Γ.mul_mem hv hw
  neg_mem' := by
    intro v hv
    simpa using Γ.inv_mem hv

@[simp] theorem mem_euclideanTranslationVectors
    {Γ : Subgroup EuclideanPlaneIsometry} {v : Plane} :
    v ∈ euclideanTranslationVectors Γ ↔ euclideanTranslation v ∈ Γ :=
  Iff.rfl

/-- The translation subgroup is the kernel of the linear representation. -/
noncomputable def euclideanTranslationSubgroup
    (Γ : Subgroup EuclideanPlaneIsometry) : Subgroup Γ :=
  (euclideanLinearRepresentation Γ).ker

/-- Conjugating a translation applies the linear part to its vector. -/
theorem euclidean_conjugate_translation (g : EuclideanPlaneIsometry) (v : Plane) :
    g * euclideanTranslation v * g⁻¹ =
      euclideanTranslation (euclideanLinearPart g v) := by
  apply AffineIsometryEquiv.ext
  intro x
  change g (v + g.symm x) = euclideanLinearPart g v + x
  simpa [euclideanLinearPart] using g.map_vadd (g.symm x) v

/-- Translation vectors are invariant under the linear representation. -/
theorem euclideanLinearRepresentation_mem_translationVectors
    (Γ : Subgroup EuclideanPlaneIsometry) (g : Γ) {v : Plane}
    (hv : v ∈ euclideanTranslationVectors Γ) :
    euclideanLinearRepresentation Γ g v ∈ euclideanTranslationVectors Γ := by
  change euclideanTranslation (euclideanLinearPart g.val v) ∈ Γ
  rw [← euclidean_conjugate_translation]
  exact Γ.mul_mem (Γ.mul_mem g.property hv) (Γ.inv_mem g.property)

/-- An affine Euclidean isometry with trivial linear part is translation by
its value at the origin. -/
theorem eq_euclideanTranslation_apply_zero_of_linearPart_eq_one
    (g : EuclideanPlaneIsometry) (hg : euclideanLinearPart g = 1) :
    g = euclideanTranslation (g 0) := by
  apply AffineIsometryEquiv.ext
  intro x
  change g.linearIsometryEquiv = 1 at hg
  have h := g.map_vadd (0 : Plane) x
  rw [show x +ᵥ (0 : Plane) = x by simp,
    show g.linearIsometryEquiv x = x by rw [hg]; rfl] at h
  simpa [add_comm] using h

theorem mem_euclideanTranslationSubgroup_iff (Γ : Subgroup EuclideanPlaneIsometry) (g : Γ) :
    g ∈ euclideanTranslationSubgroup Γ ↔
      g.val = euclideanTranslation (g.val 0) := by
  constructor
  · intro hg
    exact eq_euclideanTranslation_apply_zero_of_linearPart_eq_one g.val hg
  · intro hg
    change euclideanLinearPart g.val = 1
    rw [hg]
    exact euclideanLinearPart_translation _

/-- In the plane, a linear isometry is determined by its value on one
nonzero vector together with its determinant. -/
theorem injective_linearIsometry_apply_prod_det {v : Plane} (hv : v ≠ 0) :
    Function.Injective (fun L : Plane ≃ₗᵢ[ℝ] Plane =>
      (L v, LinearMap.det L.toLinearMap)) := by
  intro A B h
  have hAv : A v = B v := congrArg Prod.fst h
  have hdet : LinearMap.det A.toLinearMap = LinearMap.det B.toLinearMap :=
    congrArg Prod.snd h
  let S : Plane ≃ₗᵢ[ℝ] Plane := B⁻¹ * A
  have hSv : S v = v := by
    dsimp [S]
    rw [hAv, B.symm_apply_apply]
  have hdetB : determinantHom B ≠ 0 := by
    rcases det_isometry_eq_one_or_neg_one B with hB | hB
    · change LinearMap.det B.toLinearMap ≠ 0
      rw [hB]
      norm_num
    · change LinearMap.det B.toLinearMap ≠ 0
      rw [hB]
      norm_num
  have hdetS : determinantHom S = 1 := by
    dsimp [S]
    rw [map_mul, map_inv]
    change (LinearMap.det B.toLinearMap)⁻¹ * LinearMap.det A.toLinearMap = 1
    rw [hdet]
    exact inv_mul_cancel₀ hdetB
  have hS : S = 1 := by
    by_contra hSne
    have hInjective := injective_id_sub_of_isometry_det_pos S hSne (by
      change 0 < determinantHom S
      rw [hdetS]
      norm_num)
    exact hv (hInjective (by simp [hSv]))
  change B⁻¹ * A = 1 at hS
  exact (inv_mul_eq_one.mp hS).symm

/-- The orbit of a translation vector under the linear representation. -/
def euclideanLinearOrbit (Γ : Subgroup EuclideanPlaneIsometry) (v : Plane) : Set Plane :=
  Set.range fun g : Γ => euclideanLinearRepresentation Γ g v

/-- A discrete translation-vector subgroup meets the fixed-radius linear
orbit of any one of its vectors in a finite set. -/
theorem finite_euclideanLinearOrbit_of_discrete_translationVectors
    (Γ : Subgroup EuclideanPlaneIsometry)
    (hdiscrete : IsDiscrete (euclideanTranslationVectors Γ : Set Plane))
    {v : Plane} (hv : v ∈ euclideanTranslationVectors Γ) :
    (euclideanLinearOrbit Γ v).Finite := by
  let S : Set Plane :=
    (euclideanTranslationVectors Γ : Set Plane) ∩ Metric.sphere 0 ‖v‖
  have hclosed : IsClosed (euclideanTranslationVectors Γ : Set Plane) :=
    (euclideanTranslationVectors Γ).isClosed_of_isDiscrete hdiscrete
  have hcompact : IsCompact S := by
    exact (isCompact_sphere (0 : Plane) ‖v‖).inter_left hclosed
  have hSdiscrete : IsDiscrete S :=
    hdiscrete.mono inter_subset_left
  apply (hcompact.finite hSdiscrete).subset
  rintro w ⟨g, rfl⟩
  refine ⟨euclideanLinearRepresentation_mem_translationVectors Γ g hv, ?_⟩
  simp

/-- A subgroup with discrete translation vectors and one nonzero translation
has finite linear image. -/
theorem finite_euclideanLinearRepresentation_range_of_nonzero_translation
    (Γ : Subgroup EuclideanPlaneIsometry)
    (hdiscrete : IsDiscrete (euclideanTranslationVectors Γ : Set Plane))
    {v : Plane} (hv0 : v ≠ 0) (hv : v ∈ euclideanTranslationVectors Γ) :
    Finite (euclideanLinearRepresentation Γ).range := by
  let O : Set Plane := euclideanLinearOrbit Γ v
  have hOfinite : O.Finite :=
    finite_euclideanLinearOrbit_of_discrete_translationVectors Γ hdiscrete hv
  let _ : Finite O := hOfinite.to_subtype
  let D : Set ℝ := {d | d = 1 ∨ d = -1}
  have hDfinite : D.Finite := by
    convert (Set.finite_singleton (-1 : ℝ)).insert 1 using 1
    ext d
    simp [D]
  let _ : Finite D := hDfinite.to_subtype
  let encode : (euclideanLinearRepresentation Γ).range → O × D := fun L =>
    (⟨L.val v, by
        rcases L.property with ⟨g, hg⟩
        exact ⟨g, congrArg (fun R : Plane ≃ₗᵢ[ℝ] Plane => R v) hg⟩⟩,
      ⟨LinearMap.det L.val.toLinearMap, det_isometry_eq_one_or_neg_one L.val⟩)
  apply Finite.of_injective encode
  intro A B hAB
  apply Subtype.ext
  apply injective_linearIsometry_apply_prod_det hv0
  apply Prod.ext
  · exact congrArg (fun p : O × D => p.1.val) hAB
  · exact congrArg (fun p : O × D => p.2.val) hAB

/-- Under the same hypotheses, the subgroup of translations has finite index
in the original affine-isometry subgroup. -/
theorem finiteIndex_euclideanTranslationSubgroup_of_nonzero_translation
    (Γ : Subgroup EuclideanPlaneIsometry)
    (hdiscrete : IsDiscrete (euclideanTranslationVectors Γ : Set Plane))
    {v : Plane} (hv0 : v ≠ 0) (hv : v ∈ euclideanTranslationVectors Γ) :
    (euclideanTranslationSubgroup Γ).FiniteIndex := by
  let _ : Finite (euclideanLinearRepresentation Γ).range :=
    finite_euclideanLinearRepresentation_range_of_nonzero_translation Γ hdiscrete hv0 hv
  exact Subgroup.finiteIndex_ker (euclideanLinearRepresentation Γ)

end MinMax.FlatTorus
