import MinMax.FlatTorus.EuclideanCrystallographicReduction
import MinMax.FlatTorus.TranslationQuotient

/-! # Full rank of the planar translation lattice -/

namespace MinMax.FlatTorus

open Function Metric Module Set

/-- A coarsely dense affine orbit and a finite linear image imply that the
translation vectors are themselves coarsely dense in the plane. -/
theorem exists_dist_le_euclideanTranslationVectors
    (Γ : Subgroup EuclideanPlaneIsometry) [Finite (euclideanLinearRepresentation Γ).range]
    (hCoarse : ∃ R : ℝ, ∀ x : Plane, ∃ g : Γ, dist (g.val 0) x ≤ R) :
    ∃ R : ℝ, ∀ x : Plane, ∃ v ∈ euclideanTranslationVectors Γ, dist v x ≤ R := by
  let L := euclideanLinearRepresentation Γ
  have hs : Surjective L.rangeRestrict := L.rangeRestrict_surjective
  choose rep hRep using hs
  obtain ⟨B, hB⟩ := (Set.finite_range (fun a : L.range => ‖(rep a).val 0‖)).bddAbove
  obtain ⟨R, hR⟩ := hCoarse
  refine ⟨R + B, fun x => ?_⟩
  obtain ⟨g, hg⟩ := hR x
  let r := rep (L.rangeRestrict g)
  have hL : L r = L g := congrArg Subtype.val (hRep (L.rangeRestrict g))
  let k := g * r⁻¹
  have hK : k ∈ euclideanTranslationSubgroup Γ := by
    change L (g * r⁻¹) = 1
    rw [map_mul, map_inv, hL, mul_inv_cancel]
  have hk := (mem_euclideanTranslationSubgroup_iff Γ k).mp hK
  let v := k.val 0
  have hv : v ∈ euclideanTranslationVectors Γ := by
    rw [mem_euclideanTranslationVectors, ← hk]
    exact k.property
  have hgr : g.val 0 = v + r.val 0 := by
    have hkr : k * r = g := by simp [k]
    calc
      g.val 0 = k.val (r.val 0) := congrArg (fun a : Γ => a.val 0) hkr.symm
      _ = v + r.val 0 := congrArg (fun a : EuclideanPlaneIsometry => a (r.val 0)) hk
  refine ⟨v, hv, (dist_triangle v (g.val 0) x).trans ?_⟩
  have hdist : dist v (g.val 0) = ‖r.val 0‖ := by
    rw [hgr, dist_eq_norm, show v - (v + r.val 0) = -(r.val 0) by abel, norm_neg]
  rw [hdist, add_comm R B]
  exact add_le_add (hB (mem_range_self (L.rangeRestrict g))) hg

private theorem span_eq_top_of_coarselyDense_translationVectors
    (Γ : Subgroup EuclideanPlaneIsometry)
    (hCoarse : ∃ R : ℝ, ∀ x : Plane, ∃ v ∈ euclideanTranslationVectors Γ, dist v x ≤ R) :
    Submodule.span ℝ (euclideanTranslationVectors Γ : Set Plane) = ⊤ := by
  let K := Submodule.span ℝ (euclideanTranslationVectors Γ : Set Plane)
  obtain ⟨R, hR⟩ := hCoarse
  by_contra hNot
  have hOrtho : Kᗮ ≠ ⊥ := fun h => hNot (Submodule.orthogonal_eq_bot_iff.mp h)
  have hVector : ∃ z ∈ Kᗮ, z ≠ (0 : Plane) := by
    by_contra! h
    apply hOrtho (le_bot_iff.mp ?_)
    intro z hz
    rw [h z hz]
    exact Submodule.zero_mem _
  obtain ⟨z, hz, hz₀⟩ := hVector
  have hBound (y : Plane) : ‖Kᗮ.orthogonalProjectionOnto y‖ ≤ R := by
    obtain ⟨v, hv, hNear⟩ := hR y
    have hvK : v ∈ K := Submodule.subset_span hv
    have hvZero : Kᗮ.orthogonalProjectionOnto v = 0 := K.orthogonalProjectionOnto_orthogonal_apply_eq_zero hvK
    calc
      ‖Kᗮ.orthogonalProjectionOnto y‖ = ‖Kᗮ.orthogonalProjectionOnto (y - v)‖ := by
        rw [map_sub, hvZero, sub_zero]
      _ ≤ ‖y - v‖ := Kᗮ.norm_orthogonalProjectionOnto_apply_le _
      _ ≤ R := by simpa only [← dist_eq_norm, dist_comm y v] using hNear
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hBound 0)
  let c := (R + 1) / ‖z‖
  have hc : 0 ≤ c := div_nonneg (by linarith) (norm_nonneg _)
  have hNorm : ‖Kᗮ.orthogonalProjectionOnto (c • z)‖ = R + 1 := by
    rw [Kᗮ.norm_orthogonalProjectionOnto_apply (Kᗮ.smul_mem c hz), norm_smul,
      Real.norm_of_nonneg hc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz₀)]
  linarith only [hBound (c • z), hNorm]

/-- For a discrete translation subgroup with finite point group, coarse
cocompactness makes the translation vectors the integer span of a plane basis. -/
theorem exists_lattice_eq_euclideanTranslationVectors
    (Γ : Subgroup EuclideanPlaneIsometry) [Finite (euclideanLinearRepresentation Γ).range]
    (hDiscrete : IsDiscrete (euclideanTranslationVectors Γ : Set Plane))
    (hCoarse : ∃ R : ℝ, ∀ x : Plane, ∃ g : Γ, dist (g.val 0) x ≤ R) :
    ∃ b : LatticeBasis, (lattice b).toAddSubgroup = euclideanTranslationVectors Γ := by
  let M := (euclideanTranslationVectors Γ).toIntSubmodule
  let _ : DiscreteTopology M := isDiscrete_iff_discreteTopology.mp hDiscrete
  let _ : IsZLattice ℝ M :=
    ⟨span_eq_top_of_coarselyDense_translationVectors Γ (exists_dist_le_euclideanTranslationVectors Γ hCoarse)⟩
  let _ := ZLattice.module_free ℝ M
  let _ := ZLattice.module_finite ℝ M
  let b := (Module.Free.chooseBasis ℤ M).ofZLatticeBasis ℝ M
  have hc := Module.finrank_eq_card_basis b
  have hdim : finrank ℝ Plane = 2 := by simp [finrank_euclideanSpace]
  let e := (Fintype.equivFin _).trans (finCongr (hc.symm.trans hdim))
  have hLat : lattice (b.reindex e) = M := by
    change Submodule.span ℤ (range (b.reindex e)) = M
    rw [Module.Basis.coe_reindex, EquivLike.range_comp]
    exact (Module.Free.chooseBasis ℤ M).ofZLatticeBasis_span ℝ M
  exact ⟨b.reindex e, (congrArg Submodule.toAddSubgroup hLat).trans
    (AddSubgroup.toIntSubmodule_toAddSubgroup _)⟩

end MinMax.FlatTorus
