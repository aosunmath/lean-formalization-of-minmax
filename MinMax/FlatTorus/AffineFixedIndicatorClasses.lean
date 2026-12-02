import MinMax.FlatTorus.QuotientFillingDescent
import MinMax.FlatTorus.AffineTorusMassIsometries
import MinMax.FlatTorus.TorusFinitePerimeterPaths
import Mathlib.Topology.Connected.Clopen

/-! # The two possible actions on the fillings of a fixed class -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem latticeArea_nonzero : latticeArea basis univ ≠ 0 := by
  rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
  exact abs_pos.mpr (signedLatticeArea_ne_zero basis)

theorem continuous_transportIndicatorFilling (g : G) : Continuous (A.transportIndicatorFilling g) := by
  let T : Lp ℝ 1 (latticeArea basis) →ₗᵢ[ℝ] Lp ℝ 1 (latticeArea basis) :=
    Lp.compMeasurePreservingₗᵢ ℝ (A.smulHomeomorph g⁻¹) (A.measurePreserving_flatArea_torusMulAction g⁻¹)
  apply Continuous.subtype_mk
  simp only [transportDensity, one_smul]
  exact T.continuous.comp continuous_subtype_val

theorem continuous_transportIndicatorComplementClass (g : G) : Continuous (A.transportIndicatorComplementClass g) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact continuous_quotient_mk'.comp (A.continuous_transportIndicatorFilling g)

theorem transportIndicatorFilling_vadd (g : G) (s : ZMod 2) (f : IndicatorFilling (latticeArea basis)) :
    A.transportIndicatorFilling g (s +ᵥ f) = s +ᵥ A.transportIndicatorFilling g f := by
  by_cases hs : s = 0
  · simp [hs]
  · simp only [IndicatorFilling.vadd_eq_complement_of_ne_zero _ hs, A.transportIndicatorFilling_complement]

/-- A fixed class can have its two fillings preserved or exchanged by the affine action. -/
def indicatorLiftLevel (g : G) (s : ZMod 2) : Set (IndicatorFilling.ComplementQuotient (latticeArea basis)) :=
  {c | ∃ f : IndicatorFilling (latticeArea basis), IndicatorFilling.project (latticeArea basis) f = c ∧
    A.transportIndicatorFilling g f = s +ᵥ f}

theorem project_mem_indicatorLiftLevel_iff (g : G) (s : ZMod 2) (f : IndicatorFilling (latticeArea basis)) :
    IndicatorFilling.project (latticeArea basis) f ∈ A.indicatorLiftLevel g s ↔
      A.transportIndicatorFilling g f = s +ᵥ f := by
  let μ := latticeArea basis
  constructor
  · rintro ⟨u, hu, hT⟩
    obtain ⟨t, ht⟩ := (IndicatorFilling.isAddQuotientCoveringMap_project μ latticeArea_nonzero).apply_eq_iff_mem_orbit.mp hu.symm
    rw [← ht, A.transportIndicatorFilling_vadd, hT, ← add_vadd, ← add_vadd, add_comm t s]
  · intro hf
    exact ⟨f, rfl, hf⟩

theorem isClosed_indicatorLiftLevel (g : G) (s : ZMod 2) : IsClosed (A.indicatorLiftLevel g s) := by
  let μ := latticeArea basis
  apply isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage.mp
  have hP : (IndicatorFilling.project μ) ⁻¹' A.indicatorLiftLevel g s =
      {f | A.transportIndicatorFilling g f = s +ᵥ f} := by
    ext f
    exact A.project_mem_indicatorLiftLevel_iff g s f
  change IsClosed ((IndicatorFilling.project μ) ⁻¹' A.indicatorLiftLevel g s)
  rw [hP]
  exact isClosed_eq (A.continuous_transportIndicatorFilling g)
    ((IndicatorFilling.isAddQuotientCoveringMap_project μ latticeArea_nonzero).continuous_const_vadd s)

theorem indicatorLiftLevel_zero_disjoint_one (g : G) :
    Disjoint (A.indicatorLiftLevel g 0) (A.indicatorLiftLevel g 1) := by
  apply disjoint_left.mpr
  intro c h₀ h₁
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective c
  have h0 := (A.project_mem_indicatorLiftLevel_iff g 0 f).mp h₀
  have h1 := (A.project_mem_indicatorLiftLevel_iff g 1 f).mp h₁
  rw [zero_vadd] at h0
  rw [IndicatorFilling.vadd_eq_complement_of_ne_zero _ (by decide : (1 : ZMod 2) ≠ 0)] at h1
  exact IndicatorFilling.ne_complement _ latticeArea_nonzero f (h0.symm.trans h1)

theorem fixedIndicatorComplementClass_eq_union_liftLevels (g : G) :
    {c | A.transportIndicatorComplementClass g c = c} =
      A.indicatorLiftLevel g 0 ∪ A.indicatorLiftLevel g 1 := by
  ext c
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective c
  change A.transportIndicatorComplementClass g (IndicatorFilling.project _ f) = IndicatorFilling.project _ f ↔
    IndicatorFilling.project _ f ∈ A.indicatorLiftLevel g 0 ∪ A.indicatorLiftLevel g 1
  rw [A.transportIndicatorComplementClass_project, IndicatorFilling.project_eq_iff, mem_union,
    A.project_mem_indicatorLiftLevel_iff, A.project_mem_indicatorLiftLevel_iff, zero_vadd,
    IndicatorFilling.vadd_eq_complement_of_ne_zero _ (by decide : (1 : ZMod 2) ≠ 0)]

/-- The range of quotient filling classes is the common part of the
affine-fixed class sets in which the oriented fillings are preserved. -/
theorem range_liftTorusOrbitFillingClass_eq_iInter_liftLevel_zero [Finite G] :
    letI := A.torusMulAction
    range (liftTorusOrbitFillingClass (G := G) (basis := basis)) = ⋂ g : G, A.indicatorLiftLevel g 0 := by
  let _ := A.torusMulAction
  ext c
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨f, rfl⟩ := Quotient.mk''_surjective q
    change liftTorusOrbitFillingClass (IndicatorFilling.project (torusOrbitArea G basis) f) ∈ _
    rw [liftTorusOrbitFillingClass_project]
    apply mem_iInter.mpr
    intro g
    apply (A.project_mem_indicatorLiftLevel_iff g 0 _).mpr
    rw [zero_vadd]
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [A.ae_transportDensity g 1 (liftTorusOrbitFilling f).val, A.ae_affineInvariant_liftTorusOrbitFilling g f]
      with x hx hInv
    rw [A.transportIndicatorFilling_val, hx, one_mul]
    exact hInv
  · intro hc
    obtain ⟨f, rfl⟩ := Quotient.mk''_surjective c
    have hInv (g : G) : ∀ᵐ x ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ x) = f.val x := by
      have h := (A.project_mem_indicatorLiftLevel_iff g 0 f).mp (mem_iInter.mp hc g)
      rw [zero_vadd] at h
      have hT : A.transportDensity g 1 f.val = f.val := congrArg Subtype.val h
      filter_upwards [A.ae_transportDensity g 1 f.val] with x hx
      rw [hT, one_mul] at hx
      exact hx.symm
    obtain ⟨q, hq, _⟩ := A.existsUnique_quotientFilling_of_ae_affineInvariant f hInv
    refine ⟨IndicatorFilling.project (torusOrbitArea G basis) q, ?_⟩
    rw [liftTorusOrbitFillingClass_project, hq]
    rfl

theorem project_empty_mem_indicatorLiftLevel_zero (g : G) :
    IndicatorFilling.project (latticeArea basis) (emptyFinitePerimeterFilling basis).val ∈ A.indicatorLiftLevel g 0 := by
  apply (A.project_mem_indicatorLiftLevel_iff g 0 _).mpr
  rw [zero_vadd]
  apply Subtype.ext
  change A.transportDensity g 1 (0 : Lp ℝ 1 (latticeArea basis)) = 0
  simp [transportDensity]

/-- In a preconnected family of affine-fixed classes containing the
empty class, each symmetry preserves the two oriented fillings. -/
theorem subset_iInter_liftLevel_zero_of_preconnected
    (S : Set (IndicatorFilling.ComplementQuotient (latticeArea basis))) (hS : IsPreconnected S)
    (h0 : IndicatorFilling.project (latticeArea basis) (emptyFinitePerimeterFilling basis).val ∈ S)
    (hFix : ∀ g : G, S ⊆ {a | A.transportIndicatorComplementClass g a = a}) :
    S ⊆ ⋂ g : G, A.indicatorLiftLevel g 0 := by
  intro c hc
  apply mem_iInter.mpr
  intro g
  have hD := A.indicatorLiftLevel_zero_disjoint_one g
  have hE : S ∩ (A.indicatorLiftLevel g 0 ∩ A.indicatorLiftLevel g 1) = ∅ := by
    rw [disjoint_iff_inter_eq_empty.mp hD, inter_empty]
  have hC := hFix g
  rw [A.fixedIndicatorComplementClass_eq_union_liftLevels] at hC
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hS) _ _ (A.isClosed_indicatorLiftLevel g 0)
      (A.isClosed_indicatorLiftLevel g 1) hC hE with h | h
  · exact h hc
  · exact (disjoint_left.mp hD (A.project_empty_mem_indicatorLiftLevel_zero g) (h h0)).elim

end MinMax.FlatTorus.AffineTorusAction
