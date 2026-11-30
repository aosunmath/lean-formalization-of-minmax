import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Selecting a fundamental domain for finite orbits

A measurable real-valued injection orders each finite orbit. Choosing the
least orbit point gives a measurable fundamental domain when the action
is free almost everywhere.
-/

namespace MinMax

open Filter MeasureTheory Set
open scoped Pointwise

/-- A finite measurable group action on a standard Borel space admits a
measurable fundamental domain whenever almost every point is free. -/
theorem exists_measurable_fundamentalDomain_of_finite_ae_free
    {G X : Type*} [Group G] [Finite G] [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) (hMeasure : ∀ g : G, Measure.QuasiMeasurePreserving (fun x : X => g • x) μ μ)
    (hFree : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1) :
    ∃ S : Set X, MeasurableSet S ∧ IsFundamentalDomain G S μ ∧
      ∀ x : X, ∃ g : G, g • x ∈ S := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨key, hKey⟩ := exists_measurableEmbedding_real X
  let S : Set X := {x | ∀ g : G, key x ≤ key (g • x)}
  have hS : MeasurableSet S := by
    have hEq : S = ⋂ g : G, {x : X | key x ≤ key (g • x)} := by
      ext x
      simp [S]
    rw [hEq]
    exact MeasurableSet.iInter fun g => measurableSet_le hKey.measurable (hKey.measurable.comp (hMeasure g).measurable)
  have hSelect (x : X) : ∃ g : G, g • x ∈ S := by
    obtain ⟨g, _, hg⟩ := Finset.exists_min_image (Finset.univ : Finset G)
      (fun g : G => key (g • x)) Finset.univ_nonempty
    refine ⟨g, fun h => ?_⟩
    simpa only [mul_smul] using hg (h * g) (Finset.mem_univ _)
  refine ⟨S, hS, IsFundamentalDomain.mk'' hS.nullMeasurableSet (Eventually.of_forall hSelect) ?_ hMeasure, hSelect⟩
  intro g hg
  have hOut : ∀ᵐ x ∂μ, x ∉ (g • S) ∩ S := by
    filter_upwards [hFree] with x hx hMem
    have hHere : x ∈ S := hMem.2
    have hOther : g⁻¹ • x ∈ S := (mem_smul_set_iff_inv_smul_mem.mp hMem.1)
    have hOne : key x ≤ key (g⁻¹ • x) := hHere g⁻¹
    have hTwo : key (g⁻¹ • x) ≤ key x := by
      have h := hOther g
      rwa [smul_inv_smul] at h
    have he : g⁻¹ • x = x := hKey.injective (hTwo.antisymm hOne)
    exact hg (inv_eq_one.mp (hx g⁻¹ he))
  simpa only [AEDisjoint, not_not, ofPred_mem_eq] using ae_iff.mp hOut

end MinMax
