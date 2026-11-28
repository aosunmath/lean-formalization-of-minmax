import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.TietzeExtension

/-!
# Equivariant maps into spheres

Odd maps into a unit sphere extend over a neighborhood of a closed set
by Tietze extension and odd symmetrization. Local unit maps with orthogonal
values where their domains overlap glue using square-root partition weights.
-/

namespace MinMax.EquivariantSphere

open Set Function
open scoped BigOperators RealInnerProductSpace

universe u v

variable {X : Type*} {Y : Type u} {E : Type v}
  [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup E]
  {π : Y → X} {τ : Y → Y}

/-- An odd unit map over a closed subset of the base extends to the preimage of
an open neighborhood, provided the projection is closed. -/
theorem exists_odd_unit_extension [NormalSpace Y] [NormedSpace ℝ E] [TietzeExtension.{u, v} E]
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hτ : Continuous τ)
    (hinv : Involutive τ) (hproj : ∀ y, π (τ y) = π y)
    {K : Set X} (hK : IsClosed K) (f : C(π ⁻¹' K, E))
    (hunit : ∀ y, ‖f y‖ = 1)
    (hodd : ∀ y : π ⁻¹' K, f ⟨τ y.val, by
      change π (τ y.val) ∈ K
      rw [hproj]
      exact y.property⟩ = -f y) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ ∃ g : Y → E,
      ContinuousOn g (π ⁻¹' U) ∧ (∀ y ∈ π ⁻¹' U, ‖g y‖ = 1) ∧
      (∀ y, g (τ y) = -g y) ∧ (∀ y : π ⁻¹' K, g y = f y) := by
  obtain ⟨ext, hext⟩ := f.exists_extension' (hK.preimage hπ).isClosedEmbedding_subtypeVal
  have hext_apply (y : π ⁻¹' K) : ext y = f y := congrFun hext y
  let oddExt (y : Y) : E := (1 / 2 : ℝ) • (ext y - ext (τ y))
  have hcont : Continuous oddExt := (ext.continuous.sub (ext.continuous.comp hτ)).const_smul _
  have hoddExt (y : Y) : oddExt (τ y) = -oddExt y := by
    dsimp only [oddExt]
    rw [hinv y, ← neg_sub, smul_neg]
  have hrestrict (y : π ⁻¹' K) : oddExt y = f y := by
    have hτy : π (τ y.val) ∈ K := (hproj y).symm ▸ y.property
    change (1 / 2 : ℝ) • (ext y - ext (⟨τ y.val, hτy⟩ : π ⁻¹' K)) = f y
    rw [hext_apply y, hext_apply ⟨τ y.val, hτy⟩, hodd y, sub_neg_eq_add, ← two_smul ℝ,
      smul_smul]
    norm_num
  let U : Set X := (π '' {y | oddExt y = 0})ᶜ
  have hnonzero (y : Y) (hy : y ∈ π ⁻¹' U) : oddExt y ≠ 0 :=
    fun h => hy ⟨y, h, rfl⟩
  let g (y : Y) : E := ‖oddExt y‖⁻¹ • oddExt y
  refine ⟨U, (hclosed _ (isClosed_eq hcont continuous_const)).isOpen_compl, ?_, g, ?_, ?_, ?_, ?_⟩
  · rintro x hx ⟨y, hy, rfl⟩
    have h := hunit ⟨y, hx⟩
    rw [← hrestrict ⟨y, hx⟩, show oddExt y = 0 from hy, norm_zero] at h
    exact zero_ne_one h
  · exact (hcont.norm.continuousOn.inv₀ (fun y hy => norm_ne_zero_iff.mpr (hnonzero y hy))).smul
      hcont.continuousOn
  · intro y hy
    simp [g, norm_smul, norm_ne_zero_iff.mpr (hnonzero y hy)]
  · intro y
    simp only [g, hoddExt, norm_neg, smul_neg]
  · intro y
    change ‖oddExt y‖⁻¹ • oddExt y = f y
    rw [hrestrict y, hunit y, inv_one, one_smul]

variable {ι : Type*} [Fintype ι] [InnerProductSpace ℝ E]

/-- The weighted sum of local odd unit maps glues to an odd unit map if
local values are orthogonal at every overlap. -/
theorem exists_odd_unit_map_of_local [NormalSpace X] (hπ : Continuous π)
    (hproj : ∀ y, π (τ y) = π y)
    (U : ι → Set X) (hopen : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (f : ι → Y → E) (hcont : ∀ i, ContinuousOn (f i) (π ⁻¹' U i))
    (hunit : ∀ i y, π y ∈ U i → ‖f i y‖ = 1)
    (hodd : ∀ i y, π y ∈ U i → f i (τ y) = -f i y)
    (horth : ∀ i j, i ≠ j → ∀ y, π y ∈ U i → π y ∈ U j → ⟪f i y, f j y⟫ = 0) :
    ∃ F : Y → E, Continuous F ∧ (∀ y, ‖F y‖ = 1) ∧ ∀ y, F (τ y) = -F y := by
  classical
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ U hopen (locallyFinite_of_finite U) hcover.ge
  let weight (i : ι) (y : Y) := Real.sqrt (ρ i (π y))
  let term (i : ι) (y : Y) := weight i y • f i y
  have hactive (i : ι) (y : Y) (hy : ρ i (π y) ≠ 0) : π y ∈ U i :=
    hρ i (subset_closure hy)
  have hterm (i : ι) : Continuous (term i) := by
    have hweight : Continuous (weight i) := ((ρ i).continuous.comp hπ).sqrt
    apply continuous_of_tsupport
    intro y hy
    have hsupport : tsupport (weight i) ⊆ π ⁻¹' U i := by
      unfold tsupport
      refine (closure_mono ?_).trans ((hπ.closure_preimage_subset _).trans
        (preimage_mono (hρ i)))
      intro z hz
      exact show ρ i (π z) ≠ 0 from fun h => hz (by simp [weight, h])
    have hyU : y ∈ π ⁻¹' U i := hsupport (tsupport_smul_subset_left _ _ hy)
    exact hweight.continuousAt.smul ((hcont i).continuousAt
      (((hopen i).preimage hπ).mem_nhds hyU))
  let F (y : Y) : E := ∑ i, term i y
  refine ⟨F, continuous_finsetSum _ fun i _ => hterm i, ?_, ?_⟩
  · intro y
    have hdiag (i : ι) : ⟪term i y, term i y⟫ = ρ i (π y) := by
      by_cases hi : ρ i (π y) = 0
      · simp [term, weight, hi]
      · dsimp only [term, weight]
        rw [real_inner_self_eq_norm_sq, norm_smul, hunit i y (hactive i y hi),
          mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (ρ.nonneg i (π y))]
    have hoff (i j : ι) (hij : i ≠ j) : ⟪term i y, term j y⟫ = 0 := by
      by_cases hi : ρ i (π y) = 0
      · simp [term, weight, hi]
      by_cases hj : ρ j (π y) = 0
      · simp [term, weight, hj]
      simp only [term, real_inner_smul_left, real_inner_smul_right,
        horth i j hij y (hactive i y hi) (hactive j y hj), mul_zero]
    have hsq : ‖F y‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, show F y = ∑ i, term i y from rfl, sum_inner]
      calc
        (∑ i, ⟪term i y, ∑ j, term j y⟫) = ∑ i, ρ i (π y) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [inner_sum, Finset.sum_eq_single i, hdiag i]
          · exact fun j _ hj => hoff i j hj.symm
          · simp
        _ = 1 := by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ (π y))
    nlinarith only [hsq, norm_nonneg (F y)]
  · intro y
    change (∑ i, term i (τ y)) = -(∑ i, term i y)
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change Real.sqrt (ρ i (π (τ y))) • f i (τ y) = -(Real.sqrt (ρ i (π y)) • f i y)
    rw [hproj y]
    by_cases hi : ρ i (π y) = 0
    · simp [hi]
    · rw [hodd i y (hactive i y hi), smul_neg]

end MinMax.EquivariantSphere
