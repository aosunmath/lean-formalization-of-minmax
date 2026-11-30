import MinMax.FlatTorus.TorusSplicePerimeter

/-!
# Combining cut regions for torus splices

Smooth cutoffs with a uniform weighted-gradient bound can be combined
by complement, intersection, and union. The interface costs add.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {basis : LatticeBasis}

/-- Approximation to a cut region by smooth functions in `[0,1]`, with a
uniform bound for the weighted gradient integral. -/
def HasTorusSpliceCutoffs (w : Torus basis → ℝ) (S : Set (Torus basis)) (C : ℝ) : Prop :=
  ∃ χ : ℕ → C(Torus basis, ℝ),
    (∀ n, χ n ∈ differentiableTestAlgebra basis) ∧
    (∀ n x, χ n x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x, Tendsto (fun n => χ n x) atTop (𝓝 ((S.indicator fun _ => (1 : ℝ)) x))) ∧
    ∀ n, (∫ x, w x * ‖testDerivative (χ n) x‖ ∂latticeArea basis) ≤ C

namespace HasTorusSpliceCutoffs

variable {w : Torus basis → ℝ} {S T : Set (Torus basis)} {C D : ℝ}

private theorem testDerivative_one_sub (χ : C(Torus basis, ℝ))
    (hχ : χ ∈ differentiableTestAlgebra basis) (x : Torus basis) :
    testDerivative (⇑(1 - χ) : Torus basis → ℝ) x = -testDerivative χ x := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [testDerivative_coe, testDerivative_coe]
  change fderiv ℝ (fun q : Plane => 1 - χ (q : Torus basis)) p = _
  rw [show (fun q : Plane => 1 - χ (q : Torus basis)) =
    (fun _ : Plane => (1 : ℝ)) - (fun q : Plane => χ (q : Torus basis)) from rfl,
    fderiv_sub (differentiableAt_const _)
      ((show ContDiff ℝ 1 (fun q : Plane => χ (q : Torus basis)) from hχ).differentiable one_ne_zero p),
    fderiv_const_apply, zero_sub]

/-- Taking a complement preserves the weighted-gradient bound. -/
theorem compl (h : HasTorusSpliceCutoffs w S C) : HasTorusSpliceCutoffs w Sᶜ C := by
  obtain ⟨χ, hχ, hRange, hLim, hBound⟩ := h
  refine ⟨fun n => 1 - χ n, fun n => Subalgebra.sub_mem _ (Subalgebra.one_mem _) (hχ n),
    fun n x => ⟨sub_nonneg.mpr (hRange n x).2, sub_le_self _ (hRange n x).1⟩, ?_, ?_⟩
  · intro x
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hLim x)
    by_cases hx : x ∈ S <;> simpa [hx] using h
  · intro n
    simpa only [testDerivative_one_sub (χ n) (hχ n), norm_neg] using hBound n

private theorem testDerivative_mul (χ η : C(Torus basis, ℝ))
    (hχ : χ ∈ differentiableTestAlgebra basis) (hη : η ∈ differentiableTestAlgebra basis)
    (x : Torus basis) :
    testDerivative (⇑(χ * η) : Torus basis → ℝ) x =
      η x • testDerivative χ x + χ x • testDerivative η x := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [testDerivative_coe]
  have hC := hasFDerivAt_testDerivative (show ContDiff ℝ 1 (fun p : Plane => χ (p : Torus basis)) from hχ) p
  have hE := hasFDerivAt_testDerivative (show ContDiff ℝ 1 (fun p : Plane => η (p : Torus basis)) from hη) p
  change fderiv ℝ ((fun q : Plane => χ (q : Torus basis)) * (fun q : Plane => η (q : Torus basis))) p = _
  simpa only [add_comm] using (hC.mul hE).fderiv

private theorem integrable_weight_mul_norm_testDerivative (hw : Integrable w (latticeArea basis))
    (χ : C(Torus basis, ℝ)) (hχ : χ ∈ differentiableTestAlgebra basis) :
    Integrable (fun x => w x * ‖testDerivative χ x‖) (latticeArea basis) :=
  integral_mul_continuousMap_integrable hw
    ⟨_, (continuous_testDerivative (show ContDiff ℝ 1 (fun p : Plane => χ (p : Torus basis)) from hχ)).norm⟩

/-- A cutoff estimate for an integrable weight also works for any
almost-everywhere smaller integrable weight. -/
theorem mono_weight {v : Torus basis → ℝ}
    (hv : Integrable v (latticeArea basis)) (hw : Integrable w (latticeArea basis))
    (hvw : ∀ᵐ x ∂latticeArea basis, v x ≤ w x)
    (h : HasTorusSpliceCutoffs w S C) : HasTorusSpliceCutoffs v S C := by
  obtain ⟨χ, hχ, hRange, hLim, hCost⟩ := h
  refine ⟨χ, hχ, hRange, hLim, fun n => ?_⟩
  refine (integral_mono_ae (integrable_weight_mul_norm_testDerivative hv (χ n) (hχ n))
    (integrable_weight_mul_norm_testDerivative hw (χ n) (hχ n)) ?_).trans (hCost n)
  exact hvw.mono fun x hx => mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem mul_weight (h : HasTorusSpliceCutoffs w S C) {d : ℝ} (hd : 0 ≤ d) :
    HasTorusSpliceCutoffs (fun x => d * w x) S (d * C) := by
  obtain ⟨χ, hχ, hRange, hLim, hCost⟩ := h
  refine ⟨χ, hχ, hRange, hLim, fun n => ?_⟩
  simp_rw [mul_assoc, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hCost n) hd

/-- The cutoffs for an intersection are products of the two sequences.
The sum of the two weighted-gradient bounds is admissible. -/
theorem inter (hw : Integrable w (latticeArea basis)) (hw₀ : ∀ x, 0 ≤ w x)
    (hS : HasTorusSpliceCutoffs w S C) (hT : HasTorusSpliceCutoffs w T D) :
    HasTorusSpliceCutoffs w (S ∩ T) (C + D) := by
  obtain ⟨χ, hχ, hχRange, hχLim, hχBound⟩ := hS
  obtain ⟨η, hη, hηRange, hηLim, hηBound⟩ := hT
  refine ⟨fun n => χ n * η n, fun n => Subalgebra.mul_mem _ (hχ n) (hη n), ?_, ?_, ?_⟩
  · intro n x
    change χ n x * η n x ∈ Icc (0 : ℝ) 1
    exact ⟨mul_nonneg (hχRange n x).1 (hηRange n x).1,
      (mul_le_of_le_one_left (hηRange n x).1 (hχRange n x).2).trans (hηRange n x).2⟩
  · intro x
    have h := (hχLim x).mul (hηLim x)
    by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simpa [hs, ht] using h
  · intro n
    let μ := latticeArea basis
    have hCI := integrable_weight_mul_norm_testDerivative hw (χ n) (hχ n)
    have hEI := integrable_weight_mul_norm_testDerivative hw (η n) (hη n)
    have hPI := integrable_weight_mul_norm_testDerivative hw (χ n * η n)
      (Subalgebra.mul_mem _ (hχ n) (hη n))
    calc
      _ ≤ ∫ x, w x * ‖testDerivative (χ n) x‖ + w x * ‖testDerivative (η n) x‖ ∂μ := by
        apply integral_mono_ae hPI (hCI.add hEI)
        filter_upwards with x
        rw [Pi.add_apply, ← mul_add, testDerivative_mul _ _ (hχ n) (hη n)]
        apply mul_le_mul_of_nonneg_left _ (hw₀ x)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (hηRange n x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hηRange n x).2
        · rw [norm_smul, Real.norm_of_nonneg (hχRange n x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχRange n x).2
      _ ≤ C + D := by rw [integral_add hCI hEI]; exact add_le_add (hχBound n) (hηBound n)

/-- A union has a cutoff cost bounded by the sum of its costs. -/
theorem union (hw : Integrable w (latticeArea basis)) (hw₀ : ∀ x, 0 ≤ w x)
    (hS : HasTorusSpliceCutoffs w S C) (hT : HasTorusSpliceCutoffs w T D) :
    HasTorusSpliceCutoffs w (S ∪ T) (C + D) := by
  simpa only [compl_inter, compl_compl] using ((hS.compl).inter hw hw₀ hT.compl).compl

/-- Finite unions of cut regions admit a common cutoff sequence with
total cost bounded by the sum of their costs. -/
theorem finset_union {I : Type*} (s : Finset I) (A : I → Set (Torus basis)) (cost : I → ℝ)
    (hw : Integrable w (latticeArea basis)) (hw₀ : ∀ x, 0 ≤ w x)
    (h : ∀ i ∈ s, HasTorusSpliceCutoffs w (A i) (cost i)) :
    HasTorusSpliceCutoffs w (⋃ i ∈ s, A i) (∑ i ∈ s, cost i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
    refine ⟨fun _ => 0, fun _ => Subalgebra.zero_mem _, by simp, by simp, ?_⟩
    intro n
    have h0 (x : Torus basis) : testDerivative (0 : Torus basis → ℝ) x = 0 := by
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [testDerivative_coe]
      exact fderiv_const_apply 0
    simp [h0]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self i s)).union hw hw₀
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A family of splice cutoffs controls the perimeter with twice its
weighted-gradient bound as interface cost. -/
theorem perimeter_le (u v : Lp ℝ 1 (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval U ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property v =
      vectorMeasureOneFormEval V ω.val)
    (hS : MeasurableSet S)
    (h : HasTorusSpliceCutoffs (fun x => |v x - u x|) S C) :
    torusAreaDensityPerimeter (densitySplice S hS u v) ≤
      ENNReal.ofReal (U.variation.real Sᶜ + V.variation.real S + 2 * C) := by
  obtain ⟨χ, hχ, hRange, hLim, hCost⟩ := h
  exact torusAreaDensityPerimeter_densitySplice_le u v U V hU hV S hS χ hχ hRange hLim
    (Frequently.of_forall hCost)

end HasTorusSpliceCutoffs
end MinMax.FlatTorus
