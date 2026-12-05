import MinMax.FlatTorus.QuotientRelativeMetricCurrentContinuity
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Borel coefficients for metric one-currents

The mass inequality makes the coefficient action of a metric one-current a
bounded linear functional for the `L¹` norm of its chosen control measure.
This module first packages that functional on the subspace represented by
Lipschitz coefficients.  Hahn--Banach then extends it, with the same norm, to
all `L¹` coefficients.  Multiplication by measurable indicators then gives
weighted evaluation and finite splitting on disjoint Borel pieces, for each
fixed coordinate test.
-/

namespace MinMax.MetricCurrent

open MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

namespace MetricOneCurrent

private theorem integrable_lipschitzTest (μ : FiniteMeasure X)
    (f : LipschitzTest X) : Integrable f (μ : Measure X) := by
  let g : C(X, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  exact (BoundedContinuousFunction.mkOfCompact g).integrable (μ := (μ : Measure X))

/-- A Lipschitz test, regarded as an element of `L¹` for a finite measure. -/
noncomputable def lipschitzToL1 (μ : FiniteMeasure X) (f : LipschitzTest X) :
    X →₁[(μ : Measure X)] ℝ :=
  (integrable_lipschitzTest μ f).toL1 f

@[simp] theorem lipschitzToL1_add (μ : FiniteMeasure X) (f g : LipschitzTest X) :
    lipschitzToL1 μ (f.add g) = lipschitzToL1 μ f + lipschitzToL1 μ g := by
  apply Lp.ext
  filter_upwards [
    Integrable.coeFn_toL1 (integrable_lipschitzTest μ (f.add g)),
    Integrable.coeFn_toL1 (integrable_lipschitzTest μ f),
    Integrable.coeFn_toL1 (integrable_lipschitzTest μ g),
    Lp.coeFn_add (lipschitzToL1 μ f) (lipschitzToL1 μ g)] with x hfg hf hg hadd
  simp only [lipschitzToL1] at hfg hf hg hadd ⊢
  rw [hfg, hadd]
  change (f.add g).toFun x =
    ((integrable_lipschitzTest μ f).toL1 f) x +
      ((integrable_lipschitzTest μ g).toL1 g) x
  rw [hf, hg]
  rfl

@[simp] theorem lipschitzToL1_smul (μ : FiniteMeasure X) (c : ℝ)
    (f : LipschitzTest X) :
    lipschitzToL1 μ (f.smul c) = c • lipschitzToL1 μ f := by
  simpa only [lipschitzToL1, LipschitzTest.coe_smul, Pi.smul_apply,
    smul_eq_mul] using
    Integrable.toL1_smul f (integrable_lipschitzTest μ f) c

/-- The `L¹` classes which admit a Lipschitz representative. -/
noncomputable def lipschitzL1Subspace (μ : FiniteMeasure X) :
    Submodule ℝ (X →₁[(μ : Measure X)] ℝ) where
  carrier := {u | ∃ f : LipschitzTest X, lipschitzToL1 μ f = u}
  zero_mem' := ⟨LipschitzTest.const 0, by
    apply Lp.ext
    filter_upwards [Integrable.coeFn_toL1
      (integrable_lipschitzTest μ (LipschitzTest.const 0)),
      Lp.coeFn_zero ℝ (1 : ℝ≥0∞) (μ : Measure X)]
      with x hx hzero
    simp only [lipschitzToL1] at hx ⊢
    rw [hx, hzero]
    rfl⟩
  add_mem' := by
    rintro u v ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f.add g, lipschitzToL1_add μ f g⟩
  smul_mem' := by
    rintro c u ⟨f, rfl⟩
    exact ⟨f.smul c, lipschitzToL1_smul μ c f⟩

private noncomputable def lipschitzL1Representative (μ : FiniteMeasure X)
    (u : lipschitzL1Subspace μ) : LipschitzTest X :=
  Classical.choose u.property

private theorem lipschitzL1Representative_spec (μ : FiniteMeasure X)
    (u : lipschitzL1Subspace μ) :
    lipschitzToL1 μ (lipschitzL1Representative μ u) = u :=
  Classical.choose_spec u.property

private theorem action_eq_of_lipschitzToL1_eq (T : MetricOneCurrent X)
    (π f g : LipschitzTest X)
    (hfg : lipschitzToL1 T.control f = lipschitzToL1 T.control g) :
    T.action f π = T.action g π := by
  have hfgAE : f =ᵐ[(T.control : Measure X)] g :=
    (Integrable.toL1_eq_toL1_iff f g (integrable_lipschitzTest T.control f)
      (integrable_lipschitzTest T.control g)).mp hfg
  have hIntegral :
      ∫ x, |(f.add (g.smul (-1))) x| ∂(T.control : Measure X) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hfgAE] with x hx
    simp [hx]
  have hmass := T.mass_le (f.add (g.smul (-1))) π
  rw [T.add_left, T.smul_left, neg_one_mul, hIntegral, mul_zero] at hmass
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hmass (abs_nonneg _)))

/-- The current action on the subspace of `L¹` represented by Lipschitz
coefficients.  Its operator norm is bounded by the recorded Lipschitz constant
of the coordinate test. -/
noncomputable def lipschitzL1Action (T : MetricOneCurrent X)
    (π : LipschitzTest X) :
    lipschitzL1Subspace T.control →L[ℝ] ℝ := by
  let F : lipschitzL1Subspace T.control →ₗ[ℝ] ℝ :=
    { toFun := fun u => T.action (lipschitzL1Representative T.control u) π
      map_add' := by
        intro u v
        rw [action_eq_of_lipschitzToL1_eq T π
          (lipschitzL1Representative T.control (u + v))
          ((lipschitzL1Representative T.control u).add
            (lipschitzL1Representative T.control v))]
        · exact T.add_left _ _ π
        · rw [lipschitzL1Representative_spec, lipschitzToL1_add,
            lipschitzL1Representative_spec, lipschitzL1Representative_spec]
          rfl
      map_smul' := by
        intro c u
        rw [action_eq_of_lipschitzToL1_eq T π
          (lipschitzL1Representative T.control (c • u))
          ((lipschitzL1Representative T.control u).smul c)]
        · exact T.smul_left c _ π
        · rw [lipschitzL1Representative_spec, lipschitzToL1_smul,
            lipschitzL1Representative_spec]
          rfl }
  exact F.mkContinuous (π.lipschitzConstant : ℝ) (fun u => by
    change |T.action (lipschitzL1Representative T.control u) π| ≤
      (π.lipschitzConstant : ℝ) *
        ‖(u : X →₁[(T.control : Measure X)] ℝ)‖
    rw [← lipschitzL1Representative_spec T.control u]
    rw [L1.norm_eq_integral_norm]
    have hnorm :
        (fun x => ‖lipschitzToL1 T.control
          (lipschitzL1Representative T.control u) x‖) =ᵐ[(T.control : Measure X)]
          fun x => |lipschitzL1Representative T.control u x| :=
      (Integrable.coeFn_toL1
        (integrable_lipschitzTest T.control
          (lipschitzL1Representative T.control u))).mono (fun x hx => by
            simp only [lipschitzToL1]
            rw [hx, Real.norm_eq_abs])
    rw [integral_congr_ae hnorm]
    exact T.mass_le (lipschitzL1Representative T.control u) π)

theorem norm_lipschitzL1Action_le (T : MetricOneCurrent X)
    (π : LipschitzTest X) :
    ‖T.lipschitzL1Action π‖ ≤ (π.lipschitzConstant : ℝ) := by
  unfold lipschitzL1Action
  exact LinearMap.mkContinuous_norm_le _ π.lipschitzConstant.coe_nonneg _

theorem lipschitzL1Action_lipschitz (T : MetricOneCurrent X)
    (π f : LipschitzTest X) :
    T.lipschitzL1Action π
        ⟨lipschitzToL1 T.control f, ⟨f, rfl⟩⟩ = T.action f π := by
  apply action_eq_of_lipschitzToL1_eq T π
  exact lipschitzL1Representative_spec T.control _

/-- A norm-preserving Hahn--Banach extension of the coefficient action to all
of `L¹` for the current's chosen control measure. -/
noncomputable def l1CoefficientAction (T : MetricOneCurrent X)
    (π : LipschitzTest X) :
    (X →₁[(T.control : Measure X)] ℝ) →L[ℝ] ℝ :=
  Classical.choose
    (exists_extension_norm_eq (lipschitzL1Subspace T.control)
      (T.lipschitzL1Action π))

private theorem l1CoefficientAction_subspace (T : MetricOneCurrent X)
    (π : LipschitzTest X) (u : lipschitzL1Subspace T.control) :
    T.l1CoefficientAction π u = T.lipschitzL1Action π u :=
  (Classical.choose_spec
    (exists_extension_norm_eq (lipschitzL1Subspace T.control)
      (T.lipschitzL1Action π))).1 u

private theorem norm_l1CoefficientAction_eq (T : MetricOneCurrent X)
    (π : LipschitzTest X) :
    ‖T.l1CoefficientAction π‖ = ‖T.lipschitzL1Action π‖ :=
  (Classical.choose_spec
    (exists_extension_norm_eq (lipschitzL1Subspace T.control)
      (T.lipschitzL1Action π))).2

/-- The `L¹` coefficient action agrees with the original current action on
every Lipschitz coefficient. -/
theorem l1CoefficientAction_lipschitz (T : MetricOneCurrent X)
    (π f : LipschitzTest X) :
    T.l1CoefficientAction π (lipschitzToL1 T.control f) = T.action f π := by
  rw [show lipschitzToL1 T.control f =
      (⟨lipschitzToL1 T.control f, ⟨f, rfl⟩⟩ :
        lipschitzL1Subspace T.control) from rfl,
    l1CoefficientAction_subspace, lipschitzL1Action_lipschitz]

theorem norm_l1CoefficientAction_le (T : MetricOneCurrent X)
    (π : LipschitzTest X) :
    ‖T.l1CoefficientAction π‖ ≤ (π.lipschitzConstant : ℝ) := by
  rw [norm_l1CoefficientAction_eq]
  exact T.norm_lipschitzL1Action_le π

/-- The extension has the original mass bound, with no loss in the control
constant. -/
theorem abs_l1CoefficientAction_le (T : MetricOneCurrent X)
    (π : LipschitzTest X) (u : X →₁[(T.control : Measure X)] ℝ) :
    |T.l1CoefficientAction π u| ≤
      (π.lipschitzConstant : ℝ) * ‖u‖ := by
  calc
    |T.l1CoefficientAction π u| = ‖T.l1CoefficientAction π u‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ‖T.l1CoefficientAction π‖ * ‖u‖ :=
      (T.l1CoefficientAction π).le_opNorm u
    _ ≤ (π.lipschitzConstant : ℝ) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (T.norm_l1CoefficientAction_le π) (norm_nonneg u)

omit [PseudoMetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem memLp_indicator_l1 (μ : Measure X) (A : Set X)
    (hA : MeasurableSet A) (u : X →₁[μ] ℝ) :
    MemLp (A.indicator fun x => u x) 1 μ := by
  exact (Lp.memLp u).indicator hA

/-- Restriction of an `L¹` coefficient to a measurable set, represented in the
same ambient `L¹` space by multiplication with its indicator. -/
noncomputable def l1Restriction (μ : Measure X) (A : Set X)
    (hA : MeasurableSet A) (u : X →₁[μ] ℝ) : X →₁[μ] ℝ :=
  (memLp_indicator_l1 μ A hA u).toLp (A.indicator fun x => u x)

omit [PseudoMetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem l1Restriction_coeFn (μ : Measure X) (A : Set X)
    (hA : MeasurableSet A) (u : X →₁[μ] ℝ) :
    (fun x => l1Restriction μ A hA u x) =ᵐ[μ]
      A.indicator fun x => u x := by
  unfold l1Restriction
  exact MemLp.coeFn_toLp (memLp_indicator_l1 μ A hA u)

omit [PseudoMetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- The norm of a restricted coefficient is exactly its `L¹` mass on the
measurable piece. -/
theorem norm_l1Restriction (μ : Measure X) (A : Set X)
    (hA : MeasurableSet A) (u : X →₁[μ] ℝ) :
    ‖l1Restriction μ A hA u‖ = ∫ x in A, ‖u x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  rw [integral_congr_ae ((l1Restriction_coeFn μ A hA u).mono
    (fun _ hx => congrArg norm hx))]
  simp only [norm_indicator_eq_indicator_norm]
  exact integral_indicator hA

omit [PseudoMetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- Restricting an `L¹` coefficient to a disjoint union is the sum of its
restrictions to the two pieces. -/
theorem l1Restriction_disjoint_union (μ : Measure X) (A B : Set X)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (u : X →₁[μ] ℝ) :
    l1Restriction μ (A ∪ B) (hA.union hB) u =
      l1Restriction μ A hA u + l1Restriction μ B hB u := by
  apply Lp.ext
  filter_upwards [
    l1Restriction_coeFn μ (A ∪ B) (hA.union hB) u,
    l1Restriction_coeFn μ A hA u,
    l1Restriction_coeFn μ B hB u,
    Lp.coeFn_add (l1Restriction μ A hA u) (l1Restriction μ B hB u)]
      with x hUnion hLeft hRight hAdd
  rw [hUnion, hAdd, Pi.add_apply, hLeft, hRight]
  by_cases hxA : x ∈ A
  · have hxB : x ∉ B := fun hx => Set.disjoint_left.1 hAB hxA hx
    simp [hxA, hxB]
  · by_cases hxB : x ∈ B <;> simp [hxA, hxB]

/-- Evaluation of an arbitrary `L¹` coefficient after restriction to a Borel
piece.  This is the weighted form needed for chart restrictions. -/
noncomputable def restrictedCoefficientAction (T : MetricOneCurrent X)
    (π : LipschitzTest X) (u : X →₁[(T.control : Measure X)] ℝ)
    (A : Set X) (hA : MeasurableSet A) : ℝ :=
  T.l1CoefficientAction π
    (l1Restriction (T.control : Measure X) A hA u)

/-- Weighted restriction has the original coordinate Lipschitz factor and
exactly the control mass of the coefficient on the chosen piece. -/
theorem abs_restrictedCoefficientAction_le (T : MetricOneCurrent X)
    (π : LipschitzTest X) (u : X →₁[(T.control : Measure X)] ℝ)
    (A : Set X) (hA : MeasurableSet A) :
    |T.restrictedCoefficientAction π u A hA| ≤
      (π.lipschitzConstant : ℝ) *
        ∫ x in A, ‖u x‖ ∂(T.control : Measure X) := by
  simpa only [restrictedCoefficientAction, norm_l1Restriction] using
    T.abs_l1CoefficientAction_le π
      (l1Restriction (T.control : Measure X) A hA u)

/-- Weighted evaluation splits exactly over two disjoint Borel pieces. -/
theorem restrictedCoefficientAction_disjoint_union (T : MetricOneCurrent X)
    (π : LipschitzTest X) (u : X →₁[(T.control : Measure X)] ℝ)
    (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) :
    T.restrictedCoefficientAction π u (A ∪ B) (hA.union hB) =
      T.restrictedCoefficientAction π u A hA +
        T.restrictedCoefficientAction π u B hB := by
  rw [restrictedCoefficientAction, restrictedCoefficientAction,
    restrictedCoefficientAction, l1Restriction_disjoint_union _ A B hA hB hAB,
    map_add]

/-- Evaluation of the extended coefficient action on the indicator of a
Borel set. -/
noncomputable def borelCoefficientAction (T : MetricOneCurrent X)
    (π : LipschitzTest X) (A : Set X) (hA : MeasurableSet A) : ℝ :=
  T.l1CoefficientAction π
    (indicatorConstLp (μ := (T.control : Measure X)) 1 hA (by finiteness) (1 : ℝ))

/-- A Borel piece costs at most its control measure, with the original
coordinate Lipschitz factor. -/
theorem abs_borelCoefficientAction_le (T : MetricOneCurrent X)
    (π : LipschitzTest X) (A : Set X) (hA : MeasurableSet A) :
    |T.borelCoefficientAction π A hA| ≤
      (π.lipschitzConstant : ℝ) * (T.control : Measure X).real A := by
  have h := T.abs_l1CoefficientAction_le π
    (indicatorConstLp (μ := (T.control : Measure X)) 1 hA (by finiteness) (1 : ℝ))
  rw [norm_indicatorConstLp (p := (1 : ℝ≥0∞)) one_ne_zero ENNReal.one_ne_top] at h
  simpa only [borelCoefficientAction, norm_one, one_mul, ENNReal.toReal_one,
    one_div, inv_one, Real.rpow_one] using h

/-- The extended action splits exactly over two disjoint Borel pieces. -/
theorem borelCoefficientAction_disjoint_union (T : MetricOneCurrent X)
    (π : LipschitzTest X) (A B : Set X) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) :
    T.borelCoefficientAction π (A ∪ B) (hA.union hB) =
      T.borelCoefficientAction π A hA + T.borelCoefficientAction π B hB := by
  rw [borelCoefficientAction, borelCoefficientAction, borelCoefficientAction,
    indicatorConstLp_disjoint_union hA hB (by finiteness) (by finiteness) hAB,
    map_add]

end MetricOneCurrent

end MinMax.MetricCurrent
