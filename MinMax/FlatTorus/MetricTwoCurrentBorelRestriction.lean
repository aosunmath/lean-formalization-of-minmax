import MinMax.FlatTorus.MetricOneCurrentBorelRestriction
import MinMax.FlatTorus.PlanarTopDegreeCurrent
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Borel restriction of metric two-currents

On a compact metric Borel space, the mass estimate extends the coefficient
action of a metric two-current continuously from Lipschitz tests to its control
`L¹` space.  This file first constructs that extension and proves that it
retains bilinearity and simultaneous continuity in the coordinate tests.
-/

namespace MinMax.MetricCurrent

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

namespace MetricTwoCurrent

private theorem integrable_lipschitzTest (μ : FiniteMeasure X)
    (f : LipschitzTest X) : Integrable f (μ : Measure X) := by
  let g : C(X, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  exact (BoundedContinuousFunction.mkOfCompact g).integrable (μ := (μ : Measure X))

private noncomputable def lipschitzL1Representative (μ : FiniteMeasure X)
    (u : MetricOneCurrent.lipschitzL1Subspace μ) : LipschitzTest X :=
  Classical.choose u.property

private theorem lipschitzL1Representative_spec (μ : FiniteMeasure X)
    (u : MetricOneCurrent.lipschitzL1Subspace μ) :
    MetricOneCurrent.lipschitzToL1 μ (lipschitzL1Representative μ u) = u :=
  Classical.choose_spec u.property

private theorem action_eq_of_lipschitzToL1_eq (T : MetricTwoCurrent X)
    (π₁ π₂ f g : LipschitzTest X)
    (hfg : MetricOneCurrent.lipschitzToL1 T.control f =
      MetricOneCurrent.lipschitzToL1 T.control g) :
    T.action f π₁ π₂ = T.action g π₁ π₂ := by
  have hfgAE : f =ᵐ[(T.control : Measure X)] g :=
    (Integrable.toL1_eq_toL1_iff f g (integrable_lipschitzTest T.control f)
      (integrable_lipschitzTest T.control g)).mp hfg
  have hIntegral :
      ∫ x, |(f.add (g.smul (-1))) x| ∂(T.control : Measure X) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hfgAE] with x hx
    simp [hx]
  have hmass := T.mass_le (f.add (g.smul (-1))) π₁ π₂
    (by simpa only [Real.norm_eq_abs] using
      (integrable_lipschitzTest T.control (f.add (g.smul (-1)))).norm)
  rw [T.add_coefficient, T.smul_coefficient, neg_one_mul, hIntegral, mul_zero] at hmass
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hmass (abs_nonneg _)))

/-- The two-current coefficient action on the subspace of `L¹` represented by
Lipschitz functions. -/
noncomputable def lipschitzL1Action (T : MetricTwoCurrent X)
    (π₁ π₂ : LipschitzTest X) :
    MetricOneCurrent.lipschitzL1Subspace T.control →L[ℝ] ℝ := by
  let F : MetricOneCurrent.lipschitzL1Subspace T.control →ₗ[ℝ] ℝ :=
    { toFun := fun u => T.action (lipschitzL1Representative T.control u) π₁ π₂
      map_add' := by
        intro u v
        rw [action_eq_of_lipschitzToL1_eq T π₁ π₂
          (lipschitzL1Representative T.control (u + v))
          ((lipschitzL1Representative T.control u).add
            (lipschitzL1Representative T.control v))]
        · exact T.add_coefficient _ _ π₁ π₂
        · rw [lipschitzL1Representative_spec,
            MetricOneCurrent.lipschitzToL1_add,
            lipschitzL1Representative_spec, lipschitzL1Representative_spec]
          rfl
      map_smul' := by
        intro c u
        rw [action_eq_of_lipschitzToL1_eq T π₁ π₂
          (lipschitzL1Representative T.control (c • u))
          ((lipschitzL1Representative T.control u).smul c)]
        · exact T.smul_coefficient c _ π₁ π₂
        · rw [lipschitzL1Representative_spec,
            MetricOneCurrent.lipschitzToL1_smul,
            lipschitzL1Representative_spec]
          rfl }
  exact F.mkContinuous
    ((π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant) (fun u => by
      change |T.action (lipschitzL1Representative T.control u) π₁ π₂| ≤
        ((π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant) *
          ‖(u : X →₁[(T.control : Measure X)] ℝ)‖
      rw [← lipschitzL1Representative_spec T.control u, L1.norm_eq_integral_norm]
      have hnorm :
          (fun x => ‖MetricOneCurrent.lipschitzToL1 T.control
            (lipschitzL1Representative T.control u) x‖) =ᵐ[(T.control : Measure X)]
            fun x => |lipschitzL1Representative T.control u x| :=
        (Integrable.coeFn_toL1
          (integrable_lipschitzTest T.control
            (lipschitzL1Representative T.control u))).mono (fun x hx => by
              simp only [MetricOneCurrent.lipschitzToL1]
              rw [hx, Real.norm_eq_abs])
      rw [integral_congr_ae hnorm]
      exact T.mass_le (lipschitzL1Representative T.control u) π₁ π₂
        (by simpa only [Real.norm_eq_abs] using
          (integrable_lipschitzTest T.control
            (lipschitzL1Representative T.control u)).norm))

theorem norm_lipschitzL1Action_le (T : MetricTwoCurrent X)
    (π₁ π₂ : LipschitzTest X) :
    ‖T.lipschitzL1Action π₁ π₂‖ ≤
      (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant := by
  unfold lipschitzL1Action
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg π₁.lipschitzConstant.coe_nonneg π₂.lipschitzConstant.coe_nonneg) _

theorem lipschitzL1Action_lipschitz (T : MetricTwoCurrent X)
    (π₁ π₂ f : LipschitzTest X) :
    T.lipschitzL1Action π₁ π₂
        ⟨MetricOneCurrent.lipschitzToL1 T.control f, ⟨f, rfl⟩⟩ =
      T.action f π₁ π₂ := by
  apply action_eq_of_lipschitzToL1_eq T π₁ π₂
  exact lipschitzL1Representative_spec T.control _

/-- A norm-preserving Hahn--Banach extension of a two-current coefficient
action to the full control `L¹` space. -/
noncomputable def l1CoefficientAction (T : MetricTwoCurrent X)
    (π₁ π₂ : LipschitzTest X) :
    (X →₁[(T.control : Measure X)] ℝ) →L[ℝ] ℝ :=
  Classical.choose
    (exists_extension_norm_eq (MetricOneCurrent.lipschitzL1Subspace T.control)
      (T.lipschitzL1Action π₁ π₂))

private theorem l1CoefficientAction_subspace (T : MetricTwoCurrent X)
    (π₁ π₂ : LipschitzTest X)
    (u : MetricOneCurrent.lipschitzL1Subspace T.control) :
    T.l1CoefficientAction π₁ π₂ u = T.lipschitzL1Action π₁ π₂ u :=
  (Classical.choose_spec
    (exists_extension_norm_eq (MetricOneCurrent.lipschitzL1Subspace T.control)
      (T.lipschitzL1Action π₁ π₂))).1 u

private theorem norm_l1CoefficientAction_eq (T : MetricTwoCurrent X)
    (π₁ π₂ : LipschitzTest X) :
    ‖T.l1CoefficientAction π₁ π₂‖ = ‖T.lipschitzL1Action π₁ π₂‖ :=
  (Classical.choose_spec
    (exists_extension_norm_eq (MetricOneCurrent.lipschitzL1Subspace T.control)
      (T.lipschitzL1Action π₁ π₂))).2

/-- The extended coefficient action agrees with the original current on
Lipschitz coefficients. -/
theorem l1CoefficientAction_lipschitz (T : MetricTwoCurrent X)
    (π₁ π₂ f : LipschitzTest X) :
    T.l1CoefficientAction π₁ π₂
        (MetricOneCurrent.lipschitzToL1 T.control f) = T.action f π₁ π₂ := by
  rw [show MetricOneCurrent.lipschitzToL1 T.control f =
      (⟨MetricOneCurrent.lipschitzToL1 T.control f, ⟨f, rfl⟩⟩ :
        MetricOneCurrent.lipschitzL1Subspace T.control) from rfl,
    l1CoefficientAction_subspace, lipschitzL1Action_lipschitz]

theorem norm_l1CoefficientAction_le (T : MetricTwoCurrent X)
    (π₁ π₂ : LipschitzTest X) :
    ‖T.l1CoefficientAction π₁ π₂‖ ≤
      (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant := by
  rw [norm_l1CoefficientAction_eq]
  exact T.norm_lipschitzL1Action_le π₁ π₂

/-- The extension has the original product mass bound with no loss. -/
theorem abs_l1CoefficientAction_le (T : MetricTwoCurrent X)
    (π₁ π₂ : LipschitzTest X)
    (u : X →₁[(T.control : Measure X)] ℝ) :
    |T.l1CoefficientAction π₁ π₂ u| ≤
      (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant * ‖u‖ := by
  calc
    |T.l1CoefficientAction π₁ π₂ u| = ‖T.l1CoefficientAction π₁ π₂ u‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ‖T.l1CoefficientAction π₁ π₂‖ * ‖u‖ :=
      (T.l1CoefficientAction π₁ π₂).le_opNorm u
    _ ≤ ((π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (T.norm_l1CoefficientAction_le π₁ π₂) (norm_nonneg u)

private theorem lipschitzToL1_eq_toLp (μ : FiniteMeasure X)
    (f : LipschitzTest X) :
    MetricOneCurrent.lipschitzToL1 μ f =
      ContinuousMap.toLp 1 (μ : Measure X) ℝ ⟨f, f.lipschitzWith.continuous⟩ := by
  apply Lp.ext
  exact (Integrable.coeFn_toL1 (integrable_lipschitzTest μ f)).trans
    (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (μ : Measure X)
      (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ))).symm

/-- On a compact metric space, agreement on Lipschitz coefficients uniquely
determines a continuous extension to the control `L¹` space. -/
theorem l1CoefficientAction_unique (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular] (π₁ π₂ : LipschitzTest X)
    (F : (X →₁[(T.control : Measure X)] ℝ) →L[ℝ] ℝ)
    (hF : ∀ f : LipschitzTest X,
      F (MetricOneCurrent.lipschitzToL1 T.control f) = T.action f π₁ π₂) :
    F = T.l1CoefficientAction π₁ π₂ := by
  apply coefficientFunctional_ext (T.control : Measure X)
  intro f
  rw [← lipschitzToL1_eq_toLp, hF, T.l1CoefficientAction_lipschitz]

theorem l1CoefficientAction_add_first (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular] (π₁ ρ₁ π₂ : LipschitzTest X) :
    T.l1CoefficientAction (π₁.add ρ₁) π₂ =
      T.l1CoefficientAction π₁ π₂ + T.l1CoefficientAction ρ₁ π₂ := by
  symm
  apply T.l1CoefficientAction_unique
  intro f
  simp only [add_apply, T.l1CoefficientAction_lipschitz, T.add_first]

theorem l1CoefficientAction_smul_first (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular] (c : ℝ)
    (π₁ π₂ : LipschitzTest X) :
    T.l1CoefficientAction (π₁.smul c) π₂ = c • T.l1CoefficientAction π₁ π₂ := by
  symm
  apply T.l1CoefficientAction_unique
  intro f
  simp only [smul_apply, T.l1CoefficientAction_lipschitz, T.smul_first, smul_eq_mul]

theorem l1CoefficientAction_add_second (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular] (π₁ π₂ ρ₂ : LipschitzTest X) :
    T.l1CoefficientAction π₁ (π₂.add ρ₂) =
      T.l1CoefficientAction π₁ π₂ + T.l1CoefficientAction π₁ ρ₂ := by
  symm
  apply T.l1CoefficientAction_unique
  intro f
  simp only [add_apply, T.l1CoefficientAction_lipschitz, T.add_second]

theorem l1CoefficientAction_smul_second (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular] (c : ℝ)
    (π₁ π₂ : LipschitzTest X) :
    T.l1CoefficientAction π₁ (π₂.smul c) = c • T.l1CoefficientAction π₁ π₂ := by
  symm
  apply T.l1CoefficientAction_unique
  intro f
  simp only [smul_apply, T.l1CoefficientAction_lipschitz, T.smul_second, smul_eq_mul]

/-- The `L¹` coefficient extension retains simultaneous coordinate
continuity under common Lipschitz bounds. -/
theorem tendsto_l1CoefficientAction (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular]
    (u : X →₁[(T.control : Measure X)] ℝ)
    (π₁s π₂s : ℕ → LipschitzTest X) (π₁ π₂ : LipschitzTest X)
    (K₁ K₂ : ℝ≥0)
    (hK₁ : ∀ n, (π₁s n).lipschitzConstant ≤ K₁)
    (hK₂ : ∀ n, (π₂s n).lipschitzConstant ≤ K₂)
    (hπ₁ : ∀ x, Tendsto (fun n => π₁s n x) atTop (𝓝 (π₁ x)))
    (hπ₂ : ∀ x, Tendsto (fun n => π₂s n x) atTop (𝓝 (π₂ x))) :
    Tendsto (fun n => T.l1CoefficientAction (π₁s n) (π₂s n) u) atTop
      (𝓝 (T.l1CoefficientAction π₁ π₂ u)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let M := (K₁ : ℝ) * K₂ +
    (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant + 1
  have hM : 0 < M := by
    dsimp [M]
    positivity
  let δ := ε / (4 * M)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨f, hNear⟩ :=
    (denseRange_lipschitzTest_toLp (T.control : Measure X)).mem_nhds
      (Metric.ball_mem_nhds u hδ)
  let a := MetricOneCurrent.lipschitzToL1 T.control f
  have hClose : ‖u - a‖ < δ := by
    change ContinuousMap.toLp 1 (T.control : Measure X) ℝ
      (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ)) ∈ Metric.ball u δ at hNear
    rw [← lipschitzToL1_eq_toLp] at hNear
    simpa only [a, Metric.mem_ball, dist_comm, dist_eq_norm] using hNear
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (T.coordinate_continuous f π₁s π₂s π₁ π₂ K₁ K₂ hK₁ hK₂ hπ₁ hπ₂)
      (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hControl (ρ₁ ρ₂ : LipschitzTest X)
      (hρ : (ρ₁.lipschitzConstant : ℝ) * ρ₂.lipschitzConstant ≤ M) :
      dist (T.l1CoefficientAction ρ₁ ρ₂ u)
          (T.l1CoefficientAction ρ₁ ρ₂ a) < M * δ := by
    rw [Real.dist_eq, ← map_sub]
    exact (T.abs_l1CoefficientAction_le ρ₁ ρ₂ (u - a)).trans_lt
      ((mul_le_mul_of_nonneg_right hρ (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hClose hM))
  have hSeq :
      ((π₁s n).lipschitzConstant : ℝ) * (π₂s n).lipschitzConstant ≤ M := by
    have h₁ : ((π₁s n).lipschitzConstant : ℝ) ≤ K₁ := by
      exact_mod_cast hK₁ n
    have h₂ : ((π₂s n).lipschitzConstant : ℝ) ≤ K₂ := by
      exact_mod_cast hK₂ n
    have hprod : ((π₁s n).lipschitzConstant : ℝ) * (π₂s n).lipschitzConstant ≤
        (K₁ : ℝ) * K₂ :=
      mul_le_mul h₁ h₂ (π₂s n).lipschitzConstant.coe_nonneg K₁.coe_nonneg
    dsimp [M]
    nlinarith [π₁.lipschitzConstant.coe_nonneg, π₂.lipschitzConstant.coe_nonneg]
  have hLim :
      (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant ≤ M := by
    dsimp [M]
    nlinarith [K₁.coe_nonneg, K₂.coe_nonneg]
  have hMiddle :
      dist (T.l1CoefficientAction (π₁s n) (π₂s n) a)
        (T.l1CoefficientAction π₁ π₂ a) < ε / 2 := by
    simpa only [a, T.l1CoefficientAction_lipschitz] using hN n hn
  calc
    dist (T.l1CoefficientAction (π₁s n) (π₂s n) u)
        (T.l1CoefficientAction π₁ π₂ u) ≤
      dist (T.l1CoefficientAction (π₁s n) (π₂s n) u)
          (T.l1CoefficientAction (π₁s n) (π₂s n) a) +
      dist (T.l1CoefficientAction (π₁s n) (π₂s n) a)
          (T.l1CoefficientAction π₁ π₂ a) +
      dist (T.l1CoefficientAction π₁ π₂ a)
          (T.l1CoefficientAction π₁ π₂ u) := dist_triangle4 _ _ _ _
    _ < M * δ + ε / 2 + M * δ := by
      have hLast := hControl π₁ π₂ hLim
      rw [dist_comm] at hLast
      exact add_lt_add (add_lt_add (hControl _ _ hSeq) hMiddle) hLast
    _ = ε := by
      dsimp only [δ]
      field_simp [hM.ne']
      ring

/-- Multiplication by a fixed Lipschitz coefficient on the control `L¹`
space. -/
private noncomputable def l1Multiplier (μ : FiniteMeasure X)
    (f : LipschitzTest X) :
    (X →₁[(μ : Measure X)] ℝ) →L[ℝ] (X →₁[(μ : Measure X)] ℝ) :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL (μ : Measure X) ∞ 1 1)
    (ContinuousMap.toLp ∞ (μ : Measure X) ℝ
      ⟨f, f.lipschitzWith.continuous⟩)

private theorem l1Multiplier_coeFn (μ : FiniteMeasure X)
    (f : LipschitzTest X) (u : X →₁[(μ : Measure X)] ℝ) :
    (fun x => l1Multiplier μ f u x) =ᵐ[(μ : Measure X)]
      fun x => f x * u x := by
  let fTop : Lp ℝ ∞ (μ : Measure X) :=
    ContinuousMap.toLp ∞ (μ : Measure X) ℝ ⟨f, f.lipschitzWith.continuous⟩
  have hHolder := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
    (r := (1 : ℝ≥0∞)) fTop u
  have hTop := ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ)
    (μ : Measure X) (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ))
  filter_upwards [hHolder, hTop] with x hx hfx
  change fTop x = f x at hfx
  rw [show l1Multiplier μ f u =
      (ContinuousLinearMap.mul ℝ ℝ).holder 1 fTop u by
        exact ContinuousLinearMap.holderL_apply_apply _ _ _ _ _ _ _, hx, hfx]
  rfl

private theorem l1Multiplier_lipschitz (μ : FiniteMeasure X)
    (f g : LipschitzTest X) :
    l1Multiplier μ f (MetricOneCurrent.lipschitzToL1 μ g) =
      MetricOneCurrent.lipschitzToL1 μ (f.mul g) := by
  apply Lp.ext
  filter_upwards [l1Multiplier_coeFn μ f
      (MetricOneCurrent.lipschitzToL1 μ g),
    Integrable.coeFn_toL1 (integrable_lipschitzTest μ g),
    Integrable.coeFn_toL1 (integrable_lipschitzTest μ (f.mul g))]
      with x hMul hg hfg
  change MetricOneCurrent.lipschitzToL1 μ g x = g x at hg
  change MetricOneCurrent.lipschitzToL1 μ (f.mul g) x = (f.mul g) x at hfg
  rw [hMul, hg, hfg]
  rfl

private theorem l1Multiplier_indicator (μ : FiniteMeasure X)
    (f : LipschitzTest X) (A : Set X) (hA : MeasurableSet A) :
    l1Multiplier μ f
        (indicatorConstLp (μ := (μ : Measure X)) 1 hA (by finiteness) (1 : ℝ)) =
      MetricOneCurrent.l1Restriction (μ : Measure X) A hA
        (MetricOneCurrent.lipschitzToL1 μ f) := by
  apply Lp.ext
  filter_upwards [l1Multiplier_coeFn μ f
      (indicatorConstLp (μ := (μ : Measure X)) 1 hA (by finiteness) (1 : ℝ)),
    indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := (μ : Measure X))
      (hs := hA) (hμs := by finiteness) (c := (1 : ℝ)),
    MetricOneCurrent.l1Restriction_coeFn (μ : Measure X) A hA
      (MetricOneCurrent.lipschitzToL1 μ f),
    Integrable.coeFn_toL1 (integrable_lipschitzTest μ f)]
      with x hMul hOne hRestrict hf
  change MetricOneCurrent.lipschitzToL1 μ f x = f x at hf
  rw [hMul, hOne, hRestrict]
  by_cases hx : x ∈ A <;> simp [hx, hf]

/-- Evaluation of an arbitrary `L¹` coefficient after restriction to a Borel
piece. -/
noncomputable def restrictedCoefficientAction (T : MetricTwoCurrent X)
    (π₁ π₂ : LipschitzTest X)
    (u : X →₁[(T.control : Measure X)] ℝ)
    (A : Set X) (hA : MeasurableSet A) : ℝ :=
  T.l1CoefficientAction π₁ π₂
    (MetricOneCurrent.l1Restriction (T.control : Measure X) A hA u)

/-- The weighted action has the sharp product Lipschitz bound and exactly the
coefficient mass on the Borel piece. -/
theorem abs_restrictedCoefficientAction_le (T : MetricTwoCurrent X)
    (π₁ π₂ : LipschitzTest X)
    (u : X →₁[(T.control : Measure X)] ℝ)
    (A : Set X) (hA : MeasurableSet A) :
    |T.restrictedCoefficientAction π₁ π₂ u A hA| ≤
      (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant *
        ∫ x in A, ‖u x‖ ∂(T.control : Measure X) := by
  simpa only [restrictedCoefficientAction, MetricOneCurrent.norm_l1Restriction] using
    T.abs_l1CoefficientAction_le π₁ π₂
      (MetricOneCurrent.l1Restriction (T.control : Measure X) A hA u)

/-- A continuous functional on `L¹` gives a signed measure by evaluation on
measurable-set indicators. -/
private noncomputable def l1FunctionalMeasure (μ : FiniteMeasure X)
    (F : (X →₁[(μ : Measure X)] ℝ) →L[ℝ] ℝ) : SignedMeasure X := by
  classical
  let m (S : Set X) : ℝ := if hS : MeasurableSet S then
    F (indicatorConstLp (μ := (μ : Measure X)) 1 hS (by finiteness) (1 : ℝ)) else 0
  refine VectorMeasure.of_additive_of_le_measure
    (μ := ‖F‖₊ • (μ : Measure X)) m ?_ ?_ ?_
  · intro S
    by_cases hS : MeasurableSet S
    · simp only [m, dite_eq_left hS, Measure.smul_apply, ENNReal.smul_def,
        smul_eq_mul]
      apply (ENNReal.toReal_le_toReal (by simp)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))).mp
      rw [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.coe_toReal]
      have hOp := F.le_opNorm
        (indicatorConstLp (μ := (μ : Measure X)) 1 hS (by finiteness) (1 : ℝ))
      rw [norm_indicatorConstLp (p := (1 : ℝ≥0∞)) one_ne_zero ENNReal.one_ne_top]
        at hOp
      simpa only [norm_one, one_mul, ENNReal.toReal_one, one_div, inv_one,
        Real.rpow_one, coe_nnnorm, Real.norm_eq_abs, Measure.real_def] using hOp
    · simp only [m, dite_eq_right hS, enorm_zero, zero_le]
  · intro S U hS hU hDis
    simp only [m, dite_eq_left hS, dite_eq_left hU, dite_eq_left (hS.union hU)]
    rw [indicatorConstLp_disjoint_union hS hU (by finiteness) (by finiteness)
      hDis, map_add]
  · intro S hS
    exact dite_eq_right hS

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem l1FunctionalMeasure_apply (μ : FiniteMeasure X)
    (F : (X →₁[(μ : Measure X)] ℝ) →L[ℝ] ℝ)
    (S : Set X) (hS : MeasurableSet S) :
    l1FunctionalMeasure μ F S =
      F (indicatorConstLp (μ := (μ : Measure X)) 1 hS (by finiteness) (1 : ℝ)) := by
  classical
  change (if h : MeasurableSet S then
    F (indicatorConstLp (μ := (μ : Measure X)) 1 h (by finiteness) (1 : ℝ)) else 0) = _
  exact dite_eq_left hS

/-- For fixed tests, Borel restriction of the original Lipschitz coefficient
is a signed measure. -/
noncomputable def restrictedCoefficientMeasure (T : MetricTwoCurrent X)
    (π₁ π₂ f : LipschitzTest X) : SignedMeasure X :=
  l1FunctionalMeasure T.control
    ((T.l1CoefficientAction π₁ π₂).comp (l1Multiplier T.control f))

@[simp] theorem restrictedCoefficientMeasure_apply (T : MetricTwoCurrent X)
    (π₁ π₂ f : LipschitzTest X) (S : Set X) (hS : MeasurableSet S) :
    T.restrictedCoefficientMeasure π₁ π₂ f S =
      T.restrictedCoefficientAction π₁ π₂
        (MetricOneCurrent.lipschitzToL1 T.control f) S hS := by
  rw [restrictedCoefficientMeasure, l1FunctionalMeasure_apply,
    ContinuousLinearMap.comp_apply, l1Multiplier_indicator]
  rfl

/-- Borel weighting preserves first-coordinate locality. -/
theorem restrictedCoefficientAction_eq_zero_of_locally_constant_first
    (T : MetricTwoCurrent X) [(T.control : Measure X).WeaklyRegular]
    (A : Set X) (hA : MeasurableSet A) (f π₁ π₂ : LipschitzTest X) (c : ℝ)
    (U : Set X) (hU : IsOpen U) (hπ : ∀ x ∈ U, π₁ x = c)
    (hf : ∀ x, f x ≠ 0 → x ∈ U) :
    T.restrictedCoefficientAction π₁ π₂
      (MetricOneCurrent.lipschitzToL1 T.control f) A hA = 0 := by
  let M := l1Multiplier T.control f
  have hFunctional : (T.l1CoefficientAction π₁ π₂).comp M = 0 := by
    apply coefficientFunctional_ext (T.control : Measure X)
    intro g
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    dsimp only [M]
    rw [← lipschitzToL1_eq_toLp, l1Multiplier_lipschitz,
      T.l1CoefficientAction_lipschitz]
    apply T.locality_first (f.mul g) π₁ π₂ c U hU hπ
    intro x hx
    exact hf x (fun hfx => hx (by simp [hfx]))
  have hEval := DFunLike.congr_fun hFunctional
    (indicatorConstLp (μ := (T.control : Measure X)) 1 hA (by finiteness) (1 : ℝ))
  rw [ContinuousLinearMap.comp_apply] at hEval
  dsimp only [M] at hEval
  rw [l1Multiplier_indicator] at hEval
  simpa only [restrictedCoefficientAction, zero_apply] using hEval

/-- Borel weighting preserves second-coordinate locality. -/
theorem restrictedCoefficientAction_eq_zero_of_locally_constant_second
    (T : MetricTwoCurrent X) [(T.control : Measure X).WeaklyRegular]
    (A : Set X) (hA : MeasurableSet A) (f π₁ π₂ : LipschitzTest X) (c : ℝ)
    (U : Set X) (hU : IsOpen U) (hπ : ∀ x ∈ U, π₂ x = c)
    (hf : ∀ x, f x ≠ 0 → x ∈ U) :
    T.restrictedCoefficientAction π₁ π₂
      (MetricOneCurrent.lipschitzToL1 T.control f) A hA = 0 := by
  let M := l1Multiplier T.control f
  have hFunctional : (T.l1CoefficientAction π₁ π₂).comp M = 0 := by
    apply coefficientFunctional_ext (T.control : Measure X)
    intro g
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    dsimp only [M]
    rw [← lipschitzToL1_eq_toLp, l1Multiplier_lipschitz,
      T.l1CoefficientAction_lipschitz]
    apply T.locality_second (f.mul g) π₁ π₂ c U hU hπ
    intro x hx
    exact hf x (fun hfx => hx (by simp [hfx]))
  have hEval := DFunLike.congr_fun hFunctional
    (indicatorConstLp (μ := (T.control : Measure X)) 1 hA (by finiteness) (1 : ℝ))
  rw [ContinuousLinearMap.comp_apply] at hEval
  dsimp only [M] at hEval
  rw [l1Multiplier_indicator] at hEval
  simpa only [restrictedCoefficientAction, zero_apply] using hEval

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem l1Restriction_add (μ : Measure X) (A : Set X)
    (hA : MeasurableSet A) (u v : X →₁[μ] ℝ) :
    MetricOneCurrent.l1Restriction μ A hA (u + v) =
      MetricOneCurrent.l1Restriction μ A hA u +
        MetricOneCurrent.l1Restriction μ A hA v := by
  apply Lp.ext
  filter_upwards [MetricOneCurrent.l1Restriction_coeFn μ A hA (u + v),
    MetricOneCurrent.l1Restriction_coeFn μ A hA u,
    MetricOneCurrent.l1Restriction_coeFn μ A hA v, Lp.coeFn_add u v,
    Lp.coeFn_add (MetricOneCurrent.l1Restriction μ A hA u)
      (MetricOneCurrent.l1Restriction μ A hA v)]
      with x hRestrict hU hV hAdd hResult
  rw [hRestrict, hResult, Pi.add_apply, hU, hV]
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx]
    simpa only [Pi.add_apply] using hAdd
  · simp [hx]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem l1Restriction_smul (μ : Measure X) (A : Set X)
    (hA : MeasurableSet A) (c : ℝ) (u : X →₁[μ] ℝ) :
    MetricOneCurrent.l1Restriction μ A hA (c • u) =
      c • MetricOneCurrent.l1Restriction μ A hA u := by
  apply Lp.ext
  filter_upwards [MetricOneCurrent.l1Restriction_coeFn μ A hA (c • u),
    MetricOneCurrent.l1Restriction_coeFn μ A hA u, Lp.coeFn_smul c u,
    Lp.coeFn_smul c (MetricOneCurrent.l1Restriction μ A hA u)]
      with x hRestrict hU hSmul hResult
  rw [hRestrict, hResult, Pi.smul_apply, hU]
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx]
    simpa only [Pi.smul_apply] using hSmul
  · simp [hx]

/-- Restriction of a metric two-current to a Borel set.  Its control is
exactly the restriction of the original finite control measure. -/
noncomputable def restrictBorel (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular]
    (A : Set X) (hA : MeasurableSet A) : MetricTwoCurrent X where
  action f π₁ π₂ := T.restrictedCoefficientAction π₁ π₂
    (MetricOneCurrent.lipschitzToL1 T.control f) A hA
  control := T.control.restrict A
  add_coefficient := by
    intro f g π₁ π₂
    simp only [restrictedCoefficientAction, MetricOneCurrent.lipschitzToL1_add,
      l1Restriction_add, map_add]
  smul_coefficient := by
    intro c f π₁ π₂
    simp only [restrictedCoefficientAction, MetricOneCurrent.lipschitzToL1_smul,
      l1Restriction_smul, map_smul, smul_eq_mul]
  add_first := by
    intro f π₁ ρ₁ π₂
    simp only [restrictedCoefficientAction, T.l1CoefficientAction_add_first,
      add_apply]
  smul_first := by
    intro c f π₁ π₂
    simp only [restrictedCoefficientAction, T.l1CoefficientAction_smul_first,
      smul_apply, smul_eq_mul]
  add_second := by
    intro f π₁ π₂ ρ₂
    simp only [restrictedCoefficientAction, T.l1CoefficientAction_add_second,
      add_apply]
  smul_second := by
    intro c f π₁ π₂
    simp only [restrictedCoefficientAction, T.l1CoefficientAction_smul_second,
      smul_apply, smul_eq_mul]
  locality_first := by
    intro f π₁ π₂ c U hU hπ hf
    exact T.restrictedCoefficientAction_eq_zero_of_locally_constant_first
      A hA f π₁ π₂ c U hU hπ hf
  locality_second := by
    intro f π₁ π₂ c U hU hπ hf
    exact T.restrictedCoefficientAction_eq_zero_of_locally_constant_second
      A hA f π₁ π₂ c U hU hπ hf
  coordinate_continuous := by
    intro f π₁s π₂s π₁ π₂ K₁ K₂ hK₁ hK₂ hπ₁ hπ₂
    exact T.tendsto_l1CoefficientAction
      (MetricOneCurrent.l1Restriction (T.control : Measure X) A hA
        (MetricOneCurrent.lipschitzToL1 T.control f))
      π₁s π₂s π₁ π₂ K₁ K₂ hK₁ hK₂ hπ₁ hπ₂
  mass_le := by
    intro f π₁ π₂ _
    have hBound := T.abs_restrictedCoefficientAction_le π₁ π₂
      (MetricOneCurrent.lipschitzToL1 T.control f) A hA
    rw [FiniteMeasure.restrict_measure_eq]
    refine hBound.trans_eq
      (congrArg (((π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant) * ·) ?_)
    apply integral_congr_ae
    have hCoe := Integrable.coeFn_toL1 (integrable_lipschitzTest T.control f)
    filter_upwards [hCoe.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    change MetricOneCurrent.lipschitzToL1 T.control f x = f x at hx
    rw [hx, Real.norm_eq_abs]

@[simp] theorem restrictBorel_control (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular]
    (A : Set X) (hA : MeasurableSet A) :
    (T.restrictBorel A hA).control = T.control.restrict A := rfl

@[simp] theorem restrictBorel_action (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular]
    (A : Set X) (hA : MeasurableSet A)
    (f π₁ π₂ : LipschitzTest X) :
    (T.restrictBorel A hA).action f π₁ π₂ =
      T.restrictedCoefficientAction π₁ π₂
        (MetricOneCurrent.lipschitzToL1 T.control f) A hA := rfl

/-- The actions of restrictions to pairwise disjoint Borel pieces sum to the
action of the restriction to their union. -/
theorem hasSum_restrictBorel_action_iUnion {ι : Type*} [Countable ι] (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular]
    (π₁ π₂ f : LipschitzTest X) (S : ι → Set X)
    (hS : ∀ n, MeasurableSet (S n)) (hDis : Pairwise (Disjoint on S)) :
    HasSum (fun n => (T.restrictBorel (S n) (hS n)).action f π₁ π₂)
      ((T.restrictBorel (⋃ n, S n) (MeasurableSet.iUnion hS)).action f π₁ π₂) := by
  simpa only [restrictBorel_action,
    T.restrictedCoefficientMeasure_apply π₁ π₂ f _ (hS _),
    T.restrictedCoefficientMeasure_apply π₁ π₂ f _ (MeasurableSet.iUnion hS)] using
      (T.restrictedCoefficientMeasure π₁ π₂ f).hasSum_of_disjoint_iUnion hS hDis

/-- Simultaneous coordinate continuity for a Borel restriction, stated as a
standalone API theorem. -/
theorem restrictBorel_coordinate_continuous (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular]
    (A : Set X) (hA : MeasurableSet A) (f : LipschitzTest X)
    (π₁s π₂s : ℕ → LipschitzTest X) (π₁ π₂ : LipschitzTest X)
    (K₁ K₂ : ℝ≥0)
    (hK₁ : ∀ n, (π₁s n).lipschitzConstant ≤ K₁)
    (hK₂ : ∀ n, (π₂s n).lipschitzConstant ≤ K₂)
    (hπ₁ : ∀ x, Tendsto (fun n => π₁s n x) atTop (𝓝 (π₁ x)))
    (hπ₂ : ∀ x, Tendsto (fun n => π₂s n x) atTop (𝓝 (π₂ x))) :
    Tendsto (fun n => (T.restrictBorel A hA).action f (π₁s n) (π₂s n)) atTop
      (𝓝 ((T.restrictBorel A hA).action f π₁ π₂)) :=
  (T.restrictBorel A hA).coordinate_continuous
    f π₁s π₂s π₁ π₂ K₁ K₂ hK₁ hK₂ hπ₁ hπ₂

/-- Coordinates agreeing on an open neighbourhood of the nonzero coefficient
set may be changed simultaneously after Borel restriction. -/
theorem restrictBorel_action_eq_of_coordinates_eqOn (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular]
    (A : Set X) (hA : MeasurableSet A)
    (f π₁ ρ₁ π₂ ρ₂ : LipschitzTest X) (U : Set X) (hU : IsOpen U)
    (hπ₁ : EqOn π₁ ρ₁ U) (hπ₂ : EqOn π₂ ρ₂ U)
    (hf : ∀ x, f x ≠ 0 → x ∈ U) :
    (T.restrictBorel A hA).action f π₁ π₂ =
      (T.restrictBorel A hA).action f ρ₁ ρ₂ := by
  rw [(T.restrictBorel A hA).action_eq_of_first_eqOn f π₁ ρ₁ π₂ hU hπ₁ hf,
    (T.restrictBorel A hA).action_eq_of_second_eqOn f ρ₁ π₂ ρ₂ hU hπ₂ hf]

end MetricTwoCurrent

end MinMax.MetricCurrent
