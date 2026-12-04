import MinMax.FlatTorus.QuotientRelativeMetricCurrentContinuity

/-! # Recovery of metric-current tests across isometric charts -/

namespace MinMax.MetricCurrent

open MeasureTheory Set
open scoped NNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable [MeasurableSpace X]

/-- A current only depends on the almost-everywhere coefficient for its
controlling measure. -/
theorem MetricOneCurrent.action_eq_of_ae_coefficient (T : MetricOneCurrent X)
    {f g : LipschitzTest X} (h : f =ᵐ[(T.control : Measure X)] g) (π : LipschitzTest X) :
    T.action f π = T.action g π := by
  have hInt : (∫ x, |(f.add (g.smul (-1))) x| ∂(T.control : Measure X)) = 0 := by
    rw [← integral_zero X ℝ]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    change |f x + -1 * g x| = 0
    simp [hx]
  have hZero := T.mass_le (f.add (g.smul (-1))) π
  rw [hInt, mul_zero, T.add_left, T.smul_left, neg_one_mul, ← sub_eq_add_neg,
    abs_nonpos_iff, sub_eq_zero] at hZero
  exact hZero

/-- The coordinate of a metric test can be replaced by a coordinate agreeing
on an open neighborhood of the coefficient's nonzero set. -/
theorem MetricOneCurrent.action_eq_of_eqOn_open_coordinate (T : MetricOneCurrent X)
    (f : LipschitzTest X) {π ρ : LipschitzTest X} {U : Set X} (hU : IsOpen U)
    (hf : ∀ x, f x ≠ 0 → x ∈ U) (h : EqOn π ρ U) :
    T.action f π = T.action f ρ := by
  have hZero := T.locality f (π.add (ρ.smul (-1))) 0 U hU
    (fun x hx => by change π x + -1 * ρ x = 0; simp [h hx]) hf
  rw [T.add_right, T.smul_right, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at hZero
  exact hZero

omit [MeasurableSpace X] in
/-- A real Lipschitz test on an isometric sheet extends to the target with
the same Lipschitz bound. -/
theorem LipschitzTest.exists_lipschitzExtension_along_isometry {φ : X → Y} {U : Set X}
    (hIso : Isometry (fun x : U => φ x.val)) (f : LipschitzTest X) :
    ∃ g : LipschitzTest Y,
      g.lipschitzConstant = f.lipschitzConstant ∧ ∀ x ∈ U, g (φ x) = f x := by
  classical
  let D := φ '' U
  have hPre (y : D) : ∃ x : U, φ x.val = y.val := by
    obtain ⟨x, hx, he⟩ := y.property
    exact ⟨⟨x, hx⟩, he⟩
  let inv (y : D) : U := (hPre y).choose
  have hInv (y : D) : φ (inv y).val = y.val := (hPre y).choose_spec
  let F (y : Y) : ℝ := if h : y ∈ D then f (inv ⟨y, h⟩).val else 0
  have hF : LipschitzOnWith f.lipschitzConstant F D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    simp only [F, dite_eq_left hy, dite_eq_left hz]
    have hDist := hIso.dist_eq (inv ⟨y, hy⟩) (inv ⟨z, hz⟩)
    change dist (φ (inv ⟨y, hy⟩).val) (φ (inv ⟨z, hz⟩).val) =
      dist (inv ⟨y, hy⟩).val (inv ⟨z, hz⟩).val at hDist
    rw [hInv, hInv] at hDist
    rw [hDist]
    exact f.lipschitzWith.dist_le_mul _ _
  obtain ⟨g, hg, he⟩ := hF.extend_real
  refine ⟨⟨g, f.lipschitzConstant, hg⟩, rfl, ?_⟩
  intro x hx
  have hy : φ x ∈ D := mem_image_of_mem φ hx
  have hEq : inv ⟨φ x, hy⟩ = ⟨x, hx⟩ := hIso.injective (hInv ⟨φ x, hy⟩)
  change g (φ x) = f x
  rw [← he hy]
  simp only [F, dite_eq_left hy, hEq]

/-- Tests which agree across a chart give equal actions whenever the current's
control is concentrated in the chart and the source coefficient is zero off it. -/
theorem MetricOneCurrent.pushforward_action_eq_of_eqOn
    [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (T : MetricOneCurrent X) {φ : X → Y} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {U : Set X} (hU : IsOpen U) (hControl : ∀ᵐ x ∂(T.control : Measure X), x ∈ U)
    (f π : LipschitzTest X) (g ρ : LipschitzTest Y) (hf : ∀ x, f x ≠ 0 → x ∈ U)
    (hg : ∀ x ∈ U, g (φ x) = f x) (hρ : ∀ x ∈ U, ρ (φ x) = π x) :
    (T.pushforward φ hφ).action g ρ = T.action f π := by
  change T.action (g.comp φ hφ) (ρ.comp φ hφ) = T.action f π
  rw [T.action_eq_of_ae_coefficient (hControl.mono fun x hx => hg x hx)]
  exact T.action_eq_of_eqOn_open_coordinate f hU hf fun x hx => hρ x hx

/-- On an open isometric chart containing the controlling measure, every
source test localized in the chart can be recovered from the pushforward. -/
theorem MetricOneCurrent.exists_pushforward_test_of_isometryOn
    [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (T : MetricOneCurrent X) {φ : X → Y} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {U : Set X} (hU : IsOpen U) (hIso : Isometry (fun x : U => φ x.val))
    (hControl : ∀ᵐ x ∂(T.control : Measure X), x ∈ U) (f π : LipschitzTest X)
    (hf : ∀ x, f x ≠ 0 → x ∈ U) :
    ∃ g ρ : LipschitzTest Y,
      g.lipschitzConstant = f.lipschitzConstant ∧ ρ.lipschitzConstant = π.lipschitzConstant ∧
      (T.pushforward φ hφ).action g ρ = T.action f π := by
  obtain ⟨g, hg, hgU⟩ := f.exists_lipschitzExtension_along_isometry hIso
  obtain ⟨ρ, hρ, hρU⟩ := π.exists_lipschitzExtension_along_isometry hIso
  exact ⟨g, ρ, hg, hρ, T.pushforward_action_eq_of_eqOn hφ hU hControl f π g ρ hf hgU hρU⟩

omit [MeasurableSpace X] in
/-- A chart coefficient extends by zero on the relative set whenever its
values satisfy a Lipschitz bound across the gap to that set. -/
theorem LipschitzTest.exists_relativeExtension_along_isometry {φ : X → Y}
    {U : Set X} {M : Set Y} (hIso : Isometry (fun x : U => φ x.val))
    (hDisjoint : Disjoint (φ '' U) M) (f : LipschitzTest X) {L : ℝ≥0}
    (hCross : ∀ x ∈ U, ∀ y ∈ M, |f x| ≤ (L : ℝ) * dist (φ x) y) :
    ∃ g : LipschitzTest Y, (∀ y ∈ M, g y = 0) ∧ ∀ x ∈ U, g (φ x) = f x := by
  classical
  obtain ⟨F, hFLip, hF⟩ := f.exists_lipschitzExtension_along_isometry hIso
  let D := φ '' U
  let K := max f.lipschitzConstant L
  let g (y : Y) := if y ∈ D then F y else 0
  have hLip : LipschitzOnWith K g (D ∪ M) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hOutside (w : Y) (hw : w ∈ M) : w ∉ D := fun h => Set.disjoint_left.mp hDisjoint h hw
    have hBridge (w t : Y) (hw : w ∈ D) (ht : t ∈ M) : dist (g w) (g t) ≤ (K : ℝ) * dist w t := by
      obtain ⟨x, hx, rfl⟩ := hw
      have hxD : φ x ∈ D := mem_image_of_mem φ hx
      rw [show g (φ x) = F (φ x) from ite_eq_left hxD, show g t = 0 from ite_eq_right (hOutside t ht),
        hF x hx, Real.dist_eq, sub_zero]
      exact (hCross x hx t ht).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right f.lipschitzConstant L) dist_nonneg)
    rcases hy with hy | hy <;> rcases hz with hz | hz
    · simp only [g, ite_eq_left hy, ite_eq_left hz]
      exact (F.lipschitzWith.weaken (hFLip ▸ le_max_left f.lipschitzConstant L)).dist_le_mul _ _
    · exact hBridge y z hy hz
    · simpa only [dist_comm] using hBridge z y hz hy
    · simp only [g, ite_eq_right (hOutside y hy), ite_eq_right (hOutside z hz), dist_self]
      positivity
  obtain ⟨H, hHLip, hH⟩ := hLip.extend_real
  refine ⟨⟨H, K, hHLip⟩, ?_, ?_⟩
  · intro y hy
    change H y = 0
    rw [← hH (Or.inr hy), show g y = 0 from ite_eq_right (fun h => Set.disjoint_left.mp hDisjoint h hy)]
  · intro x hx
    have h : φ x ∈ D := mem_image_of_mem φ hx
    change H (φ x) = f x
    rw [← hH (Or.inl h), show g (φ x) = F (φ x) from ite_eq_left h, hF x hx]

/-- A current supported in an isometric chart is tested by mirror-zero
coefficients after projection, provided the source coefficient can be
extended by zero on the mirror. -/
theorem MetricOneCurrent.exists_relativePushforward_test_of_isometryOn
    [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (T : MetricOneCurrent X) {φ : X → Y} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {U : Set X} {M : Set Y} (hU : IsOpen U) (hIso : Isometry (fun x : U => φ x.val))
    (hDisjoint : Disjoint (φ '' U) M)
    (hControl : ∀ᵐ x ∂(T.control : Measure X), x ∈ U) (f π : LipschitzTest X)
    (hf : ∀ x, f x ≠ 0 → x ∈ U) {L : ℝ≥0}
    (hCross : ∀ x ∈ U, ∀ y ∈ M, |f x| ≤ (L : ℝ) * dist (φ x) y) :
    ∃ g ρ : LipschitzTest Y, (∀ y ∈ M, g y = 0) ∧
      (T.pushforward φ hφ).action g ρ = T.action f π := by
  obtain ⟨g, hg, hgU⟩ := f.exists_relativeExtension_along_isometry hIso hDisjoint hCross
  obtain ⟨ρ, _, hρU⟩ := π.exists_lipschitzExtension_along_isometry hIso
  exact ⟨g, ρ, hg, T.pushforward_action_eq_of_eqOn hφ hU hControl f π g ρ hf hgU hρU⟩

end MinMax.MetricCurrent
