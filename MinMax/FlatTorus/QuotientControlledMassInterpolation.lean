import MinMax.FlatTorus.AffineOrbitMassPath
import MinMax.FlatTorus.QuotientMassLocalExtension
import MinMax.FlatTorus.QuotientSweepoutDiscretization

/-!
# Controlled mass interpolation on effective affine quotients
-/

namespace MinMax.FlatTorus

open MeasureTheory Metric Set
open scoped ENNReal unitInterval

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}

/-- The normalized perimeter of a finite-perimeter quotient class. -/
noncomputable def quotientMassPerimeter [MulAction G (Torus basis)]
    (a : FinitePerimeterQuotientIndicatorClass G basis) : ℝ :=
  torusFinitePerimeterClassPerimeter (liftQuotientMassClass a) / (Nat.card G : ℝ)

theorem quotientMassPerimeter_le_add_dist [MulAction G (Torus basis)] :
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∀ a b : FinitePerimeterQuotientIndicatorClass G basis,
      quotientMassPerimeter b ≤ quotientMassPerimeter a + dist a b := by
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  intro a b
  have h := (abs_le.mp (abs_classPerimeter_sub_le_massDist (liftQuotientMassClass b) (liftQuotientMassClass a))).2
  have h' := div_le_div_of_nonneg_right h (Nat.cast_nonneg (Nat.card G) : (0 : ℝ) ≤ Nat.card G)
  rw [sub_div] at h'
  change quotientMassPerimeter b - quotientMassPerimeter a ≤ dist b a at h'
  rw [dist_comm b a] at h'
  linarith

namespace AffineTorusAction

variable (A : AffineTorusAction G basis)

/-- A sufficiently short quotient mass step is realized by a path in
any prescribed mass ball about its first endpoint. -/
theorem exists_quotientMass_path_near_anchor
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    {ε : ℝ} (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∃ δ > 0, ∀ a b : FinitePerimeterQuotientIndicatorClass G basis, dist a b ≤ δ →
      ∃ p : Path a b, ∀ t, dist a (p t) ≤ ε := by
  let _ := A.torusMulAction
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  obtain ⟨δ, hδ, hContract⟩ := A.exists_quotientMass_contraction_near_anchor (X := Unit) hEffective hε
  refine ⟨δ, hδ, fun a b hab => ?_⟩
  obtain ⟨H, hEnds, hNear⟩ := hContract a (ContinuousMap.const Unit b) (fun _ => hab)
  exact ⟨{ toContinuousMap := ⟨fun t => H ((), t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
           source' := (hEnds ()).1
           target' := (hEnds ()).2 }, fun t => hNear () t⟩

set_option maxHeartbeats 1500000 in
/-- A compact flat-continuous family with no concentration has controlled
quotient mass paths between all sufficiently near parameter values. -/
theorem exists_uniform_quotientMass_interpolation
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∀ (f : X → A.QuotientFinitePerimeterFilling)
      (_ : Continuous fun x => (A.quotientMassClass (f x)).val)
      (U : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (U x).variation],
      (∀ x (ω : SmoothTorusOneForm basis),
        areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling (f x).val).val =
          vectorMeasureOneFormEval (U x) ω.val) →
      (∀ ε : ℝ, 0 < ε → ∃ r > 0,
        ∀ x q, A.quotientBoundaryMeasure (U x) (ball q r) ≤ ENNReal.ofReal ε) →
      ∀ {M τ : ℝ}, (∀ x, (U x).variation.real univ / (Nat.card G : ℝ) ≤ M) → 0 < τ →
      ∃ ρ > 0, ∀ x y : X, dist x y < ρ →
        ∃ p : Path (A.quotientMassClass (f x)) (A.quotientMassClass (f y)), ∀ t,
          quotientMassPerimeter (p t) ≤ M + τ ∧
          quotientLiftedIndicatorFlatDist (p t).val (A.quotientMassClass (f x)).val ≤ τ := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro f hf U _ hU hConc M τ hM hτ
  let m := (Nat.card G : ℝ)
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast Nat.card_pos (α := G)
  let ν := torusOrbitArea G basis
  let L := liftTorusOrbitFilling (G := G) (basis := basis)
  let K := max 1 (torusFillingPoincareConstant basis)
  have hK : 1 ≤ K := le_max_left _ _
  let ε := τ / (2 * (1 + K))
  have hε : 0 < ε := div_pos hτ (by linarith)
  have hετ : 2 * ε ≤ τ := by
    have h := div_mul_cancel₀ τ (show 2 * (1 + K) ≠ 0 by linarith)
    change ε * (2 * (1 + K)) = τ at h
    nlinarith [mul_nonneg (show 0 ≤ 2 * ε by positivity) (show 0 ≤ K by linarith)]
  have hFlatτ : ε + K * ε ≤ τ := by
    have h := div_mul_cancel₀ τ (show 2 * (1 + K) ≠ 0 by linarith)
    change ε * (2 * (1 + K)) = τ at h
    linarith
  obtain ⟨δ, hδ, hPath⟩ := A.exists_quotientMass_path_near_anchor hEffective hε
  let stepBudget := min (m * δ) (m * ε)
  have hStepBudget : 0 < stepBudget := lt_min (mul_pos hm hδ) (mul_pos hm hε)
  have hLiftM (x : X) : (U x).variation.real univ ≤ m * M := by
    rw [mul_comm m M]
    exact (div_le_iff₀ hm).mp (hM x)
  have hCont : Continuous (fun x => IndicatorFilling.project ν (f x).val) := hf
  obtain ⟨ρ, R, hρ, _, hR, hChain⟩ := A.exists_uniform_quotient_parameter_spliceChains_bounded
    (fun x => (f x).val) hCont U hU hConc hLiftM hStepBudget
  refine ⟨ρ, hρ, fun x y hxy => ?_⟩
  let a := A.quotientMassClass (f x)
  let b := A.quotientMassClass (f y)
  let Good := {q : FinitePerimeterQuotientIndicatorClass G basis |
    quotientMassPerimeter q ≤ M + τ ∧ quotientLiftedIndicatorFlatDist q.val a.val ≤ τ}
  let F (p : IndicatorFilling ν) : FinitePerimeterQuotientIndicatorClass G basis :=
    if hp : torusAreaDensityPerimeter (L p).val ≠ ∞ then A.quotientMassClass ⟨p, hp⟩ else a
  have hF (p : A.QuotientFinitePerimeterFilling) : F p.val = A.quotientMassClass p := by
    have hp : torusAreaDensityPerimeter (L p.val).val ≠ ∞ := p.property
    simp only [F, dite_eq_left hp, Subtype.coe_eta]
  have hPer (p : A.QuotientFinitePerimeterFilling) :
      quotientMassPerimeter (A.quotientMassClass p) = (torusAreaDensityPerimeter (L p.val).val).toReal / m := by
    unfold quotientMassPerimeter torusFinitePerimeterClassPerimeter
    change (torusIndicatorClassPerimeter (liftTorusOrbitFillingClass (IndicatorFilling.project ν p.val))).toReal / m = _
    rw [liftTorusOrbitFillingClass_project, torusIndicatorClassPerimeter_project]
  have ha : a ∈ Good := by
    constructor
    · rw [show quotientMassPerimeter a = _ from hPer (f x),
        torusAreaDensityPerimeter_eq_variation_univ _ (U x) (hU x)]
      exact (hM x).trans (le_add_of_nonneg_right hτ.le)
    · change dist a.val a.val ≤ τ
      rw [dist_self]
      exact hτ.le
  have hStep (p q : IndicatorFilling ν)
      (hp : torusAreaDensityPerimeter (L p).val ≤ ENNReal.ofReal (m * M + stepBudget))
      (hq : torusAreaDensityPerimeter (L q).val ≤ ENNReal.ofReal (m * M + stepBudget))
      (hJump : torusAreaDensityPerimeter (densityParity ((L q).val - (L p).val)) ≤ ENNReal.ofReal stepBudget)
      (hNear : ‖(L p).val - (L (f x).val).val‖ < R) : JoinedIn Good (F p) (F q) := by
    let p' : A.QuotientFinitePerimeterFilling := ⟨p, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp⟩
    let q' : A.QuotientFinitePerimeterFilling := ⟨q, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq⟩
    rw [show F p = A.quotientMassClass p' from hF p', show F q = A.quotientMassClass q' from hF q']
    let ap := A.quotientMassClass p'
    let aq := A.quotientMassClass q'
    have hMass : dist ap aq ≤ δ := by
      change (torusFillingMassCost (L p) (L q)).toReal / m ≤ δ
      rw [torusFillingMassCost_comm]
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJump
      rw [ENNReal.toReal_ofReal hStepBudget.le] at h
      exact (div_le_iff₀ hm).mpr (h.trans ((min_le_left _ _).trans_eq (mul_comm m δ)))
    obtain ⟨γ, hγ⟩ := hPath ap aq hMass
    refine ⟨γ, fun t => ⟨?_, ?_⟩⟩
    · have hM₀ : 0 ≤ M := (div_nonneg measureReal_nonneg hm.le).trans (hM x)
      have hBase := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
      rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hm.le hM₀) hStepBudget.le)] at hBase
      have hBound : quotientMassPerimeter ap ≤ M + ε := by
        rw [show quotientMassPerimeter ap = _ from hPer p']
        exact (div_le_iff₀ hm).mpr (hBase.trans (by
          have h : stepBudget ≤ m * ε := min_le_right _ _
          nlinarith only [h]))
      have h := (quotientMassPerimeter_le_add_dist ap (γ t)).trans (add_le_add hBound (hγ t))
      linarith only [h, hετ]
    · have hBase : quotientLiftedIndicatorFlatDist ap.val a.val ≤ ε := by
        change torusFillingFlatCost (L p) (L (f x).val) / m ≤ ε
        have h := ((torusFillingFlatCost_comparison (L p) (L (f x).val)).1.trans (min_le_left _ _)).trans
          (hNear.le.trans (hR.trans (min_le_right _ _)))
        rw [mul_comm m ε] at h
        exact (div_le_iff₀ hm).mpr h
      have hγ' : quotientIndicatorMassDist (γ t) ap ≤ ε := by
        change dist (γ t) ap ≤ ε
        rw [dist_comm]
        exact hγ t
      have hStepFlat := (quotientLiftedIndicatorFlatDist_le_massDist (γ t) ap).trans
        (mul_le_mul (le_max_right _ _) hγ' (show 0 ≤ dist (γ t) ap from dist_nonneg) (by linarith))
      change dist (γ t).val a.val ≤ τ
      exact ((dist_triangle _ ap.val _).trans (add_le_add hStepFlat hBase)).trans
        (by simpa only [add_comm] using hFlatτ)
  obtain ⟨z, hz, h⟩ := hChain x y hxy
  have hJoin : JoinedIn Good (F (f x).val) (F z) := by
    clear hz
    induction h with
    | refl => rw [hF]; exact JoinedIn.refl ha
    | tail _ hs ih =>
        obtain ⟨hp, hq, hJump, hNear, _⟩ := hs
        exact ih.trans (hStep _ _ hp hq hJump hNear)
  have hzFin : torusAreaDensityPerimeter (L z).val ≠ ∞ := by
    have hz' : liftTorusOrbitFillingClass (IndicatorFilling.project ν z) =
        liftTorusOrbitFillingClass (IndicatorFilling.project ν (f y).val) := congrArg liftTorusOrbitFillingClass hz
    have hP := congrArg torusIndicatorClassPerimeter hz'
    rw [liftTorusOrbitFillingClass_project, liftTorusOrbitFillingClass_project,
      torusIndicatorClassPerimeter_project, torusIndicatorClassPerimeter_project] at hP
    exact hP.trans_ne (f y).property
  have hz' : F z = b := by
    rw [show F z = A.quotientMassClass ⟨z, hzFin⟩ from hF ⟨z, hzFin⟩]
    exact FinitePerimeterQuotientIndicatorClass.ext hz
  rw [hF, hz'] at hJoin
  exact hJoin

end AffineTorusAction

end MinMax.FlatTorus
