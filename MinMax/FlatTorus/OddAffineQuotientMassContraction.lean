import MinMax.FlatTorus.AffineInvariantMassPathDescent
import MinMax.FlatTorus.AffineTorusMassAdd
import MinMax.FlatTorus.TorusMassLocalExtension

/-!
# Local mass contractions on odd-order affine quotients

The orbit sum in the symmetric-difference group fixes invariant classes
when the group has odd order. Apply it to the change from the anchor in a
local contraction, then descend to the quotient with its normalized metric.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open Metric
open scoped BigOperators ENNReal unitInterval

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Lifted quotient classes are fixed under the affine mass action. -/
theorem transportFinitePerimeterIndicatorClass_liftQuotientMassClass (g : G) :
    letI := A.torusMulAction
    ∀ a : FinitePerimeterQuotientIndicatorClass G basis,
      A.transportFinitePerimeterIndicatorClass g (liftQuotientMassClass a) = liftQuotientMassClass a := by
  let _ := A.torusMulAction
  intro a
  obtain ⟨f, hf⟩ := Quotient.mk''_surjective a.val
  change IndicatorFilling.project (torusOrbitArea G basis) f = a.val at hf
  let u := liftTorusOrbitFilling f
  have hU : A.transportIndicatorFilling g u = u := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [A.ae_transportDensity g 1 u.val, A.ae_affineInvariant_liftTorusOrbitFilling g f]
      with x hx h
    change (A.transportDensity g 1 u.val) x = u.val x
    rw [hx, one_mul]
    exact h
  apply FinitePerimeterIndicatorClass.ext
  change A.transportIndicatorComplementClass g (liftTorusOrbitFillingClass a.val) =
    liftTorusOrbitFillingClass a.val
  rw [← hf, liftTorusOrbitFillingClass_project, A.transportIndicatorComplementClass_project, hU]

set_option maxHeartbeats 1200000 in
/-- A compact family on an odd-order affine quotient that is sufficiently
close to an anchor contracts inside any prescribed mass neighborhood. -/
theorem exists_quotientMass_contraction_near_anchor_of_odd
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    (hOdd : Odd (Nat.card G)) {ε : ℝ} (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∃ δ > 0, ∀ (a : FinitePerimeterQuotientIndicatorClass G basis)
      (b : C(X, FinitePerimeterQuotientIndicatorClass G basis)),
      (∀ x, dist a (b x) ≤ δ) →
      ∃ p : C(X × I, FinitePerimeterQuotientIndicatorClass G basis),
        (∀ x, p (x, 0) = a ∧ p (x, 1) = b x) ∧ ∀ x t, dist a (p (x, t)) ≤ ε := by
  classical
  let _ := A.torusMulAction
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := continuousAdd_torusIndicatorMassMetric (basis := basis)
  let _ := Fintype.ofFinite G
  let N := (Nat.card G : ℝ)
  have hN : 0 < N := by
    dsimp [N]
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_pos (α := G)
  obtain ⟨δ, hδ, hTorus⟩ := exists_torusMass_contraction_near_anchor (basis := basis) (X := X) hε
  refine ⟨δ / N, div_pos hδ hN, fun a b hb => ?_⟩
  let a' := liftQuotientMassClass a
  let b' : C(X, FinitePerimeterIndicatorClass basis) :=
    ⟨fun x => liftQuotientMassClass (b x), lipschitzWith_liftQuotientMassClass.continuous.comp b.continuous⟩
  have hClose (x : X) : dist a' (b' x) ≤ δ := by
    have h := hb x
    change dist a' (b' x) / N ≤ δ / N at h
    exact (div_le_div_iff_of_pos_right hN).mp h
  obtain ⟨P, hP, hNear⟩ := hTorus a' b' hClose
  let ρ := A.transportMassAddMonoidHom
  have hFixed (g : G) (q : FinitePerimeterQuotientIndicatorClass G basis) :
      ρ g (liftQuotientMassClass q) = liftQuotientMassClass q :=
    A.transportFinitePerimeterIndicatorClass_liftQuotientMassClass g q
  let orbitSum (z : FinitePerimeterIndicatorClass basis) := ∑ g : G, ρ g z
  have hSigmaFixed (h : G) (z : FinitePerimeterIndicatorClass basis) : ρ h (orbitSum z) = orbitSum z := by
    change ρ h (∑ g : G, ρ g z) = ∑ g : G, ρ g z
    rw [map_sum]
    have he (g : G) : ρ h (ρ g z) = ρ (h * g) z :=
      (A.transportFinitePerimeterIndicatorClass_mul h g z).symm
    simp_rw [he]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
  have hId (z : FinitePerimeterIndicatorClass basis) (hz : ∀ g, ρ g z = z) : orbitSum z = z := by
    have hOdd' : Odd (Fintype.card G) := by rwa [Nat.card_eq_fintype_card] at hOdd
    obtain ⟨k, hk⟩ := hOdd'
    have hCard : Fintype.card G = k * 2 + 1 := by omega
    calc
      orbitSum z = ∑ _ : G, z := Finset.sum_congr rfl (fun g _ => hz g)
      _ = Fintype.card G • z := by simp
      _ = z := by
        simp only [hCard, add_nsmul, mul_nsmul, two_nsmul, torusMass_add_self, one_nsmul, zero_add]
  have hSigmaCont : Continuous orbitSum := continuous_finsetSum _ fun g _ =>
    (A.isometry_transportFinitePerimeterIndicatorClass g).continuous
  let Q : C(X × I, FinitePerimeterIndicatorClass basis) :=
    ⟨fun y => a' + orbitSum (a' + P y), continuous_const.add (hSigmaCont.comp (continuous_const.add P.continuous))⟩
  have hQ0 (x : X) : Q (x, 0) = a' := by
    change a' + orbitSum (a' + P (x, 0)) = a'
    rw [(hP x).1, torusMass_add_self, hId 0 (fun g => (ρ g).map_zero), add_zero]
  have hQ1 (x : X) : Q (x, 1) = b' x := by
    change a' + orbitSum (a' + P (x, 1)) = b' x
    rw [(hP x).2, hId (a' + b' x) (fun g => by
      rw [map_add, hFixed g a]
      exact congrArg (a' + ·) (hFixed g (b x))), ← add_assoc, torusMass_add_self, zero_add]
  have hQFixed (g : G) (y : X × I) : A.transportFinitePerimeterIndicatorClass g (Q y) = Q y := by
    change ρ g (a' + orbitSum (a' + P y)) = _
    rw [map_add, hFixed g a, hSigmaFixed]
    rfl
  have hμ : latticeArea basis univ ≠ 0 := by
    rw [latticeArea_univ]
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (signedLatticeArea_ne_zero basis))).ne'
  have hRange (y : X × I) : Q y ∈ range (liftQuotientMassClass (G := G) (basis := basis)) := by
    let γ : Path a' (b' y.1) :=
      { toContinuousMap := ⟨fun t => Q (y.1, t), Q.continuous.comp (continuous_const.prodMk continuous_id)⟩
        source' := hQ0 y.1
        target' := hQ1 y.1 }
    obtain ⟨q, hq, _⟩ := A.exists_quotientMass_path_of_affine_fixed_classes hμ a (b y.1) γ
      (fun g t => hQFixed g (y.1, t))
    exact ⟨q y.2, hq y.2⟩
  obtain ⟨q, hq⟩ := exists_continuous_quotientMassDescent_of_range Q hRange
  refine ⟨q, fun x => ⟨liftQuotientMassClass_injective ((hq (x, 0)).trans (hQ0 x)),
    liftQuotientMassClass_injective ((hq (x, 1)).trans (hQ1 x))⟩, fun x t => ?_⟩
  change dist a' (liftQuotientMassClass (q (x, t))) / N ≤ ε
  rw [hq, div_le_iff₀ hN, mul_comm ε N]
  let z := a' + P (x, t)
  have hDist : dist a' (Q (x, t)) = torusFinitePerimeterClassPerimeter (orbitSum z) :=
    torusIndicatorMassDist_symmetricDifference_apply a' (orbitSum z)
  have hz : torusFinitePerimeterClassPerimeter z = dist a' (P (x, t)) := by
    have he : a' + z = P (x, t) := by
      change a' + (a' + P (x, t)) = P (x, t)
      rw [← add_assoc, torusMass_add_self, zero_add]
    have h : dist a' (a' + z) = torusFinitePerimeterClassPerimeter z :=
      torusIndicatorMassDist_symmetricDifference_apply a' z
    rwa [he, eq_comm] at h
  rw [hDist]
  refine (torusFinitePerimeterClassPerimeter_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : G, ε := Finset.sum_le_sum (fun g _ => by
      have hIso : Isometry (ρ g) := A.isometry_transportFinitePerimeterIndicatorClass g
      rw [torusFinitePerimeterClassPerimeter_eq_dist_zero, ← (ρ g).map_zero, hIso.dist_eq]
      rw [← torusFinitePerimeterClassPerimeter_eq_dist_zero, hz]
      exact hNear x t)
    _ = _ := by simp [N, Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- Mass-close data on a parameter sphere extend over the ball in an
odd-order affine quotient, fixing the anchor at the center and controlling
both mass distance and normalized perimeter. -/
theorem exists_quotientMass_ball_extension_near_anchor_of_odd
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [Nonempty (sphere (0 : V) 1)] (hOdd : Odd (Nat.card G)) {ε : ℝ} (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∃ δ > 0, ∀ (a : FinitePerimeterQuotientIndicatorClass G basis)
      (b : C(sphere (0 : V) 1, FinitePerimeterQuotientIndicatorClass G basis)),
      (∀ x, dist a (b x) ≤ δ) →
      ∃ p : C(closedBall (0 : V) 1, FinitePerimeterQuotientIndicatorClass G basis),
        p ⟨0, mem_closedBall_self zero_le_one⟩ = a ∧
        (∀ x : sphere (0 : V) 1, p ⟨x.val, sphere_subset_closedBall x.property⟩ = b x) ∧
        ∀ x, dist a (p x) ≤ ε ∧
          torusFinitePerimeterClassPerimeter (liftQuotientMassClass (p x)) / (Nat.card G : ℝ) ≤
            torusFinitePerimeterClassPerimeter (liftQuotientMassClass a) / (Nat.card G : ℝ) + ε := by
  let _ := A.torusMulAction
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  have : CompactSpace (sphere (0 : V) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨δ, hδ, hCut⟩ := A.exists_quotientMass_contraction_near_anchor_of_odd
    (X := sphere (0 : V) 1) hOdd hε
  refine ⟨δ, hδ, fun a b hb => ?_⟩
  obtain ⟨H, hH, hDist⟩ := hCut a b hb
  obtain ⟨p, hp₀, hp₁, hpRange⟩ := exists_continuous_ball_extension_of_sphere_contraction a H (fun x => (hH x).1)
  refine ⟨p, hp₀, fun x => (hp₁ x).trans (hH x).2, fun x => ?_⟩
  obtain ⟨⟨y, t⟩, hy⟩ := hpRange (mem_range_self x)
  have h := hy ▸ hDist y t
  refine ⟨h, ?_⟩
  let a' := liftQuotientMassClass a
  let x' := liftQuotientMassClass (p x)
  have hPer := (abs_le.mp (abs_classPerimeter_sub_le_massDist x' a')).2
  have hN : 0 ≤ (Nat.card G : ℝ) := Nat.cast_nonneg _
  have hPer' := div_le_div_of_nonneg_right hPer hN
  rw [sub_div] at hPer'
  change torusFinitePerimeterClassPerimeter x' / (Nat.card G : ℝ) -
    torusFinitePerimeterClassPerimeter a' / (Nat.card G : ℝ) ≤ dist (p x) a at hPer'
  rw [dist_comm] at hPer'
  linarith

end MinMax.FlatTorus.AffineTorusAction
