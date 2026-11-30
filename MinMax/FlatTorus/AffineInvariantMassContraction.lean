import MinMax.FlatTorus.AffineInvariantMassPathDescent
import MinMax.FlatTorus.AffineSectorRestrictionPartition
import MinMax.FlatTorus.AffineTorusMassAdd
import MinMax.FlatTorus.TorusMassLocalExtension
import MinMax.FlatTorus.TorusMassOrbitSum

/-!
# Joint invariant mass contractions from bounded sectors

Decompose an invariant filling into restrictions on small orbit patches.
Contract one patch at a time and take its orbit sum. At most one square
error is paid at each time.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Pointwise unitInterval

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 1800000 in
/-- An invariant family of small continuous changes admits a joint
invariant contraction with uniformly small normalized perimeter. -/
theorem exists_affineInvariant_mass_contraction_of_halfspace_trace
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hTrace : ∀ (ξ : Plane →L[ℝ] ℝ) (a : ℝ),
      HasNonnegativePlanarRestrictionBound ({x | a < ξ x} : Set Plane)
        (measurableSet_lt measurable_const ξ.continuous.measurable))
    {ε : ℝ} (hε : 0 < ε) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ δ > 0, ∀ (f : C(X, IndicatorFilling (latticeArea basis))) (b : C(X, FinitePerimeterIndicatorClass basis)),
      (∀ x, IndicatorFilling.project (latticeArea basis) (f x) = (b x).val) →
      (∀ g : G, ∀ x, A.transportIndicatorFilling g (f x) = f x) →
      (∀ x, torusFinitePerimeterClassPerimeter (b x) ≤ δ ∧ ‖(f x).val‖ ≤ δ) →
      ∃ p : C(X × I, FinitePerimeterIndicatorClass basis),
        (∀ x, p (x, 0) = 0 ∧ p (x, 1) = b x) ∧
        (∀ g : G, ∀ y, A.transportFinitePerimeterIndicatorClass g (p y) = p y) ∧
        ∀ x t, torusFinitePerimeterClassPerimeter (p (x, t)) ≤ (Nat.card G : ℝ) * ε := by
  classical
  let _ := A.torusMulAction
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := continuousAdd_torusIndicatorMassMetric (basis := basis)
  let _ := Fintype.ofFinite G
  let m := (Fintype.card G : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let π (p : Plane) := (p : Torus basis)
  obtain ⟨R, hR, hContract⟩ := exists_torusMass_square_contraction_of_supported_family
    (X := X) (exists_uniform_torusSquareRestrictionBound basis)
  let C := (2 * planarBoxRestrictionConstant) * 3
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg two_pos.le planarBoxRestrictionConstant_nonneg) (by norm_num)
  let r := min (R / 4) (ε / (2 * (1 + C)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hRr : 2 * r < R := by
    have h : r ≤ R / 4 := min_le_left _ _
    linarith
  let J := (2 * planarBoxRestrictionConstant) * (3 * r)
  have hJ : J ≤ ε / 2 := by
    have h : r ≤ ε / (2 * (1 + C)) := min_le_right _ _
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * (1 + C))).mp h
    have he : J = C * r := by dsimp [J, C]; ring
    rw [he]
    nlinarith only [h', hr.le]
  obtain ⟨N, hN, o, S, hS, hPatch, hSep, hCover⟩ :=
    A.exists_finite_affineOrbitPartition_of_halfspace_trace hEffective hTrace hr
  have hBounds (i : Fin N) := (hPatch i).2
  choose α β hα hβ hCut using hBounds
  let w (i : Fin N) := α i + β i
  let W := ∑ i : Fin N, w i
  have hw (i : Fin N) : 0 ≤ w i := add_nonneg (hα i) (hβ i)
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  let δ := ε / (2 * (1 + W))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδW : δ * W ≤ ε / 2 := by
    have hEq : δ * (2 * (1 + W)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hEq, hδ.le]
  refine ⟨δ, hδ, fun f b hf hInv hSmall => ?_⟩
  let F (i : Fin N) : C(X, IndicatorFilling (latticeArea basis)) :=
    ⟨fun x => torusRestrictedFilling (f x) (S i) (hS i),
      (lipschitzWith_torusRestrictedFilling (S i) (hS i)).continuous.comp f.continuous⟩
  have hParts (i : Fin N) : ∃ q : C(X, FinitePerimeterIndicatorClass basis),
      ∀ x, (q x).val = IndicatorFilling.project (latticeArea basis) (F i x) :=
    exists_massContinuous_torusRestriction_of_bound (S i) (hS i) (hα i) (hβ i) (hCut i) f b hf
  choose q hq using hParts
  let u (x : X) : FinitePerimeterFilling basis := ⟨f x, by
    have h := (b x).property
    rwa [← hf x, torusIndicatorClassPerimeter_project] at h⟩
  have hPartMass (i : Fin N) (x : X) : torusFinitePerimeterClassPerimeter (q i x) ≤ δ * w i := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hCut i (u x))
    rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (hα i) ENNReal.toReal_nonneg)
      (mul_nonneg (hβ i) (norm_nonneg _)))] at h
    have hP : (torusAreaDensityPerimeter (f x).val).toReal ≤ δ := by
      have h' := (hSmall x).1
      unfold torusFinitePerimeterClassPerimeter at h'
      rwa [← hf x, torusIndicatorClassPerimeter_project] at h'
    unfold torusFinitePerimeterClassPerimeter
    rw [hq i x, torusIndicatorClassPerimeter_project]
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hP (hα i))
      (mul_le_mul_of_nonneg_left (hSmall x).2 (hβ i))).trans_eq ?_)
    dsimp [w]
    ring
  have hPaths (i : Fin N) : ∃ K : C(X × I, FinitePerimeterIndicatorClass basis),
      (∀ x, K (x, 0) = 0) ∧ (∀ x, K (x, 1) = q i x) ∧
      ∀ x t, torusFinitePerimeterClassPerimeter (K (x, t)) ≤ δ * w i + J := by
    have hSupp (x : X) :
        ∀ᵐ v ∂latticeArea basis, v ∉ π '' planarDyadicSquare (o i) r → (F i x).val v = 0 := by
      filter_upwards [ae_densitySplice_zero_eq_indicator (S i) (hS i) (f x).val] with v hv hOut
      change densitySplice (S i) (hS i) 0 (f x).val v = 0
      rw [hv, indicator_of_notMem (fun hs => hOut ((hPatch i).1 hs))]
    obtain ⟨K, h₀, h₁, hM⟩ := hContract (o i) r hr hRr (F i) (q i) (fun x => (hq i x).symm) hSupp
    exact ⟨K, h₀, h₁, fun x t => (hM x t).trans (add_le_add (hPartMass i x) le_rfl)⟩
  choose K hK₀ hK₁ hKM using hPaths
  let ρ := A.transportMassAddMonoidHom
  have hMul (g h : G) (z : FinitePerimeterIndicatorClass basis) : ρ g (ρ h z) = ρ (g * h) z :=
    (A.transportFinitePerimeterIndicatorClass_mul g h z).symm
  let orbitSum (z : FinitePerimeterIndicatorClass basis) := ∑ g : G, ρ g z
  have hCont : Continuous orbitSum := continuous_finsetSum _ (fun g _ =>
    (A.isometry_transportFinitePerimeterIndicatorClass g).continuous)
  let g (i : Fin N) : C(X, FinitePerimeterIndicatorClass basis) :=
    ⟨fun x => orbitSum (q i x), hCont.comp (q i).continuous⟩
  let H (i : Fin N) : C(X × I, FinitePerimeterIndicatorClass basis) :=
    ⟨fun y => orbitSum (K i y), hCont.comp (K i).continuous⟩
  have h₀ (i : Fin N) (x : X) : H i (x, 0) = 0 := by
    change orbitSum (K i (x, 0)) = 0
    rw [hK₀]
    simp [orbitSum]
  have h₁ (i : Fin N) (x : X) : H i (x, 1) = g i x := by
    change orbitSum (K i (x, 1)) = orbitSum (q i x)
    rw [hK₁]
  have hPart (i : Fin N) (x : X) : torusFinitePerimeterClassPerimeter (g i x) ≤ m * (δ * w i) :=
    (torusFinitePerimeterClassPerimeter_orbitSum_le ρ (q i x)
      A.isometry_transportFinitePerimeterIndicatorClass).trans (mul_le_mul_of_nonneg_left (hPartMass i x) hm)
  have hCost (i : Fin N) (x : X) (t : I) :
      torusFinitePerimeterClassPerimeter (H i (x, t)) ≤ m * (δ * w i) + m * J := by
    rw [← mul_add]
    exact (torusFinitePerimeterClassPerimeter_orbitSum_le ρ (K i (x, t))
      A.isometry_transportFinitePerimeterIndicatorClass).trans (mul_le_mul_of_nonneg_left (hKM i x t) hm)
  obtain ⟨p, hp, hUses, hPer⟩ := exists_torusMass_glue_sum_contractions hN g H (fun i => m * (δ * w i)) (m * J)
    (fun i => mul_nonneg hm (mul_nonneg hδ.le (hw i))) h₀ h₁ hPart hCost
  refine ⟨p, fun x => ⟨(hp x).1, ?_⟩, ?_, ?_⟩
  · rw [(hp x).2]
    apply FinitePerimeterIndicatorClass.ext
    let V (i : Fin N × G) := i.2 • S i.1
    have hV (i : Fin N × G) := A.measurableSet_smul_torus (hS i.1) i.2
    have hVal (i : Fin N × G) :
        (ρ i.2 (q i.1 x)).val =
          IndicatorFilling.project (latticeArea basis) (torusRestrictedFilling (f x) (V i) (hV i)) := by
      change A.transportIndicatorComplementClass i.2 (q i.1 x).val = _
      rw [hq, A.transportIndicatorComplementClass_project]
      change IndicatorFilling.project (latticeArea basis)
        (A.transportIndicatorFilling i.2 (torusRestrictedFilling (f x) (S i.1) (hS i.1))) = _
      rw [A.transportIndicatorFilling_restrict, hInv]
    change (∑ i : Fin N, ∑ h : G, ρ h (q i x)).val = _
    rw [← Fintype.sum_prod_type (fun i : Fin N × G => ρ i.2 (q i.1 x))]
    rw [sum_torusRestrictedClasses_value_of_ae_disjoint V hV hSep.aedisjoint (f x) _ hVal, ← hf x]
    apply congrArg (IndicatorFilling.project (latticeArea basis))
    have hCover' : (⋃ i : Fin N × G, V i) =ᵐ[latticeArea basis] univ := by
      rw [iUnion_prod']
      exact hCover
    rw [torusRestrictedFilling_congr_ae (f x) (MeasurableSet.iUnion hV) MeasurableSet.univ hCover']
    apply Subtype.ext
    exact densitySplice_univ 0 (f x).val MeasurableSet.univ
  · intro k y
    obtain ⟨i, s, he⟩ := hUses y.1 y.2
    change ρ k (p (y.1, y.2)) = p (y.1, y.2)
    rw [he, map_add, map_sum]
    have hg (j : Fin N) : ρ k (g j y.1) = g j y.1 :=
      torusMass_orbitSum_fixed ρ hMul k (q j y.1)
    have hH : ρ k (H i (y.1, s)) = H i (y.1, s) :=
      torusMass_orbitSum_fixed ρ hMul k (K i (y.1, s))
    simp only [hg, hH]
  · intro x t
    have h := hPer x t
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h
    change torusFinitePerimeterClassPerimeter (p (x, t)) ≤ m * (δ * W) + m * J at h
    rw [Nat.card_eq_fintype_card]
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hδW hm)
      (mul_le_mul_of_nonneg_left hJ hm)).trans_eq (by change m * (ε / 2) + m * (ε / 2) = m * ε; ring))

set_option maxHeartbeats 1000000 in
/-- The small invariant contractions descend to quotient mass neighborhoods. -/
theorem exists_quotientMass_contraction_near_anchor_of_halfspace_trace
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hTrace : ∀ (ξ : Plane →L[ℝ] ℝ) (a : ℝ),
      HasNonnegativePlanarRestrictionBound ({x | a < ξ x} : Set Plane)
        (measurableSet_lt measurable_const ξ.continuous.measurable))
    {ε : ℝ} (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∃ δ > 0, ∀ (a : FinitePerimeterQuotientIndicatorClass G basis)
      (b : C(X, FinitePerimeterQuotientIndicatorClass G basis)),
      (∀ x, dist a (b x) ≤ δ) →
      ∃ p : C(X × I, FinitePerimeterQuotientIndicatorClass G basis),
        (∀ x, p (x, 0) = a ∧ p (x, 1) = b x) ∧ ∀ x t, dist a (p (x, t)) ≤ ε := by
  let _ := A.torusMulAction
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := continuousAdd_torusIndicatorMassMetric (basis := basis)
  let N := (Nat.card G : ℝ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Nat.card_pos (α := G)
  have hμ : latticeArea basis univ ≠ 0 := by
    rw [latticeArea_univ]
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (signedLatticeArea_ne_zero basis))).ne'
  obtain ⟨η, hη, hContract⟩ := A.exists_affineInvariant_mass_contraction_of_halfspace_trace
    (X := X) hEffective hTrace hε
  obtain ⟨δ, hδ, hOrient⟩ := exists_torusMass_oriented_differences_near_anchor (X := X) hμ hη
  refine ⟨δ / N, div_pos hδ hN, fun a b hb => ?_⟩
  let a' := liftQuotientMassClass a
  let b' : C(X, FinitePerimeterIndicatorClass basis) :=
    ⟨fun x => liftQuotientMassClass (b x), lipschitzWith_liftQuotientMassClass.continuous.comp b.continuous⟩
  have hClose (x : X) : dist a' (b' x) ≤ δ := by
    have h := hb x
    change dist a' (b' x) / N ≤ δ / N at h
    exact (div_le_div_iff_of_pos_right hN).mp h
  obtain ⟨f, hf, hInput⟩ := hOrient a' b' hClose
  let c := b' + ContinuousMap.const X a'
  have hFixed (g : G) (x : X) : A.transportFinitePerimeterIndicatorClass g (c x) = c x := by
    change A.transportFinitePerimeterIndicatorClass g (liftQuotientMassClass (b x) + liftQuotientMassClass a) = _
    rw [A.transportFinitePerimeterIndicatorClass_add,
      A.transportFinitePerimeterIndicatorClass_liftQuotientMassClass,
      A.transportFinitePerimeterIndicatorClass_liftQuotientMassClass]
    rfl
  have hInv (g : G) (x : X) : A.transportIndicatorFilling g (f x) = f x := by
    apply A.transportIndicatorFilling_eq_self_of_fixed_class_of_lt_half_area g (f x) (hInput x).2.2
    rw [hf x]
    exact congrArg FinitePerimeterIndicatorClass.val (hFixed g x)
  obtain ⟨P, hP, hPInv, hPer⟩ := hContract f c hf hInv (fun x => ⟨(hInput x).1, (hInput x).2.1⟩)
  let Q : C(X × I, FinitePerimeterIndicatorClass basis) := P + ContinuousMap.const (X × I) a'
  have hQEnds (x : X) : Q (x, 0) = a' ∧ Q (x, 1) = b' x := by
    constructor
    · change P (x, 0) + a' = a'
      rw [(hP x).1, zero_add]
    · change P (x, 1) + a' = b' x
      rw [(hP x).2]
      change b' x + a' + a' = b' x
      rw [add_assoc, torusMass_add_self, add_zero]
  have hQInv (g : G) (y : X × I) : A.transportFinitePerimeterIndicatorClass g (Q y) = Q y := by
    change A.transportFinitePerimeterIndicatorClass g (P y + liftQuotientMassClass a) = _
    rw [A.transportFinitePerimeterIndicatorClass_add, hPInv, A.transportFinitePerimeterIndicatorClass_liftQuotientMassClass]
    rfl
  obtain ⟨p, hpEnds, hp⟩ := A.exists_quotientMass_descent_intervalFamily a b Q hQEnds hQInv
  refine ⟨p, hpEnds, fun x t => ?_⟩
  change dist a' (liftQuotientMassClass (p (x, t))) / N ≤ ε
  rw [hp, div_le_iff₀ hN, mul_comm ε N]
  have hDist := (isometry_torusMassSymmetricDifference_right a').dist_eq 0 (P (x, t))
  change dist (0 + a') (P (x, t) + a') = dist 0 (P (x, t)) at hDist
  rw [zero_add, ← torusFinitePerimeterClassPerimeter_eq_dist_zero] at hDist
  exact hDist.le.trans (hPer x t)

end MinMax.FlatTorus.AffineTorusAction
