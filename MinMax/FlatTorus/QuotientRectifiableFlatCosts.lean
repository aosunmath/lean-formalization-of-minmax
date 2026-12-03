import MinMax.FlatTorus.AffineInvariantRectifiableFlatCosts
import MinMax.FlatTorus.QuotientRegularCarrierClass
import MinMax.FlatTorus.QuotientRelativeBoundaryCarrier
import MinMax.FlatTorus.QuotientFinitePerimeterPaths

/-! # Exact rectifiable flat costs of relative boundary classes -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private noncomputable def indicatorBoundary (f : IndicatorFilling (latticeArea basis)) :
    TorusAmbientFlatChains basis :=
  torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f)

/-- A decomposition cost is the length of a regular rectifiable quotient
remainder plus the normalized area of an invariant finite-perimeter filling.
The equality of chains is tested by their full lifts on the torus. -/
noncomputable def quotientRectifiableFlatCosts (f : FinitePerimeterFilling basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Set ℝ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact {r | ∃ (S : Set (TorusOrbit G basis)) (x : Completion A.RelativePolyhedralOneChains)
      (v : FinitePerimeterFilling basis),
    MeasurableSet S ∧ A.HasQuotientRegularCarrierClass S x ∧
    (∀ k : G, A.transportIndicatorFilling k v.val = v.val) ∧
    indicatorBoundary f.val = A.relativePolyhedralTransferOneCompletion x + indicatorBoundary v.val ∧
    r = ((μH[1] : Measure (TorusOrbit G basis)) S).toReal + ‖v.val.val‖ / (Fintype.card G : ℝ)}

/-- The infimum of the rectifiable costs of an invariant finite-perimeter
boundary equals its lifted flat norm divided by the covering degree. -/
theorem sInf_quotientRectifiableFlatCosts_eq_normalized_flatNorm
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (f : FinitePerimeterFilling basis) (hf : ∀ g : G, A.transportIndicatorFilling g f.val = f.val) :
    sInf (A.quotientRectifiableFlatCosts f) =
      ‖torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ f.val)‖ /
        (Fintype.card G : ℝ) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let N : ℝ := Fintype.card G
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let C := A.quotientRectifiableFlatCosts f
  let c := ‖indicatorBoundary f.val‖ / N
  have hLower (r : ℝ) (hr : r ∈ C) : c ≤ r := by
    obtain ⟨S, x, v, hS, hx, _, he, rfl⟩ := hr
    have hMass := (hx.massBound A hS).transfer A
    apply (div_le_iff₀ hN).mpr
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (norm_le_of_hasTorusAmbientMassBound _ hMass)
      (norm_torusIndicatorBoundaryInAmbientCompletion_le_area v.val)).trans_eq ?_)
    change N * ((μH[1] : Measure (TorusOrbit G basis)) S).toReal + ‖v.val.val‖ =
      (((μH[1] : Measure (TorusOrbit G basis)) S).toReal + ‖v.val.val‖ / N) * N
    rw [add_mul, div_mul_cancel₀ _ hN.ne', mul_comm N]
  have hNear (ε : ℝ) (hε : 0 < ε) : ∃ r ∈ C, r < c + ε := by
    obtain ⟨e, v, heInv, hvInv, he, hCost⟩ :=
      A.exists_invariantIndicatorDecomposition_near_flatNorm f hf (mul_pos hε hN)
    obtain ⟨U, hFin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff e.val.val).mp e.property
    let _ := hFin
    have heInvariant (g : G) :
        ∀ᵐ p ∂latticeArea basis, e.val.val (A.smulHomeomorph g⁻¹ p) = e.val.val p := by
      have h := congrArg Subtype.val (heInv g)
      filter_upwards [A.ae_transportDensity g 1 e.val.val] with p hp
      change A.transportDensity g 1 e.val.val = e.val.val at h
      rw [h, one_mul] at hp
      exact hp.symm
    obtain ⟨S, V, z, hS, hReg, _, hV, hVL, hVInj, hVImg, _, hScale, hz, hTransfer, _⟩ :=
      A.exists_relativeSheetCarrier_of_indicatorBoundary hEffective e.val heInvariant U hU
    let x := A.projectRelativePolyhedralOneCompletion z
    have hx : A.HasQuotientRegularCarrierClass S x := ⟨V, z, hV, hVL, hVInj, hVImg, hReg, hz, rfl⟩
    have hPer : (torusAreaDensityPerimeter e.val.val).toReal =
        N * ((μH[1] : Measure (TorusOrbit G basis)) S).toReal := by
      rw [torusAreaDensityPerimeter_eq_variation_univ e.val.val U hU, hScale,
        ENNReal.toReal_mul, ENNReal.toReal_natCast]
    refine ⟨_, ⟨S, x, v, hS, hx, hvInv, ?_, rfl⟩, ?_⟩
    · rw [show A.relativePolyhedralTransferOneCompletion x = indicatorBoundary e.val from hTransfer]
      exact he
    · change ((μH[1] : Measure (TorusOrbit G basis)) S).toReal + ‖v.val.val‖ / N < c + ε
      apply lt_of_mul_lt_mul_right _ hN.le
      have hc : c * N = ‖indicatorBoundary f.val‖ := div_mul_cancel₀ _ hN.ne'
      rw [add_mul, div_mul_cancel₀ _ hN.ne', add_mul, hc]
      have h := hCost
      change (torusAreaDensityPerimeter e.val.val).toReal + ‖v.val.val‖ <
        ‖indicatorBoundary f.val‖ + ε * N at h
      rwa [hPer, mul_comm N] at h
  change sInf C = c
  have hNonempty : C.Nonempty := by obtain ⟨r, hr, _⟩ := hNear 1 one_pos; exact ⟨r, hr⟩
  have hBdd : BddBelow C := ⟨c, fun r hr => hLower r hr⟩
  refine le_antisymm ?_ (le_csInf hNonempty hLower)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r, hr, hR⟩ := hNear ε hε
  exact (csInf_le hBdd hr).trans hR.le

/-- The rectifiable decomposition costs recover the flat norm on the
finite-perimeter part of the completed relative boundary space. -/
theorem sInf_quotientRectifiableFlatCosts_eq_relative_norm
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (f : FinitePerimeterFilling basis) (hf : ∀ g : G, A.transportIndicatorFilling g f.val = f.val)
    (x : A.completedRelativePolyhedralBoundaries)
    (hx : A.relativePolyhedralTransferOneCompletion x.val =
      torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ f.val)) :
    sInf (A.quotientRectifiableFlatCosts f) = ‖x.val‖ := by
  have hZero : 0 ∈ A.completedRelativePolyhedralBoundaries := by
    apply subset_closure
    refine ⟨0, ?_⟩
    change (A.relativePolyhedralBoundaryTwo 0 : Completion A.RelativePolyhedralOneChains) = 0
    rw [map_zero, Completion.coe_zero]
  have h := A.dist_relativePolyhedralTransferOneCompletion_eq_card_mul hEffective x.property hZero
  rw [map_zero, dist_zero_right, dist_zero_right, hx] at h
  rw [A.sInf_quotientRectifiableFlatCosts_eq_normalized_flatNorm hEffective f hf, h]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)

private noncomputable def liftedFillingSymmetricDifference
    (f g : A.QuotientFinitePerimeterFilling) : FinitePerimeterFilling basis := by
  let _ := A.torusMulAction
  exact ⟨torusFillingSymmetricDifference (liftTorusOrbitFilling f.val) (liftTorusOrbitFilling g.val),
    torusFillingMassCost_ne_top _ _ f.property g.property⟩

/-- Distance between finite-perimeter quotient boundaries computed using
regular rectifiable remainders and invariant fillings. -/
noncomputable def quotientRectifiableBoundaryDist (f g : A.QuotientFinitePerimeterFilling) : ℝ :=
  sInf (A.quotientRectifiableFlatCosts (A.liftedFillingSymmetricDifference f g))

/-- The rectifiable decomposition distance agrees on every pair of finite
perimeter fillings with the lifted flat metric used for quotient sweepouts. -/
theorem quotientRectifiableBoundaryDist_eq_liftedFlatDist
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∀ f g : A.QuotientFinitePerimeterFilling,
      A.quotientRectifiableBoundaryDist f g = quotientLiftedIndicatorFlatDist
        (IndicatorFilling.project _ f.val) (IndicatorFilling.project _ g.val) := by
  let _ := A.torusMulAction
  intro f g
  let F := liftTorusOrbitFilling f.val
  let H := liftTorusOrbitFilling g.val
  let D := A.liftedFillingSymmetricDifference f g
  have hFixed (u : IndicatorFilling (torusOrbitArea G basis)) (k : G) :
      A.transportIndicatorFilling k (liftTorusOrbitFilling u) = liftTorusOrbitFilling u := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [A.ae_transportDensity k 1 (liftTorusOrbitFilling u).val,
      A.ae_affineInvariant_liftTorusOrbitFilling k u] with p hp hq
    change A.transportDensity k 1 (liftTorusOrbitFilling u).val p = _
    rw [hp, one_mul, hq]
  have hInv (k : G) : A.transportIndicatorFilling k D.val = D.val := by
    change A.transportIndicatorFilling k (torusFillingSymmetricDifference F H) = torusFillingSymmetricDifference F H
    rw [← A.transportIndicatorFilling_symmetricDifference, hFixed f.val k, hFixed g.val k]
  let p := IndicatorFilling.project (torusOrbitArea G basis) f.val
  let q := IndicatorFilling.project (torusOrbitArea G basis) g.val
  have hF : A.quotientAmbientBoundary p = indicatorBoundary F := by
    change torusIndicatorBoundaryInAmbientCompletion basis (liftTorusOrbitFillingClass p) = _
    rw [show p = IndicatorFilling.project _ f.val from rfl, liftTorusOrbitFillingClass_project]
    rfl
  have hH : A.quotientAmbientBoundary q = indicatorBoundary H := by
    change torusIndicatorBoundaryInAmbientCompletion basis (liftTorusOrbitFillingClass q) = _
    rw [show q = IndicatorFilling.project _ g.val from rfl, liftTorusOrbitFillingClass_project]
    rfl
  have h := A.dist_quotientAmbientBoundary p q
  rw [hF, hH, dist_eq_norm, sub_eq_add_neg,
    neg_eq_iff_add_eq_zero.mpr (torusAmbientFlatChains_add_self (indicatorBoundary H)), Nat.card_eq_fintype_card] at h
  change sInf (A.quotientRectifiableFlatCosts D) = quotientLiftedIndicatorFlatDist p q
  rw [A.sInf_quotientRectifiableFlatCosts_eq_normalized_flatNorm hEffective D hInv]
  change ‖indicatorBoundary (torusFillingSymmetricDifference F H)‖ / _ = _
  rw [show indicatorBoundary (torusFillingSymmetricDifference F H) = indicatorBoundary F + indicatorBoundary H
    from torusIndicatorBoundaryInAmbientCompletion_symmDiff F H, h]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)

end MinMax.FlatTorus.AffineTorusAction
