import MinMax.FlatTorus.TorusAmbientPolyhedralFlatCost
import MinMax.FlatTorus.QuotientPolyhedralApproximation

/-! # Flat decompositions by invariant polyhedral fillings -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The residual and filling costs restricted to affine-invariant projected polyhedral densities. -/
noncomputable def invariantPolyhedralFlatCosts (a b : torusPolyhedralDensities basis) : Set ℝ :=
  {r | ∃ e v : torusPolyhedralDensities basis,
    (∀ g : G, A.transportDensity g 1 e.val = e.val) ∧
    (∀ g : G, A.transportDensity g 1 v.val = v.val) ∧
    torusPolyhedralBoundaryModTwo basis (e + v) = torusPolyhedralBoundaryModTwo basis (a - b) ∧
    r = (torusPolyhedralBoundary basis e).val.variation.real univ + ‖v.val‖}

private theorem invariantPolyhedralFlatCosts_subset (a b : torusPolyhedralDensities basis) :
    A.invariantPolyhedralFlatCosts a b ⊆ torusOrientedPolyhedralFlatCosts a b := by
  rintro _ ⟨e, v, _, _, h, rfl⟩
  exact ⟨e, v, h, rfl⟩

private theorem bddBelow_torusOrientedPolyhedralFlatCosts (a b : torusPolyhedralDensities basis) :
    BddBelow (torusOrientedPolyhedralFlatCosts a b) :=
  ⟨0, by rintro _ ⟨e, v, _, rfl⟩; exact add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)⟩

private theorem transportDensity_one_sub (g : G) (u v : Lp ℝ 1 (latticeArea basis)) :
    A.transportDensity g 1 (u - v) = A.transportDensity g 1 u - A.transportDensity g 1 v := by
  simp only [transportDensity, one_smul]
  exact map_sub (Lp.compMeasurePreservingₗ ℝ (A.smulHomeomorph g⁻¹)
    (A.measurePreserving_flatArea_torusMulAction g⁻¹)) u v

private theorem transportDensity_one_one (g : G) :
    A.transportDensity g 1 (Lp.const 1 (latticeArea basis) (1 : ℝ)) = Lp.const 1 (latticeArea basis) (1 : ℝ) := by
  let w := Lp.const 1 (latticeArea basis) (1 : ℝ)
  let hm := A.measurePreserving_flatArea_torusMulAction g⁻¹
  have hW : ∀ᵐ q ∂latticeArea basis, w q = 1 := Lp.coeFn_const _ _ _
  apply Lp.ext
  filter_upwards [A.ae_transportDensity g 1 w, hW, hm.quasiMeasurePreserving.ae hW] with q h hq hq'
  change A.transportDensity g 1 w q = w q
  change w (A.smulHomeomorph g⁻¹ q) = 1 at hq'
  rw [h, one_mul, hq', hq]

private theorem torusPolyhedralBoundaryModTwo_complement (a b c : torusPolyhedralDensities basis)
    (hc : torusPolyhedralBoundary basis c = 0) :
    torusPolyhedralBoundaryModTwo basis (a - (c - b)) = torusPolyhedralBoundaryModTwo basis (a - b) := by
  let B := torusPolyhedralBoundary basis
  apply (torusPolyhedralBoundaryModTwo_eq_iff _ _).mpr
  apply (torusPolyhedralParity_eq_iff_even_polyhedral_boundary _ _).mpr
  refine ⟨b, ?_⟩
  change B (a - (c - b)) - B (a - b) = B b + B b
  rw [B.map_sub, B.map_sub, B.map_sub, show B c = 0 from hc]
  abel

/-- Restricting the residual and filling to invariant chains raises the
flat cost by at most the constant comparing flat and filling distances. -/
theorem invariantPolyhedralFlatCost_comparison (a b : torusPolyhedralDensities basis)
    (ha : ∀ g : G, A.transportDensity g 1 a.val = a.val)
    (hb : ∀ g : G, A.transportDensity g 1 b.val = b.val) :
    let c := Lp.const 1 (latticeArea basis) (1 : ℝ)
    torusIndicatorFlatDist (torusPolyhedralParity a) (torusPolyhedralParity b) ≤
      sInf (A.invariantPolyhedralFlatCosts a b) ∧
      sInf (A.invariantPolyhedralFlatCosts a b) ≤ min ‖a.val - b.val‖ ‖a.val - (c - b.val)‖ := by
  dsimp only
  let c : torusPolyhedralDensities basis := ⟨Lp.const 1 (latticeArea basis) (1 : ℝ), torusPolyhedralDensities_const_one⟩
  let B := torusPolyhedralBoundary basis
  have hC : B c = 0 := (torusPolyhedralBoundary_eq_zero_iff c).mpr ⟨1, by rw [Int.cast_one]⟩
  have hp : torusPolyhedralBoundaryModTwo basis (a - (c - b)) = torusPolyhedralBoundaryModTwo basis (a - b) :=
    torusPolyhedralBoundaryModTwo_complement a b c hC
  have hZero (g : G) : A.transportDensity g 1 (0 : Lp ℝ 1 (latticeArea basis)) = 0 := by
    simp [transportDensity]
  have hOne (g : G) : A.transportDensity g 1 c.val = c.val := A.transportDensity_one_one g
  have hSub {u v : torusPolyhedralDensities basis}
      (hU : ∀ g : G, A.transportDensity g 1 u.val = u.val)
      (hV : ∀ g : G, A.transportDensity g 1 v.val = v.val) (g : G) :
      A.transportDensity g 1 (u - v).val = (u - v).val := by
    change A.transportDensity g 1 (u.val - v.val) = u.val - v.val
    rw [A.transportDensity_one_sub, hU, hV]
  have hApprox (v : torusPolyhedralDensities basis) (hv : ∀ g : G, A.transportDensity g 1 v.val = v.val)
      (hEq : torusPolyhedralBoundaryModTwo basis v = torusPolyhedralBoundaryModTwo basis (a - b)) :
      ‖v.val‖ ∈ A.invariantPolyhedralFlatCosts a b := by
    refine ⟨0, v, hZero, hv, ?_, ?_⟩
    · rwa [zero_add]
    · rw [map_zero]
      change ‖v.val‖ = (0 : VectorMeasure (Torus basis) Plane).variation.real univ + ‖v.val‖
      simp
  have h₁ := hApprox (a - b) (hSub ha hb) rfl
  have h₂ := hApprox (a - (c - b)) (hSub ha (hSub hOne hb)) hp
  have hSubset := A.invariantPolyhedralFlatCosts_subset a b
  have hBound := bddBelow_torusOrientedPolyhedralFlatCosts a b
  constructor
  · rw [torusIndicatorFlatDist_eq_inf_oriented_polyhedral]
    exact le_csInf ⟨_, h₁⟩ fun r hr => csInf_le hBound (hSubset hr)
  · exact le_min (csInf_le (hBound.mono hSubset) h₁) (csInf_le (hBound.mono hSubset) h₂)

/-- On polyhedral quotient fillings, the invariant flat cost normalized
by the group order lies between the lifted flat metric and the smaller
of the two quotient filling distances. -/
theorem quotientInvariantPolyhedralFlatCost_comparison [Finite G] :
    letI := A.torusMulAction
    ∀ (f g : IndicatorFilling (torusOrbitArea G basis))
      (hf : (liftTorusOrbitFilling f).val ∈ torusPolyhedralDensities basis)
      (hg : (liftTorusOrbitFilling g).val ∈ torusPolyhedralDensities basis),
      let C := sInf (A.invariantPolyhedralFlatCosts ⟨_, hf⟩ ⟨_, hg⟩) / (Nat.card G : ℝ)
      quotientLiftedIndicatorFlatDist (IndicatorFilling.project _ f) (IndicatorFilling.project _ g) ≤ C ∧
        C ≤ min (dist f g) (dist f (IndicatorFilling.complement (torusOrbitArea G basis) g)) := by
  let _ := A.torusMulAction
  intro f g hf hg
  dsimp only
  let μ := latticeArea basis
  let ν := torusOrbitArea G basis
  let L := liftTorusOrbitFilling (G := G) (basis := basis)
  let a : torusPolyhedralDensities basis := ⟨(L f).val, hf⟩
  let b : torusPolyhedralDensities basis := ⟨(L g).val, hg⟩
  let N : ℝ := Nat.card G
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.card_pos (α := G))
  have hFix (v : IndicatorFilling ν) (h : G) : A.transportDensity h 1 (L v).val = (L v).val := by
    apply Lp.ext
    filter_upwards [A.ae_transportDensity h 1 (L v).val, A.ae_affineInvariant_liftTorusOrbitFilling h v]
      with x hx hv
    rw [hx, one_mul]
    exact hv
  have hParity (v : IndicatorFilling ν) (hv : (L v).val ∈ torusPolyhedralDensities basis) :
      torusPolyhedralParity ⟨(L v).val, hv⟩ = IndicatorFilling.project μ (L v) := by
    unfold torusPolyhedralParity
    congr 1
    exact Subtype.ext (densityParity_eq_of_indicator (L v))
  have h := A.invariantPolyhedralFlatCost_comparison a b (hFix f) (hFix g)
  have hMin : torusFillingDistance (L f) (L g) =
      N * min (dist f g) (dist f (IndicatorFilling.complement ν g)) := by
    have h₁ : ‖(L f).val - (L g).val‖ = dist (L f) (L g) := by rw [Subtype.dist_eq, dist_eq_norm]
    have h₂ : ‖(L f).val - (IndicatorFilling.complement μ (L g)).val‖ =
        dist (L f) (L (IndicatorFilling.complement ν g)) := by
      have hComp : L (IndicatorFilling.complement ν g) = IndicatorFilling.complement μ (L g) :=
        liftTorusOrbitFilling_complement g
      rw [hComp, Subtype.dist_eq, dist_eq_norm]
    rw [torusFillingDistance, h₁, h₂, dist_liftTorusOrbitFilling f g,
      dist_liftTorusOrbitFilling f (IndicatorFilling.complement ν g),
      mul_min_of_nonneg _ _ hN.le]
  constructor
  · unfold quotientLiftedIndicatorFlatDist
    rw [liftTorusOrbitFillingClass_project, liftTorusOrbitFillingClass_project,
      ← hParity f hf, ← hParity g hg]
    exact div_le_div_of_nonneg_right h.1 hN.le
  · apply (div_le_iff₀ hN).mpr
    rw [mul_comm, ← hMin]
    exact h.2

end MinMax.FlatTorus.AffineTorusAction
