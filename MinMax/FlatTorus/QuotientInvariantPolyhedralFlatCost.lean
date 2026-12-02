import MinMax.FlatTorus.TorusAmbientPolyhedralFlatCost
import MinMax.FlatTorus.QuotientPolyhedralApproximation
import MinMax.FlatTorus.AffineInvariantFlatResidual

/-! # Flat decompositions by invariant polyhedral fillings -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open scoped ENNReal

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

private theorem transportDensity_one_densityParity (g : G) (u : Lp ℝ 1 (latticeArea basis)) :
    A.transportDensity g 1 (densityParity u) = densityParity (A.transportDensity g 1 u) := by
  apply Lp.ext
  have hmp := (A.measurePreserving_flatArea_torusMulAction g⁻¹).quasiMeasurePreserving
  filter_upwards [A.ae_transportDensity g 1 (densityParity u), A.ae_transportDensity g 1 u,
    hmp.ae (coeFn_densityParity u), coeFn_densityParity (A.transportDensity g 1 u)] with q hL hU hSource hR
  rw [hL, one_mul, hR, hU, one_mul]
  exact hSource

private theorem norm_parity_sum_sub_indicator (e v : IndicatorFilling (latticeArea basis)) :
    ‖densityParity (e.val + v.val) - e.val‖ = ‖v.val‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (densityParity (e.val + v.val)) e.val, coeFn_densityParity (e.val + v.val),
    Lp.coeFn_add e.val v.val, e.property, v.property] with q hSub hParity hAdd hE hV
  have h₁ : densityParityValue (1 : ℝ) = 1 := by
    rw [← Int.cast_one (R := ℝ), densityParityValue_intCast]
    norm_num
  have h₂ : densityParityValue (2 : ℝ) = 0 := by
    rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, densityParityValue_intCast]
    norm_num
  rw [hSub, Pi.sub_apply, hParity, hAdd, Pi.add_apply]
  rcases hE with he | he <;> rcases hV with hv | hv <;>
    norm_num [he, hv, h₁, h₂, densityParityValue_zero]

/-- Invariant projected polyhedral residuals and fillings give exactly the
ambient torus flat distance of two invariant boundary classes. -/
theorem invariantPolyhedralFlatCost_eq_flatDist [Fintype G]
    (a b : torusPolyhedralDensities basis)
    (ha : ∀ g : G, A.transportDensity g 1 a.val = a.val)
    (hb : ∀ g : G, A.transportDensity g 1 b.val = b.val) :
    sInf (A.invariantPolyhedralFlatCosts a b) = torusIndicatorFlatDist (torusPolyhedralParity a) (torusPolyhedralParity b) := by
  refine le_antisymm ?_ (A.invariantPolyhedralFlatCost_comparison a b ha hb).1
  rw [torusIndicatorFlatDist_eq_inf_oriented_polyhedral]
  have hNE : (torusOrientedPolyhedralFlatCosts a b).Nonempty := by
    refine ⟨_, 0, a - b, ?_, rfl⟩
    rw [zero_add]
  apply le_csInf hNE
  rintro _ ⟨e, v, heq, rfl⟩
  let B := torusPolyhedralBoundaryModTwo basis
  let D := torusPolyhedralBoundary basis
  let c := densityParityFilling (e + v).val (ae_integer_of_mem_torusPolyhedralDensities (e + v).property)
  let t := densityParityFilling (a - b).val (ae_integer_of_mem_torusPolyhedralDensities (a - b).property)
  have ht (g : G) : A.transportIndicatorFilling g t = t := by
    apply Subtype.ext
    change A.transportDensity g 1 (densityParity (a.val - b.val)) = densityParity (a.val - b.val)
    rw [A.transportDensity_one_densityParity, A.transportDensity_one_sub, ha, hb]
  have hClass : IndicatorFilling.project (latticeArea basis) c = IndicatorFilling.project (latticeArea basis) t :=
    (torusPolyhedralBoundaryModTwo_eq_iff _ _).mp heq
  have hc (g : G) : A.transportIndicatorFilling g c = c := by
    rcases (IndicatorFilling.project_eq_iff (latticeArea basis)).mp hClass with h | h
    · rw [h, ht]
    · rw [h, A.transportIndicatorFilling_complement, ht]
  let E := densityParityFilling e.val (ae_integer_of_mem_torusPolyhedralDensities e.property)
  let V := densityParityFilling v.val (ae_integer_of_mem_torusPolyhedralDensities v.property)
  let Eₚ : torusPolyhedralDensities basis := ⟨E.val, densityParity_mem_torusPolyhedralDensities e⟩
  have hMismatch : ‖c.val - E.val‖ = ‖V.val‖ := by
    change ‖densityParity (e.val + v.val) - E.val‖ = _
    rw [← densityParity_add_parities _ _ (ae_integer_of_mem_torusPolyhedralDensities e.property)
      (ae_integer_of_mem_torusPolyhedralDensities v.property)]
    exact norm_parity_sum_sub_indicator E V
  obtain ⟨f, hf, hfInv, hCost⟩ := A.exists_invariantPolyhedralIndicator_perimeter_add_mismatch_le c E hc Eₚ.property
  let F : torusPolyhedralDensities basis := ⟨f.val, hf⟩
  let C : torusPolyhedralDensities basis := ⟨c.val, densityParity_mem_torusPolyhedralDensities (e + v)⟩
  have hB : B C = B (a - b) := by
    apply (torusPolyhedralBoundaryModTwo_eq_iff _ _).mpr
    calc
      torusPolyhedralParity C = IndicatorFilling.project (latticeArea basis) c := by
        apply congrArg (IndicatorFilling.project (latticeArea basis))
        exact Subtype.ext (densityParity_eq_of_indicator c)
      _ = torusPolyhedralParity (a - b) := hClass
  have hFInv (g : G) : A.transportDensity g 1 F.val = F.val := congrArg Subtype.val (hfInv g)
  have hFillInv (g : G) : A.transportDensity g 1 (C - F).val = (C - F).val := by
    change A.transportDensity g 1 (c.val - f.val) = c.val - f.val
    rw [A.transportDensity_one_sub, hFInv g]
    exact congrArg (fun w : Lp ℝ 1 (latticeArea basis) => w - f.val) (congrArg Subtype.val (hc g))
  have hPer (w : torusPolyhedralDensities basis) : torusAreaDensityPerimeter w.val = (D w).val.variation univ :=
    torusAreaDensityPerimeter_eq_variation_univ _ _ (torusPolyhedralBoundary_apply w)
  have hEFin : torusAreaDensityPerimeter E.val ≠ ∞ := by
    change torusAreaDensityPerimeter Eₚ.val ≠ ∞
    rw [hPer]
    exact measure_ne_top _ _
  have hFFin : torusAreaDensityPerimeter f.val ≠ ∞ := by
    change torusAreaDensityPerimeter F.val ≠ ∞
    rw [hPer]
    exact measure_ne_top _ _
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hEFin, ENNReal.ofReal_ne_top⟩) hCost
  rw [ENNReal.toReal_add hFFin ENNReal.ofReal_ne_top, ENNReal.toReal_add hEFin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (norm_nonneg _), hMismatch] at hReal
  have hPE : (torusAreaDensityPerimeter E.val).toReal ≤ (D e).val.variation.real univ := by
    change (torusAreaDensityPerimeter Eₚ.val).toReal ≤ _
    rw [hPer]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (torusAreaDensityParityBoundary_variation_le e.val
      (D e).val (D Eₚ).val (torusPolyhedralBoundary_apply e) (torusPolyhedralBoundary_apply Eₚ) univ)
  let r := (D F).val.variation.real univ + ‖(C - F).val‖
  have hr : r ∈ A.invariantPolyhedralFlatCosts a b := by
    refine ⟨F, C - F, hFInv, hFillInv, ?_, rfl⟩
    rw [show F + (C - F) = C by abel]
    exact hB
  have hBound := (bddBelow_torusOrientedPolyhedralFlatCosts a b).mono (A.invariantPolyhedralFlatCosts_subset a b)
  refine (csInf_le hBound hr).trans ?_
  have hR : r ≤ (torusAreaDensityPerimeter E.val).toReal + ‖V.val‖ := by
    change ((D F).val.variation univ).toReal + ‖c.val - f.val‖ ≤ _
    rw [← hPer F]
    exact hReal
  exact hR.trans (add_le_add hPE (norm_densityParity_le v.val))

/-- The normalized invariant polyhedral cost is precisely the lifted
quotient flat distance on polyhedral fillings. -/
theorem quotientInvariantPolyhedralFlatCost_eq_lifted [Fintype G] :
    letI := A.torusMulAction
    ∀ (f g : IndicatorFilling (torusOrbitArea G basis))
      (hf : (liftTorusOrbitFilling f).val ∈ torusPolyhedralDensities basis)
      (hg : (liftTorusOrbitFilling g).val ∈ torusPolyhedralDensities basis),
      sInf (A.invariantPolyhedralFlatCosts ⟨_, hf⟩ ⟨_, hg⟩) / (Nat.card G : ℝ) =
        quotientLiftedIndicatorFlatDist (IndicatorFilling.project _ f) (IndicatorFilling.project _ g) := by
  let _ := A.torusMulAction
  intro f g hf hg
  let μ := latticeArea basis
  let L := liftTorusOrbitFilling (G := G) (basis := basis)
  have hFix (v : IndicatorFilling (torusOrbitArea G basis)) (k : G) :
      A.transportDensity k 1 (L v).val = (L v).val := by
    apply Lp.ext
    filter_upwards [A.ae_transportDensity k 1 (L v).val, A.ae_affineInvariant_liftTorusOrbitFilling k v]
      with x hx hv
    rw [hx, one_mul]
    exact hv
  have hParity (v : IndicatorFilling (torusOrbitArea G basis)) (hv : (L v).val ∈ torusPolyhedralDensities basis) :
      torusPolyhedralParity ⟨_, hv⟩ = IndicatorFilling.project μ (L v) := by
    apply congrArg (IndicatorFilling.project μ)
    exact Subtype.ext (densityParity_eq_of_indicator (L v))
  rw [A.invariantPolyhedralFlatCost_eq_flatDist _ _ (hFix f) (hFix g), hParity f hf, hParity g hg]
  unfold quotientLiftedIndicatorFlatDist
  rw [liftTorusOrbitFillingClass_project, liftTorusOrbitFillingClass_project]

end MinMax.FlatTorus.AffineTorusAction
