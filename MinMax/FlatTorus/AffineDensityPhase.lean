import MinMax.FlatTorus.AffineDensityRepresentatives

/-!
# The affine phase in the linear-reference normalization

Changing from the linear reference to the straight lattice loop shifts
every phase at the given label by the same unimodular constant.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

variable {basis : LatticeBasis}

theorem torusAreaHalfPhase_eq_of_same_boundary_and_parity
    {u v : Lp ℝ 1 (latticeArea basis)}
    (hu : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, u x = k)
    (hv : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, v x = k)
    (hbd : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = areaDensityBoundary ω.val ω.property v)
    (hp : densityParity u = densityParity v) : torusAreaHalfPhase u = torusAreaHalfPhase v := by
  let N := areaProbabilityDensity basis
  have hInt (w : Lp ℝ 1 (latticeArea basis))
      (h : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, w x = k) :
      ∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, N w x = k := by
    rw [ae_latticeArea_eq_probability] at h
    filter_upwards [coeFn_areaProbabilityDensity w, h] with x hx ⟨k, hk⟩
    exact ⟨k, hx.trans hk⟩
  apply densityHalfAreaPhase_eq_of_same_boundary_and_parity (hInt u hu) (hInt v hv)
  · funext ω
    have he := hbd ω
    rw [areaDensityBoundary_eq_normalized, areaDensityBoundary_eq_normalized] at he
    exact mul_left_cancel₀ (abs_ne_zero.mpr (signedLatticeArea_ne_zero basis)) he
  · rw [← areaProbabilityDensity_densityParity, ← areaProbabilityDensity_densityParity, hp]

/-- Write a flat-area half phase as the exponential of half the normalized integral. -/
theorem torusAreaHalfPhase_eq_areaExp (u : Lp ℝ 1 (latticeArea basis)) :
    torusAreaHalfPhase u = areaExp (((∫ x, u x ∂latticeArea basis) / |signedLatticeArea basis|) / 2) := by
  change areaExp ((∫ x, areaProbabilityDensity basis u x ∂latticeProbability basis) / 2) = _
  rw [integral_areaProbabilityDensity]

private theorem straight_density_at_even_label
    {U : VectorMeasure (Torus basis) Plane} {z : lattice basis}
    (hUL : U univ = (2 : ℝ) • (z : Plane))
    {u b : Lp ℝ 1 (latticeArea basis)}
    (hu : HasTorusRelativeDensity U u)
    (hb : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, b x = k)
    (hB : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property b =
      latticeReferenceEval (z : Plane) ω.val - translatedReferenceLoopEval 0 (z : Plane) ω.val) :
    let w := u + (2 : ℝ) • b
    (∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, w x = k) ∧ densityParity w = densityParity u ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property w =
        vectorMeasureOneFormEval U ω.val - 2 * translatedReferenceLoopEval 0 (z : Plane) ω.val) ∧
      (∫ x, w x ∂latticeArea basis) = (∫ x, u x ∂latticeArea basis) + 2 * ∫ x, b x ∂latticeArea basis := by
  intro w
  have hNeg : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, (-b) x = k := by
    filter_upwards [hb, Lp.coeFn_neg b] with x ⟨k, hk⟩ he
    exact ⟨-k, by rw [he, Pi.neg_apply, hk, Int.cast_neg]⟩
  have he : u - (2 : ℝ) • (-b) = w := by rw [smul_neg, sub_neg_eq_add]
  obtain ⟨hi, hp⟩ := he ▸ densityParity_sub_two_smul u (-b) hu.1 hNeg
  refine ⟨hi, hp, ?_, ?_⟩
  · intro ω
    change areaDensityBoundary ω.val ω.property (u + (2 : ℝ) • b) = _
    rw [map_add, map_smul, hu.2 ω.val ω.property, hUL, hB]
    simp only [latticeReferenceEval, map_smul, Finsupp.smul_apply, smul_eq_mul]
    ring
  · change (∫ x, (u + (2 : ℝ) • b) x ∂latticeArea basis) = _
    calc
      _ = ∫ x, u x + 2 * b x ∂latticeArea basis := integral_congr_ae (by
        filter_upwards [Lp.coeFn_add u ((2 : ℝ) • b), Lp.coeFn_smul (2 : ℝ) b] with x hx hb'
        rw [hx, Pi.add_apply, hb', Pi.smul_apply, smul_eq_mul])
      _ = _ := by
        rw [integral_add (L1.integrable_coeFn u) ((L1.integrable_coeFn b).const_mul 2), integral_const_mul]

namespace AffineTorusAction

variable {G : Type*} [Group G] (A : AffineTorusAction G basis)

set_option maxHeartbeats 1050000 in
/-- The affine half-area formula for the linear reference includes the
fixed shift from the straight lattice reference at the prescribed label. -/
theorem torusAreaHalfPhase_affine_linear_reference
    (g : G) {t : Plane} (ht : (t : Torus basis) = A.translation g) (z : lattice basis)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hFrequency : A.linear g (frequencyDirection basis (z : Plane)) = s • frequencyDirection basis (z : Plane))
    (E : IndicatorFilling (latticeArea basis))
    (hInvar : ∀ᵐ x ∂latticeArea basis, E.val (A.smulHomeomorph g⁻¹ x) = E.val x)
    (U V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hV : V = (s * LinearMap.det (A.linear g).toLinearMap) • A.pushVectorMeasure g U)
    (hUL : U univ = (2 : ℝ) • (z : Plane)) (hVL : V univ = (2 : ℝ) • (z : Plane))
    {u v b : Lp ℝ 1 (latticeArea basis)}
    (hu : HasTorusRelativeDensity U u) (hv : HasTorusRelativeDensity V v)
    (huP : densityParity u = E.val) (hvP : densityParity v = E.val)
    (hb : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, b x = k)
    (hB : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property b =
      latticeReferenceEval (z : Plane) ω.val - translatedReferenceLoopEval 0 (z : Plane) ω.val) :
    let a := signedLatticeArea basis * detInBasis basis (z : Plane) t / |signedLatticeArea basis|
    let r := (∫ x, b x ∂latticeArea basis) / |signedLatticeArea basis|
    torusAreaHalfPhase v =
      areaExp (-a + (s - 1) * r) *
        areaExp (s * (((∫ x, u x ∂latticeArea basis) / |signedLatticeArea basis|) / 2)) := by
  intro a r
  let us := u + (2 : ℝ) • b
  let vs := v + (2 : ℝ) • b
  obtain ⟨hUI, hUP, hUB, hUM⟩ := straight_density_at_even_label hUL hu hb hB
  obtain ⟨hVI, hVP, hVB, hVM⟩ := straight_density_at_even_label hVL hv hb hB
  have hUsP : densityParity us = E.val := hUP.trans huP
  have hVsP : densityParity vs = E.val := hVP.trans hvP
  have huParity : ∀ᵐ x ∂latticeArea basis, densityParityValue (us x) = E.val x := by
    filter_upwards [coeFn_densityParity us] with x hx
    exact hx.symm.trans (congrArg (fun y : Lp ℝ 1 (latticeArea basis) => y x) hUsP)
  have hInv : ∀ᵐ x ∂latticeArea basis,
      densityParityValue (us (A.smulHomeomorph g⁻¹ x)) = densityParityValue (us x) := by
    have hmp := A.measurePreserving_flatArea_torusMulAction g⁻¹
    filter_upwards [hmp.quasiMeasurePreserving.ae huParity, hInvar, huParity] with x hx he hy
    exact hx.trans (he.trans hy.symm)
  obtain ⟨q, hq, hQI, hQP, hQB, hQPhase⟩ := A.exists_affine_halfArea_density g ht z s hs hFrequency
    (fun ω => vectorMeasureOneFormEval U ω.val) us (L1.integrable_coeFn us) hUI hInv
    (fun ω => (areaDensityBoundary_apply ω.val ω.property us).symm.trans (hUB ω))
  let Q := (memLp_one_iff_integrable.mpr hq).toLp q
  have hQ : (⇑Q : Torus basis → ℝ) =ᵐ[latticeArea basis] q := MemLp.coeFn_toLp _
  have hiQ : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, Q x = k := by
    filter_upwards [hQ, hQI] with x hx ⟨k, hk⟩
    exact ⟨k, hx.trans hk⟩
  have hpQ : densityParity Q = densityParity vs := by
    apply Lp.ext
    filter_upwards [coeFn_densityParity Q, hQ, hQP, coeFn_densityParity us] with x h₁ h₂ h₃ h₄
    rw [hVsP.trans hUsP.symm, h₁, h₂, h₃, h₄]
  have hbQ (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property Q = areaDensityBoundary ω.val ω.property vs := by
    rw [hVB ω, areaDensityBoundary_apply]
    calc
      _ = ∫ x, q x * exteriorDerivativeCoefficient ω.val x ∂latticeArea basis :=
        integral_congr_ae (hQ.mono fun x hx => congrArg (· * exteriorDerivativeCoefficient ω.val x) hx)
      _ = _ := (hQB ω).trans (by
        rw [hV, vectorMeasureOneFormEval_smul, A.vectorMeasureOneFormEval_pushVectorMeasure]
        rfl)
  have hPh := torusAreaHalfPhase_eq_of_same_boundary_and_parity hiQ hVI hbQ hpQ
  have hQMean : (∫ x, Q x ∂latticeProbability basis) = ∫ x, q x ∂latticeProbability basis := by
    rw [ae_latticeArea_eq_probability] at hQ
    exact integral_congr_ae hQ
  have huMean : (∫ x, us x ∂latticeProbability basis) = (∫ x, us x ∂latticeArea basis) /
      |signedLatticeArea basis| := by
    rw [← integral_areaProbabilityDensity us]
    exact integral_congr_ae (coeFn_areaProbabilityDensity us).symm
  have hQNormalized : torusAreaHalfPhase Q = areaExp ((∫ x, q x ∂latticeProbability basis) / 2) := by
    change areaExp ((∫ x, areaProbabilityDensity basis Q x ∂latticeProbability basis) / 2) = _
    rw [integral_congr_ae (coeFn_areaProbabilityDensity Q), hQMean]
  rw [hQNormalized] at hPh
  have hVphase : torusAreaHalfPhase vs = areaExp r * torusAreaHalfPhase v := by
    rw [torusAreaHalfPhase_eq_areaExp vs, torusAreaHalfPhase_eq_areaExp v, hVM, ← areaExp_add]
    congr 1
    dsimp [r]
    ring
  apply mul_left_cancel (a := areaExp r)
  rw [← hVphase, hPh.symm, hQPhase, huMean, hUM]
  simp_rw [← areaExp_add]
  congr 1
  dsimp [a, r]
  ring

end AffineTorusAction
end MinMax.FlatTorus
