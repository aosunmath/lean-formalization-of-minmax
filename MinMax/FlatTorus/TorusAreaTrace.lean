import MinMax.FlatTorus.AreaPhase
import MinMax.FlatTorus.TorusBVCompactness
import MinMax.VolumeSpectrum.IntegralDensityParity

/-!
# The area phase of a torus density

The distributional boundary and the parity of an integral density determine
its half-area phase. On families with bounded distributional variation, the
phase depends continuously on these two data.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology

variable {basis : LatticeBasis}

/-- Smooth periodic one-forms, viewed as distributional boundary tests. -/
abbrev SmoothTorusOneForm (basis : LatticeBasis) :=
  {ω : ContinuousOneForm basis // ContDiff ℝ 1 (fun x : Plane => ω (x : Torus basis))}

/-- The values of the distributional boundary on all smooth periodic
one-forms, with the product topology of pointwise evaluation. -/
noncomputable def densityBoundaryTrace (basis : LatticeBasis) :
    C(Lp ℝ 1 (latticeProbability basis), SmoothTorusOneForm basis → ℝ) where
  toFun u ω := ∫ x, u x * exteriorDerivativeCoefficient ω.val x ∂latticeProbability basis
  continuous_toFun := by
    apply continuous_pi
    intro ω
    let d : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω.val,
      LatticePolygon.continuous_exteriorDerivativeCoefficient ω.val ω.property⟩
    exact (integralAgainstBoundedTest (latticeProbability basis) d
      d.continuous.aestronglyMeasurable (Eventually.of_forall d.norm_coe_le_norm)).continuous

/-- A mass bound for the normalized distributional boundary supplies
the variation bound used for compactness. -/
theorem torusVariationBound_of_densityBoundaryTrace {u : Lp ℝ 1 (latticeProbability basis)}
    {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ ω : SmoothTorusOneForm basis, ‖densityBoundaryTrace basis u ω‖ ≤ B * ‖ω.val‖) :
    TorusVariationBound u B := by
  intro ψ hψ v
  obtain ⟨ω, hω, hnorm, he⟩ := exists_exteriorDerivative_eq_testDerivative ψ hψ v
  have h := hbd ⟨ω, hω⟩
  change ‖∫ x, u x * exteriorDerivativeCoefficient ω x ∂latticeProbability basis‖ ≤ _ at h
  simp only [he] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hnorm hB).trans_eq (by ring))

private theorem densityBoundaryTrace_eq_zero_normalized {u v : Lp ℝ 1 (latticeProbability basis)}
    (h : densityBoundaryTrace basis u = densityBoundaryTrace basis v) :
    (fun x => u x - v x) =ᵐ[latticeProbability basis]
      fun _ => (∫ x, u x ∂latticeProbability basis) - ∫ x, v x ∂latticeProbability basis := by
  have hu := L1.integrable_coeFn u
  have hv := L1.integrable_coeFn v
  have he := ae_eq_average_of_zero_normalized_boundary (hu.sub hv) (fun ω hω => ?_)
  · change (fun x => u x - v x) =ᵐ[latticeProbability basis]
      (fun _ => ∫ y, u y - v y ∂latticeProbability basis) at he
    rwa [integral_sub hu hv] at he
  · have hw := congrFun h ⟨ω, hω⟩
    let d : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
      LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
    change (∫ x, u x * d x ∂latticeProbability basis) = (∫ x, v x * d x ∂latticeProbability basis) at hw
    change (∫ x, (u x - v x) * d x ∂latticeProbability basis) = 0
    simp_rw [sub_mul]
    rw [integral_sub (integral_mul_continuousMap_integrable hu d)
      (integral_mul_continuousMap_integrable hv d), hw, sub_self]

/-- Subtracting a constant does not change the distributional boundary. -/
theorem densityBoundaryTrace_sub_const (u : Lp ℝ 1 (latticeProbability basis)) (c : ℝ) :
    densityBoundaryTrace basis (u - Lp.const 1 (latticeProbability basis) c) =
      densityBoundaryTrace basis u := by
  let μ := latticeProbability basis
  let v := Lp.const 1 μ c
  funext ω
  let d : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω.val,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω.val ω.property⟩
  change (∫ x, (u - v) x * d x ∂μ) = ∫ x, u x * d x ∂μ
  have he : (fun x => (u - v) x * d x) =ᵐ[μ] fun x => (u x - c) * d x := by
    filter_upwards [Lp.coeFn_sub u v, Lp.coeFn_const (p := 1) (μ := μ) c] with x hx hv
    change v x = c at hv
    rw [hx, Pi.sub_apply, hv]
  have hd := d.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  rw [integral_congr_ae he]
  simp only [sub_mul]
  rw [integral_sub (integral_mul_continuousMap_integrable (L1.integrable_coeFn u) d) (hd.const_mul c),
    integral_const_mul]
  change _ - c * (∫ x, exteriorDerivativeCoefficient ω.val x ∂latticeProbability basis) = _
  rw [integral_exteriorDerivativeCoefficient_probability_eq_zero ω.val ω.property, mul_zero, sub_zero]

/-- The signed half-area phase of a specific top-degree density. -/
noncomputable def densityHalfAreaPhase (basis : LatticeBasis) :
    C(Lp ℝ 1 (latticeProbability basis), Circle) :=
  ⟨fun u => areaExp ((∫ x, u x ∂latticeProbability basis) / 2),
    (Circle.exp.continuous.comp (continuous_const.mul
      (MeasureTheory.continuous_integral.div_const (2 : ℝ))))⟩

private theorem exists_mean_diff_of_same_boundary {u v : Lp ℝ 1 (latticeProbability basis)}
    (hu : ∀ᵐ x ∂latticeProbability basis, ∃ m : ℤ, u x = m)
    (hv : ∀ᵐ x ∂latticeProbability basis, ∃ n : ℤ, v x = n)
    (hbd : densityBoundaryTrace basis u = densityBoundaryTrace basis v)
    {R : ℝ → ℝ → Prop} (hR : ∀ᵐ x ∂latticeProbability basis, R (densityParity u x) (densityParity v x)) :
    ∃ m n : ℤ, (∫ x, u x ∂latticeProbability basis) - (∫ x, v x ∂latticeProbability basis) =
        ((m - n : ℤ) : ℝ) ∧ R ((m % 2 : ℤ) : ℝ) ((n % 2 : ℤ) : ℝ) := by
  let μ := latticeProbability basis
  let a := ∫ x, u x ∂μ
  let b := ∫ x, v x ∂μ
  have h : ∀ᵐ x ∂μ, ∃ m n : ℤ, a - b = ((m - n : ℤ) : ℝ) ∧
      R ((m % 2 : ℤ) : ℝ) ((n % 2 : ℤ) : ℝ) := by
    filter_upwards [hu, hv, densityBoundaryTrace_eq_zero_normalized hbd,
      coeFn_densityParity u, coeFn_densityParity v, hR] with
      x ⟨m, hm⟩ ⟨n, hn⟩ hx hpu hpv hp
    refine ⟨m, n, ?_, ?_⟩
    · change u x - v x = a - b at hx
      rw [← hx, hm, hn, Int.cast_sub]
    · rwa [hpu, hpv, hm, hn, densityParityValue_intCast, densityParityValue_intCast] at hp
  obtain ⟨_, m, n, hm, hn⟩ := h.exists
  exact ⟨m, n, hm, hn⟩

/-- Fixed boundary and parity determine the half-area phase. -/
theorem densityHalfAreaPhase_eq_of_same_boundary_and_parity
    {u v : Lp ℝ 1 (latticeProbability basis)}
    (hu : ∀ᵐ x ∂latticeProbability basis, ∃ m : ℤ, u x = m)
    (hv : ∀ᵐ x ∂latticeProbability basis, ∃ n : ℤ, v x = n)
    (hbd : densityBoundaryTrace basis u = densityBoundaryTrace basis v)
    (hParity : densityParity u = densityParity v) :
    densityHalfAreaPhase basis u = densityHalfAreaPhase basis v := by
  let a := ∫ x, u x ∂latticeProbability basis
  let b := ∫ x, v x ∂latticeProbability basis
  obtain ⟨m, n, hmean, hmod⟩ := exists_mean_diff_of_same_boundary hu hv hbd (R := Eq)
    (Eventually.of_forall fun x => congrArg (fun w : Lp ℝ 1 (latticeProbability basis) => w x) hParity)
  have hp : m % 2 = n % 2 := by exact_mod_cast hmod
  let k : ℤ := (m - n) / 2
  have hk : m - n = 2 * k := by dsimp [k]; omega
  have hr : a / 2 = b / 2 + (k : ℝ) := by
    rw [hk, Int.cast_mul, Int.cast_ofNat] at hmean
    linarith
  change areaExp (a / 2) = areaExp (b / 2)
  rw [hr, areaExp_add, areaExp_intCast, mul_one]

/-- Complementary parities with the same boundary give opposite half-area phases. -/
theorem densityHalfAreaPhase_eq_neg_of_same_boundary_and_complementary_parity
    {u v : Lp ℝ 1 (latticeProbability basis)}
    (hu : ∀ᵐ x ∂latticeProbability basis, ∃ m : ℤ, u x = m)
    (hv : ∀ᵐ x ∂latticeProbability basis, ∃ n : ℤ, v x = n)
    (hbd : densityBoundaryTrace basis u = densityBoundaryTrace basis v)
    (hParity : ∀ᵐ x ∂latticeProbability basis, densityParity u x = 1 - densityParity v x) :
    densityHalfAreaPhase basis u = -densityHalfAreaPhase basis v := by
  let a := ∫ x, u x ∂latticeProbability basis
  let b := ∫ x, v x ∂latticeProbability basis
  obtain ⟨m, n, hmean, hmod⟩ := exists_mean_diff_of_same_boundary hu hv hbd
    (R := fun r s => r = 1 - s) hParity
  have hp : m % 2 = 1 - n % 2 := by exact_mod_cast hmod
  let k : ℤ := (m - n) / 2
  have hk : m - n = 2 * k + 1 := by dsimp [k]; omega
  have hr : a / 2 = b / 2 + (k : ℝ) + 1 / 2 := by
    rw [hk, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at hmean
    linarith
  change areaExp (a / 2) = -areaExp (b / 2)
  rw [hr, areaExp_add, areaExp_add, areaExp_intCast, mul_one, areaExp_half]
  apply Subtype.ext
  change (areaExp (b / 2) : ℂ) * (-1) = -(areaExp (b / 2) : ℂ)
  rw [mul_neg, mul_one]

/-- The square of the half-area phase is determined by the integral
density's boundary alone. -/
theorem densityHalfAreaPhase_sq_eq_of_same_boundary {u v : Lp ℝ 1 (latticeProbability basis)}
    (hu : ∀ᵐ x ∂latticeProbability basis, ∃ m : ℤ, u x = m)
    (hv : ∀ᵐ x ∂latticeProbability basis, ∃ n : ℤ, v x = n)
    (hbd : densityBoundaryTrace basis u = densityBoundaryTrace basis v) :
    densityHalfAreaPhase basis u ^ 2 = densityHalfAreaPhase basis v ^ 2 := by
  let a := ∫ x, u x ∂latticeProbability basis
  let b := ∫ x, v x ∂latticeProbability basis
  obtain ⟨m, n, hmean, _⟩ := exists_mean_diff_of_same_boundary hu hv hbd (R := fun _ _ => True)
    (Eventually.of_forall fun _ => trivial)
  have hr : a = b + ((m - n : ℤ) : ℝ) := by linarith
  change areaExp (a / 2) ^ 2 = areaExp (b / 2) ^ 2
  rw [areaExp_half_area_sq, areaExp_half_area_sq, hr, areaExp_add, areaExp_intCast, mul_one]

/-- An integral filling of half the boundary difference supplies the
area correction between the half-area phases for identical parities. -/
theorem densityHalfAreaPhase_eq_mul_of_half_difference
    {u v a : Lp ℝ 1 (latticeProbability basis)}
    (hu : ∀ᵐ x ∂latticeProbability basis, ∃ m : ℤ, u x = m)
    (hv : ∀ᵐ x ∂latticeProbability basis, ∃ n : ℤ, v x = n)
    (ha : ∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, a x = k)
    (hbd : densityBoundaryTrace basis (u - (2 : ℝ) • a) = densityBoundaryTrace basis v)
    (hp : densityParity u = densityParity v) :
    densityHalfAreaPhase basis u =
      areaExp (∫ x, a x ∂latticeProbability basis) * densityHalfAreaPhase basis v := by
  let μ := latticeProbability basis
  let w := u - (2 : ℝ) • a
  obtain ⟨hint, hparity⟩ := densityParity_sub_two_smul u a hu ha
  have hphase := densityHalfAreaPhase_eq_of_same_boundary_and_parity hint hv hbd (hparity.trans hp)
  change areaExp ((∫ x, w x ∂μ) / 2) = areaExp ((∫ x, v x ∂μ) / 2) at hphase
  have hmean : (∫ x, w x ∂μ) = (∫ x, u x ∂μ) - 2 * ∫ x, a x ∂μ := by
    simp only [w, ← L1.integral_eq_integral, L1.integral_sub, L1.integral_smul, smul_eq_mul]
  have he : (∫ x, u x ∂μ) / 2 = (∫ x, a x ∂μ) + (∫ x, w x ∂μ) / 2 := by linarith
  change areaExp ((∫ x, u x ∂μ) / 2) = areaExp (∫ x, a x ∂μ) * areaExp ((∫ x, v x ∂μ) / 2)
  rw [he, areaExp_add, hphase]

/-- The normalized integral density choices for phases with a common
distributional variation bound. -/
abbrev EvenNormalizedDensity (basis : LatticeBasis) (B : ℝ) :=
  {u : Lp ℝ 1 (latticeProbability basis) |
    (∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, u x = k) ∧
      (∫ x, u x ∂latticeProbability basis) ∈ Icc 0 2 ∧ TorusVariationBound u B}

/-- Record the boundary and parity of an integral-density choice. -/
noncomputable def densityAreaData (basis : LatticeBasis) (B : ℝ) :
    C(EvenNormalizedDensity basis B,
      (SmoothTorusOneForm basis → ℝ) × Lp ℝ 1 (latticeProbability basis)) :=
  ⟨fun u => (densityBoundaryTrace basis u.val, densityParity u.val),
    ((densityBoundaryTrace basis).continuous.comp continuous_subtype_val).prodMk
      (lipschitzWith_densityParity.continuous.comp continuous_subtype_val)⟩

/-- Every integral density with bounded variation is represented in the
compact normalized space, with identical boundary and parity data. -/
theorem exists_evenNormalizedDensity (u : Lp ℝ 1 (latticeProbability basis)) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, u x = k) (hvar : TorusVariationBound u B) :
    ∃ v : EvenNormalizedDensity basis B,
      densityAreaData basis B v = (densityBoundaryTrace basis u, densityParity u) := by
  let μ := latticeProbability basis
  obtain ⟨k, hmean, hvar', _⟩ := exists_even_normalization_of_variation (L1.integrable_coeFn u) hB hvar
  let c := Lp.const 1 μ (2 * (k : ℝ))
  let v := u - c
  have he : v =ᵐ[μ] fun x => u x - 2 * (k : ℝ) := by
    filter_upwards [Lp.coeFn_sub u c, Lp.coeFn_const (p := 1) (μ := μ) (2 * (k : ℝ))] with x hx hc
    change c x = 2 * (k : ℝ) at hc
    rw [hx, Pi.sub_apply, hc]
  have hint : ∀ᵐ x ∂μ, ∃ n : ℤ, v x = n := by
    filter_upwards [hu, he] with x ⟨n, hn⟩ hx
    exact ⟨n - 2 * k, by rw [hx, hn]; push_cast; rfl⟩
  have hm : (∫ x, v x ∂μ) ∈ Icc 0 2 := by
    rw [integral_congr_ae he]
    exact ⟨hmean.1, hmean.2.le⟩
  have hvarv : TorusVariationBound v B := by
    intro ψ hψ w
    have h := hvar' ψ hψ w
    rw [integral_congr_ae (he.mono fun x hx => congrArg (· * testDerivative ψ x w) hx)]
    exact h
  exact ⟨⟨v, hint, hm, hvarv⟩,
    Prod.ext (densityBoundaryTrace_sub_const u _) (densityParity_sub_even u hu k)⟩

/-- The phase is continuous as a function of the boundary evaluations and
the parity in `L¹`, on integral densities with bounded variation. -/
theorem exists_continuous_phase_on_densityAreaData (B : ℝ) (hB : 0 ≤ B) :
    ∃ θ : C(range (densityAreaData basis B), Circle),
      ∀ u : EvenNormalizedDensity basis B,
        θ ⟨densityAreaData basis B u, mem_range_self u⟩ = densityHalfAreaPhase basis u.val := by
  let _ : CompactSpace (EvenNormalizedDensity basis B) :=
    isCompact_iff_compactSpace.mp (isCompact_even_normalized_integral_densities (basis := basis) B hB)
  let f := densityAreaData basis B
  let p : C(EvenNormalizedDensity basis B, range f) :=
    ⟨fun u => ⟨f u, mem_range_self u⟩, f.continuous.subtype_mk _⟩
  let ψ : C(EvenNormalizedDensity basis B, Circle) :=
    ⟨fun u => densityHalfAreaPhase basis u.val, (densityHalfAreaPhase basis).continuous.comp continuous_subtype_val⟩
  have hsurj : Surjective p := by
    rintro ⟨_, u, rfl⟩
    exact ⟨u, rfl⟩
  have hq := p.continuous.isClosedMap.isQuotientMap p.continuous hsurj
  have hfact : FactorsThrough ψ p := by
    intro u v h
    have he := congrArg Subtype.val h
    exact densityHalfAreaPhase_eq_of_same_boundary_and_parity u.property.1 v.property.1
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  refine ⟨hq.lift ψ hfact, fun u => ?_⟩
  exact congrArg (fun g : C(EvenNormalizedDensity basis B, Circle) => g u) (hq.lift_comp ψ hfact)

/-- In the common variation sublevel, the continuous phase evaluates to the
signed half-area of every integral density having the given data. -/
theorem exists_continuous_densityHalfAreaPhase (B : ℝ) (hB : 0 ≤ B) :
    ∃ θ : C(range (densityAreaData basis B), Circle),
      ∀ (u : Lp ℝ 1 (latticeProbability basis))
        (_hu : ∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, u x = k) (_hvar : TorusVariationBound u B),
        ∃ hmem : (densityBoundaryTrace basis u, densityParity u) ∈ range (densityAreaData basis B),
          θ ⟨(densityBoundaryTrace basis u, densityParity u), hmem⟩ = densityHalfAreaPhase basis u := by
  obtain ⟨θ, hθ⟩ := exists_continuous_phase_on_densityAreaData (basis := basis) B hB
  refine ⟨θ, fun u hu hvar => ?_⟩
  obtain ⟨v, hv⟩ := exists_evenNormalizedDensity u hB hu hvar
  refine ⟨⟨v, hv⟩, ?_⟩
  have h := densityHalfAreaPhase_eq_of_same_boundary_and_parity v.property.1 hu
    (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  exact (congrArg θ (Subtype.ext hv.symm)).trans ((hθ v).trans h)

end MinMax.FlatTorus
