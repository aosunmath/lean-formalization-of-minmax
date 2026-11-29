import MinMax.FlatTorus.AffineVectorMeasure
import MinMax.FlatTorus.TorusRepresentativePhase
import MinMax.FlatTorus.TorusDensityClosedGraph

/-!
# Affine transport of the density representative classes

The transported linear winding reference differs from the reference at the
transported lattice label by an integer boundary. At an even label this
difference is even and preserves the filling parity.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The affine image of an integer density, signed when its orientation
needs to be transported. -/
noncomputable def transportDensity (g : G) (s : ℝ) (u : Lp ℝ 1 (latticeArea basis)) :
    Lp ℝ 1 (latticeArea basis) :=
  s • Lp.compMeasurePreserving (A.smulHomeomorph g⁻¹)
    (A.measurePreserving_flatArea_torusMulAction g⁻¹) u

theorem ae_transportDensity (g : G) (s : ℝ) (u : Lp ℝ 1 (latticeArea basis)) :
    (⇑(A.transportDensity g s u) : Torus basis → ℝ) =ᵐ[latticeArea basis]
      fun x => s * u (A.smulHomeomorph g⁻¹ x) := by
  have h := Lp.coeFn_compMeasurePreserving u (A.measurePreserving_flatArea_torusMulAction g⁻¹)
  filter_upwards [h, Lp.coeFn_smul s (Lp.compMeasurePreserving (A.smulHomeomorph g⁻¹)
    (A.measurePreserving_flatArea_torusMulAction g⁻¹) u)] with x hx hs
  exact hs.trans (congrArg (s * ·) hx)

theorem transportDensity_boundary (g : G) (s : ℝ) (u : Lp ℝ 1 (latticeArea basis))
    (ω : SmoothTorusOneForm basis) :
    areaDensityBoundary ω.val ω.property (A.transportDensity g s u) =
      (s * LinearMap.det (A.linear g).toLinearMap) *
        areaDensityBoundary (A.pullbackSmoothOneForm g ω).val
          (A.pullbackSmoothOneForm g ω).property u := by
  simp only [areaDensityBoundary_apply, pullbackSmoothOneForm]
  calc
    _ = ∫ x, (s * u (A.smulHomeomorph g⁻¹ x)) * exteriorDerivativeCoefficient ω.val x ∂latticeArea basis :=
      integral_congr_ae ((A.ae_transportDensity g s u).mono fun x hx =>
        congrArg (· * exteriorDerivativeCoefficient ω.val x) hx)
    _ = _ := A.integral_affine_density_boundary g ω u s

/-- The linear winding reference and its affine image differ by the
boundary of an integer density after aligning their lattice labels. -/
theorem exists_integerDensity_of_affine_reference_difference (g : G) (z : lattice basis) :
    ∃ b : Lp ℝ 1 (latticeArea basis), (∀ᵐ x ∂latticeArea basis, ∃ n : ℤ, b x = n) ∧
      ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property b =
        latticeReferenceEval (z : Plane) (A.pullbackSmoothOneForm g ω).val -
          latticeReferenceEval (A.linear g (z : Plane)) ω.val := by
  let δ := LinearMap.det (A.linear g).toLinearMap
  have hδ : δ = 1 ∨ δ = -1 := det_isometry_eq_one_or_neg_one (A.linear g)
  have hδ₂ : δ * δ = 1 := by rcases hδ with h | h <;> simp [h]
  let wz : lattice basis := ⟨A.linear g (z : Plane), A.lattice_mem g z⟩
  obtain ⟨p, hp, _, hPb⟩ := exists_integralDensity_latticeReference_sub_straight z
  obtain ⟨q, hq, _, hQb⟩ := exists_integralDensity_latticeReference_sub_straight wz
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  obtain ⟨r, _, hri, hr, hRb⟩ := exists_projectedParallelogram_density (basis := basis) t (wz : Plane)
  let R := (memLp_one_iff_integrable.mpr hri).toLp r
  have hR : (⇑R : Torus basis → ℝ) =ᵐ[latticeArea basis] r := MemLp.coeFn_toLp _
  have hRT : ∀ᵐ x ∂latticeArea basis, ∃ n : ℤ, R x = n := by
    filter_upwards [hR] with x hx
    obtain ⟨n, hn⟩ := hr x
    exact ⟨n, hx.trans hn⟩
  have hTb : ∀ᵐ x ∂latticeArea basis, ∃ n : ℤ, A.transportDensity g δ p x = n := by
    have hmp := A.measurePreserving_flatArea_torusMulAction g⁻¹
    filter_upwards [A.ae_transportDensity g δ p, hmp.quasiMeasurePreserving.ae hp] with x hx ⟨n, hn⟩
    change p (A.smulHomeomorph g⁻¹ x) = (n : ℝ) at hn
    rcases parity_signed_add_even n 0 δ hδ with ⟨m, hm, _⟩
    exact ⟨m, by rw [hx, hn]; simpa using hm⟩
  let b := A.transportDensity g δ p + R - q
  have hb : ∀ᵐ x ∂latticeArea basis, ∃ n : ℤ, b x = n := by
    filter_upwards [hTb, hRT, hq, Lp.coeFn_add (A.transportDensity g δ p) R,
      Lp.coeFn_sub (A.transportDensity g δ p + R) q] with x ⟨a, ha⟩ ⟨d, hd⟩ ⟨c, hc⟩ hAdd hSub
    change b x = _ at hSub
    refine ⟨a + d - c, ?_⟩
    rw [hSub, Pi.sub_apply, hAdd, Pi.add_apply, ha, hd, hc, Int.cast_sub, Int.cast_add]
  refine ⟨b, hb, ?_⟩
  intro ω
  have hRbd : areaDensityBoundary ω.val ω.property R =
      A.affineReferenceLoopEval g (z : Plane) ω.val - translatedReferenceLoopEval 0 (wz : Plane) ω.val := by
    let f : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω.val,
      LatticePolygon.continuous_exteriorDerivativeCoefficient ω.val ω.property⟩
    rw [areaDensityBoundary_apply]
    change (∫ x, R x * f x ∂latticeArea basis) = _
    rw [integral_congr_ae (hR.mono fun x hx => congrArg (· * f x) hx), ← hRb f,
      projectedParallelogramEval_exteriorDerivative t wz ω.val ω.property,
      A.affineReferenceLoopEval_eq_translated g ht]
  dsimp only [b]
  rw [map_sub, map_add, A.transportDensity_boundary, hδ₂, one_mul,
    areaDensityBoundary_apply, hPb (A.pullbackSmoothOneForm g ω).val (A.pullbackSmoothOneForm g ω).property,
    hRbd, areaDensityBoundary_apply, hQb ω.val ω.property]
  simp only [pullbackSmoothOneForm, A.translatedReferenceLoopEval_pullback]
  change _ = latticeReferenceEval (z : Plane) (A.pullbackOneForm g ω.val) -
    latticeReferenceEval (wz : Plane) ω.val
  ring

private theorem latticeReferenceEval_two_smul (z : Plane) (ω : ContinuousOneForm basis) :
    latticeReferenceEval ((2 : ℝ) • z) ω = 2 * latticeReferenceEval z ω := by
  simp only [latticeReferenceEval, map_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

/-- An affine symmetry of the chosen indicator filling maps every
mass-attaining representative to another representative of its class. -/
theorem isTorusDensityRepresentative_pushVectorMeasure (g : G)
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ᵐ x ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ x) = f.val x)
    {U : VectorMeasure (Torus basis) Plane} {m : ℝ}
    (hU : IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) f) m) :
    IsTorusDensityRepresentative (A.pushVectorMeasure g U)
      (IndicatorFilling.project (latticeArea basis) f) m := by
  let _ := hU.finiteVariation
  let δ := LinearMap.det (A.linear g).toLinearMap
  have hδ : δ = 1 ∨ δ = -1 := det_isometry_eq_one_or_neg_one (A.linear g)
  have hδ₂ : δ * δ = 1 := by rcases hδ with h | h <;> simp [h]
  obtain ⟨z, hz⟩ := hU.evenLabel
  obtain ⟨u, hu, hp⟩ := exists_hasTorusRelativeDensity_of_chosenFilling f hU.parity
  obtain ⟨b, hb, hB⟩ := A.exists_integerDensity_of_affine_reference_difference g z
  let v := A.transportDensity g δ u + (2 : ℝ) • b
  have hLabel : A.pushVectorMeasure g U univ = (2 : ℝ) • A.linear g (z : Plane) := by
    rw [A.pushVectorMeasure_univ, hz, map_smul]
  have hvAE : ∀ᵐ x ∂latticeArea basis, v x = δ * u (A.smulHomeomorph g⁻¹ x) + 2 * b x := by
    filter_upwards [A.ae_transportDensity g δ u, Lp.coeFn_add (A.transportDensity g δ u) ((2 : ℝ) • b),
      Lp.coeFn_smul (2 : ℝ) b] with x hT hAdd hSmul
    simpa only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hT, hSmul] using hAdd
  have hmp := A.measurePreserving_flatArea_torusMulAction g⁻¹
  have hPoint : ∀ᵐ x ∂latticeArea basis, ∃ n : ℤ, v x = n ∧ densityParityValue (v x) = f.val x := by
    have huP := (coeFn_densityParity u).mono fun x hx =>
      (congrArg (fun l : Lp ℝ 1 (latticeArea basis) => l x) hp).symm.trans hx
    filter_upwards [hvAE, hmp.quasiMeasurePreserving.ae hu.1, hb,
      hmp.quasiMeasurePreserving.ae huP, hf] with x hx ⟨k, hk⟩ ⟨j, hj⟩ hpx hfx
    change u (A.smulHomeomorph g⁻¹ x) = (k : ℝ) at hk
    change f.val (A.smulHomeomorph g⁻¹ x) = densityParityValue (u (A.smulHomeomorph g⁻¹ x)) at hpx
    obtain ⟨n, hn, hnP⟩ := parity_signed_add_even k j δ hδ
    rw [hk] at hpx
    have hvn : v x = (n : ℝ) := by rwa [hx, hk, hj]
    exact ⟨n, hvn, by rw [hvn, hnP, ← hpx, hfx]⟩
  have hRel : HasTorusRelativeDensity (A.pushVectorMeasure g U) v := by
    refine ⟨hPoint.mono fun x ⟨n, hn, _⟩ => ⟨n, hn⟩, ?_⟩
    intro ω hω
    let a : SmoothTorusOneForm basis := ⟨ω, hω⟩
    change areaDensityBoundary a.val a.property (A.transportDensity g δ u + (2 : ℝ) • b) = _
    rw [map_add, map_smul, A.transportDensity_boundary, hδ₂, one_mul, hB a,
      hu.2 (A.pullbackSmoothOneForm g a).val (A.pullbackSmoothOneForm g a).property]
    simp only [pullbackSmoothOneForm, a]
    rw [← A.vectorMeasureOneFormEval_pushVectorMeasure g U ω, hz, hLabel,
      latticeReferenceEval_two_smul, latticeReferenceEval_two_smul]
    simp only [smul_eq_mul]
    ring
  refine ⟨A.finiteVariation_pushVectorMeasure g U,
    ⟨⟨A.linear g (z : Plane), A.lattice_mem g z⟩, hLabel⟩, ⟨v, hRel, ?_⟩, ?_⟩
  · congr 1
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hPoint, coeFn_densityParity v] with x ⟨_, _, hParity⟩ hx
    exact hx.trans hParity
  · rw [A.variation_pushVectorMeasure, measureReal_def, Measure.map_apply
      (A.smulHomeomorph g).continuous.measurable MeasurableSet.univ, preimage_univ, ← measureReal_def]
    exact hU.mass

/-- If the filling is invariant, its polygon of realized half-labels is
invariant under the linear point group. -/
theorem image_carrier_eq_of_affine_invariant_density (g : G)
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ a : G, ∀ᵐ x ∂latticeArea basis, f.val (A.smulHomeomorph a⁻¹ x) = f.val x)
    (m : ℝ) (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) f) m ∧
        U univ = (2 : ℝ) • (z : Plane)) :
    (A.linear g : Plane → Plane) '' P.carrier = P.carrier := by
  let S := Subtype.val '' (P.generators : Set (lattice basis))
  have hMap (a : G) : MapsTo (A.linear a : Plane → Plane) S S := by
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨U, hU, hZ⟩ := (hP z).mp hz
    let w : lattice basis := ⟨A.linear a (z : Plane), A.lattice_mem a z⟩
    refine ⟨w, (hP w).mpr ⟨A.pushVectorMeasure a U,
      A.isTorusDensityRepresentative_pushVectorMeasure a f (hf a) hU, ?_⟩, rfl⟩
    rw [A.pushVectorMeasure_univ, hZ, map_smul]
  have himage : (A.linear g : Plane → Plane) '' S = S := by
    refine (hMap g).image_subset.antisymm ?_
    intro x hx
    refine ⟨A.linear g⁻¹ x, hMap g⁻¹ hx, ?_⟩
    rw [map_inv]
    exact (A.linear g).apply_symm_apply x
  change (A.linear g : Plane → Plane) '' convexHull ℝ S = convexHull ℝ S
  exact ((A.linear g).toLinearEquiv.toLinearMap.image_convexHull S).trans
    (congrArg (convexHull ℝ) himage)

end MinMax.FlatTorus.AffineTorusAction
