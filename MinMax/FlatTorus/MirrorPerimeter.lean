import MinMax.FlatTorus.AffinePerimeterSymmetry
import MinMax.FlatTorus.QuotientPerimeterBounds
import MinMax.FlatTorus.ReflectionOrbitGeometry

/-!
# Fourier perimeter at reflection fixed sets

The transverse variation estimate eliminates the derivative parallel to
a mirror. Reflection equivariance eliminates the normal derivative on
the fixed set. Thus a reflection-invariant Fourier filling has zero
perimeter on the mirror.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem countable_circle_double_fiber (a : UnitAddCircle) :
    ({b : UnitAddCircle | b + b = a} : Set UnitAddCircle).Countable := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective a
  refine (countable_range (fun k : ℤ => (((t + (k : ℝ)) / 2 : ℝ) : UnitAddCircle))).mono ?_
  intro b hb
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective b
  change (s : UnitAddCircle) + (s : UnitAddCircle) = a at hb
  have hz : ((s + s - t : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, hb, ht, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  change k • (1 : ℝ) = s + s - t at hk
  simp only [zsmul_eq_mul, mul_one] at hk
  exact ⟨k, congrArg (fun q : ℝ => (q : UnitAddCircle)) (by linarith)⟩

private theorem torusPhase_smul_of_linear_fixed (g : G)
    (hdet : LinearMap.det (A.linear g).toLinearMap = -1)
    (w : lattice basis) (hw : A.linear g (w : Plane) = (w : Plane)) (x : Torus basis) :
    letI := A.torusMulAction
    torusPhase basis w (g • x) = -torusPhase basis w x + torusPhase basis w (A.translation g) := by
  let _ := A.torusMulAction
  change torusPhase basis w (A.linearTorus g x + A.translation g) = _
  rw [map_add]
  congr 1
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [linearTorus, mapTorus_coe, torusPhase_coe, torusPhase_coe]
  have h := detInBasis_map_map basis (A.linear g).toLinearMap (w : Plane) y
  change detInBasis basis (A.linear g (w : Plane)) (A.linear g y) =
    LinearMap.det (A.linear g).toLinearMap * detInBasis basis (w : Plane) y at h
  rw [hw, hdet, neg_one_mul] at h
  change (detInBasis basis (w : Plane) (A.linear g y) : UnitAddCircle) =
    -(detInBasis basis (w : Plane) y : UnitAddCircle)
  rw [h, AddCircle.coe_neg]

private theorem exists_lattice_fixedDirection (g : G)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ x, c (A.linear g x) = conj (c x)) :
    ∃ w : lattice basis, (w : Plane) ≠ 0 ∧ A.linear g (w : Plane) = (w : Plane) := by
  let L := A.linear g
  have hSq (x : Plane) : L (L x) = x := by
    apply c.injective
    rw [hc, hc, Complex.conj_conj]
  have hsome : ∃ i, basis i + L (basis i) ≠ 0 := by
    by_contra! h
    have hlin : LinearMap.id + L.toLinearMap = 0 := basis.ext fun i => h i
    let u := c.symm 1
    have hu : L u = u := by
      apply c.injective
      rw [hc, show c u = 1 from c.apply_symm_apply _, map_one]
    have he := LinearMap.congr_fun hlin u
    change u + L u = 0 at he
    rw [hu] at he
    have hz := congrArg c he
    rw [map_add, map_zero, show c u = 1 from c.apply_symm_apply _] at hz
    norm_num at hz
  obtain ⟨i, hi⟩ := hsome
  let a := latticeBasisVector basis i
  refine ⟨⟨basis i + L (basis i), (lattice basis).add_mem a.property (A.lattice_mem g a)⟩, hi, ?_⟩
  change L (basis i + L (basis i)) = _
  rw [map_add, hSq, add_comm]

set_option maxHeartbeats 900000 in
/-- A Fourier sublevel invariant under a reversing affine isometry has
zero perimeter on its fixed set. -/
theorem fourierPerimeterMeasure_reversing_fixedSet_eq_zero
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace)
    (g : G) (hg : LinearMap.det (A.linear g).toLinearMap < 0)
    (hf : letI := A.torusMulAction; ∀ x : Torus basis, f.val (g • x) = f.val x) :
    letI := A.torusMulAction
    P.fourierPerimeterMeasure f {x : Torus basis | g • x = x} = 0 := by
  let _ := A.torusMulAction
  let M : Set (Torus basis) := {x | g • x = x}
  have hM : MeasurableSet M := (isClosed_eq (A.isometry_smul g).continuous continuous_id).measurableSet
  have hdet : LinearMap.det (A.linear g).toLinearMap = -1 :=
    (det_isometry_eq_one_or_neg_one (A.linear g)).resolve_left (fun h => by linarith)
  obtain ⟨c, hc⟩ := exists_complexCoordinates_reversing (A.linear g) hg
  obtain ⟨w, hw, hFixw⟩ := A.exists_lattice_fixedDirection g c hc
  let v : Plane := c.symm Complex.I
  have hFixv : A.linear g v = -v := by
    apply c.injective
    rw [hc, map_neg, show c v = Complex.I from c.apply_symm_apply _, Complex.conj_I]
  let q := torusPhase basis w
  let a := q (A.translation g)
  let B : Set UnitAddCircle := {b | b + b = a}
  have hB : MeasurableSet B := (isClosed_eq (continuous_id.add continuous_id) continuous_const).measurableSet
  have hB0 : (volume : Measure UnitAddCircle) B = 0 := (countable_circle_double_fiber a).measure_zero _
  have hSub : M ⊆ q ⁻¹' B := by
    intro x hx
    have hx' : g • x = x := hx
    have he := A.torusPhase_smul_of_linear_fixed g hdet w hFixw x
    rw [hx'] at he
    change q x + q x = a
    change q x = -q x + a at he
    calc
      q x + q x = q x + (-q x + a) := congrArg (q x + ·) he
      _ = a := by abel
  let ν := P.fourierSignedDerivative f
  have hwVar : (ν w).variation M = 0 := by
    apply measure_mono_null hSub
    rw [← Measure.map_apply (continuous_torusPhase basis w).measurable hB]
    have h := (Measure.le_iff.mp (P.map_fourierSignedDerivative_variation_le_of_nonzero f w hw)) B hB
    rw [Measure.smul_apply, hB0, smul_zero] at h
    exact le_antisymm h bot_le
  have hwZ (s : Set (Torus basis)) (hs : s ⊆ M) : ν w s = 0 := by
    have hz := measure_mono_null hs hwVar
    simpa only [hz, nonpos_iff_eq_zero, enorm_eq_zero] using (ν w).enorm_measure_le_variation s
  have hvZ (s : Set (Torus basis)) (hs : MeasurableSet s) (hsub : s ⊆ M) : ν v s = 0 := by
    have hpre : (fun x : Torus basis => g • x) ⁻¹' s = s := by
      ext x
      constructor
      · intro hx
        have hx' : g • x ∈ s := hx
        have he : g • (g • x) = g • x := hsub hx'
        have hfix : g • x = x := (A.isometry_smul g).injective he
        rwa [hfix] at hx'
      · intro hx
        have hfix : g • x = x := hsub hx
        change g • x ∈ s
        rwa [hfix]
    have he := congrArg (fun η : SignedMeasure (Torus basis) => η s)
      (A.map_fourierSignedDerivative_smul P f g hf v)
    change (ν v).map (fun x : Torus basis => g • x) s = ν (A.linear g v) s at he
    rw [VectorMeasure.map_apply (ν v) (A.isometry_smul g).continuous.measurable hs, hpre, hFixv,
      map_neg, neg_apply] at he
    linarith
  have hwIm : (c (w : Plane)).im = 0 := by
    have h := hc (w : Plane)
    rw [hFixw] at h
    have he := congrArg Complex.im h
    rw [Complex.conj_im] at he
    linarith
  have hwRe : (c (w : Plane)).re ≠ 0 := by
    intro he
    apply hw
    apply c.injective
    rw [map_zero]
    exact Complex.ext he hwIm
  have hSpan (z : Plane) : ((c z).re / (c (w : Plane)).re) • (w : Plane) + (c z).im • v = z := by
    apply c.injective
    rw [map_add, map_smul, map_smul, show c v = Complex.I from c.apply_symm_apply _]
    apply Complex.ext
    · simp [Complex.add_re, div_mul_cancel₀ _ hwRe]
    · simp [Complex.add_im, hwIm]
  have hν (s : Set (Torus basis)) (hs : MeasurableSet s) (hsub : s ⊆ M) (z : Plane) : ν z s = 0 := by
    have he := congrArg (fun u : Plane => ν u s) (hSpan z)
    simpa only [map_add, map_smul, add_apply, smul_apply, hwZ s hsub,
      hvZ s hs hsub, smul_zero, add_zero] using he.symm
  have hG : (P.fourierGradientMeasure f).restrict M = 0 := by
    apply VectorMeasure.ext
    intro s hs
    rw [VectorMeasure.restrict_apply _ hM hs]
    have he := P.inner_fourierGradientMeasure f (P.fourierGradientMeasure f (s ∩ M)) (hs.inter hM)
    rw [hν _ (hs.inter hM) inter_subset_right] at he
    simpa using he
  have he := congrArg (fun ξ : VectorMeasure (Torus basis) Plane => ξ.variation univ) hG
  change (P.fourierGradientMeasure f).variation M = 0
  simpa only [VectorMeasure.variation_restrict hM, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, VectorMeasure.variation_zero, Measure.coe_zero, Pi.zero_apply] using he

/-- The points fixed by some orientation-reversing element of the affine action. -/
def reversingFixedPoints : Set (Torus basis) := by
  letI := A.torusMulAction
  exact {x | ∃ g : G, LinearMap.det (A.linear g).toLinearMap < 0 ∧ g • x = x}

private theorem reversingFixedPoints_eq_iUnion :
    letI := A.torusMulAction
    A.reversingFixedPoints = ⋃ g : G, {x : Torus basis | LinearMap.det (A.linear g).toLinearMap < 0 ∧ g • x = x} := by
  let _ := A.torusMulAction
  ext x
  change (∃ g : G, LinearMap.det (A.linear g).toLinearMap < 0 ∧ g • x = x) ↔ _
  simp only [mem_iUnion, mem_ofPred_eq]

theorem isClosed_reversingFixedPoints [Finite G] : IsClosed A.reversingFixedPoints := by
  let _ := A.torusMulAction
  rw [A.reversingFixedPoints_eq_iUnion]
  apply isClosed_iUnion_of_finite
  intro g
  by_cases hg : LinearMap.det (A.linear g).toLinearMap < 0
  · simp only [hg, true_and]
    exact isClosed_eq (A.isometry_smul g).continuous continuous_id
  · simp [hg]

theorem smul_mem_reversingFixedPoints (k : G) {x : Torus basis} (hx : x ∈ A.reversingFixedPoints) :
    letI := A.torusMulAction
    k • x ∈ A.reversingFixedPoints := by
  let _ := A.torusMulAction
  obtain ⟨g, hg, hxg⟩ := hx
  refine ⟨k * g * k⁻¹, ?_, ?_⟩
  · let D := determinantHom.comp A.linear
    change D (k * g * k⁻¹) < 0
    have he : D (k * g * k⁻¹) = D g := by
      rw [map_mul, map_mul, mul_comm (D k), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    rwa [he]
  · rw [mul_smul, inv_smul_smul, mul_smul, hxg]

theorem preimage_image_reversingFixedPoints :
    letI := A.torusMulAction
    torusOrbitProjection G basis ⁻¹' (torusOrbitProjection G basis '' A.reversingFixedPoints) =
      A.reversingFixedPoints := by
  let _ := A.torusMulAction
  ext x
  constructor
  · rintro ⟨y, hy, hq⟩
    have hOrb : MulAction.orbitRel G (Torus basis) x y := Quotient.exact' hq.symm
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hOrb)
    exact A.smul_mem_reversingFixedPoints g hy
  · exact fun hx => mem_image_of_mem _ hx

/-- The Fourier perimeter gives zero mass to the union of all reversing
fixed sets of a finite group preserving the filling. -/
theorem fourierPerimeterMeasure_reversingFixedPoints_eq_zero [Finite G]
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace)
    (hf : letI := A.torusMulAction; ∀ (g : G) (x : Torus basis), f.val (g • x) = f.val x) :
    P.fourierPerimeterMeasure f A.reversingFixedPoints = 0 := by
  let _ := A.torusMulAction
  rw [A.reversingFixedPoints_eq_iUnion]
  apply measure_iUnion_null
  intro g
  by_cases hg : LinearMap.det (A.linear g).toLinearMap < 0
  · simp only [hg, true_and]
    exact A.fourierPerimeterMeasure_reversing_fixedSet_eq_zero P f g hg (hf g)
  · simp [hg]

/-- Normalized quotient Fourier perimeter gives zero mass to the image
of the reversing fixed sets. -/
theorem quotientFourierPerimeterMeasure_image_reversingFixedPoints_eq_zero [Finite G]
    (P : @InvariantPolygon G basis _ A.frequencyMulAction)
    (f : @InvariantPolygon.realInvariantFourierSpace G basis _ A.frequencyMulAction P A.torusMulAction) :
    letI := A.torusMulAction
    A.quotientFourierPerimeterMeasure P f (torusOrbitProjection G basis '' A.reversingFixedPoints) = 0 := by
  let _ := A.torusMulAction
  let _ := A.frequencyMulAction
  let _ := A.orbitMetric
  have hClosed : IsClosed (torusOrbitProjection G basis '' A.reversingFixedPoints) :=
    (A.isClosed_reversingFixedPoints.isCompact.image (continuous_torusOrbitProjection G basis)).isClosed
  rw [quotientFourierPerimeterMeasure, Measure.smul_apply, Measure.map_apply
    (continuous_torusOrbitProjection G basis).measurable hClosed.measurableSet,
    A.preimage_image_reversingFixedPoints,
    A.fourierPerimeterMeasure_reversingFixedPoints_eq_zero P.polygon (P.invariantToContinuousFourier f)
      (fun g x => P.invariantToContinuousFourier_smul g x f), smul_zero]

end MinMax.FlatTorus.AffineTorusAction
