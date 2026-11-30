import MinMax.FlatTorus.DoubleSquareSphere
import MinMax.FlatTorus.SquareRotationLattice

/-!
# A radial fold for the half-turn quotient of a sphere

Squaring the complex longitude coordinate while preserving its radius
identifies exactly the points with opposite longitudes.
-/

namespace MinMax.FlatTorus

open Filter Function Metric Set Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The complex square with its radius rescaled to the input radius. -/
noncomputable def complexRadialSquare (z : ℂ) : ℂ := z ^ 2 / (‖z‖ : ℂ)

@[simp] theorem complexRadialSquare_zero : complexRadialSquare 0 = 0 := by simp [complexRadialSquare]

@[simp] theorem norm_complexRadialSquare (z : ℂ) : ‖complexRadialSquare z‖ = ‖z‖ := by
  by_cases h : z = 0
  · rw [h, complexRadialSquare_zero]
  · rw [complexRadialSquare, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
      pow_two, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]

theorem continuous_complexRadialSquare : Continuous complexRadialSquare := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z = 0
  · subst z
    change Tendsto complexRadialSquare (𝓝 (0 : ℂ)) (𝓝 (complexRadialSquare 0))
    rw [complexRadialSquare_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_complexRadialSquare, norm_zero] using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto
  · have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    exact ((continuous_id.pow 2).continuousAt (x := z)).div
      (Complex.continuous_ofReal.comp continuous_norm).continuousAt hz

theorem complexRadialSquare_surjective : Surjective complexRadialSquare := by
  intro z
  by_cases hz : z = 0
  · exact ⟨0, complexRadialSquare_zero.trans hz.symm⟩
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z * (‖z‖ : ℂ)) (n := 2) (by decide)
  have hNorm : ‖w‖ = ‖z‖ := by
    have h := congrArg norm hw
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), ← pow_two] at h
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  exact ⟨w, by rw [complexRadialSquare, hw, hNorm, mul_div_cancel_right₀ _ hn]⟩

theorem complexRadialSquare_eq_iff (z w : ℂ) : complexRadialSquare z = complexRadialSquare w ↔
    z = w ∨ z = -w := by
  constructor
  · intro h
    have hn : ‖z‖ = ‖w‖ := (norm_complexRadialSquare z).symm.trans
      ((congrArg norm h).trans (norm_complexRadialSquare w))
    by_cases hz : z = 0
    · have hw : w = 0 := norm_eq_zero.mp (by rw [← hn, hz, norm_zero])
      exact Or.inl (hz.trans hw.symm)
    have he : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    have hs : z ^ 2 = w ^ 2 := by
      simp only [complexRadialSquare, ← hn] at h
      have hh := congrArg (fun a : ℂ => a * (‖z‖ : ℂ)) h
      simpa only [div_mul_cancel₀ _ he] using hh
    have hp : (z - w) * (z + w) = 0 := by
      calc
        _ = z ^ 2 - w ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hs
    rcases mul_eq_zero.mp hp with h₀ | h₀
    · exact Or.inl (sub_eq_zero.mp h₀)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h₀)
  · rintro (rfl | rfl)
    · rfl
    · simp [complexRadialSquare]

/-- A sphere represented by a real axis and a complex transverse plane. -/
abbrev LatitudeSphere := {p : ℝ × ℂ // p.1 ^ 2 + ‖p.2‖ ^ 2 = 1}

private noncomputable def latitudeCoordinates (p : ThreeSpace) : ℝ × ℂ :=
  ((p 0 + p 1) / Real.sqrt 2, (↑((p 0 - p 1) / Real.sqrt 2) : ℂ) + (p 2 : ℂ) * Complex.I)

private noncomputable def ofLatitudeCoordinates (p : ℝ × ℂ) : ThreeSpace :=
  WithLp.toLp 2 ![(p.1 + p.2.re) / Real.sqrt 2, (p.1 - p.2.re) / Real.sqrt 2, p.2.im]

private theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem latitudeCoordinates_norm_sq (p : ThreeSpace) :
    (latitudeCoordinates p).1 ^ 2 + ‖(latitudeCoordinates p).2‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  simp only [latitudeCoordinates, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  simp only [← pow_two, div_pow, sqrt_two_sq]
  ring

private theorem ofLatitudeCoordinates_left_inv (p : ThreeSpace) :
    ofLatitudeCoordinates (latitudeCoordinates p) = p := by
  ext i
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := by simpa only [pow_two] using sqrt_two_sq
  fin_cases i
  · change ((p 0 + p 1) / Real.sqrt 2 +
      ((↑((p 0 - p 1) / Real.sqrt 2) : ℂ) + (p 2 : ℂ) * Complex.I).re) / Real.sqrt 2 = p 0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [← add_div, div_div, h]
    ring
  · change ((p 0 + p 1) / Real.sqrt 2 -
      ((↑((p 0 - p 1) / Real.sqrt 2) : ℂ) + (p 2 : ℂ) * Complex.I).re) / Real.sqrt 2 = p 1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [← sub_div, div_div, h]
    ring
  · change ((↑((p 0 - p 1) / Real.sqrt 2) : ℂ) + (p 2 : ℂ) * Complex.I).im = p 2
    simp [Complex.add_im, Complex.mul_im]

private theorem latitudeCoordinates_right_inv (p : ℝ × ℂ) :
    latitudeCoordinates (ofLatitudeCoordinates p) = p := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := by simpa only [pow_two] using sqrt_two_sq
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · change ((p.1 + p.2.re) / Real.sqrt 2 + (p.1 - p.2.re) / Real.sqrt 2) / Real.sqrt 2 = p.1
    rw [← add_div, div_div, h]
    ring
  · change ((↑(((p.1 + p.2.re) / Real.sqrt 2 - (p.1 - p.2.re) / Real.sqrt 2) / Real.sqrt 2) : ℂ) +
      (p.2.im : ℂ) * Complex.I).re = p.2.re
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [← sub_div, div_div, h]
    ring
  · change ((↑(((p.1 + p.2.re) / Real.sqrt 2 - (p.1 - p.2.re) / Real.sqrt 2) / Real.sqrt 2) : ℂ) +
      (p.2.im : ℂ) * Complex.I).im = p.2.im
    simp [Complex.add_im, Complex.mul_im]

private theorem latitudeCoordinates_neg (p : ThreeSpace) :
    latitudeCoordinates (-p) = (-(latitudeCoordinates p).1, -(latitudeCoordinates p).2) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · change (-p 0 + -p 1) / Real.sqrt 2 = -((p 0 + p 1) / Real.sqrt 2)
    ring
  · change ((↑((-p 0 - -p 1) / Real.sqrt 2) : ℂ) + (↑(-p 2) : ℂ) * Complex.I).re =
      (-((↑((p 0 - p 1) / Real.sqrt 2) : ℂ) + (p 2 : ℂ) * Complex.I)).re
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    ring
  · change ((↑((-p 0 - -p 1) / Real.sqrt 2) : ℂ) + (↑(-p 2) : ℂ) * Complex.I).im =
      (-((↑((p 0 - p 1) / Real.sqrt 2) : ℂ) + (p 2 : ℂ) * Complex.I)).im
    simp [Complex.add_im, Complex.mul_im]

private theorem continuous_latitudeCoordinates : Continuous latitudeCoordinates := by
  have HC (i : Fin 3) : Continuous (fun p : ThreeSpace => p i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  exact (((HC 0).add (HC 1)).div_const _).prodMk
    ((Complex.continuous_ofReal.comp (((HC 0).sub (HC 1)).div_const _)).add
      ((Complex.continuous_ofReal.comp (HC 2)).mul_const _))

/-- Coordinates with the real axis aligned with the first two coordinate axes' diagonal. -/
noncomputable def sphereLatitudeHomeomorph : sphere (0 : ThreeSpace) 1 ≃ₜ LatitudeSphere := by
  let F (p : sphere (0 : ThreeSpace) 1) : LatitudeSphere := ⟨latitudeCoordinates p.val, by
    rw [latitudeCoordinates_norm_sq, mem_sphere_zero_iff_norm.mp p.property, one_pow]⟩
  let G (p : LatitudeSphere) : sphere (0 : ThreeSpace) 1 := ⟨ofLatitudeCoordinates p.val, by
    apply mem_sphere_zero_iff_norm.mpr
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← latitudeCoordinates_norm_sq, latitudeCoordinates_right_inv, p.property, one_pow]⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := ⟨F, G,
    fun p => Subtype.ext (ofLatitudeCoordinates_left_inv p.val),
    fun p => Subtype.ext (latitudeCoordinates_right_inv p.val)⟩)
    ((continuous_latitudeCoordinates.comp continuous_subtype_val).subtype_mk _)

private theorem latitudeCoordinates_swapNegThird (p : ThreeSpace) :
    latitudeCoordinates (swapNegThird p) = ((latitudeCoordinates p).1, -(latitudeCoordinates p).2) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · change (p 1 + p 0) / Real.sqrt 2 = (p 0 + p 1) / Real.sqrt 2
    rw [add_comm]
  · change ((↑((p 1 - p 0) / Real.sqrt 2) : ℂ) + (↑(-p 2) : ℂ) * Complex.I).re =
      (-((↑((p 0 - p 1) / Real.sqrt 2) : ℂ) + (p 2 : ℂ) * Complex.I)).re
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [← neg_div, neg_sub]
  · change ((↑((p 1 - p 0) / Real.sqrt 2) : ℂ) + (↑(-p 2) : ℂ) * Complex.I).im =
      (-((↑((p 0 - p 1) / Real.sqrt 2) : ℂ) + (p 2 : ℂ) * Complex.I)).im
    simp [Complex.add_im, Complex.mul_im]

/-- Double the angular coordinate around the real axis. -/
noncomputable def latitudeFold (p : LatitudeSphere) : LatitudeSphere :=
  ⟨(p.val.1, complexRadialSquare p.val.2), by simpa only [norm_complexRadialSquare] using p.property⟩

theorem continuous_latitudeFold : Continuous latitudeFold :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_complexRadialSquare.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

theorem latitudeFold_surjective : Surjective latitudeFold := by
  intro p
  obtain ⟨z, hz⟩ := complexRadialSquare_surjective p.val.2
  have hn : ‖z‖ = ‖p.val.2‖ := (norm_complexRadialSquare z).symm.trans (congrArg norm hz)
  exact ⟨⟨(p.val.1, z), by simpa only [hn] using p.property⟩, Subtype.ext (Prod.ext rfl hz)⟩

theorem latitudeFold_eq_iff (p q : LatitudeSphere) :
    latitudeFold p = latitudeFold q ↔ p.val = q.val ∨ p.val = (q.val.1, -q.val.2) := by
  calc
    latitudeFold p = latitudeFold q ↔ (latitudeFold p).val = (latitudeFold q).val :=
      Subtype.val_inj.symm
    _ ↔ _ := by
      simp only [latitudeFold, Prod.ext_iff, complexRadialSquare_eq_iff, ← and_or_left]

/-- A fold of the sphere whose fibers are the two-point orbits of
the half-turn interchanging the first two axes and reversing the third. -/
noncomputable def sphereDiagonalHalfTurnFold : sphere (0 : ThreeSpace) 1 → sphere (0 : ThreeSpace) 1 :=
  sphereLatitudeHomeomorph.symm ∘ latitudeFold ∘ sphereLatitudeHomeomorph

theorem continuous_sphereDiagonalHalfTurnFold : Continuous sphereDiagonalHalfTurnFold :=
  sphereLatitudeHomeomorph.symm.continuous.comp (continuous_latitudeFold.comp sphereLatitudeHomeomorph.continuous)

theorem sphereDiagonalHalfTurnFold_surjective : Surjective sphereDiagonalHalfTurnFold :=
  sphereLatitudeHomeomorph.symm.surjective.comp (latitudeFold_surjective.comp sphereLatitudeHomeomorph.surjective)

theorem sphereDiagonalHalfTurnFold_eq_iff (p q : sphere (0 : ThreeSpace) 1) :
    sphereDiagonalHalfTurnFold p = sphereDiagonalHalfTurnFold q ↔ p = q ∨ p.val = swapNegThird q.val := by
  simp only [sphereDiagonalHalfTurnFold, comp_apply, sphereLatitudeHomeomorph.symm.injective.eq_iff,
    latitudeFold_eq_iff]
  change latitudeCoordinates p.val = latitudeCoordinates q.val ∨
    latitudeCoordinates p.val = ((latitudeCoordinates q.val).1, -(latitudeCoordinates q.val).2) ↔ _
  rw [← latitudeCoordinates_swapNegThird]
  have hLeft : LeftInverse ofLatitudeCoordinates latitudeCoordinates := ofLatitudeCoordinates_left_inv
  have hInj := hLeft.injective
  rw [hInj.eq_iff, hInj.eq_iff, Subtype.val_inj]

private noncomputable def circlePairSphere (p : UnitAddCircle × UnitAddCircle) : sphere (0 : ThreeSpace) 1 :=
  circlePairInversionQuotientHomeomorphSphere (Quotient.mk'' p)

private theorem circlePairSphere_eq_iff (p q : UnitAddCircle × UnitAddCircle) :
    circlePairSphere p = circlePairSphere q ↔ p = q ∨ p = -q := by
  change circlePairInversionQuotientHomeomorphSphere (Quotient.mk'' p) =
    circlePairInversionQuotientHomeomorphSphere (Quotient.mk'' q) ↔ _
  rw [circlePairInversionQuotientHomeomorphSphere.injective.eq_iff]
  exact Quotient.eq

/-- The quotient map for quarter-turn orbits on the product of two unit period circles. -/
noncomputable def quarterTurnCirclePairFold :
    UnitAddCircle × UnitAddCircle → sphere (0 : ThreeSpace) 1 :=
  sphereDiagonalHalfTurnFold ∘ circlePairSphere

theorem continuous_quarterTurnCirclePairFold : Continuous quarterTurnCirclePairFold :=
  continuous_sphereDiagonalHalfTurnFold.comp
    (circlePairInversionQuotientHomeomorphSphere.continuous.comp continuous_quot_mk)

theorem quarterTurnCirclePairFold_surjective : Surjective quarterTurnCirclePairFold :=
  sphereDiagonalHalfTurnFold_surjective.comp
    (circlePairInversionQuotientHomeomorphSphere.surjective.comp Quotient.mk_surjective)

theorem quarterTurnCirclePairFold_eq_iff (p q : UnitAddCircle × UnitAddCircle) :
    quarterTurnCirclePairFold p = quarterTurnCirclePairFold q ↔
      (p = q ∨ p = -q) ∨ (p = quarterTurnCirclePair q ∨ p = -quarterTurnCirclePair q) := by
  change sphereDiagonalHalfTurnFold (circlePairSphere p) = sphereDiagonalHalfTurnFold (circlePairSphere q) ↔ _
  rw [sphereDiagonalHalfTurnFold_eq_iff,
    ← show (circlePairSphere (quarterTurnCirclePair q)).val = swapNegThird (circlePairSphere q).val
      from circlePairInversionQuotient_quarterTurn q,
    Subtype.val_inj, circlePairSphere_eq_iff, circlePairSphere_eq_iff]

/-- The quarter-turn quotient expressed directly in latitude--longitude
coordinates. -/
noncomputable def quarterTurnLatitudeFold
    (p : UnitAddCircle × UnitAddCircle) : LatitudeSphere :=
  sphereLatitudeHomeomorph (quarterTurnCirclePairFold p)

theorem continuous_quarterTurnLatitudeFold : Continuous quarterTurnLatitudeFold :=
  sphereLatitudeHomeomorph.continuous.comp continuous_quarterTurnCirclePairFold

theorem quarterTurnLatitudeFold_surjective : Surjective quarterTurnLatitudeFold :=
  sphereLatitudeHomeomorph.surjective.comp quarterTurnCirclePairFold_surjective

theorem quarterTurnLatitudeFold_eq_iff (p q : UnitAddCircle × UnitAddCircle) :
    quarterTurnLatitudeFold p = quarterTurnLatitudeFold q ↔
      (p = q ∨ p = -q) ∨ (p = quarterTurnCirclePair q ∨ p = -quarterTurnCirclePair q) := by
  change sphereLatitudeHomeomorph (quarterTurnCirclePairFold p) =
      sphereLatitudeHomeomorph (quarterTurnCirclePairFold q) ↔ _
  rw [sphereLatitudeHomeomorph.injective.eq_iff, quarterTurnCirclePairFold_eq_iff]

/-- On the quarter-turn quotient sphere, the double glide acts by reflection
of the real latitude coordinate. -/
theorem quarterTurnLatitudeFold_doubleGlide (p : UnitAddCircle × UnitAddCircle) :
    (quarterTurnLatitudeFold (doubleGlideCirclePair p)).val =
      (-(quarterTurnLatitudeFold p).val.1, (quarterTurnLatitudeFold p).val.2) := by
  simp only [quarterTurnLatitudeFold, quarterTurnCirclePairFold,
    sphereDiagonalHalfTurnFold, comp_apply, sphereLatitudeHomeomorph.apply_symm_apply]
  have hSphere : (circlePairSphere (doubleGlideCirclePair p)).val =
      -(circlePairSphere p).val := circlePairInversionQuotient_doubleGlide p
  have hLatitude :
      (sphereLatitudeHomeomorph (circlePairSphere (doubleGlideCirclePair p))).val =
        (-(sphereLatitudeHomeomorph (circlePairSphere p)).val.1,
          -(sphereLatitudeHomeomorph (circlePairSphere p)).val.2) := by
    change latitudeCoordinates (circlePairSphere (doubleGlideCirclePair p)).val =
      (-(latitudeCoordinates (circlePairSphere p).val).1,
        -(latitudeCoordinates (circlePairSphere p).val).2)
    rw [hSphere, latitudeCoordinates_neg]
  rw [show sphereLatitudeHomeomorph (circlePairSphere (doubleGlideCirclePair p)) =
      ⟨(-(sphereLatitudeHomeomorph (circlePairSphere p)).val.1,
        -(sphereLatitudeHomeomorph (circlePairSphere p)).val.2), by
          rw [norm_neg]
          nlinarith [(sphereLatitudeHomeomorph (circlePairSphere p)).property]⟩ from
      Subtype.ext hLatitude]
  apply Prod.ext
  · rfl
  · simp [latitudeFold, complexRadialSquare]

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- An affine planar rotation with nontrivial linear part has a fixed point on the torus. -/
theorem exists_fixedOrigin (g : G) (hL : A.linear g ≠ 1)
    (hdet : 0 < LinearMap.det (A.linear g).toLinearMap) :
    letI := A.torusMulAction
    ∃ x : Torus basis, g • x = x := by
  let _ := A.torusMulAction
  let D : Plane ≃ₗ[ℝ] Plane := LinearEquiv.ofInjectiveEndo (LinearMap.id - (A.linear g).toLinearMap)
    (injective_id_sub_of_isometry_det_pos (A.linear g) hL hdet)
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  let z := D.symm t
  have hz : z - A.linear g z = t := D.apply_symm_apply t
  refine ⟨(z : Torus basis), ?_⟩
  change A.linearTorus g (z : Torus basis) + A.translation g = _
  rw [← ht]
  change ((A.linear g z : Plane) : Torus basis) + (t : Torus basis) = (z : Torus basis)
  rw [← QuotientAddGroup.mk_add, ← hz, add_sub_cancel]

private theorem exists_quarterTurnTorusCoordinates (g : G)
    (hDet : 0 < LinearMap.det (A.linear g).toLinearMap) (hOrder : orderOf (A.linear g) = 4) :
    letI := A.torusMulAction
    ∃ E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis,
      (∀ p, g • E p = E (quarterTurnCirclePair p)) ∨
      (∀ p, g • E p = E (-quarterTurnCirclePair p)) := by
  let _ := A.torusMulAction
  have hL : A.linear g ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hOrder
    norm_num at hOrder
  obtain ⟨x, hx⟩ := A.exists_fixedOrigin g hL hDet
  obtain ⟨c, a, ha, hRotation, hLat⟩ :=
    exists_squareRotationLatticeCoordinates basis (A.linear g) (A.lattice_mem g) hDet hOrder
  obtain ⟨e, he⟩ := exists_rectangularTorusCoordinates c ha.ne' ha.ne' hLat
  let E := e.trans (Homeomorph.addLeft x)
  let V (s t : ℝ) := complexAxis c 1 (s * a) + complexAxis c Complex.I (t * a)
  have hV (s t : ℝ) : c (V s t) = (↑(s * a) : ℂ) + ↑(t * a) * Complex.I := by
    change c (complexAxis c 1 (s * a) + complexAxis c Complex.I (t * a)) = _
    rw [map_add, complexAxis_coordinates, complexAxis_coordinates]
    simp only [Complex.real_smul, mul_one]
  have hE (s t : ℝ) : E ((s : UnitAddCircle), (t : UnitAddCircle)) = x + (V s t : Torus basis) := by
    change x + e ((s : UnitAddCircle), (t : UnitAddCircle)) = _
    rw [he]
  have hAct (s t : ℝ) : g • E ((s : UnitAddCircle), (t : UnitAddCircle)) =
      x + ((A.linear g (V s t) : Plane) : Torus basis) := by
    rw [hE]
    change A.linearTorus g (x + (V s t : Torus basis)) + A.translation g = _
    rw [map_add]
    have hx' : A.linearTorus g x + A.translation g = x := hx
    calc
      _ = (A.linearTorus g x + A.translation g) + A.linearTorus g (V s t : Torus basis) := by abel
      _ = _ := by rw [hx']; rfl
  have hEval (s t : ℝ) (k : ℝ)
      (H : ∀ p, c (A.linear g p) = (k : ℂ) * Complex.I * c p) :
      A.linear g (V s t) = V (-(k * t)) (k * s) := by
    apply c.injective
    rw [H, hV, hV]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    calc
      _ = ((k : ℂ) * (s : ℂ) * (a : ℂ)) * Complex.I +
          ((k : ℂ) * (t : ℂ) * (a : ℂ)) * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  refine ⟨E, ?_⟩
  rcases hRotation with hc | hc
  · left
    rintro ⟨p, q⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective p
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [hAct, hEval s t 1 (by simpa only [Complex.ofReal_one, one_mul] using hc), one_mul, one_mul]
    change x + (V (-t) s : Torus basis) = E (-(t : UnitAddCircle), (s : UnitAddCircle))
    rw [← AddCircle.coe_neg, hE]
  · right
    rintro ⟨p, q⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective p
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [hAct, hEval s t (-1) (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] using hc),
      neg_one_mul, neg_neg, neg_one_mul]
    change x + (V t (-s) : Torus basis) = E (-(-(t : UnitAddCircle)), -(s : UnitAddCircle))
    rw [neg_neg, ← AddCircle.coe_neg, hE]

set_option maxHeartbeats 950000 in
/-- An affine torus action generated by an order-four rotation has sphere quotient. -/
theorem fourElementRotationQuotient_topology (g : G)
    (hG : ∀ k : G, k = 1 ∨ k = g ∨ k = g ^ 2 ∨ k = g ^ 3)
    (hdet : 0 < LinearMap.det (A.linear g).toLinearMap) (hord : orderOf (A.linear g) = 4) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ sphere (0 : ThreeSpace) 1) := by
  let _ := A.torusMulAction
  obtain ⟨E, hAct⟩ := A.exists_quarterTurnTorusCoordinates g hdet hord
  let F := quarterTurnCirclePairFold ∘ E.symm
  have hSq (q : UnitAddCircle × UnitAddCircle) : g ^ 2 • E q = E (-q) := by
    rw [pow_succ', pow_one, mul_smul]
    rcases hAct with h | h
    · rw [h, h, quarterTurnCirclePair_twice]
    · rw [h, h, quarterTurnCirclePair_neg, neg_neg, quarterTurnCirclePair_twice]
  have hCube (q : UnitAddCircle × UnitAddCircle) :
      (g • E q = E (quarterTurnCirclePair q) ∧ g ^ 3 • E q = E (-quarterTurnCirclePair q)) ∨
      (g • E q = E (-quarterTurnCirclePair q) ∧ g ^ 3 • E q = E (quarterTurnCirclePair q)) := by
    rw [pow_succ', mul_smul, hSq]
    rcases hAct with h | h
    · exact Or.inl ⟨h q, by rw [h, quarterTurnCirclePair_neg]⟩
    · exact Or.inr ⟨h q, by rw [h, quarterTurnCirclePair_neg, neg_neg]⟩
  refine ⟨quotientHomeomorphOfFibers (MulAction.orbitRel G (Torus basis)) F
    (continuous_quarterTurnCirclePairFold.comp E.symm.continuous)
    (quarterTurnCirclePairFold_surjective.comp E.symm.surjective) ?_⟩
  intro x y
  obtain ⟨p, rfl⟩ := E.surjective x
  obtain ⟨q, rfl⟩ := E.surjective y
  change quarterTurnCirclePairFold (E.symm (E p)) = quarterTurnCirclePairFold (E.symm (E q)) ↔ _
  rw [E.symm_apply_apply, E.symm_apply_apply, quarterTurnCirclePairFold_eq_iff,
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  rcases hCube q with ⟨h₁, h₃⟩ | ⟨h₁, h₃⟩
  · constructor
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨g ^ 2, hSq q⟩
      · exact ⟨g, h₁⟩
      · exact ⟨g ^ 3, h₃⟩
    · rintro ⟨k, hk⟩
      rcases hG k with (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl (E.injective (hk.symm.trans (one_smul _ _))))
      · exact Or.inr (Or.inl (E.injective (hk.symm.trans h₁)))
      · exact Or.inl (Or.inr (E.injective (hk.symm.trans (hSq q))))
      · exact Or.inr (Or.inr (E.injective (hk.symm.trans h₃)))
  · constructor
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨g ^ 2, hSq q⟩
      · exact ⟨g ^ 3, h₃⟩
      · exact ⟨g, h₁⟩
    · rintro ⟨k, hk⟩
      rcases hG k with (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl (E.injective (hk.symm.trans (one_smul _ _))))
      · exact Or.inr (Or.inr (E.injective (hk.symm.trans h₁)))
      · exact Or.inl (Or.inr (E.injective (hk.symm.trans (hSq q))))
      · exact Or.inr (Or.inl (E.injective (hk.symm.trans h₃)))

end AffineTorusAction

end MinMax.FlatTorus
