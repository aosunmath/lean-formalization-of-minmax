import MinMax.FlatTorus.TwistedCylinder

/-!
# The centered reflection quotient

The centered torus is the quotient of the rectangular double cover by
a simultaneous half-period shift in the two circle factors.
-/

namespace MinMax.FlatTorus

open Function Set Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The rectangular grid together with its diagonal half-period translate. -/
def IsCenteredRectangularLattice (basis : LatticeBasis) (c : Plane ≃ₗᵢ[ℝ] ℂ) (a b : ℝ) : Prop :=
  ∀ p : Plane, p ∈ lattice basis ↔ ∃ η : ℝ, (η = 0 ∨ η = 1 / 2) ∧ ∃ m n : ℤ,
    (c p).re = ((m : ℝ) + η) * a ∧ (c p).im = ((n : ℝ) + η) * b

private theorem complexAxis_pair_coordinates (c : Plane ≃ₗᵢ[ℝ] ℂ) (r s : ℝ) :
    c (complexAxis c 1 r + complexAxis c Complex.I s) = (r : ℂ) + (s : ℂ) * Complex.I := by
  rw [map_add, complexAxis_coordinates, complexAxis_coordinates]
  simp only [Complex.real_smul, mul_one]

set_option maxHeartbeats 850000 in
/-- The product of period circles covers the centered torus, with kernel
consisting of zero and the diagonal half-period. -/
theorem exists_centeredTorusCoordinates {basis : LatticeBasis} (c : Plane ≃ₗᵢ[ℝ] ℂ) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hLat : IsCenteredRectangularLattice basis c a b) :
    ∃ F : UnitAddCircle × UnitAddCircle →+ Torus basis, Continuous F ∧ Surjective F ∧
      (∀ s t : ℝ, F ((s : UnitAddCircle), (t : UnitAddCircle)) =
        ((complexAxis c 1 (s * a) + complexAxis c Complex.I (t * b) : Plane) : Torus basis)) ∧
      ∀ p, F p = 0 ↔ p = 0 ∨ p = (((1 / 2 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)) := by
  let u := complexAxis c 1
  let v := complexAxis c Complex.I
  have hC (r s : ℝ) : c (u r + v s) = (r : ℂ) + (s : ℂ) * Complex.I := complexAxis_pair_coordinates c r s
  have hRe (r s : ℝ) : (c (u r + v s)).re = r := by rw [hC]; simp [Complex.add_re]
  have hIm (r s : ℝ) : (c (u r + v s)).im = s := by rw [hC]; simp [Complex.add_im]
  have hu : u a ∈ lattice basis := (hLat _).mpr ⟨0, Or.inl rfl, 1, 0, by
    simpa only [map_zero, add_zero, Int.cast_one, one_mul, Int.cast_zero, zero_mul] using
      And.intro (hRe a 0) (hIm a 0)⟩
  have hv : v b ∈ lattice basis := (hLat _).mpr ⟨0, Or.inl rfl, 0, 1, by
    simpa only [map_zero, add_zero, zero_add, Int.cast_one, one_mul, Int.cast_zero, zero_mul] using
      And.intro (hRe 0 b) (hIm 0 b)⟩
  obtain ⟨F, hF, hSurj, hEval⟩ := exists_axisPeriodTorusMap c ha hb hu hv
  refine ⟨F, hF, hSurj, hEval, ?_⟩
  rintro ⟨s₀, t₀⟩
  constructor
  · intro h
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s₀
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t₀
    rw [hEval] at h
    obtain ⟨η, hη, m, n, hm, hn⟩ := (hLat _).mp ((QuotientAddGroup.eq_zero_iff _).mp h)
    rw [hRe (s * a) (t * b)] at hm
    rw [hIm (s * a) (t * b)] at hn
    have hInt (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      ⟨k, by simp only [zsmul_eq_mul, mul_one]⟩
    have hs : (s : UnitAddCircle) = (η : UnitAddCircle) := by
      rw [mul_right_cancel₀ ha hm, AddCircle.coe_add, hInt, zero_add]
    have ht : (t : UnitAddCircle) = (η : UnitAddCircle) := by
      rw [mul_right_cancel₀ hb hn, AddCircle.coe_add, hInt, zero_add]
    rcases hη with rfl | rfl
    · exact Or.inl (Prod.ext hs ht)
    · exact Or.inr (Prod.ext hs ht)
  · rintro (h | h)
    · rw [h, map_zero]
    · rw [h, hEval]
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      refine (hLat _).mpr ⟨1 / 2, Or.inr rfl, 0, 0, ?_, ?_⟩
      · rw [hRe, Int.cast_zero, zero_add]
      · rw [hIm, Int.cast_zero, zero_add]

private noncomputable abbrev diagonalHalfPeriod : UnitAddCircle × UnitAddCircle :=
  (((1 / 2 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle))

private theorem centeredTorusCoordinates_eq_iff {basis : LatticeBasis}
    (F : UnitAddCircle × UnitAddCircle →+ Torus basis)
    (hKer : ∀ p, F p = 0 ↔ p = 0 ∨ p = diagonalHalfPeriod) (p q : UnitAddCircle × UnitAddCircle) :
    F p = F q ↔ p = q ∨ p = q + diagonalHalfPeriod := by
  have he : F p = F q ↔ F (p - q) = 0 := by rw [map_sub, sub_eq_zero]
  rw [he, hKer, sub_eq_zero, sub_eq_iff_eq_add, add_comm diagonalHalfPeriod]

private abbrev HalfInterval := Icc (0 : ℝ) (1 / 2)

private noncomputable def foldPeriodCircle (z : UnitAddCircle) : HalfInterval :=
  ⟨‖z‖, norm_nonneg _, by simpa only [abs_one] using AddCircle.norm_le_half_period 1 (x := z) one_ne_zero⟩

private theorem foldPeriodCircle_coe (t : HalfInterval) : foldPeriodCircle (t.val : UnitAddCircle) = t := by
  apply Subtype.ext
  change ‖(t.val : UnitAddCircle)‖ = t.val
  rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by
      simpa only [abs_one, abs_of_nonneg t.property.1] using t.property.2), abs_of_nonneg t.property.1]

private theorem foldPeriodCircle_neg (z : UnitAddCircle) : foldPeriodCircle (-z) = foldPeriodCircle z :=
  Subtype.ext (norm_neg z)

private theorem foldPeriodCircle_add_half (z : UnitAddCircle) :
    foldPeriodCircle (z + ((1 / 2 : ℝ) : UnitAddCircle)) = reverseHalfInterval (foldPeriodCircle z) :=
  Subtype.ext (unitAddCircle_norm_add_half z)

private def reflectSecondCircle (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle := (p.1, -p.2)

private noncomputable def foldSecondCircle (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × HalfInterval :=
  (p.1, foldPeriodCircle p.2)

private def includeHalfPeriod (p : UnitAddCircle × HalfInterval) : UnitAddCircle × UnitAddCircle :=
  (p.1, (p.2.val : UnitAddCircle))

private theorem foldSecondCircle_include (p : UnitAddCircle × HalfInterval) :
    foldSecondCircle (includeHalfPeriod p) = p := Prod.ext rfl (foldPeriodCircle_coe p.2)

private theorem foldSecondCircle_reflect (p : UnitAddCircle × UnitAddCircle) :
    foldSecondCircle (reflectSecondCircle p) = foldSecondCircle p := Prod.ext rfl (foldPeriodCircle_neg p.2)

private theorem foldSecondCircle_add_half (p : UnitAddCircle × UnitAddCircle) :
    foldSecondCircle (p + diagonalHalfPeriod) = halfShiftProduct reverseHalfInterval (foldSecondCircle p) :=
  Prod.ext rfl (foldPeriodCircle_add_half p.2)

private theorem foldSecondCircle_eq_iff (p q : UnitAddCircle × UnitAddCircle) :
    foldSecondCircle p = foldSecondCircle q ↔ p = q ∨ p = reflectSecondCircle q := by
  constructor
  · intro h
    have h₁ : p.1 = q.1 := congrArg (fun x : UnitAddCircle × HalfInterval => x.1) h
    have h₂ : ‖p.2‖ = ‖q.2‖ := congrArg (fun x : UnitAddCircle × HalfInterval => x.2.val) h
    rcases (unitAddCircle_norm_eq_iff _ _).mp h₂ with he | he
    · exact Or.inl (Prod.ext h₁ he)
    · exact Or.inr (Prod.ext h₁ he)
  · rintro (rfl | rfl)
    · rfl
    · exact foldSecondCircle_reflect q

private theorem reflectSecondCircle_add_half (p : UnitAddCircle × UnitAddCircle) :
    reflectSecondCircle (p + diagonalHalfPeriod) = reflectSecondCircle p + diagonalHalfPeriod := by
  have h : -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    exact neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half
  refine Prod.ext rfl ?_
  change -(p.2 + ((1 / 2 : ℝ) : UnitAddCircle)) = -p.2 + ((1 / 2 : ℝ) : UnitAddCircle)
  rw [neg_add, h]

namespace AffineTorusAction

open scoped ComplexConjugate

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 1750000 in
/-- A centered rectangular torus modulo a reflection with a fixed point
is homeomorphic to the Möbius band. -/
theorem exists_centeredReflectionQuotientHomeomorphMobiusBand (g : G) (hG : ∀ k : G, k = 1 ∨ k = g)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear g p) = conj (c p)) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hLat : IsCenteredRectangularLattice basis c a b)
    (x : Plane) (hx : letI := A.torusMulAction; g • (x : Torus basis) = (x : Torus basis)) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ MobiusBand) := by
  let _ := A.torusMulAction
  let P := UnitAddCircle × UnitAddCircle
  let C := UnitAddCircle × HalfInterval
  obtain ⟨F, hF, hSurj, hEval, hKer⟩ := exists_centeredTorusCoordinates c ha hb hLat
  let u := complexAxis c 1
  let v := complexAxis c Complex.I
  let E (p : P) := (x : Torus basis) + F p
  have hEC : Continuous E := continuous_const.add hF
  have hES : Surjective E := by
    intro q
    obtain ⟨p, hp⟩ := hSurj (q - (x : Torus basis))
    exact ⟨p, by change (x : Torus basis) + F p = q; rw [hp]; abel⟩
  have hE (s t : ℝ) : E ((s : UnitAddCircle), (t : UnitAddCircle)) =
      ((x + (u (s * a) + v (t * b)) : Plane) : Torus basis) := by
    change (x : Torus basis) + F ((s : UnitAddCircle), (t : UnitAddCircle)) = _
    rw [hEval, ← QuotientAddGroup.mk_add]
  have hEPair (p q : P) : E p = E q ↔ p = q ∨ p = q + diagonalHalfPeriod := by
    change (x : Torus basis) + F p = (x : Torus basis) + F q ↔ _
    rw [add_left_cancel_iff, centeredTorusCoordinates_eq_iff F hKer]
  have hU (r : ℝ) : A.linear g (u r) = u r := by
    apply c.injective
    rw [hc, show c (u r) = r • (1 : ℂ) from complexAxis_coordinates c 1 r]
    simp [Complex.real_smul]
  have hV (r : ℝ) : A.linear g (v r) = -v r := by
    apply c.injective
    rw [hc, map_neg, show c (v r) = r • Complex.I from complexAxis_coordinates c Complex.I r]
    simp [Complex.real_smul]
  have hShift (y : Plane) : g • ((x + y : Plane) : Torus basis) = ((x + A.linear g y : Plane) : Torus basis) := by
    change A.linearTorus g ((x + y : Plane) : Torus basis) + A.translation g = _
    change A.linearTorus g (x : Torus basis) + A.translation g = (x : Torus basis) at hx
    rw [QuotientAddGroup.mk_add, map_add,
      show A.linearTorus g (x : Torus basis) + A.linearTorus g (y : Torus basis) + A.translation g =
        (A.linearTorus g (x : Torus basis) + A.translation g) + A.linearTorus g (y : Torus basis) by abel,
      hx, linearTorus, mapTorus_coe, ← QuotientAddGroup.mk_add]
    rfl
  have hAction (p : P) : E (reflectSecondCircle p) = g • E p := by
    rcases p with ⟨s, t⟩
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective s
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective t
    change E ((r : UnitAddCircle), -(q : UnitAddCircle)) = g • E ((r : UnitAddCircle), (q : UnitAddCircle))
    rw [← AddCircle.coe_neg, hE, hE, hShift, map_add, hU, hV, neg_mul, map_neg]
  have hGroupOrbit (p q : Torus basis) : MulAction.orbitRel G (Torus basis) p q ↔ p = q ∨ p = g • q := by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, hk⟩
      rcases hG k with rfl | rfl
      · exact Or.inl (by simpa only [one_smul] using hk.symm)
      · exact Or.inr hk.symm
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨g, rfl⟩
  let Q := TorusOrbit G basis
  let q : Torus basis → Q := torusOrbitProjection G basis
  let V : P → Q := q ∘ E
  have hVE (p r : P) : V p = V r ↔ (p = r ∨ p = r + diagonalHalfPeriod) ∨
      (p = reflectSecondCircle r ∨ p = reflectSecondCircle r + diagonalHalfPeriod) := by
    change (Quotient.mk'' (E p) : Q) = Quotient.mk'' (E r) ↔ _
    rw [Quotient.eq'', hGroupOrbit, ← hAction, hEPair, hEPair]
  let J : C → Q := V ∘ includeHalfPeriod
  have hJ : Continuous J := (continuous_torusOrbitProjection G basis |>.comp hEC).comp
    (continuous_fst.prodMk ((QuotientAddGroup.continuous_mk.comp continuous_subtype_val).comp continuous_snd))
  have hJS : Surjective J := by
    intro z
    induction z using Quotient.inductionOn with
    | h z =>
      obtain ⟨p, hp⟩ := hES z
      refine ⟨foldSecondCircle p, ?_⟩
      change V (includeHalfPeriod (foldSecondCircle p)) = q z
      rw [← hp, show q (E p) = V p from rfl]
      have he := (foldSecondCircle_eq_iff (includeHalfPeriod (foldSecondCircle p)) p).mp
        (foldSecondCircle_include (foldSecondCircle p))
      rcases he with he | he
      · exact (hVE _ _).mpr (Or.inl (Or.inl he))
      · exact (hVE _ _).mpr (Or.inr (Or.inl he))
  have hFibers (p r : C) : J p = J r ↔ p = r ∨ p = halfShiftProduct reverseHalfInterval r := by
    constructor
    · intro he
      rcases (hVE _ _).mp he with (h | h) | (h | h)
      · exact Or.inl (by rw [← foldSecondCircle_include p, ← foldSecondCircle_include r, h])
      · exact Or.inr (by rw [← foldSecondCircle_include p, h, foldSecondCircle_add_half, foldSecondCircle_include])
      · exact Or.inl (by rw [← foldSecondCircle_include p, h, foldSecondCircle_reflect, foldSecondCircle_include])
      · exact Or.inr (by rw [← foldSecondCircle_include p, h, foldSecondCircle_add_half, foldSecondCircle_reflect,
          foldSecondCircle_include])
    · rintro (rfl | hp)
      · rfl
      · have he : foldSecondCircle (includeHalfPeriod p) = foldSecondCircle (includeHalfPeriod r + diagonalHalfPeriod) := by
          rw [foldSecondCircle_include, foldSecondCircle_add_half, foldSecondCircle_include, hp]
        rcases (foldSecondCircle_eq_iff _ _).mp he with h | h
        · exact (hVE _ _).mpr (Or.inl (Or.inr h))
        · exact (hVE _ _).mpr (Or.inr (Or.inr (h.trans (reflectSecondCircle_add_half _))))
  have hgg : g * g = 1 := by
    rcases hG (g * g) with h | h
    · exact h
    · have hg : g = 1 := mul_right_cancel (h.trans (one_mul g).symm)
      rw [hg, one_mul]
  have hInv : Involutive (fun p : Torus basis => g • p) := fun p => by
    change g • (g • p) = p
    rw [← mul_smul, hgg, one_smul]
  let : T2Space (Quotient (involutionOrbitSetoid (fun p : Torus basis => g • p) hInv)) :=
    t2Space_involutionOrbitQuotient hInv (A.isometry_smul g).continuous
  have he : Quotient (involutionOrbitSetoid (fun p : Torus basis => g • p) hInv) ≃ₜ Q :=
    Homeomorph.Quotient.congrRight fun p r => (hGroupOrbit p r).symm
  let : T2Space Q := he.symm.isEmbedding.t2Space
  have hHomeo := involutionOrbitHomeomorph (halfShiftProduct reverseHalfInterval)
    (involutive_halfShiftProduct involutive_reverseHalfInterval) J hJ hJS hFibers
  exact ⟨hHomeo.symm.trans halfShiftAnnulusQuotientHomeomorphMobiusBand⟩

private theorem exists_centeredReflection_fixedPoint (g : G) (hG : ∀ k : G, k = 1 ∨ k = g)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear g p) = conj (c p)) {a b : ℝ} (hb : b ≠ 0)
    (hLat : IsCenteredRectangularLattice basis c a b) :
    letI := A.torusMulAction
    ∃ x : Plane, g • (x : Torus basis) = (x : Torus basis) := by
  let _ := A.torusMulAction
  have hgg : g * g = 1 := by
    rcases hG (g * g) with h | h
    · exact h
    · have hg : g = 1 := mul_right_cancel (h.trans (one_mul g).symm)
      rw [hg, one_mul]
  let u := complexAxis c 1
  let v := complexAxis c Complex.I
  have hPeriod (t : ℝ) : u t ∈ lattice basis ↔ ∃ m : ℤ, t = (m : ℝ) * a := by
    rw [hLat, show c (u t) = t • (1 : ℂ) from complexAxis_coordinates c 1 t]
    have hRe : (t • (1 : ℂ)).re = t := by simp [Complex.real_smul]
    have hIm : (t • (1 : ℂ)).im = 0 := by simp [Complex.real_smul]
    rw [hRe, hIm]
    constructor
    · rintro ⟨η, hη, m, n, hm, hn⟩
      have he := (mul_eq_zero.mp hn.symm).resolve_right hb
      rcases hη with rfl | rfl
      · exact ⟨m, by simpa only [add_zero] using hm⟩
      · have he' : (2 : ℝ) * (n : ℝ) = -1 := by linarith
        have h : (2 : ℤ) * n = -1 := by exact_mod_cast he'
        omega
    · rintro ⟨m, hm⟩
      exact ⟨0, Or.inl rfl, m, 0, by simpa only [add_zero] using hm, by simp⟩
  obtain ⟨x, r, hr, hShift⟩ := A.exists_rebased_affine_reflection_involution_of_periods g c hc a hPeriod hgg
  rcases hr with rfl | hr
  · exact ⟨x, by simpa only [map_zero, add_zero] using hShift 0⟩
  · let y := v (-b / 4)
    have hReflect (s : ℝ) : A.linear g (v s) = -v s := by
      apply c.injective
      rw [hc, map_neg, show c (v s) = s • Complex.I from complexAxis_coordinates c Complex.I s]
      simp [Complex.real_smul]
    have hL : A.linear g y = -y := hReflect (-b / 4)
    have hY : -y - y = v (b / 2) := by
      change -v (-b / 4) - v (-b / 4) = v (b / 2)
      rw [← map_neg, ← map_sub]
      congr 1
      ring
    refine ⟨x + y, ?_⟩
    rw [hShift y, hr]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change (x + A.linear g y + u (a / 2)) - (x + y) ∈ lattice basis
    rw [hL, show (x + -y + u (a / 2)) - (x + y) = u (a / 2) + (-y - y) by abel, hY]
    refine (hLat _).mpr ⟨1 / 2, Or.inr rfl, 0, 0, ?_, ?_⟩
    · rw [complexAxis_pair_coordinates]
      simpa [Complex.add_re] using (show a / 2 = 1 / 2 * a by ring)
    · rw [complexAxis_pair_coordinates]
      simpa [Complex.add_im] using (show b / 2 = 1 / 2 * b by ring)

set_option maxHeartbeats 1200000 in
/-- Reflection coordinates give either the rectangular or centered rectangular period lattice. -/
theorem exists_rectangular_or_centered_reflection_periods (g : G)
    (hg : LinearMap.det (A.linear g).toLinearMap < 0) :
    ∃ (c : Plane ≃ₗᵢ[ℝ] ℂ) (a b : ℝ),
      (∀ p, c (A.linear g p) = conj (c p)) ∧ a ≠ 0 ∧ b ≠ 0 ∧
      ((∀ p : Plane, p ∈ lattice basis ↔ ∃ m n : ℤ, (c p).re = (m : ℝ) * a ∧ (c p).im = (n : ℝ) * b) ∨
       IsCenteredRectangularLattice basis c a b) := by
  obtain ⟨c, a, b, hc, ha, hb, hLat⟩ := A.exists_rectangular_or_centered_reflection_lattice g hg
  let grid (η : ℝ) := range fun mn : ℤ × ℤ =>
    complexAxis c 1 (((mn.1 : ℝ) + η) * a) + complexAxis c Complex.I (((mn.2 : ℝ) + η) * b)
  have hGrid (η : ℝ) (p : Plane) : p ∈ grid η ↔ ∃ m n : ℤ,
      (c p).re = ((m : ℝ) + η) * a ∧ (c p).im = ((n : ℝ) + η) * b := by
    constructor
    · rintro ⟨⟨m, n⟩, rfl⟩
      refine ⟨m, n, ?_, ?_⟩
      · rw [complexAxis_pair_coordinates]; simp [Complex.add_re]
      · rw [complexAxis_pair_coordinates]; simp [Complex.add_im]
    · rintro ⟨m, n, hm, hn⟩
      refine ⟨(m, n), ?_⟩
      apply c.injective
      change c (complexAxis c 1 (((m : ℝ) + η) * a) + complexAxis c Complex.I (((n : ℝ) + η) * b)) = c p
      rw [complexAxis_pair_coordinates, ← hm, ← hn, Complex.re_add_im]
  change (lattice basis : Set Plane) = grid 0 ∨ (lattice basis : Set Plane) = grid 0 ∪ grid (1 / 2) at hLat
  refine ⟨c, a, b, hc, ha, hb, ?_⟩
  rcases hLat with he | he
  · left
    intro p
    change p ∈ (lattice basis : Set Plane) ↔ _
    rw [he, hGrid]
    simp only [add_zero]
  · right
    intro p
    change p ∈ (lattice basis : Set Plane) ↔ _
    rw [he, mem_union, hGrid, hGrid]
    constructor
    · rintro (h | h)
      · exact ⟨0, Or.inl rfl, h⟩
      · exact ⟨1 / 2, Or.inr rfl, h⟩
    · rintro ⟨η, hη, h⟩
      rcases hη with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h

set_option maxHeartbeats 1200000 in
/-- The quotient by a two-element reversing group is an annulus, a
Klein bottle, or a Möbius band. -/
theorem twoElementReversingQuotient_topology (g : G) (hG : ∀ k : G, k = 1 ∨ k = g)
    (hg : LinearMap.det (A.linear g).toLinearMap < 0) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ UnitAddCircle × Icc (0 : ℝ) (1 / 2)) ∨
      Nonempty (TorusOrbit G basis ≃ₜ KleinBottle) ∨ Nonempty (TorusOrbit G basis ≃ₜ MobiusBand) := by
  let _ := A.torusMulAction
  obtain ⟨c, a, b, hc, ha, hb, hL | hL⟩ := A.exists_rectangular_or_centered_reflection_periods g hg
  · rcases A.rectangularReflectionQuotient_annulus_or_kleinBottle g hG c hc ha hb hL with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨x, hx⟩ := A.exists_centeredReflection_fixedPoint g hG c hc hb hL
    exact Or.inr (Or.inr (A.exists_centeredReflectionQuotientHomeomorphMobiusBand g hG c hc ha hb hL x hx))

end AffineTorusAction

end MinMax.FlatTorus
