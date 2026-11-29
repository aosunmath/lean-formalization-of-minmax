import MinMax.FlatTorus.ReflectionQuotientTopology

/-!
# Twisted cylinder models for free half-period actions

A product action by a half-period shift and an involution has the closed
half-period cylinder as fundamental domain, with twisted ends.
-/

namespace MinMax.FlatTorus

open Function Set Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

theorem t2Space_involutionOrbitQuotient {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : X → X} (hf : Involutive f) (hCont : Continuous f) : T2Space (Quotient (involutionOrbitSetoid f hf)) := by
  let Q := Quotient (involutionOrbitSetoid f hf)
  let q : X → Q := Quotient.mk''
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hPreimage (U : Set X) : q ⁻¹' (q '' U) = U ∪ f ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      have hh : y = x ∨ y = f x := Quotient.exact he
      rcases hh with rfl | rfl
      · exact Or.inl hy
      · exact Or.inr hy
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨f x, hx, Quotient.sound (Or.inr rfl)⟩
  have hOpen : IsOpenMap q := by
    intro U hU
    apply hq.isCoinducing.isOpen_preimage.mp
    rw [hPreimage]
    exact hU.union (hU.preimage hCont)
  have hQ : IsOpenQuotientMap q := ⟨hq.surjective, hq.continuous, hOpen⟩
  apply (t2Space_iff_of_isOpenQuotientMap hQ).mpr
  have he : {p : X × X | q p.1 = q p.2} = {p | p.1 = p.2} ∪ {p | p.1 = f p.2} := by
    ext p
    exact Quotient.eq''
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (hCont.comp continuous_snd))

theorem unitAddCircle_half_add_half : ((1 / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
  rw [← AddCircle.coe_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1, by simp⟩

private theorem half_period_ne_zero : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  simp only [zsmul_eq_mul, mul_one] at hn
  have he : (2 : ℝ) * (n : ℝ) = 1 := by linarith
  have he' : (2 : ℤ) * n = 1 := by exact_mod_cast he
  omega

/-- Simultaneously shift the circle by one half-period and apply a map on the fiber. -/
noncomputable def halfShiftProduct {X : Type*} (f : X → X) (p : UnitAddCircle × X) : UnitAddCircle × X :=
  (p.1 + ((1 / 2 : ℝ) : UnitAddCircle), f p.2)

theorem involutive_halfShiftProduct {X : Type*} {f : X → X} (hf : Involutive f) :
    Involutive (halfShiftProduct f) := by
  intro p
  exact Prod.ext (by change (p.1 + _) + _ = p.1; rw [add_assoc, unitAddCircle_half_add_half, add_zero]) (hf p.2)

theorem halfShiftProduct_ne_self {X : Type*} (f : X → X) (p : UnitAddCircle × X) : halfShiftProduct f p ≠ p := by
  intro h
  have he : p.1 + ((1 / 2 : ℝ) : UnitAddCircle) = p.1 := congrArg Prod.fst h
  exact half_period_ne_zero (add_left_cancel (he.trans (add_zero p.1).symm))

/-- A half-period shift on the circle reverses the folded interval coordinate. -/
theorem unitAddCircle_norm_add_half (z : UnitAddCircle) :
    ‖z + ((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 - ‖z‖ := by
  let r := AddCircle.equivIoc (1 : ℝ) (-1 / 2) z
  have hr : (r.val : UnitAddCircle) = z := AddCircle.coe_equivIoc
  have hLo : -(1 / 2 : ℝ) ≤ r.val := by linarith [r.property.1]
  have hHi : r.val ≤ 1 / 2 := by linarith [r.property.2]
  have hNorm (t : ℝ) (ht : |t| ≤ 1 / 2) : ‖(t : UnitAddCircle)‖ = |t| :=
    (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by simpa only [abs_one] using ht)
  rw [← hr, ← AddCircle.coe_add, hNorm _ (abs_le.mpr ⟨hLo, hHi⟩)]
  by_cases h : 0 ≤ r.val
  · have he : ((r.val + 1 / 2 : ℝ) : UnitAddCircle) = ((r.val - 1 / 2 : ℝ) : UnitAddCircle) := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by rw [one_zsmul]; ring⟩
    rw [he, hNorm _ (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith), abs_of_nonneg h]
    ring
  · have h₁ : 0 ≤ r.val + 1 / 2 := by linarith
    rw [hNorm _ (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonneg h₁, abs_of_nonpos (le_of_not_ge h)]
    ring

private abbrev HalfInterval := Icc (0 : ℝ) (1 / 2)

private def halfCylinderInclusion {X : Type*} (p : HalfInterval × X) : UnitAddCircle × X :=
  ((p.1.val : UnitAddCircle), p.2)

/-- The endpoint gluing relation induced by a half-period product action. -/
noncomputable def twistedCylinderSetoid {X : Type*} (f : X → X) (hf : Involutive f) : Setoid (HalfInterval × X) :=
  (involutionOrbitSetoid (halfShiftProduct f) (involutive_halfShiftProduct hf)).comap halfCylinderInclusion

private theorem continuous_halfCylinderInclusion {X : Type*} [TopologicalSpace X] :
    Continuous (halfCylinderInclusion (X := X)) :=
  ((QuotientAddGroup.continuous_mk.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd

private theorem halfInterval_coe_eq_coe_iff {s t : HalfInterval} :
    (s.val : UnitAddCircle) = (t.val : UnitAddCircle) ↔ s = t := by
  have hmem (r : HalfInterval) : r.val ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨r.property.1, by linarith [r.property.2]⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem s) (hmem t)).trans Subtype.ext_iff.symm

private theorem halfInterval_coe_eq_add_half_iff {s t : HalfInterval} :
    (s.val : UnitAddCircle) = (t.val : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) ↔
      (s.val = 0 ∧ t.val = 1 / 2) ∨ (s.val = 1 / 2 ∧ t.val = 0) := by
  rw [← AddCircle.coe_add, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (k : ℝ) = s.val - (t.val + 1 / 2) := by simpa only [zsmul_eq_mul, mul_one] using hk
    have hLower : (-1 : ℝ) ≤ (k : ℝ) := by rw [hk']; linarith [s.property.1, t.property.2]
    have hUpper : (k : ℝ) ≤ 0 := by rw [hk']; linarith [s.property.2, t.property.1]
    have ho : k = -1 ∨ k = 0 := by
      have hl : (-1 : ℤ) ≤ k := by exact_mod_cast hLower
      have hu : k ≤ 0 := by exact_mod_cast hUpper
      omega
    rcases ho with rfl | rfl
    · norm_num at hk'
      exact Or.inl ⟨by linarith [s.property.1, t.property.2], by linarith [s.property.1, t.property.2]⟩
    · norm_num at hk'
      exact Or.inr ⟨by linarith [s.property.2, t.property.1], by linarith [s.property.2, t.property.1]⟩
  · rintro (⟨hs, ht⟩ | ⟨hs, ht⟩)
    · exact ⟨-1, by rw [hs, ht]; norm_num⟩
    · exact ⟨0, by rw [hs, ht]; norm_num⟩

/-- The cylinder relation identifies the two ends by the involution and
does not identify distinct interior points. -/
theorem twistedCylinderSetoid_iff {X : Type*} {f : X → X} (hf : Involutive f) (p q : HalfInterval × X) :
    (twistedCylinderSetoid f hf).r p q ↔ p = q ∨
      ((p.1.val = 0 ∧ q.1.val = 1 / 2) ∨ (p.1.val = 1 / 2 ∧ q.1.val = 0)) ∧ p.2 = f q.2 := by
  change (halfCylinderInclusion p = halfCylinderInclusion q ∨
    halfCylinderInclusion p = halfShiftProduct f (halfCylinderInclusion q)) ↔ _
  exact or_congr (Prod.ext_iff.trans ((and_congr_left fun _ => halfInterval_coe_eq_coe_iff).trans Prod.ext_iff.symm))
    (Prod.ext_iff.trans (and_congr_left fun _ => halfInterval_coe_eq_add_half_iff))

set_option maxHeartbeats 800000 in
/-- The free half-shift product quotient is homeomorphic to a closed
cylinder whose two ends are glued by the involution. -/
noncomputable def halfShiftProductQuotientHomeomorphTwistedCylinder {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] (f : X → X) (hf : Involutive f) (hCont : Continuous f) :
    Quotient (involutionOrbitSetoid (halfShiftProduct f) (involutive_halfShiftProduct hf)) ≃ₜ
      Quotient (twistedCylinderSetoid f hf) := by
  let R := involutionOrbitSetoid (halfShiftProduct f) (involutive_halfShiftProduct hf)
  let S := twistedCylinderSetoid f hf
  let q : UnitAddCircle × X → Quotient R := Quotient.mk''
  let F : HalfInterval × X → Quotient R := q ∘ halfCylinderInclusion
  have hF : Continuous F := continuous_quot_mk.comp continuous_halfCylinderInclusion
  have hRel (p r : HalfInterval × X) (h : S.r p r) : F p = F r := Quotient.sound h
  let Fq : Quotient S → Quotient R := Quotient.lift F hRel
  have hC : Continuous Fq := continuous_quot_lift hRel hF
  have hI : Injective Fq := by
    intro p r
    induction p, r using Quotient.inductionOn₂ with
    | h p r =>
      intro h
      exact Quotient.sound (show R.r (halfCylinderInclusion p) (halfCylinderInclusion r) from Quotient.exact h)
  have hSurj : Surjective Fq := by
    intro z
    induction z using Quotient.inductionOn with
    | h p =>
      rcases p with ⟨s, x⟩
      let r := AddCircle.equivIco (1 : ℝ) 0 s
      have hr : (r.val : UnitAddCircle) = s := AddCircle.coe_equivIco
      by_cases h : r.val ≤ 1 / 2
      · let p : HalfInterval × X := (⟨r.val, r.property.1, h⟩, x)
        exact ⟨Quotient.mk'' p, Quotient.sound (Or.inl (Prod.ext hr rfl))⟩
      · let a : HalfInterval := ⟨r.val - 1 / 2, by linarith, by linarith [r.property.2]⟩
        let p : HalfInterval × X := (a, f x)
        have hp : (s, x) = halfShiftProduct f (halfCylinderInclusion p) := by
          apply Prod.ext
          · change s = (↑(r.val - 1 / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle)
            rw [← AddCircle.coe_add, sub_add_cancel, hr]
          · exact (hf x).symm
        exact ⟨Quotient.mk'' p, (Quotient.sound (Or.inr hp)).symm⟩
  have hShiftContinuous : Continuous (halfShiftProduct f) :=
    (continuous_fst.add continuous_const).prodMk (hCont.comp continuous_snd)
  let : T2Space (Quotient R) := t2Space_involutionOrbitQuotient (involutive_halfShiftProduct hf) hShiftContinuous
  exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Fq ⟨hI, hSurj⟩) hC).symm

/-- The Klein bottle as a circle cylinder with its ends glued by negation. -/
noncomputable abbrev KleinBottle := Quotient (twistedCylinderSetoid (fun z : UnitAddCircle => -z) neg_neg)

/-- The glide-reflection product quotient is the Klein bottle. -/
noncomputable def glideReflectionProductQuotientHomeomorphKleinBottle :
    Quotient (involutionOrbitSetoid (halfShiftProduct (fun z : UnitAddCircle => -z))
      (involutive_halfShiftProduct neg_neg)) ≃ₜ KleinBottle :=
  halfShiftProductQuotientHomeomorphTwistedCylinder (fun z : UnitAddCircle => -z) neg_neg continuous_neg

/-- Reverse the closed interval from zero to one half. -/
noncomputable def reverseHalfInterval (t : Icc (0 : ℝ) (1 / 2)) : Icc (0 : ℝ) (1 / 2) :=
  ⟨1 / 2 - t.val, sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩

theorem involutive_reverseHalfInterval : Involutive reverseHalfInterval := fun t =>
  Subtype.ext (sub_sub_cancel (1 / 2 : ℝ) t.val)

/-- The Möbius band as an interval cylinder with its ends glued by interval reflection. -/
noncomputable abbrev MobiusBand := Quotient (twistedCylinderSetoid reverseHalfInterval involutive_reverseHalfInterval)

/-- The half-shift quotient of an annulus that swaps its two boundary
circles is the Möbius band, with the interval reflection on each fiber. -/
noncomputable def halfShiftAnnulusQuotientHomeomorphMobiusBand :
    Quotient (involutionOrbitSetoid (halfShiftProduct reverseHalfInterval)
      (involutive_halfShiftProduct involutive_reverseHalfInterval)) ≃ₜ MobiusBand :=
  halfShiftProductQuotientHomeomorphTwistedCylinder reverseHalfInterval involutive_reverseHalfInterval
    ((continuous_const.sub continuous_subtype_val).subtype_mk _)

namespace AffineTorusAction

open scoped ComplexConjugate

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A rectangular affine glide reflection with a horizontal half-period
shift gives the Klein bottle. -/
theorem exists_rectangularGlideReflectionQuotientHomeomorphKleinBottle (g : G) (hG : ∀ k : G, k = 1 ∨ k = g)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear g p) = conj (c p)) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hLattice : ∀ p : Plane, p ∈ lattice basis ↔
      ∃ m n : ℤ, (c p).re = (m : ℝ) * a ∧ (c p).im = (n : ℝ) * b)
    (x : Plane) (hShift : letI := A.torusMulAction; ∀ y : Plane, g • ((x + y : Plane) : Torus basis) =
      ((x + A.linear g y + complexAxis c 1 (a / 2) : Plane) : Torus basis)) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ KleinBottle) := by
  let _ := A.torusMulAction
  obtain ⟨e⟩ := A.exists_rectangularAffineReflectionQuotientHomeomorph g hG c hc ha hb hLattice x (1 / 2)
    unitAddCircle_half_add_half (fun y => by simpa only [show (1 / 2 : ℝ) * a = a / 2 by ring] using hShift y)
  exact ⟨e.trans glideReflectionProductQuotientHomeomorphKleinBottle⟩

/-- A two-element reversing action in rectangular reflection coordinates
has quotient homeomorphic to an annulus or a Klein bottle. -/
theorem rectangularReflectionQuotient_annulus_or_kleinBottle (g : G) (hG : ∀ k : G, k = 1 ∨ k = g)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear g p) = conj (c p)) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hLattice : ∀ p : Plane, p ∈ lattice basis ↔
      ∃ m n : ℤ, (c p).re = (m : ℝ) * a ∧ (c p).im = (n : ℝ) * b) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ UnitAddCircle × Icc (0 : ℝ) (1 / 2)) ∨
      Nonempty (TorusOrbit G basis ≃ₜ KleinBottle) := by
  let _ := A.torusMulAction
  have hgg : g * g = 1 := by
    rcases hG (g * g) with h | h
    · exact h
    · have hg : g = 1 := mul_right_cancel (h.trans (one_mul g).symm)
      rw [hg, one_mul]
  have hPeriod (t : ℝ) : complexAxis c 1 t ∈ lattice basis ↔ ∃ m : ℤ, t = (m : ℝ) * a := by
    rw [hLattice, complexAxis_coordinates]
    have hRe : (t • (1 : ℂ)).re = t := by simp [Complex.real_smul]
    have hIm : (t • (1 : ℂ)).im = 0 := by simp [Complex.real_smul]
    rw [hRe, hIm]
    constructor
    · rintro ⟨m, _, hm, _⟩
      exact ⟨m, hm⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, 0, hm, by simp⟩
  obtain ⟨x, r, hr, hShift⟩ := A.exists_rebased_affine_reflection_involution_of_periods g c hc a hPeriod hgg
  rcases hr with rfl | hr
  · have hx : g • (x : Torus basis) = (x : Torus basis) := by simpa only [map_zero, add_zero] using hShift 0
    exact Or.inl (A.exists_rectangularReflectionQuotientHomeomorphAnnulus g hG c hc ha hb hLattice x hx)
  · exact Or.inr (A.exists_rectangularGlideReflectionQuotientHomeomorphKleinBottle g hG c hc ha hb hLattice x
      (fun y => by simpa only [hr] using hShift y))

end AffineTorusAction

end MinMax.FlatTorus
