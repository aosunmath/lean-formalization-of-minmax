import MinMax.VolumeSpectrum.FiberCocycle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Descent of the area phase to the filling cover

The signed-area cocycle corrects the representative-dependent phase.
A reversing symmetry gives an explicit potential and a real-valued odd map.
-/

namespace MinMax.FlatTorus

open Function Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pairs of an integral representative and a filling over the same cycle. -/
abbrev RepresentativeFilling (p : C(Y, X)) (π : C(Z, X)) :=
  {uz : Y × Z // p uz.1 = π uz.2}

/-- The exponential of a signed area in units of the torus area. -/
noncomputable def areaExp (r : ℝ) : Circle := Circle.exp (2 * Real.pi * r)

private theorem areaExp_continuous : Continuous areaExp :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

@[simp] theorem areaExp_zero : areaExp 0 = 1 := by simp [areaExp]

theorem areaExp_add (r s : ℝ) : areaExp (r + s) = areaExp r * areaExp s := by
  rw [areaExp, mul_add, Circle.exp_add]
  rfl

@[simp] theorem areaExp_intCast (n : ℤ) : areaExp (n : ℝ) = 1 :=
  Circle.exp_two_pi_mul_int n

@[simp] theorem areaExp_half : areaExp (1 / 2) = -1 := by
  apply Subtype.ext
  change (Circle.exp (2 * Real.pi * (1 / 2)) : ℂ) = -1
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Circle.coe_exp, Complex.exp_pi_mul_I]

private theorem areaExp_sq (r : ℝ) : areaExp r ^ 2 = areaExp (r + r) := by
  rw [pow_two, areaExp_add]

/-- The square of the phase formed with half of the normalized area is the
unrefined area phase. -/
theorem areaExp_half_area_sq (r : ℝ) : areaExp (r / 2) ^ 2 = areaExp r := by
  rw [areaExp_sq, show r / 2 + r / 2 = r by ring]

/-- The continuous phase and real cocycle supplied by the geometric area construction. -/
structure RepresentativeAreaPhase (p : C(Y, X)) (π : C(Z, X)) (τ : Z → Z)
    (hτ : ∀ z, π (τ z) = π z) where
  cocycle : C(FiberPair p, ℝ)
  isCocycle : FiberPair.IsCocycle p cocycle
  phase : C(RepresentativeFilling p π, Circle)
  phase_change (u v : Y) (z : Z) (hu : p u = π z) (hv : p v = π z) :
    phase ⟨(u, z), hu⟩ =
      areaExp (cocycle (FiberPair.ofEq p u v (hu.trans hv.symm))) * phase ⟨(v, z), hv⟩
  phase_odd (u : Y) (z : Z) (hu : p u = π z) :
    phase ⟨(u, τ z), hu.trans (hτ z).symm⟩ = -phase ⟨(u, z), hu⟩

namespace RepresentativeAreaPhase

variable {p : C(Y, X)} {π : C(Z, X)} {τ : Z → Z} {hτ : ∀ z, π (τ z) = π z}

open FiberPair

/-- Continuous half-area data on a compact space of choices give a continuous
phase on representative-filling pairs. The two residue identities are the
integer-period and complement relations for the chosen signed areas. -/
theorem exists_of_compact_halfArea [T2Space Y] [T2Space Z] {W : Type*}
    [TopologicalSpace W] [CompactSpace W] (r : C(W, RepresentativeFilling p π))
    (hsurj : Surjective r) (halfArea : C(W, ℝ)) (c : C(FiberPair p, ℝ)) (hc : IsCocycle p c)
    (hrelative : ∀ w w' (hz : (r w).val.2 = (r w').val.2), ∃ n : ℤ,
      halfArea w = halfArea w' +
        c (ofEq p (r w).val.1 (r w').val.1 ((r w).property.trans
          ((congrArg π hz).trans (r w').property.symm))) + (n : ℝ))
    (hcomplement : ∀ w w', (r w).val.1 = (r w').val.1 → (r w).val.2 = τ (r w').val.2 →
      ∃ n : ℤ, halfArea w = halfArea w' + 1 / 2 + (n : ℝ)) :
    ∃ D : RepresentativeAreaPhase p π τ hτ, D.cocycle = c ∧
      ∀ w, D.phase (r w) = areaExp (halfArea w) := by
  let f : C(W, Circle) := ⟨areaExp ∘ halfArea, areaExp_continuous.comp halfArea.continuous⟩
  have hfactors : FactorsThrough f r := by
    intro w w' hww
    have hu := congrArg (fun uz : RepresentativeFilling p π => uz.val.1) hww
    have hz := congrArg (fun uz : RepresentativeFilling p π => uz.val.2) hww
    obtain ⟨n, hn⟩ := hrelative w w' hz
    have heq : ofEq p (r w).val.1 (r w').val.1
        ((r w).property.trans ((congrArg π hz).trans (r w').property.symm)) =
        ofEq p (r w').val.1 (r w').val.1 rfl :=
      Subtype.ext (Prod.ext hu rfl)
    change areaExp (halfArea w) = areaExp (halfArea w')
    rw [hn, heq, IsCocycle.refl p hc, add_zero, areaExp_add, areaExp_intCast, mul_one]
  have hquot : IsQuotientMap r := r.continuous.isClosedMap.isQuotientMap r.continuous hsurj
  let θ := hquot.lift f hfactors
  have hθ (w : W) : θ (r w) = areaExp (halfArea w) :=
    congrArg (fun f : C(W, Circle) => f w) (hquot.lift_comp f hfactors)
  refine ⟨⟨c, hc, θ, ?_, ?_⟩, rfl, hθ⟩
  · intro u v z hu hv
    obtain ⟨w, hw⟩ := hsurj ⟨(u, z), hu⟩
    obtain ⟨w', hw'⟩ := hsurj ⟨(v, z), hv⟩
    have hz : (r w).val.2 = (r w').val.2 := by rw [hw, hw']
    obtain ⟨n, hn⟩ := hrelative w w' hz
    have heq : ofEq p (r w).val.1 (r w').val.1
        ((r w).property.trans ((congrArg π hz).trans (r w').property.symm)) =
        ofEq p u v (hu.trans hv.symm) := by
      apply Subtype.ext
      change ((r w).val.1, (r w').val.1) = (u, v)
      rw [hw, hw']
    rw [← hw, ← hw', hθ, hθ, hn, heq, areaExp_add, areaExp_intCast, mul_one, areaExp_add, mul_comm]
  · intro u z hu
    obtain ⟨w, hw⟩ := hsurj ⟨(u, τ z), hu.trans (hτ z).symm⟩
    obtain ⟨w', hw'⟩ := hsurj ⟨(u, z), hu⟩
    obtain ⟨n, hn⟩ := hcomplement w w' (by rw [hw, hw']) (by rw [hw, hw'])
    rw [← hw, ← hw', hθ, hθ, hn, areaExp_add, areaExp_intCast, mul_one, areaExp_add, areaExp_half]
    apply Subtype.ext
    change (areaExp (halfArea w') : ℂ) * (-1) = -(areaExp (halfArea w') : ℂ)
    rw [mul_neg, mul_one]

variable (D : RepresentativeAreaPhase p π τ hτ)

section Descent

variable [T2Space X] [CompactSpace Y] [CompactSpace Z] [T2Space Z]

/-- Any potential for the real cocycle produces a continuous, odd corrected
phase on the filling cover. -/
theorem exists_corrected_circle_map (hsurj : Surjective p) (h : C(Y, ℝ))
    (hpotential : difference p h = D.cocycle) (η : Circle) :
    ∃ ψ : C(Z, Circle), (∀ z, ψ (τ z) = -ψ z) ∧
      ∀ u z (hu : p u = π z), ψ z = η * D.phase ⟨(u, z), hu⟩ * areaExp (-h u) := by
  have hpair : IsClosed {uz : Y × Z | p uz.1 = π uz.2} :=
    isClosed_eq (p.continuous.comp continuous_fst) (π.continuous.comp continuous_snd)
  let : CompactSpace (RepresentativeFilling p π) := hpair.isClosedEmbedding_subtypeVal.compactSpace
  let project : C(RepresentativeFilling p π, Z) :=
    ⟨fun uz => uz.val.2, continuous_snd.comp continuous_subtype_val⟩
  have hproject : Surjective project := by
    intro z
    obtain ⟨u, hu⟩ := hsurj (π z)
    exact ⟨⟨(u, z), hu⟩, rfl⟩
  have hquot : IsQuotientMap project :=
    project.continuous.isClosedMap.isQuotientMap project.continuous hproject
  let corrected : C(RepresentativeFilling p π, Circle) :=
    ⟨fun uz => η * D.phase uz * areaExp (-h uz.val.1),
      (continuous_const.mul D.phase.continuous).mul
        (areaExp_continuous.comp (h.continuous.comp
          (continuous_fst.comp continuous_subtype_val)).neg)⟩
  have hfact : FactorsThrough corrected project := by
    rintro ⟨⟨u, z⟩, hu⟩ ⟨⟨v, z'⟩, hv⟩ hz
    change z = z' at hz
    subst z'
    have hc : h u - h v = D.cocycle (ofEq p u v (hu.trans hv.symm)) :=
      congrArg (fun f : C(FiberPair p, ℝ) => f (ofEq p u v (hu.trans hv.symm))) hpotential
    change η * D.phase ⟨(u, z), hu⟩ * areaExp (-h u) =
      η * D.phase ⟨(v, z), hv⟩ * areaExp (-h v)
    rw [D.phase_change u v z hu hv, ← hc]
    -- Multiplying the phase change by the correction cancels the same potential.
    rw [show h u - h v = h u + -h v from sub_eq_add_neg _ _, areaExp_add]
    calc
      _ = η * D.phase ⟨(v, z), hv⟩ * (areaExp (h u) * areaExp (-h u)) *
          areaExp (-h v) := by ac_rfl
      _ = _ := by rw [← areaExp_add, add_neg_cancel, areaExp_zero, mul_one]
  let ψ := hquot.lift corrected hfact
  have hval (u : Y) (z : Z) (hu : p u = π z) :
      ψ z = η * D.phase ⟨(u, z), hu⟩ * areaExp (-h u) :=
    congrArg (fun f : C(RepresentativeFilling p π, Circle) => f ⟨(u, z), hu⟩)
      (hquot.lift_comp corrected hfact)
  refine ⟨ψ, ?_, hval⟩
  intro z
  obtain ⟨u, hu⟩ := hsurj (π z)
  rw [hval u (τ z) (hu.trans (hτ z).symm), hval u z hu, D.phase_odd u z hu]
  apply Subtype.ext
  simp only [Circle.coe_mul, Circle.coe_neg, mul_neg, neg_mul]

include D in
/-- The local circle map in the nonzero homology case. -/
theorem exists_odd_circle_map [CompactSpace X] [T2Space Y] (hsurj : Surjective p) :
    ∃ ψ : C(Z, Circle), ∀ z, ψ (τ z) = -ψ z := by
  obtain ⟨h, hh⟩ := IsCocycle.exists_potential p hsurj D.cocycle D.isCocycle
  obtain ⟨ψ, hodd, _⟩ := D.exists_corrected_circle_map hsurj h hh 1
  exact ⟨ψ, hodd⟩

include D in
/-- The local circle map expressed in the two real coordinates used by the
stratified obstruction theorem. -/
theorem exists_odd_plane_map [CompactSpace X] [T2Space Y] (hsurj : Surjective p) :
    ∃ f : C(Z, EuclideanSpace ℝ (Fin 2)), (∀ z, ‖f z‖ = 1) ∧ ∀ z, f (τ z) = -f z := by
  obtain ⟨ψ, hψ⟩ := D.exists_odd_circle_map hsurj
  let e := Complex.orthonormalBasisOneI.repr
  let f : C(Z, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun z => e (ψ z : ℂ), e.continuous.comp (continuous_subtype_val.comp ψ.continuous)⟩
  refine ⟨f, fun z => (e.norm_map _).trans (ψ z).norm_coe, fun z => ?_⟩
  change e (ψ (τ z) : ℂ) = -e (ψ z : ℂ)
  rw [hψ, Circle.coe_neg, map_neg]

/-- A representative symmetry reversing the cocycle yields the explicit
half-cocycle potential and a real-valued odd unit map. -/
theorem exists_odd_sign_map_of_reversing_symmetry (hsurj : Surjective p)
    (T : C(Y, Y)) (hT : ∀ u, p (T u) = p u) (a : ℝ)
    (hanti : ∀ u v (huv : p u = p v),
      D.cocycle (ofEq p (T u) (T v) ((hT u).trans (huv.trans (hT v).symm))) =
        -D.cocycle (ofEq p u v huv))
    (hreverse : ∀ u z (hu : p u = π z),
      D.phase ⟨(T u, z), (hT u).trans hu⟩ =
        areaExp (-a) * (D.phase ⟨(u, z), hu⟩)⁻¹) :
    ∃ f : C(Z, ℝ), (∀ z, ‖f z‖ = 1) ∧ ∀ z, f (τ z) = -f z := by
  let h : C(Y, ℝ) :=
    ⟨fun u => D.cocycle (ofEq p u (T u) (hT u).symm) / 2,
      (D.cocycle.continuous.comp ((continuous_id.prodMk T.continuous).subtype_mk _)).div_const _⟩
  have hpotential : difference p h = D.cocycle := by
    ext ⟨⟨u, v⟩, huv⟩
    change D.cocycle (ofEq p u (T u) (hT u).symm) / 2 -
      D.cocycle (ofEq p v (T v) (hT v).symm) / 2 = D.cocycle (ofEq p u v huv)
    linarith only [D.isCocycle u v (T v) huv (hT v).symm,
      D.isCocycle u (T v) (T u) (huv.trans (hT v).symm) ((hT v).trans (huv.symm.trans (hT u).symm)),
      hanti v u huv.symm, IsCocycle.swap p D.isCocycle u v huv]
  obtain ⟨ψ, hodd, hψ⟩ := D.exists_corrected_circle_map hsurj h hpotential (areaExp (a / 2))
  have hsq (z : Z) : ψ z ^ 2 = 1 := by
    obtain ⟨u, hu⟩ := hsurj (π z)
    have hθsq : D.phase ⟨(u, z), hu⟩ ^ 2 = areaExp (2 * h u - a) := by
      calc
        _ = (areaExp (D.cocycle (ofEq p u (T u) (hT u).symm)) *
          D.phase ⟨(T u, z), (hT u).trans hu⟩) * D.phase ⟨(u, z), hu⟩ := by
            rw [pow_two]
            exact congrArg (· * D.phase ⟨(u, z), hu⟩)
              (D.phase_change u (T u) z hu ((hT u).trans hu))
        _ = areaExp (2 * h u - a) := by
          rw [hreverse u z hu, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, ← areaExp_add]
          congr 1
          change D.cocycle (ofEq p u (T u) (hT u).symm) + -a =
            2 * (D.cocycle (ofEq p u (T u) (hT u).symm) / 2) - a
          ring
    rw [hψ u z hu, mul_pow, mul_pow, hθsq, areaExp_sq, areaExp_sq, ← areaExp_add, ← areaExp_add]
    rw [show (a / 2 + a / 2 + (2 * h u - a)) + (-h u + -h u) = 0 by ring, areaExp_zero]
  let f : C(Z, ℝ) := ⟨fun z => (ψ z : ℂ).re,
    Complex.continuous_re.comp (continuous_subtype_val.comp ψ.continuous)⟩
  refine ⟨f, fun z => ?_, fun z => ?_⟩
  · have hz : (ψ z : ℂ) ^ 2 = 1 := by
      simpa only [Circle.coe_pow, Circle.coe_one] using
        congrArg (fun w : Circle => (w : ℂ)) (hsq z)
    change ‖(ψ z : ℂ).re‖ = 1
    rcases sq_eq_one_iff.mp hz with hpos | hneg
    · simp [hpos]
    · simp [hneg]
  · change (ψ (τ z) : ℂ).re = -(ψ z : ℂ).re
    rw [hodd, Circle.coe_neg, Complex.neg_re]

end Descent

/-- An invariant cocycle vanishes along a periodic representative shift, so a
symmetry fixing the frequency has translation phase zero modulo one. -/
theorem translation_phase_eq_zero_of_fixing_symmetry
    (T : Y → Y) (hT : ∀ u, p (T u) = p u) (a : ℝ)
    (hinv : ∀ u v (huv : p u = p v),
      D.cocycle (ofEq p (T u) (T v) ((hT u).trans (huv.trans (hT v).symm))) =
        D.cocycle (ofEq p u v huv))
    (hfix : ∀ u z (hu : p u = π z),
      D.phase ⟨(T u, z), (hT u).trans hu⟩ = areaExp (-a) * D.phase ⟨(u, z), hu⟩)
    (u : Y) (z : Z) (hu : p u = π z) (n : ℕ) (hn : n ≠ 0) (hperiod : T^[n] u = u) :
    (a : AddCircle (1 : ℝ)) = 0 := by
  have hzero := IsCocycle.eq_zero_at_periodic_shift p D.isCocycle T hT hinv u n hn hperiod
  have hpair : D.phase ⟨(u, z), hu⟩ = D.phase ⟨(T u, z), (hT u).trans hu⟩ := by
    have h := D.phase_change u (T u) z hu ((hT u).trans hu)
    change D.phase ⟨(u, z), hu⟩ =
      areaExp (D.cocycle (ofEq p u (T u) (hT u).symm)) * D.phase ⟨(T u, z), (hT u).trans hu⟩ at h
    simpa only [hzero, areaExp_zero, one_mul] using h
  have hrot : areaExp (-a) = 1 := by
    exact mul_right_cancel (show areaExp (-a) * D.phase ⟨(u, z), hu⟩ =
      1 * D.phase ⟨(u, z), hu⟩ by rw [one_mul, ← hfix u z hu, ← hpair])
  have hcircle : AddCircle.toCircle ((-a : ℝ) : AddCircle (1 : ℝ)) =
      AddCircle.toCircle (0 : AddCircle (1 : ℝ)) := by
    rw [AddCircle.toCircle_apply_mk, div_one, AddCircle.toCircle_zero]
    exact hrot
  have h := (AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0)) hcircle
  rw [AddCircle.coe_neg] at h
  exact neg_eq_zero.mp h

end RepresentativeAreaPhase
end MinMax.FlatTorus
