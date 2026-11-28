import MinMax.FlatTorus.AffineFourier
import MinMax.FlatTorus.InvariantFourier
import MinMax.FlatTorus.QuotientSpectrum

/-!
# Invariant Fourier polynomials on a flat torus

Fourier expansion identifies the fixed coefficients of the phase representation
with the trigonometric polynomials invariant under pullback. For the affine
action, the determinant twist identifies the planar frequency coordinates.
-/

namespace MinMax.FlatTorus.InvariantPolygon

open scoped BigOperators

noncomputable section

variable {G B : Type*} {basis : LatticeBasis}
  [Group G] [MulAction G (lattice basis)]
  (P : InvariantPolygon G basis)

private def coefficientBasis : Module.Basis P.frequencies ℂ P.polygon.fourierSpace :=
  Module.Basis.span ((linearIndependent_torusCharacter basis).comp
    (fun z : P.frequencies => z.val) Subtype.val_injective)

/-- The Fourier expansion is a linear equivalence from coefficients to polynomials. -/
def coefficientEquiv :
    (P.frequencies → ℂ) ≃ₗ[ℂ] P.polygon.fourierSpace :=
  P.coefficientBasis.equivFun.symm

theorem coefficientEquiv_apply [Fintype P.frequencies] (c : P.frequencies → ℂ) (x : Torus basis) :
    (P.coefficientEquiv c).val x = ∑ z : P.frequencies, c z * torusCharacter basis z.val x := by
  classical
  have hchar (z : P.frequencies) :
      (P.coefficientBasis z).val = (torusCharacter basis z.val : Torus basis → ℂ) :=
    Module.Basis.coe_span_apply _ z
  simp only [coefficientEquiv, Module.Basis.equivFun_symm_apply, Submodule.coe_sum,
    Submodule.coe_smul, hchar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

variable [MulAction G (Torus basis)]

/-- The subspace of Fourier polynomials invariant under the action on the torus. -/
def invariantFourierSpace : Submodule ℂ P.polygon.fourierSpace where
  carrier := {f | ∀ (g : G) x, f.val (g⁻¹ • x) = f.val x}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hf' g x => congrArg₂ (· + ·) (hf g x) (hf' g x)
  smul_mem' := fun c _ hf g x => congrArg (c * ·) (hf g x)

instance : StarAddMonoid P.invariantFourierSpace where
  star f := ⟨star f.val, fun g x => congrArg star (f.property g x)⟩
  star_involutive f := Subtype.ext (star_star f.val)
  star_add f f' := Subtype.ext (star_add f.val f'.val)

instance : StarModule ℂ P.invariantFourierSpace where
  star_smul c f := Subtype.ext (star_smul c f.val)

/-- The invariant Fourier polynomials taking real values. -/
def realInvariantFourierSpace : Submodule ℝ P.invariantFourierSpace :=
  selfAdjoint.submodule ℝ P.invariantFourierSpace

theorem mem_realInvariantFourierSpace_iff (f : P.invariantFourierSpace) :
    f ∈ P.realInvariantFourierSpace ↔ ∀ x, (f.val.val x).im = 0 := by
  change star f = f ↔ ∀ x, (f.val.val x).im = 0
  rw [Subtype.ext_iff]
  exact P.polygon.mem_realFourierSpace_iff f.val

theorem finrank_realInvariantFourierSpace_eq_complex :
    Module.finrank ℝ P.realInvariantFourierSpace = Module.finrank ℂ P.invariantFourierSpace := by
  let : Module.Finite ℂ P.polygon.fourierSpace := Module.Finite.span_of_finite _ (Set.finite_range _)
  exact MinMax.finrank_selfAdjoint_eq_complex P.invariantFourierSpace

variable [Fintype P.frequencies] [AddGroup B]
  (F : FrequencyPhase G (lattice basis) B) (χ : AddChar B ℂ)
  (hcov : ∀ (g : G) (z : lattice basis) x,
    torusCharacter basis z (g⁻¹ • x) = χ (F.phase g z) * torusCharacter basis (g • z) x)

include hcov in
private theorem coefficientEquiv_pullback (g : G) (c : P.frequencies → ℂ) (x : Torus basis) :
    (P.coefficientEquiv (F.coefficientRepresentation χ P.frequencies g c)).val x =
      (P.coefficientEquiv c).val (g⁻¹ • x) := by
  classical
  simp only [coefficientEquiv_apply, FrequencyPhase.coefficientRepresentation_apply, hcov]
  let perm : P.frequencies ≃ P.frequencies :=
    ⟨fun z => g⁻¹ • z, fun z => g • z, smul_inv_smul g, inv_smul_smul g⟩
  rw [← Equiv.sum_comp perm (fun z : P.frequencies =>
    c z * (χ (F.phase g z.val) * torusCharacter basis (g • z.val) x))]
  apply Finset.sum_congr rfl
  intro z _
  change χ (F.phase g (g⁻¹ • z.val)) * c (g⁻¹ • z) * torusCharacter basis z.val x =
    c (g⁻¹ • z) * (χ (F.phase g (g⁻¹ • z.val)) * torusCharacter basis (g • (g⁻¹ • z.val)) x)
  rw [smul_inv_smul, mul_comm (χ (F.phase g (g⁻¹ • z.val))), mul_assoc]

/-- Fourier expansion restricts to a linear equivalence of invariant spaces. -/
def invariantCoefficientEquiv :
    (F.coefficientRepresentation χ P.frequencies).invariants ≃ₗ[ℂ] P.invariantFourierSpace := by
  apply P.coefficientEquiv.ofSubmodules
  ext f
  change (∃ c ∈ (F.coefficientRepresentation χ P.frequencies).invariants,
    P.coefficientEquiv c = f) ↔ ∀ (g : G) x, f.val (g⁻¹ • x) = f.val x
  constructor
  · rintro ⟨c, hc, rfl⟩ g x
    rw [← P.coefficientEquiv_pullback F χ hcov, (Representation.mem_invariants _ c).mp hc g]
  · intro hf
    obtain ⟨c, rfl⟩ := P.coefficientEquiv.surjective f
    refine ⟨c, (Representation.mem_invariants _ c).mpr ?_, rfl⟩
    intro g
    apply P.coefficientEquiv.injective
    apply Subtype.ext
    funext x
    exact (P.coefficientEquiv_pullback F χ hcov g c x).trans (hf g x)

include hcov in
/-- The real invariant dimension is the number of compatible frequency orbits. -/
theorem finrank_realInvariantFourierSpace [Fintype G] (hχ : Function.Injective χ) :
    Module.finrank ℝ P.realInvariantFourierSpace = P.orbitCount F := by
  rw [P.finrank_realInvariantFourierSpace_eq_complex, ← (P.invariantCoefficientEquiv F χ hcov).finrank_eq]
  exact F.finrank_coefficientInvariants χ P.frequencies hχ

include hcov in
/-- The real invariant dimension is the average of the fixed-frequency phase sums. -/
theorem finrank_realInvariantFourierSpace_eq_average [Fintype G] :
    (Module.finrank ℝ P.realInvariantFourierSpace : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, ∑ z : P.frequencies, F.fixedPhaseWeight χ g z.val := by
  rw [P.finrank_realInvariantFourierSpace_eq_complex, ← (P.invariantCoefficientEquiv F χ hcov).finrank_eq]
  exact F.finrank_invariants_eq_average χ P.frequencies

end
end MinMax.FlatTorus.InvariantPolygon

namespace MinMax.FlatTorus.AffineTorusAction

open scoped BigOperators

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
  (P : @InvariantPolygon G basis _ A.frequencyMulAction)

/-- The affine-invariant real dimension counts the compatible orbits in the polygon. -/
theorem finrank_realInvariantFourierSpace [Fintype G] :
    letI := A.frequencyMulAction
    letI := A.torusMulAction
    Module.finrank ℝ P.realInvariantFourierSpace = P.orbitCount A.frequencyPhase := by
  let := A.frequencyMulAction
  let := A.torusMulAction
  let := Fintype.ofFinite P.frequencies
  exact P.finrank_realInvariantFourierSpace A.frequencyPhase unitPhaseCharacter
    A.torusCharacter_smul_inv unitPhaseCharacter_injective

/-- The trace average in terms of the translation of each group element. -/
theorem finrank_realInvariantFourierSpace_eq_average [Fintype G] [DecidableEq (lattice basis)] :
    letI := A.frequencyMulAction
    letI := A.torusMulAction
    letI := Fintype.ofFinite P.frequencies
    (Module.finrank ℝ P.realInvariantFourierSpace : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, ∑ z : P.frequencies,
        if g • z.val = z.val then torusCharacter basis z.val (A.translation g) else 0 := by
  classical
  let := A.frequencyMulAction
  let := A.torusMulAction
  let := Fintype.ofFinite P.frequencies
  change (Module.finrank ℝ P.realInvariantFourierSpace : ℂ) = _
  rw [P.finrank_realInvariantFourierSpace_eq_average A.frequencyPhase unitPhaseCharacter
    A.torusCharacter_smul_inv]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g =>
    ∑ z : P.frequencies, A.frequencyPhase.fixedPhaseWeight unitPhaseCharacter g z.val)]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro z _
  change A.frequencyPhase.fixedPhaseWeight unitPhaseCharacter g⁻¹ z.val = _
  have hiff : g⁻¹ • z.val = z.val ↔ g • z.val = z.val := by
    rw [inv_smul_eq_iff, eq_comm]
  by_cases hg : g • z.val = z.val
  · rw [A.frequencyPhase.fixedPhaseWeight_of_fixed unitPhaseCharacter (hiff.mpr hg), ite_eq_left hg]
    change unitPhaseCharacter (torusPhase basis z.val (A.translation (g⁻¹)⁻¹)) = _
    rw [inv_inv]
    rfl
  · rw [A.frequencyPhase.fixedPhaseWeight_of_not_fixed unitPhaseCharacter (mt hiff.mp hg), ite_eq_right hg]

/-- Restricting the hull to compatible indices preserves the affine-invariant
dimension and can only decrease the half-perimeter. -/
theorem exists_compatible_generator_polygon [Fintype G] :
    letI := A.frequencyMulAction
    letI := A.torusMulAction
    ∃ Q : InvariantPolygon G basis,
      (∀ z, z ∈ Q.polygon.generators ↔
        z ∈ P.polygon.latticePoints ∧ A.frequencyPhase.Compatible z) ∧
      Q.polygon.carrier ⊆ P.polygon.carrier ∧
      Module.finrank ℝ Q.realInvariantFourierSpace = Module.finrank ℝ P.realInvariantFourierSpace ∧
      Q.polygon.halfPerimeter ≤ P.polygon.halfPerimeter := by
  let := A.frequencyMulAction
  let := A.torusMulAction
  obtain ⟨Q, hcompat, hsub, horbits, hper⟩ :=
    P.exists_compatible_generator_polygon A.frequencyPhase A.compatible_zero A.frequencyPhase_neg
      (fun g => ⟨LinearMap.det (A.linear g).toLinearEquiv.toLinearMap •
        (A.linear g).toLinearEquiv.toLinearMap, fun _ => rfl⟩)
  exact ⟨Q, hcompat, hsub, (A.finrank_realInvariantFourierSpace Q).trans
    (horbits.trans (A.finrank_realInvariantFourierSpace P).symm), hper⟩

/-- Whenever there is a competitor, the quotient minimum is attained by a
polygon generated by compatible frequencies. -/
theorem exists_quotientPolygonWidth_compatible_minimizer [Fintype G] (p : ℕ)
    (hexists : letI := A.frequencyMulAction
      ∃ R : InvariantPolygon G basis, p + 1 ≤ R.orbitCount A.frequencyPhase) :
    letI := A.frequencyMulAction
    ∃ Q : InvariantPolygon G basis, p + 1 ≤ Q.orbitCount A.frequencyPhase ∧
      (∀ z ∈ Q.polygon.generators, A.frequencyPhase.Compatible z) ∧
      quotientPolygonWidth A.frequencyPhase p = Q.quotientCost := by
  let := A.frequencyMulAction
  let := A.torusMulAction
  obtain ⟨R, hR, hmin⟩ := exists_quotientPolygonWidth_minimizer A.frequencyPhase p hexists
  obtain ⟨Q, hgen, _, hdim, hper⟩ := A.exists_compatible_generator_polygon R
  rw [A.finrank_realInvariantFourierSpace Q, A.finrank_realInvariantFourierSpace R] at hdim
  have hQ : p + 1 ≤ Q.orbitCount A.frequencyPhase := hdim.symm ▸ hR
  refine ⟨Q, hQ, fun z hz => ((hgen z).mp hz).2, le_antisymm ?_ ?_⟩
  · exact iInf_le (fun S : {S : InvariantPolygon G basis //
      p + 1 ≤ S.orbitCount A.frequencyPhase} => S.val.quotientCost) ⟨Q, hQ⟩
  · rw [hmin]
    exact ENNReal.div_le_div_right hper _

end MinMax.FlatTorus.AffineTorusAction
