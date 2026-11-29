import MinMax.FlatTorus.FourierFilling
import MinMax.FlatTorus.QuotientFourier
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Fourier fillings on finite quotients

Invariant real Fourier polynomials descend to continuous functions on the
orbit quotient. With normalized pushforward area the nodal set remains null,
so the compatible-orbit count produces continuous families on projective
parameter spaces through complementary fillings on their antipodal covers.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

section Orbit

variable (G : Type*) [Group G] (basis : LatticeBasis) [MulAction G (Torus basis)]

/-- The topological orbit quotient of the flat torus. -/
abbrev TorusOrbit : Type _ := MulAction.orbitRel.Quotient G (Torus basis)

/-- The map from the torus to its orbit quotient. -/
def torusOrbitProjection : Torus basis → TorusOrbit G basis := Quotient.mk''

theorem continuous_torusOrbitProjection : Continuous (torusOrbitProjection G basis) :=
  continuous_quotient_mk'

instance : MeasurableSpace (TorusOrbit G basis) := borel _

instance : BorelSpace (TorusOrbit G basis) := ⟨rfl⟩

/-- Area on the quotient normalized so that its mass is the torus area
divided by the group order. -/
noncomputable def torusOrbitArea [Finite G] : Measure (TorusOrbit G basis) :=
  ENNReal.ofReal ((Nat.card G : ℝ)⁻¹) •
    (latticeArea basis).map (torusOrbitProjection G basis)

instance [Finite G] : IsFiniteMeasure (torusOrbitArea G basis) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem torusOrbitArea_univ [Finite G] :
    torusOrbitArea G basis univ =
      ENNReal.ofReal (|signedLatticeArea basis| / Nat.card G) := by
  rw [torusOrbitArea, Measure.smul_apply, Measure.map_apply
    (continuous_torusOrbitProjection G basis).measurable MeasurableSet.univ,
    preimage_univ, latticeArea_univ, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr
      (Nat.cast_nonneg (Nat.card G))), div_eq_mul_inv, mul_comm]

namespace InvariantPolygon

variable {G basis} [MulAction G (lattice basis)] (P : InvariantPolygon G basis)

/-- Include the real invariant polynomials into the real Fourier space. -/
noncomputable def invariantToRealFourier :
    P.realInvariantFourierSpace →ₗ[ℝ] P.polygon.realFourierSpace where
  toFun f := ⟨f.val.val, (P.polygon.mem_realFourierSpace_iff f.val.val).mpr
    ((P.mem_realInvariantFourierSpace_iff f.val).mp f.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem invariantToRealFourier_injective : Function.Injective P.invariantToRealFourier := by
  intro g h heq
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun f : P.polygon.realFourierSpace => f.val) heq

/-- Include the invariant polynomials into the uniform-norm real Fourier space. -/
noncomputable def invariantToContinuousFourier :
    P.realInvariantFourierSpace →ₗ[ℝ] P.polygon.continuousRealFourierSpace :=
  P.polygon.toContinuousReal.rangeRestrict.comp P.invariantToRealFourier

theorem invariantToContinuousFourier_injective : Function.Injective P.invariantToContinuousFourier := by
  intro g h heq
  apply P.invariantToRealFourier_injective
  exact P.polygon.toContinuousReal_injective (congrArg Subtype.val heq)

/-- The continuous torus representative of an invariant real Fourier
polynomial is invariant under the torus action. -/
theorem invariantToContinuousFourier_smul (g : G) (x : Torus basis)
    (f : P.realInvariantFourierSpace) :
    (P.invariantToContinuousFourier f).val (g • x) = (P.invariantToContinuousFourier f).val x := by
  change (f.val.val.val (g • x)).re = (f.val.val.val x).re
  apply congrArg Complex.re
  simpa only [inv_inv] using f.val.property g⁻¹ x

private theorem quotientReal_respects (f : P.realInvariantFourierSpace)
    (a b : Torus basis) (hab : MulAction.orbitRel G (Torus basis) a b) :
    (P.invariantToContinuousFourier f).val a = (P.invariantToContinuousFourier f).val b := by
  obtain ⟨g, rfl⟩ := hab
  exact P.invariantToContinuousFourier_smul g b f

/-- Descend an invariant real Fourier polynomial to a continuous real function
on the orbit quotient. -/
noncomputable def toContinuousQuotientReal :
    P.realInvariantFourierSpace →ₗ[ℝ] C(TorusOrbit G basis, ℝ) where
  toFun f := ⟨Quotient.lift (P.invariantToContinuousFourier f).val (P.quotientReal_respects f),
    continuous_quot_lift (P.quotientReal_respects f) (P.invariantToContinuousFourier f).val.continuous⟩
  map_add' f h := by
    ext x
    induction x using Quotient.inductionOn with
    | _ y => change (P.invariantToContinuousFourier (f + h)).val y =
                  (P.invariantToContinuousFourier f).val y + (P.invariantToContinuousFourier h).val y
             rw [map_add]
             rfl
  map_smul' r f := by
    ext x
    induction x using Quotient.inductionOn with
    | _ y => change (P.invariantToContinuousFourier (r • f)).val y =
                  r * (P.invariantToContinuousFourier f).val y
             rw [map_smul]
             rfl

@[simp] theorem toContinuousQuotientReal_projection
    (f : P.realInvariantFourierSpace) (x : Torus basis) :
    P.toContinuousQuotientReal f (torusOrbitProjection G basis x) =
      (P.invariantToContinuousFourier f).val x := rfl

theorem toContinuousQuotientReal_injective : Function.Injective P.toContinuousQuotientReal := by
  intro f g heq
  apply P.invariantToContinuousFourier_injective
  apply Subtype.ext
  ext x
  exact congrArg (fun F : C(TorusOrbit G basis, ℝ) => F (torusOrbitProjection G basis x)) heq

theorem torusOrbitArea_nodal_eq_zero [Finite G]
    (f : P.realInvariantFourierSpace) (hf : f ≠ 0) :
    torusOrbitArea G basis {x | P.toContinuousQuotientReal f x = 0} = 0 := by
  have hz : MeasurableSet {x | P.toContinuousQuotientReal f x = 0} :=
    measurableSet_eq_fun (P.toContinuousQuotientReal f).continuous.measurable measurable_const
  rw [torusOrbitArea, Measure.smul_apply, Measure.map_apply
    (continuous_torusOrbitProjection G basis).measurable hz]
  change ENNReal.ofReal ((Nat.card G : ℝ)⁻¹) •
    latticeArea basis {x | (P.invariantToContinuousFourier f).val x = 0} = 0
  rw [P.polygon.latticeArea_realNodal_eq_zero _ (fun h =>
    hf (P.invariantToContinuousFourier_injective (h.trans (map_zero _).symm))), smul_zero]

/-- Pulling the descended sublevel set back gives the invariant sublevel
set on the covering torus. -/
theorem preimage_negativeSet_toContinuousQuotientReal (f : P.realInvariantFourierSpace) :
    torusOrbitProjection G basis ⁻¹' negativeSet (P.toContinuousQuotientReal f) =
      negativeSet (P.invariantToContinuousFourier f).val := rfl

/-- A subspace of invariant polynomials of dimension at least p+1 produces
a continuous Sᵖ family of complementary fillings on the quotient. -/
theorem exists_quotientFourierFilling_on_sphere [Finite G] {p : ℕ}
    (hp : p + 1 ≤ Module.finrank ℝ P.realInvariantFourierSpace) :
    ∃ A : EuclideanSpace ℝ (Fin (p + 1)) →ₗ[ℝ] P.realInvariantFourierSpace,
      Function.Injective A ∧
      ∃ Φ : C(EquivariantSphere.UnitSphere (EuclideanSpace ℝ (Fin (p + 1))),
          Lp ℝ 1 (torusOrbitArea G basis)),
        (∀ f, Φ f = negativeFilling (torusOrbitArea G basis)
          (P.toContinuousQuotientReal (A f.val))) ∧
        ∀ f, Φ (EquivariantSphere.antipode f) =
          Lp.const 1 (torusOrbitArea G basis) (1 : ℝ) - Φ f := by
  obtain ⟨family, hfamily⟩ :=
    exists_linearIndependent_of_le_finrank (R := ℝ) (M := P.realInvariantFourierSpace) hp
  let source := (EuclideanSpace.basisFun (Fin (p + 1)) ℝ).toBasis
  let A := source.constr ℝ family
  have hA : Function.Injective A := source.injective_constr_of_linearIndependent hfamily
  have hnonzero (f : EquivariantSphere.UnitSphere (EuclideanSpace ℝ (Fin (p + 1)))) :
      A f.val ≠ 0 := by
    intro h
    have hz : f.val = 0 := hA (h.trans A.map_zero.symm)
    exact zero_ne_one (by simpa only [hz, norm_zero] using f.property)
  let C := P.toContinuousQuotientReal.comp A
  let Φ : C(EquivariantSphere.UnitSphere (EuclideanSpace ℝ (Fin (p + 1))),
      Lp ℝ 1 (torusOrbitArea G basis)) :=
    ⟨fun f => negativeFilling (torusOrbitArea G basis) (C f.val),
      continuous_iff_continuousAt.mpr fun f =>
        (continuousAt_negativeFilling (torusOrbitArea G basis) (C f.val)
          (P.torusOrbitArea_nodal_eq_zero _ (hnonzero f))).comp
          (f := fun g : EquivariantSphere.UnitSphere
            (EuclideanSpace ℝ (Fin (p + 1))) => C g.val)
          (C.continuous_of_finiteDimensional.comp continuous_subtype_val).continuousAt⟩
  refine ⟨A, hA, Φ, fun _ => rfl, fun f => ?_⟩
  change negativeFilling (torusOrbitArea G basis) (C (-f.val)) =
    Lp.const 1 (torusOrbitArea G basis) (1 : ℝ) -
      negativeFilling (torusOrbitArea G basis) (C f.val)
  rw [C.map_neg]
  exact negativeFilling_neg _ _ (P.torusOrbitArea_nodal_eq_zero _ (hnonzero f))

end InvariantPolygon
end Orbit

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

theorem continuous_linearTorus (g : G) : Continuous (A.linearTorus g) := by
  apply (QuotientAddGroup.isQuotientMap_mk (lattice basis).toAddSubgroup).continuous_iff.mpr
  change Continuous (fun z : Plane => A.linearTorus g (z : Torus basis))
  simp only [linearTorus, mapTorus_coe]
  exact QuotientAddGroup.continuous_mk.comp (A.linear g).continuous

theorem surjective_linearTorus (g : G) : Function.Surjective (A.linearTorus g) := by
  intro x
  refine ⟨A.linearTorus g⁻¹ x, ?_⟩
  rw [← A.linearTorus_mul, mul_inv_cancel, A.linearTorus_one]

/-- Affine torus symmetries preserve normalized flat area. -/
theorem measurePreserving_torusMulAction (g : G) :
    letI := A.torusMulAction
    MeasurePreserving (g • · : Torus basis → Torus basis)
      (latticeProbability basis) (latticeProbability basis) := by
  let := A.torusMulAction
  have hp : MeasurePreserving (A.linearTorus g) (latticeProbability basis)
      (latticeProbability basis) :=
    AddMonoidHom.measurePreserving (A.continuous_linearTorus g) (A.surjective_linearTorus g) rfl
  exact (measurePreserving_add_right (latticeProbability basis) (A.translation g)).comp hp

/-- Affine torus symmetries preserve flat area at the covolume normalization. -/
theorem measurePreserving_flatArea_torusMulAction (g : G) :
    letI := A.torusMulAction
    MeasurePreserving (g • · : Torus basis → Torus basis)
      (latticeArea basis) (latticeArea basis) := by
  let := A.torusMulAction
  have hp := A.measurePreserving_torusMulAction g
  refine ⟨hp.measurable, ?_⟩
  rw [latticeArea, Measure.map_smul _ hp.measurable.aemeasurable, hp.map_eq]

/-- The compatible orbit threshold yields the quotient filling family required
for the upper-bound construction. -/
theorem exists_affineQuotientFourierFilling_on_sphere [Fintype G]
    (P : @InvariantPolygon G basis _ A.frequencyMulAction) {p : ℕ}
    (hp : letI := A.frequencyMulAction; p + 1 ≤ P.orbitCount A.frequencyPhase) :
    letI := A.frequencyMulAction
    letI := A.torusMulAction
    ∃ L : EuclideanSpace ℝ (Fin (p + 1)) →ₗ[ℝ] P.realInvariantFourierSpace,
      Function.Injective L ∧
      ∃ Φ : C(EquivariantSphere.UnitSphere (EuclideanSpace ℝ (Fin (p + 1))),
          Lp ℝ 1 (torusOrbitArea G basis)),
        (∀ f, Φ f = negativeFilling (torusOrbitArea G basis)
          (P.toContinuousQuotientReal (L f.val))) ∧
        ∀ f, Φ (EquivariantSphere.antipode f) =
          Lp.const 1 (torusOrbitArea G basis) (1 : ℝ) - Φ f := by
  let := A.frequencyMulAction
  let := A.torusMulAction
  apply P.exists_quotientFourierFilling_on_sphere
  rw [A.finrank_realInvariantFourierSpace P]
  exact hp

/-- The affine quotient construction also pulls the complement cover back
to the antipodal cover, at the compatible orbit threshold. -/
theorem exists_affineQuotientFourierFilling_projective_pullback [Fintype G]
    (P : @InvariantPolygon G basis _ A.frequencyMulAction) {p : ℕ}
    (hp : letI := A.frequencyMulAction; p + 1 ≤ P.orbitCount A.frequencyPhase) :
    letI := A.frequencyMulAction
    letI := A.torusMulAction
    let E := EuclideanSpace ℝ (Fin (p + 1))
    let μ := torusOrbitArea G basis
    ∃ L : E →ₗ[ℝ] P.realInvariantFourierSpace,
      Function.Injective L ∧
      ∃ b : C(EquivariantSphere.AntipodalQuotient E, IndicatorFilling.ComplementQuotient μ),
        ∃ e : EquivariantSphere.UnitSphere E ≃ₜ
            {z : EquivariantSphere.AntipodalQuotient E × IndicatorFilling μ //
              b z.1 = IndicatorFilling.project μ z.2},
          (∀ v, (e v).val.1 = EquivariantSphere.projectivize v) ∧
          ∀ v, (e v).val.2.val = negativeFilling μ (P.toContinuousQuotientReal (L v.val)) := by
  let := A.frequencyMulAction
  let := A.torusMulAction
  let E := EuclideanSpace ℝ (Fin (p + 1))
  let μ := torusOrbitArea G basis
  have hμ : μ univ ≠ 0 := by
    change torusOrbitArea G basis univ ≠ 0
    rw [torusOrbitArea_univ, ENNReal.ofReal_ne_zero_iff]
    exact div_pos (abs_pos.mpr (signedLatticeArea_ne_zero basis))
      (Nat.cast_pos.mpr (Nat.card_pos (α := G)))
  obtain ⟨L, hL, Φ, hΦ, hodd⟩ := A.exists_affineQuotientFourierFilling_on_sphere P hp
  have h01 (v : EquivariantSphere.UnitSphere E) : ∀ᵐ x ∂μ, Φ v x = 0 ∨ Φ v x = 1 := by
    rw [hΦ]
    exact (negativeIndicatorFilling μ (P.toContinuousQuotientReal (L v.val))).property
  obtain ⟨b, e, hproj, he⟩ := IndicatorFilling.exists_projective_pullback μ hμ Φ h01 hodd
  exact ⟨L, hL, b, e, hproj, fun v => (he v).trans (hΦ v)⟩

end AffineTorusAction
end MinMax.FlatTorus
