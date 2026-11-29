import MinMax.FlatTorus.LocalOrbitGeometry
import MinMax.FlatTorus.QuotientFilling
import MinMax.FlatTorus.FourierPerimeter

/-!
# Equivariance of Fourier perimeter derivatives

Under an affine symmetry preserving the filling, pushforward of a
directional derivative rotates its test direction by the linear part.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set Topology

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The homeomorphism induced by an affine torus symmetry. -/
def smulHomeomorph (g : G) : Torus basis ≃ₜ Torus basis := by
  letI := A.torusMulAction
  exact
    { toEquiv := MulAction.toPerm g
      continuous_toFun := (A.isometry_smul g).continuous
      continuous_invFun := (A.isometry_smul g⁻¹).continuous }

theorem smul_homeomorph_lift (g : G) (t : Plane) (ht : (t : Torus basis) = A.translation g)
    (x : Plane) : A.smulHomeomorph g (x : Torus basis) = ((A.linear g x + t : Plane) : Torus basis) := by
  change A.linearTorus g (x : Torus basis) + A.translation g = _
  rw [QuotientAddGroup.mk_add, ht, linearTorus, mapTorus_coe]
  rfl

set_option maxHeartbeats 600000 in
private theorem fourierDerivative_comp_smul (P : LatticePolygon basis) (f : P.continuousRealFourierSpace)
    (g : G) (hf : letI := A.torusMulAction; ∀ x : Torus basis, f.val (g • x) = f.val x)
    (v : Plane) (ψ : C(Torus basis, ℝ)) :
    P.fourierDerivative f v (ψ.comp (A.smulHomeomorph g : C(Torus basis, Torus basis))) =
      P.fourierDerivative f (A.linear g v) ψ := by
  let _ := A.torusMulAction
  let e : C(Torus basis, Torus basis) := A.smulHomeomorph g
  have hDense : DenseRange (Subtype.val : differentiableTestAlgebra basis → C(Torus basis, ℝ)) := by
    change Dense (range (Subtype.val : differentiableTestAlgebra basis → C(Torus basis, ℝ)))
    rw [Subtype.range_coe]
    exact dense_differentiableTestAlgebra basis
  refine isClosed_property hDense
    (p := fun ψ => P.fourierDerivative f v (ψ.comp e) = P.fourierDerivative f (A.linear g v) ψ)
    (isClosed_eq ((P.fourierDerivative f v).continuous.comp (ContinuousMap.compCLM ℝ ℝ e).continuous)
      (P.fourierDerivative f (A.linear g v)).continuous) ?_ ψ
  intro φ
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  have he (x : Plane) : e (x : Torus basis) = ((A.linear g x + t : Plane) : Torus basis) :=
    A.smul_homeomorph_lift g t ht x
  have hφ : ContDiff ℝ 1 (fun x : Plane => φ.val (x : Torus basis)) := φ.property
  have hcomp : φ.val.comp e ∈ differentiableTestAlgebra basis := by
    change ContDiff ℝ 1 (fun x : Plane => φ.val (e (x : Torus basis)))
    simp only [he]
    exact hφ.comp ((A.linear g).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add contDiff_const)
  have hd (x : Torus basis) :
      testDerivative (φ.val.comp e) x v = testDerivative φ.val (e x) (A.linear g v) := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [he, testDerivative_coe]
    have hY := ((A.linear g).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := y)).add_const t
    have hF := (hasFDerivAt_testDerivative hφ (A.linear g y + t)).comp y hY
    simp only [ContinuousMap.coe_comp, Function.comp_apply, he]
    exact congrArg (fun D : Plane →L[ℝ] ℝ => D v) hF.fderiv
  change P.fourierDerivative f v (φ.val.comp e) = P.fourierDerivative f (A.linear g v) φ.val
  rw [P.fourierDerivative_apply_of_contDiff _ _ _ hcomp, P.fourierDerivative_apply_of_contDiff _ _ _ φ.property]
  simp only [hd]
  have heq (x : Torus basis) : f.val (e x) = f.val x := hf x
  have ha : MeasurePreserving (A.smulHomeomorph g).toMeasurableEquiv
      (latticeArea basis) (latticeArea basis) := A.measurePreserving_flatArea_torusMulAction g
  have hi := ha.integral_comp' (fun x => negativeIndicator f.val x * testDerivative φ.val x (A.linear g v))
  change (∫ x, negativeIndicator f.val (e x) * testDerivative φ.val (e x) (A.linear g v) ∂latticeArea basis) = _ at hi
  simpa only [negativeIndicator, heq] using hi

/-- Pushforward of the Fourier directional derivative by a symmetry of the
filling is the derivative in the transported direction. -/
theorem map_fourierSignedDerivative_smul (P : LatticePolygon basis) (f : P.continuousRealFourierSpace)
    (g : G) (hf : letI := A.torusMulAction; ∀ x : Torus basis, f.val (g • x) = f.val x) (v : Plane) :
    letI := A.torusMulAction
    (P.fourierSignedDerivative f v).map (fun x : Torus basis => g • x) =
      P.fourierSignedDerivative f (A.linear g v) := by
  let _ := A.torusMulAction
  let e := A.smulHomeomorph g
  apply signedMeasure_eq_of_integral_eq
  intro ψ
  change (∫ᵛ x, ψ x ∂<•(P.fourierSignedDerivative f v).map e.toMeasurableEquiv) =
      ∫ᵛ x, ψ x ∂<•P.fourierSignedDerivative f (A.linear g v)
  rw [VectorMeasure.integral_map_equiv]
  change (∫ᵛ x, (ψ.comp (e : C(Torus basis, Torus basis))) x ∂<•signedRiesz (P.fourierDerivative f v)) =
    ∫ᵛ x, ψ x ∂<•signedRiesz (P.fourierDerivative f (A.linear g v))
  rw [integral_signedRiesz, integral_signedRiesz]
  exact A.fourierDerivative_comp_smul P f g hf v ψ

end MinMax.FlatTorus.AffineTorusAction
