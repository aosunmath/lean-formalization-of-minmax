import MinMax.FlatTorus.AffineTorusMassIsometries
import MinMax.FlatTorus.TorusMassAddGroup

/-!
# Affine transport and symmetric difference

An affine torus isometry acts by an additive isometry of the mass group.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

theorem transportFinitePerimeterIndicatorClass_add (g : G)
    (a b : FinitePerimeterIndicatorClass basis) :
    A.transportFinitePerimeterIndicatorClass g (a + b) =
      A.transportFinitePerimeterIndicatorClass g a + A.transportFinitePerimeterIndicatorClass g b := by
  obtain ⟨f, hf⟩ := Quotient.mk''_surjective a.val
  obtain ⟨h, hh⟩ := Quotient.mk''_surjective b.val
  let F : FinitePerimeterFilling basis := ⟨f, by
    change torusIndicatorClassPerimeter (IndicatorFilling.project (latticeArea basis) f) ≠ _
    rw [show IndicatorFilling.project (latticeArea basis) f = a.val from hf]
    exact a.property⟩
  let H : FinitePerimeterFilling basis := ⟨h, by
    change torusIndicatorClassPerimeter (IndicatorFilling.project (latticeArea basis) h) ≠ _
    rw [show IndicatorFilling.project (latticeArea basis) h = b.val from hh]
    exact b.property⟩
  rw [← (FinitePerimeterIndicatorClass.ext hf :
    finitePerimeterIndicatorClass F = a), ← (FinitePerimeterIndicatorClass.ext hh :
    finitePerimeterIndicatorClass H = b)]
  let F' : FinitePerimeterFilling basis :=
    ⟨A.transportIndicatorFilling g f, (A.transportIndicatorFilling_perimeter_ne_top_iff g f).2 F.property⟩
  let H' : FinitePerimeterFilling basis :=
    ⟨A.transportIndicatorFilling g h, (A.transportIndicatorFilling_perimeter_ne_top_iff g h).2 H.property⟩
  change A.transportFinitePerimeterIndicatorClass g
      (torusMassSymmetricDifference (finitePerimeterIndicatorClass F) (finitePerimeterIndicatorClass H)) =
    torusMassSymmetricDifference (finitePerimeterIndicatorClass F') (finitePerimeterIndicatorClass H')
  apply FinitePerimeterIndicatorClass.ext
  rw [transportFinitePerimeterIndicatorClass_val, torusMassSymmetricDifference_project,
    torusMassSymmetricDifference_project, transportIndicatorComplementClass_project]
  exact congrArg (IndicatorFilling.project (latticeArea basis))
    (A.transportIndicatorFilling_symmetricDifference g f h).symm

/-- Affine transport as an additive endomorphism of the torus mass group. -/
noncomputable def transportMassAddMonoidHom (g : G) :
    FinitePerimeterIndicatorClass basis →+ FinitePerimeterIndicatorClass basis where
  toFun := A.transportFinitePerimeterIndicatorClass g
  map_add' := A.transportFinitePerimeterIndicatorClass_add g
  map_zero' := by
    have h := A.transportFinitePerimeterIndicatorClass_add g 0 0
    simpa only [zero_add, torusMass_add_self] using h

end MinMax.FlatTorus.AffineTorusAction
