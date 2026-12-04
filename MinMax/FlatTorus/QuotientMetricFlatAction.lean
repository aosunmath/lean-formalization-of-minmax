import MinMax.FlatTorus.TorusMetricFlatComparison
import MinMax.FlatTorus.QuotientRelativeMetricPolyhedralDescent

/-! # Pushforward actions of signed integral-flat currents -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The intrinsic quotient action of a signed integral-flat de Rham current
uses the pullbacks of the Lipschitz scalar tests. -/
noncomputable def torusDeRhamToQuotientMetricFlatAction :
    letI := A.torusMulAction
    letI := A.orbitMetric
    TorusDeRhamIntegralFlatOne basis →+ A.QuotientMetricTestPairAction :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  { toFun := fun T f π => torusDeRhamIntegralFlatToMetricAction basis T
      (f.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
      (π.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
    map_zero' := by
      funext f π
      simp only [map_zero, Pi.zero_apply]
    map_add' := fun T S => by
      funext f π
      simp only [map_add, Pi.add_apply] }

/-- Signed quotient actions obtained from rectifiable remainders and integrable
integer area fillings on the torus. -/
noncomputable def signedQuotientMetricFlatActions :
    letI := A.torusMulAction
    letI := A.orbitMetric
    AddSubgroup A.QuotientMetricTestPairAction :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  A.torusDeRhamToQuotientMetricFlatAction.range

/-- A signed projected integral-flat metric action. -/
noncomputable abbrev SignedQuotientMetricFlatAction :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Type :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  A.signedQuotientMetricFlatActions

/-- Signed actions invisible on every relative coefficient test form a
subgroup of projected integral-flat actions. -/
noncomputable def relativeVanishingQuotientMetricFlatActions :
    letI := A.torusMulAction
    letI := A.orbitMetric
    AddSubgroup A.SignedQuotientMetricFlatAction :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  { carrier := {T | ∀ f, A.IsRelativeCoefficientTest f → ∀ π, T.val f π = 0}
    zero_mem' := fun _ _ _ => rfl
    add_mem' := by
      intro T S hT hS f hf π
      change T.val f π + S.val f π = 0
      rw [hT f hf π, hS f hf π, add_zero]
    neg_mem' := by
      intro T hT f hf π
      change -T.val f π = 0
      rw [hT f hf π, neg_zero] }

private noncomputable def relativeProjectedMetricFlatRelations :
    letI := A.torusMulAction
    letI := A.orbitMetric
    AddSubgroup A.SignedQuotientMetricFlatAction :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  (nsmulAddMonoidHom (2 : ℕ)).range ⊔ A.relativeVanishingQuotientMetricFlatActions

/-- The relative mod-two group of projected integral-flat metric actions. -/
noncomputable abbrev RelativeProjectedMetricFlatActions :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Type :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  A.SignedQuotientMetricFlatAction ⧸ A.relativeProjectedMetricFlatRelations

/-- Push a signed integral-flat de Rham current to its relative mod-two
quotient test class. -/
noncomputable def torusDeRhamToRelativeProjectedMetricFlatAction :
    letI := A.torusMulAction
    letI := A.orbitMetric
    TorusDeRhamIntegralFlatOne basis →+ A.RelativeProjectedMetricFlatActions := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let F : TorusDeRhamIntegralFlatOne basis →+ A.SignedQuotientMetricFlatAction :=
    A.torusDeRhamToQuotientMetricFlatAction.rangeRestrict
  exact (QuotientAddGroup.mk' A.relativeProjectedMetricFlatRelations).comp F

@[simp] theorem torusDeRhamToRelativeProjectedMetricFlatAction_two_nsmul (T : TorusDeRhamIntegralFlatOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.torusDeRhamToRelativeProjectedMetricFlatAction (2 • T) = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let F : TorusDeRhamIntegralFlatOne basis →+ A.SignedQuotientMetricFlatAction :=
    A.torusDeRhamToQuotientMetricFlatAction.rangeRestrict
  change (QuotientAddGroup.mk (F (2 • T)) : A.RelativeProjectedMetricFlatActions) = 0
  rw [map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff (N := A.relativeProjectedMetricFlatRelations) _).mpr
  let D := (nsmulAddMonoidHom (α := A.SignedQuotientMetricFlatAction) (2 : ℕ)).range
  have hD : D ≤ A.relativeProjectedMetricFlatRelations := le_sup_left
  exact hD (show 2 • F T ∈ D from ⟨F T, rfl⟩)

end MinMax.FlatTorus.AffineTorusAction
