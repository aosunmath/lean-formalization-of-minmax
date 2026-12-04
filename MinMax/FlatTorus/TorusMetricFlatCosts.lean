import MinMax.FlatTorus.TorusMetricFlatComparison

/-! # Flat costs on the closed-torus metric test actions -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open MinMax.MetricCurrent

variable {basis : LatticeBasis}

/-- The signed integral-flat torus metric actions are the action range on
Lipschitz pairs. -/
noncomputable def torusSignedMetricFlatActions (basis : LatticeBasis) :=
  (torusDeRhamIntegralFlatToMetricAction basis).range

/-- Signed de Rham and metric test actions agree on every presentation and
determine each other. -/
noncomputable def torusDeRhamIntegralFlatMetricEquiv (basis : LatticeBasis) :
    TorusDeRhamIntegralFlatOne basis ≃+ torusSignedMetricFlatActions basis :=
  AddEquiv.ofBijective (torusDeRhamIntegralFlatToMetricAction basis).rangeRestrict
    ⟨fun _ _ h => injective_torusDeRhamIntegralFlatToMetricAction basis (congrArg Subtype.val h),
      (torusDeRhamIntegralFlatToMetricAction basis).rangeRestrict_surjective⟩

/-- Doubles in the signed test-action group. -/
noncomputable def torusEvenMetricFlatActions (basis : LatticeBasis) :
    AddSubgroup (torusSignedMetricFlatActions basis) := (nsmulAddMonoidHom (2 : ℕ)).range

/-- Mod-two integral-flat torus classes defined by metric test actions. -/
noncomputable abbrev TorusMetricFlatActionsModTwo (basis : LatticeBasis) :=
  torusSignedMetricFlatActions basis ⧸ torusEvenMetricFlatActions basis

/-- The comparison of signed test actions descends modulo doubles. -/
noncomputable def torusDeRhamIntegralFlatMetricModTwoEquiv (basis : LatticeBasis) :
    TorusDeRhamIntegralFlatOneModTwo basis ≃+ TorusMetricFlatActionsModTwo basis := by
  let E := torusDeRhamIntegralFlatMetricEquiv basis
  apply QuotientAddGroup.congr _ _ E
  ext T
  constructor
  · rintro ⟨_, ⟨H, rfl⟩, rfl⟩
    refine ⟨E H, ?_⟩
    exact (map_nsmul E 2 H).symm
  · rintro ⟨H, rfl⟩
    refine ⟨2 • E.symm H, ⟨E.symm H, rfl⟩, ?_⟩
    change E (2 • E.symm H) = 2 • H
    rw [map_nsmul, E.apply_symm_apply]

private noncomputable def torusMetricFlatPresentationClass (P : TorusIntegerFlatPresentation basis) :
    torusSignedMetricFlatActions basis :=
  ⟨torusMetricFlatPresentationEval basis P,
    ⟨torusIntegerFlatPresentationToDeRham basis P, torusDeRhamIntegralFlatToMetricAction_presentation P⟩⟩

/-- Costs of the rectifiable remainder and area filling in a metric-action
presentation of a mod-two class on the torus. -/
noncomputable def torusMetricFlatActionCosts (T : TorusMetricFlatActionsModTwo basis) : Set ℝ :=
  {c | ∃ P : TorusIntegerFlatPresentation basis,
    (QuotientAddGroup.mk (torusMetricFlatPresentationClass P) : TorusMetricFlatActionsModTwo basis) = T ∧
      c = P.1.val.variation.real univ + ‖P.2.val‖}

/-- The metric-action comparison preserves every admissible flat cost on the
closed torus. -/
theorem torusMetricFlatActionCosts_eq (T : TorusDeRhamIntegralFlatOneModTwo basis) :
    torusMetricFlatActionCosts (torusDeRhamIntegralFlatMetricModTwoEquiv basis T) =
      torusDeRhamIntegralFlatOneCosts T := by
  let E := torusDeRhamIntegralFlatMetricModTwoEquiv basis
  have hMk (P : TorusIntegerFlatPresentation basis) :
      E (QuotientAddGroup.mk (torusIntegerFlatPresentationToDeRham basis P)) =
        QuotientAddGroup.mk (torusMetricFlatPresentationClass P) := by
    change QuotientAddGroup.mk ((torusDeRhamIntegralFlatMetricEquiv basis)
      (torusIntegerFlatPresentationToDeRham basis P)) = _
    exact congrArg QuotientAddGroup.mk (Subtype.ext (torusDeRhamIntegralFlatToMetricAction_presentation P))
  ext c
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨torusIntegerFlatPresentationToDeRham basis P, E.injective ((hMk P).trans hP), P, 0, ?_, rfl⟩
    rw [nsmul_zero, add_zero]
  · rintro ⟨U, hU, P, H, hEq, rfl⟩
    refine ⟨P, ?_, rfl⟩
    have hDouble : (QuotientAddGroup.mk ((2 : ℕ) • H) : TorusDeRhamIntegralFlatOneModTwo basis) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨H, rfl⟩
    have hP : (QuotientAddGroup.mk (torusIntegerFlatPresentationToDeRham basis P) :
        TorusDeRhamIntegralFlatOneModTwo basis) = T := by
      rw [hEq] at hU
      change (QuotientAddGroup.mk' (torusDeRhamEvenIntegralFlatOneCurrents basis))
        (torusIntegerFlatPresentationToDeRham basis P + 2 • H) = T at hU
      rw [map_add, show (QuotientAddGroup.mk' (torusDeRhamEvenIntegralFlatOneCurrents basis)) (2 • H) = 0 from hDouble,
        add_zero] at hU
      exact hU
    rw [← hMk P, hP]

end MinMax.FlatTorus
