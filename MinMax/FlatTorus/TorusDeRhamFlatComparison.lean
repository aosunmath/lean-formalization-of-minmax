import MinMax.FlatTorus.TorusIntegralFlatCycleComparison

/-! # De Rham integral-flat currents and the torus cycle model

This module defines integral-flat one-currents as actual functionals on the
existing smooth periodic one-form type.  Such a functional has a classical
decomposition `R + dU`, with `R` integer rectifiable and `U` an integrable
integer area density.  The target is quotiented by its own subgroup of doubled
currents, rather than identified definitionally with the presentation quotient.

The resulting quotient is additively equivalent to
`TorusIntegralFlatOneModTwo`.  Its flat costs are defined by the current
equation `T = (R + dU) + 2H`; the comparison preserves the entire cost set,
using the same `R` and `U`, and hence preserves its infimum.

The current test type remains the project's bare subtype of smooth forms, so
this module does not assert a separate real-linear/continuous-functional
structure, a chartwise vector-measure identification, or a description of the
finite-mass endpoint kernel in the completed space.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Real-valued functionals on the existing type of smooth periodic torus
one-forms.  The present project packages smooth forms as a subtype, so no
linearity or continuity structure is claimed at this level. -/
abbrev TorusOneFormFunctional (basis : LatticeBasis) := SmoothTorusOneForm basis → ℝ

/-- The subgroup of one-form functionals admitting a classical integral-flat
decomposition `R + dU`. -/
noncomputable def torusDeRhamIntegralFlatOneCurrents (basis : LatticeBasis) :
    AddSubgroup (TorusOneFormFunctional basis) :=
  (torusIntegerFlatPresentationEval basis).range

theorem mem_torusDeRhamIntegralFlatOneCurrents (T : TorusOneFormFunctional basis) :
    T ∈ torusDeRhamIntegralFlatOneCurrents basis ↔
      ∃ R : torusIntegerRectifiableOneMeasures basis,
        ∃ U : torusIntegerAreaDensities basis,
          ∀ ω : SmoothTorusOneForm basis,
            T ω = vectorMeasureOneFormEval R.val ω.val +
              areaDensityBoundary ω.val ω.property U.val := by
  constructor
  · rintro ⟨⟨R, U⟩, rfl⟩
    exact ⟨R, U, fun _ => rfl⟩
  · rintro ⟨R, U, h⟩
    refine ⟨(R, U), ?_⟩
    funext ω
    exact (h ω).symm

/-- Integral-flat de Rham one-currents, as a genuine subgroup of smooth
one-form functionals. -/
noncomputable abbrev TorusDeRhamIntegralFlatOne (basis : LatticeBasis) :=
  torusDeRhamIntegralFlatOneCurrents basis

/-- Evaluate an integer flat presentation as a de Rham current. -/
noncomputable def torusIntegerFlatPresentationToDeRham (basis : LatticeBasis) :
    TorusIntegerFlatPresentation basis →+ TorusDeRhamIntegralFlatOne basis where
  toFun P := ⟨torusIntegerFlatPresentationEval basis P, ⟨P, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero (torusIntegerFlatPresentationEval basis))
  map_add' P Q := Subtype.ext (map_add (torusIntegerFlatPresentationEval basis) P Q)

@[simp] theorem coe_torusIntegerFlatPresentationToDeRham
    (P : TorusIntegerFlatPresentation basis) :
    (torusIntegerFlatPresentationToDeRham basis P : TorusOneFormFunctional basis) =
      torusIntegerFlatPresentationEval basis P :=
  rfl

/-- Doubled integral-flat de Rham currents. -/
noncomputable def torusDeRhamEvenIntegralFlatOneCurrents (basis : LatticeBasis) :
    AddSubgroup (TorusDeRhamIntegralFlatOne basis) :=
  (nsmulAddMonoidHom (2 : ℕ)).range

/-- Integral-flat de Rham one-currents modulo their own subgroup of doubled
currents. -/
abbrev TorusDeRhamIntegralFlatOneModTwo (basis : LatticeBasis) :=
  TorusDeRhamIntegralFlatOne basis ⧸ torusDeRhamEvenIntegralFlatOneCurrents basis

/-- Send a presentation directly to its de Rham current class modulo two. -/
noncomputable def torusIntegerFlatPresentationToDeRhamModTwo (basis : LatticeBasis) :
    TorusIntegerFlatPresentation basis →+ TorusDeRhamIntegralFlatOneModTwo basis :=
  (QuotientAddGroup.mk' (torusDeRhamEvenIntegralFlatOneCurrents basis)).comp
    (torusIntegerFlatPresentationToDeRham basis)

private theorem surjective_torusIntegerFlatPresentationToDeRhamModTwo :
    Surjective (torusIntegerFlatPresentationToDeRhamModTwo basis) := by
  intro x
  obtain ⟨T, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨P, hP⟩ := T.property
  refine ⟨P, ?_⟩
  exact congrArg (QuotientAddGroup.mk' (torusDeRhamEvenIntegralFlatOneCurrents basis))
    (Subtype.ext hP)

set_option maxHeartbeats 800000 in
private theorem ker_torusIntegerFlatPresentationToDeRhamModTwo :
    (torusIntegerFlatPresentationToDeRhamModTwo basis).ker =
      torusEvenFlatPresentationRelations basis := by
  ext P
  constructor
  · intro hP
    have hZero : torusIntegerFlatPresentationToDeRhamModTwo basis P = 0 := hP
    have hEven : torusIntegerFlatPresentationToDeRham basis P ∈
        torusDeRhamEvenIntegralFlatOneCurrents basis :=
      (QuotientAddGroup.eq_zero_iff _).mp hZero
    obtain ⟨T, hT⟩ := hEven
    obtain ⟨H, hH⟩ := T.property
    apply (mem_torusEvenFlatPresentationRelations P).mpr
    refine ⟨H, ?_⟩
    calc
      torusIntegerFlatPresentationEval basis ((2 : ℕ) • H) =
          (2 : ℕ) • torusIntegerFlatPresentationEval basis H :=
        map_nsmul (torusIntegerFlatPresentationEval basis) 2 H
      _ = (2 : ℕ) • (T : TorusOneFormFunctional basis) := congrArg ((2 : ℕ) • ·) hH
      _ = torusIntegerFlatPresentationEval basis P := congrArg Subtype.val hT
  · intro hP
    obtain ⟨H, hH⟩ := (mem_torusEvenFlatPresentationRelations P).mp hP
    change torusIntegerFlatPresentationToDeRhamModTwo basis P = 0
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨torusIntegerFlatPresentationToDeRham basis H, ?_⟩
    apply Subtype.ext
    change (2 : ℕ) • torusIntegerFlatPresentationEval basis H =
      torusIntegerFlatPresentationEval basis P
    rw [← map_nsmul]
    exact hH

/-- The canonical additive equivalence from mod-two flat presentations to the
independently defined quotient of de Rham currents by doubled currents. -/
noncomputable def torusIntegralFlatOneDeRhamEquiv (basis : LatticeBasis) :
    TorusIntegralFlatOneModTwo basis ≃+ TorusDeRhamIntegralFlatOneModTwo basis :=
  (QuotientAddGroup.quotientAddEquivOfEq
      (ker_torusIntegerFlatPresentationToDeRhamModTwo (basis := basis)).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (torusIntegerFlatPresentationToDeRhamModTwo basis)
      surjective_torusIntegerFlatPresentationToDeRhamModTwo)

@[simp] theorem torusIntegralFlatOneDeRhamEquiv_mk
    (P : TorusIntegerFlatPresentation basis) :
    torusIntegralFlatOneDeRhamEquiv basis (QuotientAddGroup.mk P) =
      QuotientAddGroup.mk (torusIntegerFlatPresentationToDeRham basis P) :=
  rfl

/-- A de Rham current represents zero modulo two exactly when all smooth test
evaluations are pointwise twice those of another integral-flat current. -/
theorem torusDeRhamIntegralFlatOne_mk_eq_zero_iff
    (T : TorusDeRhamIntegralFlatOne basis) :
    (QuotientAddGroup.mk T : TorusDeRhamIntegralFlatOneModTwo basis) = 0 ↔
      ∃ H : TorusDeRhamIntegralFlatOne basis,
        ∀ ω : SmoothTorusOneForm basis, T.val ω = H.val ω + H.val ω := by
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨H, fun ω => ?_⟩
    have h := congrArg (fun S : TorusDeRhamIntegralFlatOne basis => S.val ω) hH
    rw [nsmulAddMonoidHom_apply, two_nsmul] at h
    change H.val ω + H.val ω = T.val ω at h
    exact h.symm
  · rintro ⟨H, hH⟩
    refine ⟨H, ?_⟩
    apply Subtype.ext
    funext ω
    rw [nsmulAddMonoidHom_apply, two_nsmul]
    change H.val ω + H.val ω = T.val ω
    exact (hH ω).symm

/-- Compare a de Rham current class directly with the existing ambient torus
cycle model.  This is defined through the proved additive equivalence, not by
identifying the two quotient types. -/
noncomputable def torusDeRhamIntegralFlatOneAmbientComparison (basis : LatticeBasis) :
    TorusDeRhamIntegralFlatOneModTwo basis →+ TorusAmbientFlatChains basis :=
  (torusIntegralFlatOneAmbientComparison basis).comp
    (torusIntegralFlatOneDeRhamEquiv basis).symm.toAddMonoidHom

@[simp] theorem torusDeRhamIntegralFlatOneAmbientComparison_mk
    (P : TorusIntegerFlatPresentation basis) :
    torusDeRhamIntegralFlatOneAmbientComparison basis
        (QuotientAddGroup.mk (torusIntegerFlatPresentationToDeRham basis P)) =
      torusIntegerFlatPresentationReduction basis P := by
  change torusIntegralFlatOneAmbientComparison basis
    ((torusIntegralFlatOneDeRhamEquiv basis).symm
      (QuotientAddGroup.mk (torusIntegerFlatPresentationToDeRham basis P))) = _
  rw [← torusIntegralFlatOneDeRhamEquiv_mk,
    (torusIntegralFlatOneDeRhamEquiv basis).symm_apply_apply,
    torusIntegralFlatOneAmbientComparison_mk]

/-- Flat costs defined intrinsically on the de Rham current quotient.  The
equation records an actual representative `T = (R + dU) + 2H`; its cost is the
mass of that same `R` plus the `L¹` norm of that same `U`. -/
noncomputable def torusDeRhamIntegralFlatOneCosts
    (x : TorusDeRhamIntegralFlatOneModTwo basis) : Set ℝ :=
  {r | ∃ T : TorusDeRhamIntegralFlatOne basis,
    QuotientAddGroup.mk T = x ∧
      ∃ P : TorusIntegerFlatPresentation basis,
        ∃ H : TorusDeRhamIntegralFlatOne basis,
          T = torusIntegerFlatPresentationToDeRham basis P + (2 : ℕ) • H ∧
            r = P.1.val.variation.real univ + ‖P.2.val‖}

private theorem torusDeRham_mk_two_nsmul
    (H : TorusDeRhamIntegralFlatOne basis) :
    (QuotientAddGroup.mk ((2 : ℕ) • H) : TorusDeRhamIntegralFlatOneModTwo basis) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨H, rfl⟩

/-- The canonical comparison preserves every admissible flat cost, not only
their infimum.  Both sides use the identical rectifiable remainder and integer
filling from the equation `T = (R + dU) + 2H`. -/
theorem torusDeRhamIntegralFlatOneCosts_equiv
    (x : TorusIntegralFlatOneModTwo basis) :
    torusDeRhamIntegralFlatOneCosts (torusIntegralFlatOneDeRhamEquiv basis x) =
      torusIntegralFlatOneCosts x := by
  ext r
  constructor
  · rintro ⟨T, hT, P, H, hEq, rfl⟩
    refine ⟨P, ?_, rfl⟩
    apply (torusIntegralFlatOneDeRhamEquiv basis).injective
    rw [torusIntegralFlatOneDeRhamEquiv_mk]
    calc
      QuotientAddGroup.mk (torusIntegerFlatPresentationToDeRham basis P) =
          QuotientAddGroup.mk T := by
        symm
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        rw [hEq]
        refine ⟨H, ?_⟩
        simp only [nsmulAddMonoidHom_apply]
        abel
      _ = torusIntegralFlatOneDeRhamEquiv basis x := hT
  · rintro ⟨P, hP, rfl⟩
    refine ⟨torusIntegerFlatPresentationToDeRham basis P, ?_, P, 0, ?_, rfl⟩
    · rw [← hP, torusIntegralFlatOneDeRhamEquiv_mk]
    · simp

/-- Consequently, the infimum flat cost is preserved exactly by the de Rham
comparison. -/
theorem sInf_torusDeRhamIntegralFlatOneCosts_equiv
    (x : TorusIntegralFlatOneModTwo basis) :
    sInf (torusDeRhamIntegralFlatOneCosts (torusIntegralFlatOneDeRhamEquiv basis x)) =
      sInf (torusIntegralFlatOneCosts x) := by
  rw [torusDeRhamIntegralFlatOneCosts_equiv]

end MinMax.FlatTorus
