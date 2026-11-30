import MinMax.FlatTorus.AffineInvariantMassPathDescent
import MinMax.FlatTorus.AffineTorusMassAdd
import MinMax.FlatTorus.AffineTorusRestrictedFilling
import MinMax.FlatTorus.QuotientFinitePerimeterPaths
import MinMax.FlatTorus.TorusMassOrbitSum

/-!
# Descending an orbit of local mass paths

Restrictions to almost-everywhere disjoint affine translates sum to the
filling on their union. This applies when the edges of a fundamental
sector meet their translates in sets of area zero.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The finite-perimeter class of a quotient filling. -/
noncomputable def quotientMassClass (f : A.QuotientFinitePerimeterFilling) :
    letI := A.torusMulAction
    FinitePerimeterQuotientIndicatorClass G basis := by
  let _ := A.torusMulAction
  refine ⟨IndicatorFilling.project (torusOrbitArea G basis) f.val, ?_⟩
  rw [liftTorusOrbitFillingClass_project, torusIndicatorClassPerimeter_project]
  exact f.property

private theorem liftQuotientMassClass_quotientMassClass (f : A.QuotientFinitePerimeterFilling) :
    letI := A.torusMulAction
    (liftQuotientMassClass (A.quotientMassClass f)).val =
      IndicatorFilling.project (latticeArea basis) (liftTorusOrbitFilling f.val) := by
  let _ := A.torusMulAction
  exact liftTorusOrbitFillingClass_project f.val

set_option maxHeartbeats 1000000 in
/-- A path to a restriction on one patch descends by taking the symmetric
difference over its affine orbit. The filling must be supported on the
union of the translates, which need only be disjoint almost everywhere. -/
theorem exists_quotientMass_path_of_orbit_patch
    (f : A.QuotientFinitePerimeterFilling) (S : Set (Torus basis)) (hS : MeasurableSet S) :
    letI := A.torusMulAction
    letI := torusIndicatorMassMetric (basis := basis)
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    Pairwise (fun g h : G => AEDisjoint (latticeArea basis) (g • S) (h • S)) →
    (∀ᵐ x ∂latticeArea basis, x ∉ (⋃ g : G, g • S) → (liftTorusOrbitFilling f.val).val x = 0) →
    ∀ (b : FinitePerimeterIndicatorClass basis),
      b.val = IndicatorFilling.project (latticeArea basis)
        (torusRestrictedFilling (liftTorusOrbitFilling f.val) S hS) →
      ∀ (γ : Path 0 b) (M : ℝ), (∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤ M) →
        ∃ p : Path (A.quotientMassClass A.emptyQuotientFinitePerimeterFilling) (A.quotientMassClass f),
          ∀ t, torusFinitePerimeterClassPerimeter (liftQuotientMassClass (p t)) / (Nat.card G : ℝ) ≤ M := by
  classical
  let _ := A.torusMulAction
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := Fintype.ofFinite G
  intro hDisjoint hSupport b hb γ M hγ
  let u := liftTorusOrbitFilling f.val
  let ρ := A.transportMassAddMonoidHom
  have hρ (g h : G) (z : FinitePerimeterIndicatorClass basis) : ρ g (ρ h z) = ρ (g * h) z :=
    (A.transportFinitePerimeterIndicatorClass_mul g h z).symm
  obtain ⟨γ', hFix, hγ'⟩ := exists_torusMass_orbitSum_path ρ hρ b M
    (A.isometry_transportFinitePerimeterIndicatorClass) γ hγ
  have hUInv (g : G) : A.transportIndicatorFilling g u = u := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [A.ae_transportDensity g 1 u.val, A.ae_affineInvariant_liftTorusOrbitFilling g f.val]
      with x hx h
    change (A.transportDensity g 1 u.val) x = u.val x
    rw [hx, one_mul]
    exact h
  let V (g : G) := g • S
  have hV (g : G) : MeasurableSet (V g) := A.measurableSet_smul_torus hS g
  have hVal (g : G) :
      (ρ g b).val = IndicatorFilling.project (latticeArea basis) (torusRestrictedFilling u (V g) (hV g)) := by
    change A.transportIndicatorComplementClass g b.val = _
    rw [hb, A.transportIndicatorComplementClass_project, A.transportIndicatorFilling_restrict, hUInv]
  have hSum := sum_torusRestrictedClasses_value_of_ae_disjoint V hV hDisjoint u (fun g => ρ g b) hVal
  have hUnion :
      torusRestrictedFilling u (⋃ g, V g) (MeasurableSet.iUnion hV) = u := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hSupport, ae_densitySplice_zero_eq_indicator _ (MeasurableSet.iUnion hV) u.val]
      with x hx hSplice
    change (densitySplice _ (MeasurableSet.iUnion hV) 0 u.val) x = u.val x
    rw [hSplice]
    by_cases hxUnion : x ∈ ⋃ g, V g
    · exact indicator_of_mem hxUnion _
    · rw [indicator_of_notMem hxUnion, hx hxUnion]
  rw [hUnion] at hSum
  have hEnd : liftQuotientMassClass (A.quotientMassClass f) = ∑ g : G, ρ g b :=
    FinitePerimeterIndicatorClass.ext ((A.liftQuotientMassClass_quotientMassClass f).trans hSum.symm)
  have hStart : liftQuotientMassClass (A.quotientMassClass A.emptyQuotientFinitePerimeterFilling) = 0 := by
    apply FinitePerimeterIndicatorClass.ext
    rw [A.liftQuotientMassClass_quotientMassClass, A.liftTorusOrbitFilling_emptyQuotientFinitePerimeterFilling]
    rfl
  have hμ : latticeArea basis univ ≠ 0 := by
    rw [latticeArea_univ]
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (signedLatticeArea_ne_zero basis))).ne'
  obtain ⟨p, hp, _⟩ := A.exists_quotientMass_path_of_affine_fixed_classes hμ _ _
    (γ'.cast hStart hEnd) hFix
  refine ⟨p, fun t => ?_⟩
  rw [hp, Nat.card_eq_fintype_card, div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := G)), mul_comm M]
  exact hγ' t

end MinMax.FlatTorus.AffineTorusAction
