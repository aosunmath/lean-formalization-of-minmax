import MinMax.FlatTorus.AffineInvariantMassPathDescent
import MinMax.FlatTorus.AffineRegularSquare
import MinMax.FlatTorus.AffineTorusMassAdd
import MinMax.FlatTorus.AffineTorusRestrictedFilling
import MinMax.FlatTorus.QuotientFinitePerimeterPaths
import MinMax.FlatTorus.TorusDyadicPrefixPath
import MinMax.FlatTorus.TorusMassOrbitSum

/-!
# Local quotient mass paths on the regular locus

Form the orbit sum of a path supported on one square in a covering sheet.
The resulting invariant path descends, with the group order canceled by
the quotient normalization of perimeter.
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

set_option maxHeartbeats 1100000 in
/-- An indicator supported on the orbit of a small square on the regular
locus admits a quotient mass path from the empty class. Its normalized
perimeter bound is the variation on one square plus a universal multiple
of the square's side length. -/
theorem exists_quotientMass_path_of_supported_regular_square (o : Plane) :
    letI := A.torusMulAction
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    (∀ g : G, g • (o : Torus basis) = (o : Torus basis) → g = 1) →
    ∃ R > 0, ∀ (r : ℝ), 0 < r → 2 * r < R →
      let S := (fun x : Plane => (x : Torus basis)) '' planarDyadicSquare o r
      ∀ (f : A.QuotientFinitePerimeterFilling) (U : VectorMeasure (Torus basis) Plane),
        ∀ [IsFiniteMeasure U.variation],
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property
          (liftTorusOrbitFilling f.val).val = vectorMeasureOneFormEval U ω.val) →
        (∀ᵐ x ∂latticeArea basis, x ∉ (⋃ g : G, g • S) → (liftTorusOrbitFilling f.val).val x = 0) →
        ∃ p : Path (A.quotientMassClass A.emptyQuotientFinitePerimeterFilling) (A.quotientMassClass f),
          ∀ t, torusFinitePerimeterClassPerimeter (liftQuotientMassClass (p t)) / (Nat.card G : ℝ) ≤
            U.variation.real S + (2 * planarBoxRestrictionConstant) * (3 * r) := by
  classical
  let _ := A.torusMulAction
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := Fintype.ofFinite G
  intro hFree
  obtain ⟨R₁, hR₁, hDisjoint⟩ := A.exists_pairwiseDisjoint_translates_of_small_regular_square o hFree
  obtain ⟨R₂, hR₂, hSquare⟩ := exists_uniform_torusMass_dyadicSquare_paths basis
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, fun r hr hSmall => ?_⟩
  dsimp only
  let S := (fun x : Plane => (x : Torus basis)) '' planarDyadicSquare o r
  intro f U _ hU hSupport
  let u := liftTorusOrbitFilling f.val
  let M := U.variation.real S + (2 * planarBoxRestrictionConstant) * (3 * r)
  have hS : MeasurableSet S := measurableSet_image_torusProjection (measurableSet_planarDyadicSquare o r)
  obtain ⟨b, hb, γ, hγ, _⟩ := hSquare r hr (hSmall.trans_le (min_le_right _ _)) u U hU o
  have hPrefix : torusDyadicPrefixFilling u o r 0 1 = torusRestrictedFilling u S hS := by
    unfold torusDyadicPrefixFilling torusRestrictedFilling
    apply Subtype.ext
    refine densitySplice_congr_set ?_
      (measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix o r 0 1)) hS 0 u.val
    exact congrArg ((fun p : Plane => (p : Torus basis)) '' ·) (by
      simpa only [pow_zero] using planarDyadicPrefix_full o hr.le 0)
  rw [hPrefix] at hb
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
  have hVal (g : G) (_ : g ∈ (Finset.univ : Finset G)) :
      (ρ g b).val = IndicatorFilling.project (latticeArea basis) (torusRestrictedFilling u (V g) (hV g)) := by
    change A.transportIndicatorComplementClass g b.val = _
    rw [hb, A.transportIndicatorComplementClass_project, A.transportIndicatorFilling_restrict, hUInv]
  have hDisjoint' : ((Finset.univ : Finset G) : Set G).PairwiseDisjoint V :=
    fun g _ h _ hgh => hDisjoint r (hSmall.trans_le (min_le_left _ _)) hgh
  have hSum := sum_torusRestrictedClasses_value_of_disjoint Finset.univ V hV hDisjoint' u (fun g => ρ g b) hVal
  have hUnion (hMeas : MeasurableSet (⋃ g ∈ (Finset.univ : Finset G), V g)) :
      torusRestrictedFilling u (⋃ g ∈ (Finset.univ : Finset G), V g) hMeas = u := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hSupport, ae_densitySplice_zero_eq_indicator _ hMeas u.val] with x hx hSplice
    change (densitySplice _ hMeas 0 u.val) x = u.val x
    rw [hSplice]
    by_cases hxUnion : x ∈ ⋃ g ∈ (Finset.univ : Finset G), V g
    · exact indicator_of_mem hxUnion _
    · rw [indicator_of_notMem hxUnion, hx (by simpa only [Finset.mem_univ, iUnion_true] using hxUnion)]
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
