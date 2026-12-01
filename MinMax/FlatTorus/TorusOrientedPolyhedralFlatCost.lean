import MinMax.FlatTorus.TorusPolyhedralMass
import MinMax.FlatTorus.TorusPolyhedralFlatDistance

/-! # The torus polyhedral flat norm by oriented representatives -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Taking the boundary and reducing it modulo twice a boundary. -/
noncomputable def torusPolyhedralBoundaryModTwo (basis : LatticeBasis) :
    torusPolyhedralDensities basis →+ TorusPolyhedralBoundariesModTwo basis :=
  (QuotientAddGroup.mk' (evenTorusPolyhedralBoundaries basis)).comp (torusPolyhedralBoundary basis).rangeRestrict

@[simp] theorem torusParityOfPolyhedralBoundary_boundaryModTwo (u : torusPolyhedralDensities basis) :
    torusParityOfPolyhedralBoundary (torusPolyhedralBoundaryModTwo basis u) = torusPolyhedralParity u :=
  torusParityOfPolyhedralBoundary_mk_boundary u

theorem torusPolyhedralBoundaryModTwo_eq_iff (u v : torusPolyhedralDensities basis) :
    torusPolyhedralBoundaryModTwo basis u = torusPolyhedralBoundaryModTwo basis v ↔
      torusPolyhedralParity u = torusPolyhedralParity v := by
  rw [← torusParityOfPolyhedralBoundary_boundaryModTwo u, ← torusParityOfPolyhedralBoundary_boundaryModTwo v]
  exact torusParityOfPolyhedralBoundary_injective.eq_iff.symm

private noncomputable def polyhedralUnitDensity (basis : LatticeBasis) : torusPolyhedralDensities basis :=
  ⟨Lp.const 1 (latticeArea basis) (1 : ℝ), torusPolyhedralDensities_const_one⟩

private theorem densityParity_add_polyhedralUnit (u : torusPolyhedralDensities basis) :
    densityParity (u.val + (polyhedralUnitDensity basis).val) =
      (polyhedralUnitDensity basis).val - densityParity u.val := by
  let C := (polyhedralUnitDensity basis).val
  have hC : ∀ᵐ x ∂latticeArea basis, C x = 1 := Lp.coeFn_const _ _ _
  apply Lp.ext
  filter_upwards [coeFn_densityParity (u.val + C), coeFn_densityParity u.val,
    Lp.coeFn_add u.val C, Lp.coeFn_sub C (densityParity u.val), hC,
    ae_integer_of_mem_torusPolyhedralDensities u.property] with x h₁ h₂ h₃ h₄ hc hx
  obtain ⟨k, hk⟩ := hx
  rw [h₁, h₄, Pi.sub_apply, h₂, h₃, Pi.add_apply, hc, hk, densityParityValue_intCast,
    show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; rfl, densityParityValue_intCast]
  exact_mod_cast (show (k + 1) % 2 = 1 - k % 2 by omega)

private theorem densityParity_sub_polyhedralUnit (u : torusPolyhedralDensities basis) :
    densityParity (u.val - (polyhedralUnitDensity basis).val) =
      (polyhedralUnitDensity basis).val - densityParity u.val := by
  let C := polyhedralUnitDensity basis
  change densityParity (u.val - C.val) = C.val - densityParity u.val
  rw [show u.val - C.val = (u.val + C.val) - (2 : ℝ) • C.val by rw [two_smul]; abel]
  exact (densityParity_sub_two_smul _ _ (ae_integer_of_mem_torusPolyhedralDensities (u + C).property)
    (ae_integer_of_mem_torusPolyhedralDensities C.property)).2.trans (densityParity_add_polyhedralUnit u)

private theorem torusPolyhedralParity_sub_polyhedralUnit (u : torusPolyhedralDensities basis) :
    torusPolyhedralParity (u - polyhedralUnitDensity basis) = torusPolyhedralParity u := by
  apply (IndicatorFilling.project_eq_iff (latticeArea basis)).mpr
  apply Or.inr
  apply Subtype.ext
  exact densityParity_sub_polyhedralUnit u

/-- Costs of writing a difference of mod-two polyhedral boundaries as an
oriented polyhedral residual plus the boundary of an oriented polyhedral filling. -/
noncomputable def torusOrientedPolyhedralFlatCosts (a b : torusPolyhedralDensities basis) : Set ℝ :=
  {r | ∃ e v : torusPolyhedralDensities basis,
    torusPolyhedralBoundaryModTwo basis (e + v) = torusPolyhedralBoundaryModTwo basis (a - b) ∧
    r = (torusPolyhedralBoundary basis e).val.variation.real univ + ‖v.val‖}

private theorem torusPolyhedralPerimeter_eq_variation (u : torusPolyhedralDensities basis) :
    torusAreaDensityPerimeter u.val = (torusPolyhedralBoundary basis u).val.variation univ :=
  torusAreaDensityPerimeter_eq_variation_univ _ _ (torusPolyhedralBoundary_apply u)

private theorem torusAreaDensityPerimeter_polyhedralParity_le (e : torusPolyhedralDensities basis) :
    (torusAreaDensityPerimeter (densityParity e.val)).toReal ≤
      (torusPolyhedralBoundary basis e).val.variation.real univ := by
  let E := torusPolyhedralBoundary basis e
  let W := torusPolyhedralBoundary basis (torusPolyhedralParityDensity e)
  have h := torusAreaDensityParityBoundary_variation_le e.val E.val W.val
    (torusPolyhedralBoundary_apply e) (torusPolyhedralBoundary_apply (torusPolyhedralParityDensity e))
  rw [show densityParity e.val = (torusPolyhedralParityDensity e).val from rfl, torusPolyhedralPerimeter_eq_variation]
  exact ENNReal.toReal_mono (measure_ne_top E.val.variation univ) (h univ)

private theorem torusPolyhedralFlatCosts_subset_oriented (a b : torusPolyhedralDensities basis) :
    torusPolyhedralFlatCosts a b ⊆ torusOrientedPolyhedralFlatCosts a b := by
  rintro r ⟨b', hb', e, v, _, hEq, rfl⟩
  let E := torusPolyhedralParityDensity e
  let V := torusPolyhedralParityDensity v
  have hb : torusPolyhedralBoundaryModTwo basis b' = torusPolyhedralBoundaryModTwo basis b :=
    (torusPolyhedralBoundaryModTwo_eq_iff b' b).mpr hb'
  have hNorm (u : torusPolyhedralDensities basis) := ae_integer_of_mem_torusPolyhedralDensities u.property
  refine ⟨E, V, ?_, ?_⟩
  · calc
      torusPolyhedralBoundaryModTwo basis (E + V) = torusPolyhedralBoundaryModTwo basis (a - b') := by
        apply (torusPolyhedralBoundaryModTwo_eq_iff _ _).mpr
        unfold torusPolyhedralParity
        congr 1
        apply Subtype.ext
        change densityParity (densityParity e.val + densityParity v.val) = densityParity (a.val - b'.val)
        rw [densityParity_add_parities _ _ (hNorm e) (hNorm v), hEq]
      _ = torusPolyhedralBoundaryModTwo basis (a - b) := by rw [map_sub, map_sub, hb]
  · change (torusAreaDensityPerimeter E.val).toReal + ‖V.val‖ = _
    rw [torusPolyhedralPerimeter_eq_variation]
    rfl

private theorem exists_torusPolyhedralFlatCost_le_oriented (a b : torusPolyhedralDensities basis) {r : ℝ}
    (hr : r ∈ torusOrientedPolyhedralFlatCosts a b) : ∃ s ∈ torusPolyhedralFlatCosts a b, s ≤ r := by
  obtain ⟨e, v, hEq, rfl⟩ := hr
  have hP := (torusPolyhedralBoundaryModTwo_eq_iff _ _).mp hEq
  have hFin : torusAreaDensityPerimeter (densityParity e.val) ≠ ∞ := by
    change torusAreaDensityPerimeter (torusPolyhedralParityDensity e).val ≠ ∞
    rw [torusPolyhedralPerimeter_eq_variation]
    exact measure_ne_top _ _
  have hCost := add_le_add (torusAreaDensityPerimeter_polyhedralParity_le e) (norm_densityParity_le v.val)
  rcases (IndicatorFilling.project_eq_iff (latticeArea basis)).mp hP with hp | hp
  · exact ⟨_, ⟨b, rfl, e, v, hFin, congrArg Subtype.val hp, rfl⟩, hCost⟩
  · let b' := b - polyhedralUnitDensity basis
    refine ⟨_, ⟨b', torusPolyhedralParity_sub_polyhedralUnit b, e, v, hFin, ?_, rfl⟩, hCost⟩
    have hComp : densityParity (e.val + v.val) =
        (polyhedralUnitDensity basis).val - densityParity (a.val - b.val) := congrArg Subtype.val hp
    have hb : a.val - b'.val = (a - b).val + (polyhedralUnitDensity basis).val := by
      change a.val - (b.val - (polyhedralUnitDensity basis).val) =
        (a.val - b.val) + (polyhedralUnitDensity basis).val
      abel
    rw [hb, densityParity_add_polyhedralUnit (a - b)]
    exact hComp

/-- On projected polyhedral boundaries, the torus flat distance is the
infimum of mass of an oriented polyhedral residual plus area of an
oriented polyhedral filling, with the boundary identity imposed modulo two. -/
theorem torusIndicatorFlatDist_eq_inf_oriented_polyhedral (a b : torusPolyhedralDensities basis) :
    torusIndicatorFlatDist (torusPolyhedralParity a) (torusPolyhedralParity b) =
      sInf (torusOrientedPolyhedralFlatCosts a b) := by
  rw [torusIndicatorFlatDist_eq_inf_polyhedral]
  have hSubset := torusPolyhedralFlatCosts_subset_oriented a b
  have hBdd : BddBelow (torusOrientedPolyhedralFlatCosts a b) := ⟨0, by
    rintro _ ⟨e, v, _, rfl⟩
    exact add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)⟩
  have hNonempty : (torusPolyhedralFlatCosts a b).Nonempty := by
    refine ⟨_, b, rfl, 0, a - b, ?_, ?_, rfl⟩
    · simp [densityParity_zero, torusAreaDensityPerimeter]
    · exact congrArg densityParity (zero_add (a.val - b.val))
  refine le_antisymm ?_ (le_csInf hNonempty fun r hr => csInf_le hBdd (hSubset hr))
  apply le_csInf (hNonempty.mono hSubset)
  intro r hr
  obtain ⟨s, hs, hsr⟩ := exists_torusPolyhedralFlatCost_le_oriented a b hr
  exact (csInf_le (hBdd.mono hSubset) hs).trans hsr

end MinMax.FlatTorus
