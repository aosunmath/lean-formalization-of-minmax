import MinMax.FlatTorus.FourierPeriodicFlow
import MinMax.FlatTorus.RegularFourierGraphs
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Finite simple loops on a regular Fourier level

The distinct flow orbits are disjoint. A global Lipschitz bound for the
field and the injectivity radius of the quotient give a uniform lower
bound on the period. Finite Hausdorff length therefore gives a finite
family of orbits covering the entire level.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

variable {basis : LatticeBasis} {P : LatticePolygon basis}

private theorem exists_uniform_no_small_integralCurve_returns {F : Torus basis → Plane}
    {K : ℝ≥0} (hF : LipschitzWith K (fun x : Plane => F (x : Torus basis))) :
    ∃ δ > 0, ∀ γ : ℝ → Plane, (∀ t, HasDerivAt γ (F (γ t : Torus basis)) t) →
      (∀ t, ‖F (γ t : Torus basis)‖ = 1) →
      ∀ t, 0 < t → t < δ → (γ t : Torus basis) ≠ (γ 0 : Torus basis) := by
  obtain ⟨r, hr, hProj⟩ := exists_torusProjection_edist_eq_of_lt basis
  let δ := min r (1 / ((K : ℝ) + 1))
  have hK : 0 < (K : ℝ) + 1 := by positivity
  have hδ : 0 < δ := lt_min hr (div_pos zero_lt_one hK)
  refine ⟨δ, hδ, fun γ hD hUnit t ht htδ he => ?_⟩
  let v (u : ℝ) := F (γ u : Torus basis)
  have hγ : LipschitzWith 1 γ := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hD t).differentiableAt)
    intro t
    change ‖deriv γ t‖ ≤ 1
    rw [(hD t).deriv, hUnit t]
  have hDist (u : ℝ) (hu : 0 ≤ u) : dist (γ 0) (γ u) ≤ u := by
    simpa [Real.dist_eq, abs_of_nonpos (neg_nonpos.mpr hu)] using hγ.dist_le_mul 0 u
  have hrr : dist (γ 0) (γ t) < r :=
    (hDist t ht.le).trans_lt (htδ.trans_le (min_le_left _ _))
  have heq := hProj (γ 0) (γ t) hrr
  rw [he, edist_self, eq_comm, edist_eq_zero] at heq
  let ℓ := innerSL ℝ (v 0)
  let a (u : ℝ) : ℝ := ℓ (γ u)
  have ha (u : ℝ) : HasDerivAt a ⟪v 0, v u⟫_ℝ u :=
    ℓ.hasFDerivAt.comp_hasDerivAt u (hD u)
  have hStrict : StrictMonoOn a (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t) (continuousOn_of_forall_continuousAt fun u _ => (ha u).continuousAt)
    intro u hu
    rw [interior_Icc] at hu
    rw [(ha u).deriv]
    have hU : u < 1 / ((K : ℝ) + 1) :=
      hu.2.trans (htδ.trans_le (min_le_right _ _))
    have hSmall : (K : ℝ) * u < 1 :=
      (mul_lt_mul_of_pos_right (lt_add_one (K : ℝ)) hu.1).trans (by
        rw [mul_comm]
        exact (lt_div_iff₀ hK).mp hU)
    have hV : ‖v 0 - v u‖ ≤ (K : ℝ) * u := by
      rw [← dist_eq_norm]
      exact (hF.dist_le_mul (γ 0) (γ u)).trans (mul_le_mul_of_nonneg_left (hDist u hu.1.le) K.coe_nonneg)
    have hBound := (real_inner_le_norm (v 0) (v 0 - v u)).trans_lt
      (by rw [hUnit 0, one_mul]; exact hV.trans_lt hSmall)
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hUnit 0, one_pow] at hBound
    linarith
  exact (hStrict ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht).ne (congrArg ℓ heq)

/-- A complete tangent orbit with one simple period. -/
structure RegularFourierOrbit (f : P.continuousRealFourierSpace) (s : ℝ) where
  curve : ℝ → Plane
  period : ℝ
  period_pos : 0 < period
  hasDerivAt_curve : ∀ t, HasDerivAt curve (fourierTangentField f s (curve t : Torus basis)) t
  on_level : ∀ t, f.val (curve t : Torus basis) = s
  periodic_proj : Periodic (fun t : ℝ => (curve t : Torus basis)) period
  simple : InjOn (fun t : ℝ => (curve t : Torus basis)) (Ico 0 period)
  image_period : (fun t : ℝ => (curve t : Torus basis)) '' Icc 0 period =
    range (fun t : ℝ => (curve t : Torus basis))

namespace RegularFourierOrbit

variable {f : P.continuousRealFourierSpace} {s : ℝ}

/-- The closed loop traced by the projected orbit. -/
def carrier (o : RegularFourierOrbit f s) : Set (Torus basis) :=
  range (fun t : ℝ => (o.curve t : Torus basis))

theorem carrier_subset_level (o : RegularFourierOrbit f s) : o.carrier ⊆ {q | f.val q = s} := by
  rintro _ ⟨t, rfl⟩
  exact o.on_level t

private theorem continuous_curve (o : RegularFourierOrbit f s) : Continuous o.curve :=
  continuous_iff_continuousAt.mpr fun t => (o.hasDerivAt_curve t).continuousAt

private theorem continuous_projection (o : RegularFourierOrbit f s) :
    Continuous (fun t : ℝ => (o.curve t : Torus basis)) :=
  (lattice basis).toAddSubgroup.normedMk.continuous.comp o.continuous_curve

theorem isCompact_carrier (o : RegularFourierOrbit f s) : IsCompact o.carrier := by
  rw [carrier, ← o.image_period]
  exact isCompact_Icc.image o.continuous_projection

/-- The length of the simple loop is its period. -/
theorem hausdorffMeasure_carrier (o : RegularFourierOrbit f s) (hs : IsRegularFourierLevel f s) :
    (μH[1] : Measure (Torus basis)) o.carrier = ENNReal.ofReal o.period := by
  let v (t : ℝ) := fourierTangentField f s (o.curve t : Torus basis)
  have hNorm (t : ℝ) : ‖v t‖ = 1 := norm_fourierTangentField_of_level f hs (o.on_level t)
  have hLip : LipschitzWith 1 o.curve := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (o.hasDerivAt_curve t).differentiableAt)
    intro t
    change ‖deriv o.curve t‖ ≤ 1
    rw [(o.hasDerivAt_curve t).deriv, hNorm t]
  have hq : LipschitzWith (‖(lattice basis).toAddSubgroup.normedMk‖₊ * 1)
      (fun t : ℝ => (o.curve t : Torus basis)) :=
    (lattice basis).toAddSubgroup.normedMk.lipschitz.comp hLip
  have hV : Continuous v := (contDiff_fourierTangentField f hs).continuous.comp o.continuous_curve
  rw [carrier, ← o.image_period, hausdorffMeasure_image_Icc_eq_eVariationOn_of_injOn hq o.period_pos.le
    (o.simple.mono Ioo_subset_Ico_self)]
  exact eVariationOn_torusProjection_of_unitSpeed hV o.hasDerivAt_curve hNorm o.period_pos.le

/-- Two distinct orbit carriers are disjoint. -/
theorem disjoint_carrier_of_ne (o₁ o₂ : RegularFourierOrbit f s) (hs : IsRegularFourierLevel f s)
    (hne : o₁.carrier ≠ o₂.carrier) : Disjoint o₁.carrier o₂.carrier := by
  obtain ⟨K, hF⟩ := exists_lipschitzWith_periodicLift (contDiff_fourierTangentField f hs)
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hab⟩
  apply hne
  have hEqual t := projection_eq_of_integralCurves hF o₁.hasDerivAt_curve o₂.hasDerivAt_curve hab.symm t
  apply subset_antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨t - a + b, by simpa only [sub_add_cancel] using (hEqual (t - a)).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨t - b + a, by simpa only [sub_add_cancel] using hEqual (t - b)⟩

end RegularFourierOrbit

/-- Each point on a regular Fourier level lies on a simple tangent orbit. -/
theorem exists_regularFourierOrbit (f : P.continuousRealFourierSpace) {s : ℝ}
    (hs : IsRegularFourierLevel f s) {q : Torus basis} (hq : f.val q = s) :
    ∃ o : RegularFourierOrbit f s, q ∈ o.carrier := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨γ, T, hγ, hT, hD, hLevel, hPer, hInj, hIm⟩ :=
    exists_simple_fourierTangentPeriod f hs (measure_hausdorff_regularFourierLevel_lt_top f hs).ne hq
  exact ⟨⟨γ, T, hT, hD, hLevel, hPer, hInj, hIm⟩, 0, congrArg (fun x : Plane => (x : Torus basis)) hγ⟩

/-- A regular Fourier level is a finite disjoint union of simple closed tangent orbits. -/
theorem exists_finite_disjoint_regularFourierOrbits (f : P.continuousRealFourierSpace) {s : ℝ}
    (hs : IsRegularFourierLevel f s) :
    ∃ (J : Type) (_ : Fintype J) (o : J → RegularFourierOrbit f s),
      Pairwise (Disjoint on fun j => (o j).carrier) ∧ (⋃ j, (o j).carrier) = {q | f.val q = s} := by
  classical
  let H := {q : Torus basis | f.val q = s}
  let S := {A : Set (Torus basis) | ∃ o : RegularFourierOrbit f s, o.carrier = A}
  choose o ho using (fun j : S => j.property)
  have hDisj : Pairwise (Disjoint on fun j => (o j).carrier) := by
    intro i j hij
    apply (o i).disjoint_carrier_of_ne (o j) hs
    rw [ho i, ho j]
    exact fun h => hij (Subtype.ext h)
  have hCover : (⋃ j, (o j).carrier) = H := by
    apply subset_antisymm (iUnion_subset fun j => (o j).carrier_subset_level)
    intro x hx
    obtain ⟨p, hp⟩ := exists_regularFourierOrbit f hs hx
    let j : S := ⟨p.carrier, p, rfl⟩
    exact mem_iUnion.mpr ⟨j, (ho j).symm ▸ hp⟩
  obtain ⟨K, hF⟩ := exists_lipschitzWith_periodicLift (contDiff_fourierTangentField f hs)
  obtain ⟨δ, hδ, hLocal⟩ := exists_uniform_no_small_integralCurve_returns hF
  have hLower (j : S) : ENNReal.ofReal δ ≤ (μH[1] : Measure (Torus basis)) (o j).carrier := by
    rw [(o j).hausdorffMeasure_carrier hs]
    apply ENNReal.ofReal_le_ofReal
    by_contra! h
    apply hLocal (o j).curve (o j).hasDerivAt_curve (fun t => norm_fourierTangentField_of_level f hs
      ((o j).on_level t)) (o j).period (o j).period_pos h
    simpa only [zero_add] using (o j).periodic_proj 0
  have hFin := Measure.finite_const_le_meas_of_disjoint_iUnion (μH[1] : Measure (Torus basis))
    (ENNReal.ofReal_pos.mpr hδ) (fun j => (o j).isCompact_carrier.measurableSet) hDisj
      (by rw [hCover]; exact (measure_hausdorff_regularFourierLevel_lt_top f hs).ne)
  have hUniv : {j : S | ENNReal.ofReal δ ≤ (μH[1] : Measure (Torus basis)) (o j).carrier} = univ :=
    eq_univ_of_forall hLower
  rw [hUniv] at hFin
  let _ : Finite S := Set.finite_univ_iff.mp hFin
  exact ⟨S, Fintype.ofFinite S, o, hDisj, hCover⟩

end MinMax.FlatTorus
