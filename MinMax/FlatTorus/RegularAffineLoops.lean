import MinMax.FlatTorus.AffineTangentFlow
import MinMax.FlatTorus.FourierPeriodicFlow
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Finite simple loops on a regular affine Fourier level

The periodic-flow geometry for regular Fourier levels applies to the affine
tangent field on the torus.  Its plane integral curves need not close, but
their projections split each regular affine phase into finitely many disjoint
simple closed unit-speed orbits.  Each lifted orbit preserves the real affine
height exactly.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

variable {basis : LatticeBasis} {P : LatticePolygon basis}

/-- A regular affine tangent orbit with one simple projected period. -/
structure RegularAffineOrbit (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) (s : ℝ) where
  curve : ℝ → Plane
  period : ℝ
  period_pos : 0 < period
  hasDerivAt_curve :
    ∀ t, HasDerivAt curve (affineTangentField f ℓ hℓ s (curve t : Torus basis)) t
  preserves_liftedHeight :
    ∀ t, f.val (curve t : Torus basis) + ℓ (curve t) =
      f.val (curve 0 : Torus basis) + ℓ (curve 0)
  on_level : ∀ t, (curve t : Torus basis) ∈ affineFourierLevel f ℓ hℓ s
  periodic_proj : Periodic (fun t : ℝ => (curve t : Torus basis)) period
  simple : InjOn (fun t : ℝ => (curve t : Torus basis)) (Ico 0 period)
  image_period : (fun t : ℝ => (curve t : Torus basis)) '' Icc 0 period =
    range (fun t : ℝ => (curve t : Torus basis))

namespace RegularAffineOrbit

variable {f : P.continuousRealFourierSpace} {ℓ : Plane →L[ℝ] ℝ}
  {hℓ : IsLatticeIntegral basis ℓ} {s : ℝ}

/-- The closed loop traced by the projected affine orbit. -/
def carrier (o : RegularAffineOrbit f ℓ hℓ s) : Set (Torus basis) :=
  range (fun t : ℝ => (o.curve t : Torus basis))

theorem carrier_subset_level (o : RegularAffineOrbit f ℓ hℓ s) :
    o.carrier ⊆ affineFourierLevel f ℓ hℓ s := by
  rintro _ ⟨t, rfl⟩
  exact o.on_level t

private theorem continuous_curve (o : RegularAffineOrbit f ℓ hℓ s) : Continuous o.curve :=
  continuous_iff_continuousAt.mpr fun t => (o.hasDerivAt_curve t).continuousAt

private theorem continuous_projection (o : RegularAffineOrbit f ℓ hℓ s) :
    Continuous (fun t : ℝ => (o.curve t : Torus basis)) :=
  (lattice basis).toAddSubgroup.normedMk.continuous.comp o.continuous_curve

theorem isCompact_carrier (o : RegularAffineOrbit f ℓ hℓ s) : IsCompact o.carrier := by
  rw [carrier, ← o.image_period]
  exact isCompact_Icc.image o.continuous_projection

/-- The Hausdorff length of a simple affine orbit is its period. -/
theorem hausdorffMeasure_carrier (o : RegularAffineOrbit f ℓ hℓ s)
    (hs : IsRegularAffineFourierPhase f ℓ s) :
    (μH[1] : Measure (Torus basis)) o.carrier = ENNReal.ofReal o.period := by
  let v (t : ℝ) := affineTangentField f ℓ hℓ s (o.curve t : Torus basis)
  have hNorm (t : ℝ) : ‖v t‖ = 1 :=
    norm_affineTangentField_of_mem_level f ℓ hℓ hs (o.on_level t)
  have hLip : LipschitzWith 1 o.curve := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (o.hasDerivAt_curve t).differentiableAt)
    intro t
    change ‖deriv o.curve t‖ ≤ 1
    rw [(o.hasDerivAt_curve t).deriv, hNorm t]
  have hq : LipschitzWith (‖(lattice basis).toAddSubgroup.normedMk‖₊ * 1)
      (fun t : ℝ => (o.curve t : Torus basis)) :=
    (lattice basis).toAddSubgroup.normedMk.lipschitz.comp hLip
  have hV : Continuous v :=
    (contDiff_affineTangentField f ℓ hℓ hs).continuous.comp o.continuous_curve
  rw [carrier, ← o.image_period,
    hausdorffMeasure_image_Icc_eq_eVariationOn_of_injOn hq o.period_pos.le
      (o.simple.mono Ioo_subset_Ico_self)]
  exact eVariationOn_torusProjection_of_unitSpeed hV o.hasDerivAt_curve hNorm o.period_pos.le

/-- Two distinct affine orbit carriers are disjoint. -/
theorem disjoint_carrier_of_ne (o₁ o₂ : RegularAffineOrbit f ℓ hℓ s)
    (hs : IsRegularAffineFourierPhase f ℓ s) (hne : o₁.carrier ≠ o₂.carrier) :
    Disjoint o₁.carrier o₂.carrier := by
  obtain ⟨K, hF⟩ := exists_lipschitzWith_periodicLift
    (contDiff_affineTangentField f ℓ hℓ hs)
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hab⟩
  apply hne
  have hEqual t :=
    projection_eq_of_integralCurves hF o₁.hasDerivAt_curve o₂.hasDerivAt_curve hab.symm t
  apply subset_antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨t - a + b, by simpa only [sub_add_cancel] using (hEqual (t - a)).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨t - b + a, by simpa only [sub_add_cancel] using hEqual (t - b)⟩

end RegularAffineOrbit

/-- A regular affine tangent orbit through a chosen lift, with exact lifted-height
preservation and one simple projected period. -/
theorem exists_simple_affineTangentPeriod (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f ℓ s) {x : Plane}
    (hx : (x : Torus basis) ∈ affineFourierLevel f ℓ hℓ s) :
    ∃ (γ : ℝ → Plane) (T : ℝ), γ 0 = x ∧ 0 < T ∧
      (∀ t, HasDerivAt γ (affineTangentField f ℓ hℓ s (γ t : Torus basis)) t) ∧
      (∀ t, f.val (γ t : Torus basis) + ℓ (γ t) =
        f.val (x : Torus basis) + ℓ x) ∧
      (∀ t, (γ t : Torus basis) ∈ affineFourierLevel f ℓ hℓ s) ∧
      Periodic (fun t : ℝ => (γ t : Torus basis)) T ∧
      InjOn (fun t : ℝ => (γ t : Torus basis)) (Ico 0 T) ∧
      (fun t : ℝ => (γ t : Torus basis)) '' Icc 0 T =
        range (fun t : ℝ => (γ t : Torus basis)) := by
  obtain ⟨γ, hγ, hD, hHeight, hLevel, hUnit⟩ :=
    exists_unitSpeed_affineTangentCurve f ℓ hℓ hs hx
  let v (t : ℝ) := affineTangentField f ℓ hℓ s (γ t : Torus basis)
  have hNorm (t : ℝ) : ‖v t‖ = 1 := by
    simpa only [(hD t).deriv] using hUnit t
  have hγLip : LipschitzWith 1 γ := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hD t).differentiableAt)
    intro t
    change ‖deriv γ t‖ ≤ 1
    rw [hUnit t]
  let q (t : ℝ) : Torus basis := γ t
  have hq : LipschitzWith (‖(lattice basis).toAddSubgroup.normedMk‖₊ * 1) q :=
    (lattice basis).toAddSubgroup.normedMk.lipschitz.comp hγLip
  have hvc : Continuous v :=
    (contDiff_affineTangentField f ℓ hℓ hs).continuous.comp hγLip.continuous
  have hNe : v 0 ≠ 0 := fun h => by simpa [h] using hNorm 0
  obtain ⟨δ, hδ, hLocal⟩ :=
    exists_no_small_projection_returns (basis := basis) (hD 0) hNe
  obtain ⟨K, hF⟩ := exists_lipschitzWith_periodicLift
    (contDiff_affineTangentField f ℓ hℓ hs)
  obtain ⟨T, hT, hPeriod, hInj, hIm⟩ :=
    exists_simple_period_of_unit_speed_in_finite_length q hq
      (fun _ hb => eVariationOn_torusProjection_of_unitSpeed (basis := basis) hvc hD hNorm hb)
      (fun h => periodic_projection_of_equal_integralCurve hF hD h) hδ hLocal
      (measure_hausdorff_regularAffineFourierLevel_lt_top f ℓ hℓ hs).ne
      (by rintro _ ⟨t, rfl⟩; exact hLevel t)
  exact ⟨γ, T, hγ, hT, hD, hHeight, hLevel, hPeriod, hInj, hIm⟩

/-- Each point of a regular affine level lies on a simple tangent orbit. -/
theorem exists_regularAffineOrbit (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f ℓ s) {q : Torus basis}
    (hq : q ∈ affineFourierLevel f ℓ hℓ s) :
    ∃ o : RegularAffineOrbit f ℓ hℓ s, q ∈ o.carrier := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨γ, T, hγ, hT, hD, hHeight, hLevel, hPer, hInj, hIm⟩ :=
    exists_simple_affineTangentPeriod f ℓ hℓ hs hq
  have hHeightZero (t : ℝ) :
      f.val (γ t : Torus basis) + ℓ (γ t) =
        f.val (γ 0 : Torus basis) + ℓ (γ 0) := by
    simpa only [hγ] using hHeight t
  exact ⟨⟨γ, T, hT, hD, hHeightZero, hLevel, hPer, hInj, hIm⟩,
    0, congrArg (fun y : Plane => (y : Torus basis)) hγ⟩

/-- A regular affine Fourier level is a finite disjoint union of simple closed
unit-speed tangent orbits. -/
theorem exists_finite_disjoint_regularAffineOrbits (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f ℓ s) :
    ∃ (J : Type) (_ : Fintype J) (o : J → RegularAffineOrbit f ℓ hℓ s),
      Pairwise (Disjoint on fun j => (o j).carrier) ∧
        (⋃ j, (o j).carrier) = affineFourierLevel f ℓ hℓ s := by
  classical
  let H := affineFourierLevel f ℓ hℓ s
  let S := {A : Set (Torus basis) | ∃ o : RegularAffineOrbit f ℓ hℓ s, o.carrier = A}
  choose o ho using (fun j : S => j.property)
  have hDisj : Pairwise (Disjoint on fun j => (o j).carrier) := by
    intro i j hij
    apply (o i).disjoint_carrier_of_ne (o j) hs
    rw [ho i, ho j]
    exact fun h => hij (Subtype.ext h)
  have hCover : (⋃ j, (o j).carrier) = H := by
    apply subset_antisymm (iUnion_subset fun j => (o j).carrier_subset_level)
    intro x hx
    obtain ⟨p, hp⟩ := exists_regularAffineOrbit f ℓ hℓ hs hx
    let j : S := ⟨p.carrier, p, rfl⟩
    exact mem_iUnion.mpr ⟨j, (ho j).symm ▸ hp⟩
  obtain ⟨K, hF⟩ := exists_lipschitzWith_periodicLift
    (contDiff_affineTangentField f ℓ hℓ hs)
  obtain ⟨δ, hδ, hLocal⟩ := exists_uniform_no_small_integralCurve_returns hF
  have hLower (j : S) :
      ENNReal.ofReal δ ≤ (μH[1] : Measure (Torus basis)) (o j).carrier := by
    rw [(o j).hausdorffMeasure_carrier hs]
    apply ENNReal.ofReal_le_ofReal
    by_contra! h
    apply hLocal (o j).curve (o j).hasDerivAt_curve
      (fun t => norm_affineTangentField_of_mem_level f ℓ hℓ hs ((o j).on_level t))
      (o j).period (o j).period_pos h
    simpa only [zero_add] using (o j).periodic_proj 0
  have hFin := Measure.finite_const_le_meas_of_disjoint_iUnion
    (μH[1] : Measure (Torus basis)) (ENNReal.ofReal_pos.mpr hδ)
      (fun j => (o j).isCompact_carrier.measurableSet) hDisj
      (by rw [hCover]; exact (measure_hausdorff_regularAffineFourierLevel_lt_top f ℓ hℓ hs).ne)
  have hUniv :
      {j : S | ENNReal.ofReal δ ≤ (μH[1] : Measure (Torus basis)) (o j).carrier} = univ :=
    eq_univ_of_forall hLower
  rw [hUniv] at hFin
  let _ : Finite S := Set.finite_univ_iff.mp hFin
  exact ⟨S, Fintype.ofFinite S, o, hDisj, hCover⟩

end MinMax.FlatTorus
