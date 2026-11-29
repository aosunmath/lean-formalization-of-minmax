import MinMax.FlatTorus.PlanarLiftedLoopFamilies

/-!
# Length bounds for lifted boundary measures

Exact preservation of variation under lattice projection transfers a
unit length bound and a countable Lipschitz carrier to the plane.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

private instance : Countable (lattice basis) :=
  (basis.restrictScalars ℤ).repr.injective.countable

/-- The Borel image of a planar Borel set under lattice projection is Borel. -/
theorem measurableSet_image_torusProjection {s : Set Plane} (hs : MeasurableSet s) :
    MeasurableSet ((fun p : Plane => (p : Torus basis)) '' s) := by
  obtain ⟨sec, hsec, _, hProj⟩ := exists_measurable_fundamentalDomain_section basis
  have he : (fun p : Plane => (p : Torus basis)) '' s =
      ⋃ z : lattice basis, (fun q : Torus basis => sec q + (z : Plane)) ⁻¹' s := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      let z : lattice basis := ⟨p - sec (p : Torus basis),
        QuotientAddGroup.eq_iff_sub_mem.mp (hProj (p : Torus basis)).symm⟩
      refine mem_iUnion.mpr ⟨z, ?_⟩
      change sec (p : Torus basis) + (p - sec (p : Torus basis)) ∈ s
      rwa [add_comm, sub_add_cancel]
    · intro hq
      obtain ⟨z, hz⟩ := mem_iUnion.mp hq
      refine ⟨sec q + (z : Plane), hz, ?_⟩
      change ((sec q + (z : Plane) : Plane) : Torus basis) = q
      rw [QuotientAddGroup.mk_add, hProj, (QuotientAddGroup.eq_zero_iff _).mpr z.property, add_zero]
  rw [he]
  exact MeasurableSet.iUnion fun z => hs.preimage (hsec.add_const (z : Plane))

/-- A mass-preserving planar lift of a unit-multiplicity boundary is
dominated by one-dimensional Hausdorff measure. -/
theorem variation_le_hausdorffMeasure_of_torusProjection {V : VectorMeasure Plane Plane}
    {U : VectorMeasure (Torus basis) Plane}
    (hProj : U.variation = V.variation.map (fun p : Plane => (p : Torus basis)))
    (hU : U.variation ≤ μH[1]) : V.variation ≤ μH[1] := by
  let π (p : Plane) : Torus basis := p
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  apply Measure.le_iff.mpr
  intro s hs
  have hImage : MeasurableSet (π '' s) := measurableSet_image_torusProjection hs
  calc
    V.variation s ≤ V.variation (π ⁻¹' (π '' s)) := measure_mono (subset_preimage_image _ _)
    _ = U.variation (π '' s) := by rw [hProj, Measure.map_apply hπ hImage]
    _ ≤ μH[1] (π '' s) := hU _
    _ ≤ μH[1] s := by
      simpa [π] using
        (lipschitzWith_torusProjection basis).hausdorffMeasure_image_le (d := 1) zero_le_one s

/-- All lifts of the image of a torus path are the lattice translates
of the image of any one lifted path. -/
theorem preimage_range_torusPath_eq_iUnion {a b : Torus basis} (γ : Path a b)
    (x : Plane) (hx : (x : Torus basis) = a) :
    (fun p : Plane => (p : Torus basis)) ⁻¹' range γ =
      ⋃ z : lattice basis, range (fun t : I => liftTorusPath basis x γ hx t + (z : Plane)) := by
  ext p
  constructor
  · rintro ⟨t, ht⟩
    let y := liftTorusPath basis x γ hx t
    have hy : (y : Torus basis) = γ t := congrFun (liftTorusPath_lifts basis x γ hx) t
    let z : lattice basis := ⟨p - y, QuotientAddGroup.eq_iff_sub_mem.mp (ht.symm.trans hy.symm)⟩
    refine mem_iUnion.mpr ⟨z, t, ?_⟩
    change y + (p - y) = p
    rw [add_comm, sub_add_cancel]
  · intro hp
    obtain ⟨z, t, rfl⟩ := mem_iUnion.mp hp
    refine ⟨t, ?_⟩
    change γ t = ((liftTorusPath basis x γ hx t + (z : Plane) : Plane) : Torus basis)
    have hz : ((z : Plane) : Torus basis) = 0 :=
      (QuotientAddGroup.eq_zero_iff (z : Plane)).mpr z.property
    rw [QuotientAddGroup.mk_add, hz, add_zero]
    exact (congrFun (liftTorusPath_lifts basis x γ hx) t).symm

/-- A lift with no loss of variation has a countable planar Lipschitz
carrier whenever the projected measure has a countable path carrier. -/
theorem exists_countable_lipschitz_carrier_of_torusProjection {J : Type} [Countable J]
    {a b : J → Torus basis} (γ : ∀ j, Path (a j) (b j)) {K : J → ℝ≥0}
    (hγ : ∀ j, LipschitzWith (K j) (γ j)) {V : VectorMeasure Plane Plane}
    {U : VectorMeasure (Torus basis) Plane}
    (hProj : U.variation = V.variation.map (fun p : Plane => (p : Torus basis)))
    (hU : U.variation (⋃ j, range (γ j))ᶜ = 0) :
    ∃ F : J × lattice basis → I → Plane,
      (∀ j, LipschitzWith (K j.1) (F j)) ∧ V.variation (⋃ j, range (F j))ᶜ = 0 := by
  choose x hx using fun j => QuotientAddGroup.mk_surjective (a j)
  let F (j : J × lattice basis) (t : I) := liftTorusPath basis (x j.1) (γ j.1) (hx j.1) t + (j.2 : Plane)
  have hF (j : J × lattice basis) : LipschitzWith (K j.1) (F j) := by
    simpa only [one_mul, F, Function.comp_def] using (isometry_add_right (j.2 : Plane)).lipschitzWith.comp
      (lipschitzWith_liftTorusPath basis (x j.1) (γ j.1) (hx j.1) (hγ j.1))
  let π (p : Plane) : Torus basis := p
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  have hSet : π ⁻¹' (⋃ j, range (γ j)) = ⋃ j, range (F j) := by
    rw [preimage_iUnion, iUnion_prod']
    congr 1
    funext j
    exact preimage_range_torusPath_eq_iUnion (γ j) (x j) (hx j)
  have hBorel (j : J) : MeasurableSet (range (γ j)) :=
    (isCompact_range (γ j).continuous).isClosed.measurableSet
  refine ⟨F, hF, ?_⟩
  rwa [hProj, Measure.map_apply hπ (MeasurableSet.iUnion hBorel).compl, preimage_compl, hSet] at hU

end MinMax.FlatTorus
