import MinMax.FlatTorus.RepresentativeRelaxation
import MinMax.FlatTorus.TorusAffineBoundaryIdentity
import MinMax.FlatTorus.TorusDensityPolygonPerimeter
import MinMax.FlatTorus.TorusDominatedDensity

/-!
# Representative relaxation in the torus density model

The residual of a dominated cycle admits a mass-additive decomposition
into oriented restrictions of each mass-attaining representative.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- A finite measure with an integral relative density and lattice label
has a mass-additive simple-loop decomposition. -/
theorem HasTorusRelativeDensity.exists_mass_additive_simpleLoopFamily
    {U : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation]
    {u : Lp ℝ 1 (latticeArea basis)} (hu : HasTorusRelativeDensity U u)
    (z : lattice basis) (hz : U univ = (z : Plane)) :
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents U ∧
      D.totalLength = U.variation.real univ := by
  apply exists_mass_additive_simpleLoopFamily_of_windingDensityBoundary z u hu.1 U
  intro ω
  rw [hu.2 ω.val ω.property, hz, sub_add_cancel]

/-- Integral relative densities are closed under differences with natural multiples. -/
theorem HasTorusRelativeDensity.nsmul_sub
    {U T : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation] [IsFiniteMeasure T.variation]
    {u v : Lp ℝ 1 (latticeArea basis)} (hu : HasTorusRelativeDensity U u)
    (hv : HasTorusRelativeDensity T v) (n : ℕ) :
    HasTorusRelativeDensity ((n : ℝ) • U - T) ((n : ℝ) • u - v) := by
  let : IsFiniteMeasure ((n : ℝ) • U).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  constructor
  · filter_upwards [hu.1, hv.1, Lp.coeFn_smul (n : ℝ) u, Lp.coeFn_sub ((n : ℝ) • u) v]
      with q ⟨i, hi⟩ ⟨j, hj⟩ hmul hsub
    refine ⟨(n : ℤ) * i - j, ?_⟩
    rw [hsub, Pi.sub_apply, hmul, Pi.smul_apply, smul_eq_mul, hi, hj, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  · intro ω hω
    rw [map_sub, map_smul, smul_eq_mul, hu.2 ω hω, hv.2 ω hω,
      vectorMeasureOneFormEval_sub, vectorMeasureOneFormEval_smul, sub_apply, smul_apply]
    simp only [latticeReferenceEval, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    ring

/-- The scaled lattice label of a dominated relative cycle belongs to the
polygon of mass-attaining representatives of the reference density parity. -/
theorem scaledHomology_mem_torusDensity_associatedPolygon
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hCarrier : W.variation = (μH[1] : Measure (Torus basis)).restrict S)
    (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) f)
        (W.variation.real univ) ∧ U univ = (2 : ℝ) • (z : Plane))
    (T : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure T.variation]
    {v : Lp ℝ 1 (latticeArea basis)} (hv : HasTorusRelativeDensity T v)
    (zT : lattice basis) (hzT : T univ = (zT : Plane))
    {n : ℕ} (hn : 0 < n) (hDom : T.variation ≤ (n : ℝ≥0∞) • W.variation) :
    (2 * (n : ℝ))⁻¹ • T univ ∈ P.carrier := by
  let M := VectorMeasure (Torus basis) Plane
  let R : Set M := {U | IsTorusDensityRepresentative U
    (IndicatorFilling.project (latticeArea basis) f) (W.variation.real univ)}
  let L : M →+ Plane :=
    { toFun := fun U => U univ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hR : R.Nonempty := ⟨W, (isTorusDensityRepresentative_of_indicatorBoundary f W hW).1⟩
  have hHalf : (fun U : M => (2 : ℝ)⁻¹ • L U) '' R = Subtype.val '' (P.generators : Set (lattice basis)) := by
    ext x
    constructor
    · rintro ⟨U, hU, rfl⟩
      obtain ⟨z, hz⟩ := hU.evenLabel
      refine ⟨z, (hP z).mpr ⟨U, hU, hz⟩, ?_⟩
      change (z : Plane) = (2 : ℝ)⁻¹ • U univ
      rw [hz, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨U, hU, hLabel⟩ := (hP z).mp hz
      refine ⟨U, hU, ?_⟩
      change (2 : ℝ)⁻¹ • U univ = (z : Plane)
      rw [hLabel, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  have hFinite : ((fun U : M => (2 : ℝ)⁻¹ • L U) '' R).Finite := by
    rw [hHalf]
    exact (Finset.finite_toSet _).image _
  change (2 * (n : ℝ))⁻¹ • L T ∈ convexHull ℝ _
  rw [← hHalf]
  apply scaledHomology_mem_convexHull_of_indexed_reversible_loop_decomposition L R hR hFinite T hn
  intro U hRep
  let hU : IsTorusDensityRepresentative U _ _ := hRep
  let _ := hU.finiteVariation
  obtain ⟨zU, hzU⟩ := hU.evenLabel
  have hVar := parityRepresentative_variation_eq U W zU hzU f hU.parity hW hU.mass
  have hUlabel : U univ = ((2 • zU : lattice basis) : Plane) := by
    change U univ = (lattice basis).subtype ((2 : ℕ) • zU)
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    exact hzU
  obtain ⟨u, hu, _⟩ := hU.parity
  obtain ⟨D, hD, hDU⟩ := hu.exists_mass_additive_simpleLoopFamily _ hUlabel
  obtain ⟨E, hE, hET⟩ := hv.exists_mass_additive_simpleLoopFamily _ hzT
  let V := (n : ℝ) • U - T
  let _ : IsFiniteMeasure ((n : ℝ) • U).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  let _ : IsFiniteMeasure V.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hVlabel : V univ = ((n • (2 • zU) - zT : lattice basis) : Plane) := by
    change (n : ℝ) • U univ - T univ = (lattice basis).subtype (n • ((2 : ℕ) • zU) - zT)
    rw [map_sub, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, hUlabel, hzT]
    rfl
  obtain ⟨F, hF, hMass⟩ := (hu.nsmul_sub hv n).exists_mass_additive_simpleLoopFamily _ hVlabel
  obtain ⟨g, hg, hgI, hgD, hgN, hAC, hgVI, hgVD⟩ :=
    exists_common_polar_of_dominated_loopFamilies hD hE hDU hET (hVar.symm ▸ hDom)
  have hEq : U.variation = (μH[1] : Measure (Torus basis)).restrict S := hVar.trans hCarrier
  rw [hEq] at hAC hgI hgD
  refine ⟨F.Index, F.loopMeasure, ?_, ?_⟩
  · change HasSum (fun j => F.loopMeasure j univ) (n • U univ - T univ)
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact hF univ MeasurableSet.univ
  · intro j
    have hFlip := hU.flip_mass_additive_loop hF hMass hS hAC hg hgVI hgVD hgN hgI hgD j
    change IsTorusDensityRepresentative (U - (2 : ℕ) • F.loopMeasure j)
      (IndicatorFilling.project (latticeArea basis) f) (W.variation.real univ)
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact hFlip

/-- A relative cycle dominated by a carrier with only the zero half-label
has zero total vector. -/
theorem totalVector_eq_zero_of_dominated_torusDensity_inessential
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hCarrier : W.variation = (μH[1] : Measure (Torus basis)).restrict S)
    (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) f)
        (W.variation.real univ) ∧ U univ = (2 : ℝ) • (z : Plane))
    (hZero : P.carrier = {0})
    (T : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure T.variation]
    {v : Lp ℝ 1 (latticeArea basis)} (hv : HasTorusRelativeDensity T v)
    (zT : lattice basis) (hzT : T univ = (zT : Plane))
    {n : ℕ} (hn : 0 < n) (hDom : T.variation ≤ (n : ℝ≥0∞) • W.variation) : T univ = 0 := by
  have h := scaledHomology_mem_torusDensity_associatedPolygon f W hW hS hCarrier P hP T hv zT hzT hn hDom
  rw [hZero, mem_singleton_iff] at h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact (smul_eq_zero.mp h).resolve_left (by positivity)

end MinMax.FlatTorus
