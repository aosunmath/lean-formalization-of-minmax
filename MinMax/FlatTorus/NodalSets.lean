import MinMax.FlatTorus.DirectionalWidth
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Nodal sets of flat-torus Fourier polynomials

A pair of basis circles parametrizes the torus. Almost every line parallel to
one basis direction has a nonzero restriction, since it intersects a fixed
transverse line where only finitely many zeros occur. The product-measure
formula then gives zero area for the nodal set.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private instance : NullSingletonClass (volume : Measure (AddCircle (1 : ℝ))) where
  measure_singleton x := by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp

instance (basis : LatticeBasis) : DiscreteTopology (lattice basis).toAddSubgroup :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range basis)).toAddSubgroup)

instance (basis : LatticeBasis) : T2Space (Torus basis) := by
  change T2Space (Plane ⧸ (lattice basis).toAddSubgroup)
  infer_instance

instance (basis : LatticeBasis) : MeasurableSpace (Torus basis) :=
  QuotientAddGroup.measurableSpace (lattice basis).toAddSubgroup

instance (basis : LatticeBasis) : BorelSpace (Torus basis) :=
  QuotientAddGroup.borelSpace

/-- The lattice vector represented by a basis vector. -/
noncomputable def latticeBasisVector (basis : LatticeBasis) (i : Fin 2) : lattice basis :=
  ⟨basis i, Submodule.subset_span (mem_range_self i)⟩

/-- The lattice basis gives a map from a product of two unit-period circles. -/
noncomputable def latticeCoordinates (basis : LatticeBasis) :
    AddCircle (1 : ℝ) × AddCircle (1 : ℝ) →+ Torus basis where
  toFun st := latticeLine basis (latticeBasisVector basis 0) st.1 +
    latticeLine basis (latticeBasisVector basis 1) st.2
  map_zero' := by simp
  map_add' st uv := by
    change latticeLine basis _ (st.1 + uv.1) + latticeLine basis _ (st.2 + uv.2) = _
    simp only [map_add]
    abel

theorem continuous_latticeCoordinates (basis : LatticeBasis) : Continuous (latticeCoordinates basis) :=
  ((continuous_latticeLine basis _).comp continuous_fst).add
    ((continuous_latticeLine basis _).comp continuous_snd)

theorem latticeCoordinates_surjective (basis : LatticeBasis) :
    Function.Surjective (latticeCoordinates basis) := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨((basis.repr x 0 : AddCircle (1 : ℝ)), (basis.repr x 1 : AddCircle (1 : ℝ))), ?_⟩
    change latticeLine basis _ (basis.repr x 0 : AddCircle (1 : ℝ)) +
      latticeLine basis _ (basis.repr x 1 : AddCircle (1 : ℝ)) = _
    rw [latticeLine_coe, latticeLine_coe, ← QuotientAddGroup.mk_add]
    congr 1
    exact (Fin.sum_univ_two (fun i => basis.repr x i • basis i)).symm.trans (basis.sum_repr x)

theorem latticeCoordinates_injective (basis : LatticeBasis) :
    Function.Injective (latticeCoordinates basis) := by
  apply (injective_iff_map_eq_zero (latticeCoordinates basis)).mpr
  rintro ⟨s, t⟩
  induction s using QuotientAddGroup.induction_on with
  | H s =>
    induction t using QuotientAddGroup.induction_on with
    | H t =>
      intro hz
      change latticeLine basis _ (s : AddCircle (1 : ℝ)) +
        latticeLine basis _ (t : AddCircle (1 : ℝ)) = 0 at hz
      rw [latticeLine_coe, latticeLine_coe, ← QuotientAddGroup.mk_add] at hz
      let x : Plane := s • basis 0 + t • basis 1
      have hlat : x ∈ lattice basis := (QuotientAddGroup.eq_zero_iff _).mp hz
      let v : lattice basis := ⟨x, hlat⟩
      have hrepr (i : Fin 2) : ((basis.restrictScalars ℤ).repr v i : ℝ) = basis.repr x i :=
        basis.restrictScalars_repr_apply ℤ v i
      apply Prod.ext
      · apply (AddCircle.coe_eq_zero_iff _).mpr
        refine ⟨(basis.restrictScalars ℤ).repr v 0, ?_⟩
        rw [zsmul_one, hrepr]
        simp [x]
      · apply (AddCircle.coe_eq_zero_iff _).mpr
        refine ⟨(basis.restrictScalars ℤ).repr v 1, ?_⟩
        rw [zsmul_one, hrepr]
        simp [x]

/-- A lattice basis identifies the torus topologically with two period-one circles. -/
noncomputable def latticeCoordinateHomeomorph (basis : LatticeBasis) :
    (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₜ Torus basis :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (latticeCoordinates basis)
      ⟨latticeCoordinates_injective basis, latticeCoordinates_surjective basis⟩)
    (continuous_latticeCoordinates basis)

/-- The flat torus area normalized to total mass one, in lattice coordinates. -/
noncomputable def latticeProbability (basis : LatticeBasis) : Measure (Torus basis) :=
  Measure.map (latticeCoordinates basis)
    ((volume : Measure (AddCircle (1 : ℝ))).prod volume)

theorem latticeProbability_univ (basis : LatticeBasis) : latticeProbability basis univ = 1 := by
  rw [latticeProbability, Measure.map_apply (continuous_latticeCoordinates basis).measurable
    MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod]
  simp [AddCircle.measure_univ]

instance (basis : LatticeBasis) : IsProbabilityMeasure (latticeProbability basis) :=
  ⟨latticeProbability_univ basis⟩

instance (basis : LatticeBasis) : (latticeProbability basis).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_map_of_isFiniteMeasure
    ((volume : Measure (AddCircle (1 : ℝ))).prod volume) (latticeCoordinates basis)
    (continuous_latticeCoordinates basis) (latticeCoordinates_surjective basis)

/-- Flat area on the lattice quotient, scaled by the area of its fundamental parallelogram. -/
noncomputable def latticeArea (basis : LatticeBasis) : Measure (Torus basis) :=
  ENNReal.ofReal |signedLatticeArea basis| • latticeProbability basis

theorem latticeArea_univ (basis : LatticeBasis) :
    latticeArea basis univ = ENNReal.ofReal |signedLatticeArea basis| := by
  simp [latticeArea]

instance (basis : LatticeBasis) : IsFiniteMeasure (latticeArea basis) :=
  ⟨by rw [latticeArea_univ]; exact ENNReal.ofReal_lt_top⟩

namespace LatticePolygon

variable {basis : LatticeBasis} (P : LatticePolygon basis)

/-- Every nonzero Fourier polynomial has a null nodal set for the normalized
area measure. -/
theorem latticeProbability_nodal_eq_zero {f : Torus basis → ℂ}
    (hf : f ∈ P.fourierSpace) (hnonzero : f ≠ 0) :
    latticeProbability basis {x | f x = 0} = 0 := by
  let w₀ := latticeBasisVector basis 0
  let w₁ := latticeBasisVector basis 1
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! heq
    exact hnonzero (funext heq)
  obtain ⟨⟨s₀, t₀⟩, hcoords⟩ := latticeCoordinates_surjective basis x
  have hpoint : f (latticeLine basis w₀ s₀ + latticeLine basis w₁ t₀) ≠ 0 := by
    change f (latticeCoordinates basis (s₀, t₀)) ≠ 0
    rwa [hcoords]
  have hbad : {s | f (latticeLine basis w₀ s + latticeLine basis w₁ t₀) = 0}.Finite := by
    have h := (P.latticeLine_zero_bound_directionalWidth hf w₀ (latticeLine basis w₁ t₀)
      ⟨s₀, by simpa only [add_comm] using hpoint⟩).1
    simpa only [add_comm] using h
  have hae : ∀ᵐ s ∂(volume : Measure (AddCircle (1 : ℝ))),
      f (latticeLine basis w₀ s + latticeLine basis w₁ t₀) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_ne_iff] using hbad.measure_zero (volume : Measure (AddCircle (1 : ℝ)))
  have hm : MeasurableSet {x | f x = 0} :=
    (isClosed_eq (P.continuous_of_mem_fourierSpace hf) continuous_const).measurableSet
  rw [latticeProbability, Measure.map_apply (continuous_latticeCoordinates basis).measurable hm]
  apply Measure.measure_prod_null_of_ae_null (hm.preimage (continuous_latticeCoordinates basis).measurable)
  filter_upwards [hae] with s hs
  change (volume : Measure (AddCircle (1 : ℝ)))
    {t | f (latticeLine basis w₀ s + latticeLine basis w₁ t) = 0} = 0
  exact (P.latticeLine_zero_bound_directionalWidth hf w₁ (latticeLine basis w₀ s) ⟨t₀, hs⟩).1.measure_zero _

theorem latticeArea_nodal_eq_zero {f : Torus basis → ℂ}
    (hf : f ∈ P.fourierSpace) (hnonzero : f ≠ 0) : latticeArea basis {x | f x = 0} = 0 := by
  simp [latticeArea, P.latticeProbability_nodal_eq_zero hf hnonzero]

end LatticePolygon
end MinMax.FlatTorus
