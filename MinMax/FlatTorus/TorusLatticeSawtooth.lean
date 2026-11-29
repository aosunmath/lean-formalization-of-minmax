import MinMax.FlatTorus.TorusLatticeReference
import MinMax.FlatTorus.PeriodicRectangleMoment
import MinMax.FlatTorus.LatticeAreaCoordinates

/-!
# Periodic sawtooth densities for lattice references

The fractional lift supplies bounded coordinate sawtooths on a flat torus.
Their distributional boundaries compare the two straight basis references
with the corresponding constant tangent densities.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

/-- The orientation of the ordered lattice basis, normalized to have absolute value one. -/
noncomputable def latticeOrientation (basis : LatticeBasis) : ℝ :=
  signedLatticeArea basis / |signedLatticeArea basis|

theorem abs_latticeOrientation (basis : LatticeBasis) : |latticeOrientation basis| = 1 := by
  rw [latticeOrientation, abs_div, abs_abs, div_self]
  exact abs_ne_zero.mpr (signedLatticeArea_ne_zero basis)

/-- The bounded sawtooth whose two coordinate pieces correspond to the two
straight basis references. -/
noncomputable def latticeSawtoothFunction (basis : LatticeBasis) (z : Plane)
    (q : Torus basis) : ℝ :=
  latticeOrientation basis *
    (basis.repr z 1 * basis.repr (torusFractionalLift basis q) 0 -
      basis.repr z 0 * basis.repr (torusFractionalLift basis q) 1)

theorem measurable_latticeSawtoothFunction (basis : LatticeBasis) (z : Plane) :
    Measurable (latticeSawtoothFunction basis z) := by
  have hcoord (i : Fin 2) :
      Measurable (fun q : Torus basis => basis.repr (torusFractionalLift basis q) i) :=
    ((basis.coord i).continuous_of_finiteDimensional.measurable).comp
      (measurable_torusFractionalLift basis)
  exact measurable_const.mul
    ((measurable_const.mul (hcoord 0)).sub (measurable_const.mul (hcoord 1)))

private theorem norm_fractionalLift_coord_le_one (basis : LatticeBasis) (q : Torus basis) (i : Fin 2) :
    ‖basis.repr (torusFractionalLift basis q) i‖ ≤ 1 := by
  have hi := ((ZSpan.mem_fundamentalDomain (b := basis)).mp
    (torusFractionalLift_mem_fundamentalDomain basis q)) i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(by linarith only [hi.1]), hi.2.le⟩

theorem norm_latticeSawtoothFunction_le (basis : LatticeBasis) (z : Plane) (q : Torus basis) :
    ‖latticeSawtoothFunction basis z q‖ ≤ ‖basis.repr z 1‖ + ‖basis.repr z 0‖ := by
  rw [latticeSawtoothFunction, norm_mul, Real.norm_eq_abs, abs_latticeOrientation]
  calc
    1 * ‖basis.repr z 1 * basis.repr (torusFractionalLift basis q) 0 -
        basis.repr z 0 * basis.repr (torusFractionalLift basis q) 1‖
        ≤ ‖basis.repr z 1‖ * ‖basis.repr (torusFractionalLift basis q) 0‖ +
          ‖basis.repr z 0‖ * ‖basis.repr (torusFractionalLift basis q) 1‖ := by
            simpa only [one_mul, norm_mul] using norm_sub_le
              (basis.repr z 1 * basis.repr (torusFractionalLift basis q) 0)
              (basis.repr z 0 * basis.repr (torusFractionalLift basis q) 1)
    _ ≤ ‖basis.repr z 1‖ * 1 + ‖basis.repr z 0‖ * 1 :=
      add_le_add
        (mul_le_mul_of_nonneg_left (norm_fractionalLift_coord_le_one basis q 0) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_fractionalLift_coord_le_one basis q 1) (norm_nonneg _))
    _ = _ := by ring

theorem integrable_latticeSawtoothFunction (basis : LatticeBasis) (z : Plane) :
    Integrable (latticeSawtoothFunction basis z) (latticeArea basis) := by
  apply Integrable.of_bound (measurable_latticeSawtoothFunction basis z).aestronglyMeasurable
    (‖basis.repr z 1‖ + ‖basis.repr z 0‖)
  exact Filter.Eventually.of_forall (norm_latticeSawtoothFunction_le basis z)

/-- The `L¹` sawtooth associated to an arbitrary constant tangent vector. -/
noncomputable def latticeSawtoothDensity (basis : LatticeBasis) (z : Plane) :
    Lp ℝ 1 (latticeArea basis) :=
  ((memLp_one_iff_integrable).mpr (integrable_latticeSawtoothFunction basis z)).toLp
    (latticeSawtoothFunction basis z)

theorem ae_latticeSawtoothDensity (basis : LatticeBasis) (z : Plane) :
    latticeSawtoothDensity basis z =ᵐ[latticeArea basis] latticeSawtoothFunction basis z :=
  MemLp.coeFn_toLp _

private theorem basisCombination_mem_fundamentalDomain {p : ℝ × ℝ}
    (hp : p ∈ openLatticeCell 0 0) :
    p.1 • basis 0 + p.2 • basis 1 ∈ ZSpan.fundamentalDomain basis := by
  rw [ZSpan.mem_fundamentalDomain]
  intro i
  fin_cases i
  · simpa [map_add, map_smul] using
      (show p.1 ∈ Ico (0 : ℝ) 1 from ⟨hp.1.1.le, by simpa only [zero_add] using hp.1.2⟩)
  · simpa [map_add, map_smul] using
      (show p.2 ∈ Ico (0 : ℝ) 1 from ⟨hp.2.1.le, by simpa only [zero_add] using hp.2.2⟩)

theorem torusFractionalLift_realLatticeCoordinates_of_mem {p : ℝ × ℝ}
    (hp : p ∈ openLatticeCell 0 0) :
    torusFractionalLift basis (realLatticeCoordinates basis p) =
      p.1 • basis 0 + p.2 • basis 1 := by
  rw [realLatticeCoordinates_eq]
  exact torusFractionalLift_coe_of_mem_fundamentalDomain basis
    (basisCombination_mem_fundamentalDomain hp)

theorem latticeSawtoothFunction_realLatticeCoordinates_of_mem (z : Plane) {p : ℝ × ℝ}
    (hp : p ∈ openLatticeCell 0 0) :
    latticeSawtoothFunction basis z (realLatticeCoordinates basis p) =
      latticeOrientation basis * (basis.repr z 1 * p.1 - basis.repr z 0 * p.2) := by
  rw [latticeSawtoothFunction, torusFractionalLift_realLatticeCoordinates_of_mem hp]
  simp [map_add, map_smul]

/-- The first basis reference differs from its Haar-mean constant tangent
density by the boundary of the negative transverse sawtooth. -/
theorem integral_latticeSawtoothFunction_basis_zero_mul_exteriorDerivative
    (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun x : Plane => ω (x : Torus basis))) :
    (∫ q, latticeSawtoothFunction basis (basis 0) q * exteriorDerivativeCoefficient ω q
      ∂latticeArea basis) =
      translatedReferenceLoopEval 0 (basis 0) ω -
        ∫ q, ω q (basis 0) ∂latticeProbability basis := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let q := realLatticeCoordinates basis
  let P (p : ℝ × ℝ) := ω (q p) (basis 0)
  let Q (p : ℝ × ℝ) := ω (q p) (basis 1)
  let dP (p : ℝ × ℝ) := testDerivative ω (q p) (basis 1) (basis 0)
  let dQ (p : ℝ × ℝ) := testDerivative ω (q p) (basis 0) (basis 1)
  have hq : Continuous q := by
    rw [show q = fun p : ℝ × ℝ => ((p.1 • basis 0 + p.2 • basis 1 : Plane) : Torus basis) by
      funext p; exact realLatticeCoordinates_eq basis p]
    exact QuotientAddGroup.continuous_mk.comp
      ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
  have hPc : Continuous P := (ω.continuous.comp hq).clm_apply continuous_const
  have hdPc : Continuous dP := (((continuous_testDerivative hω).comp hq).clm_apply
    continuous_const).clm_apply continuous_const
  have hdQc : Continuous dQ := (((continuous_testDerivative hω).comp hq).clm_apply
    continuous_const).clm_apply continuous_const
  have hP (r u : ℝ) : HasDerivAt (fun s : ℝ => P (r, s)) (dP (r, u)) u := by
    have hline : HasDerivAt (fun s : ℝ => r • basis 0 + s • basis 1) (basis 1) u := by
      simpa only [one_smul, id_eq] using
        (((hasDerivAt_id u).smul_const (basis 1)).const_add (r • basis 0))
    convert (((ContinuousLinearMap.apply ℝ ℝ (basis 0)).hasFDerivAt.comp _
      (hasFDerivAt_testDerivative hω _)).comp_hasDerivAt u hline) using 1 <;>
      simp [P, dP, q, realLatticeCoordinates_eq, Function.comp_def]
  have hQ (r u : ℝ) : HasDerivAt (fun s : ℝ => Q (s, u)) (dQ (r, u)) r := by
    have hline : HasDerivAt (fun s : ℝ => s • basis 0 + u • basis 1) (basis 0) r := by
      simpa only [one_smul, id_eq] using
        (((hasDerivAt_id r).smul_const (basis 0)).add_const (u • basis 1))
    convert (((ContinuousLinearMap.apply ℝ ℝ (basis 1)).hasFDerivAt.comp _
      (hasFDerivAt_testDerivative hω _)).comp_hasDerivAt r hline) using 1 <;>
      simp [Q, dQ, q, realLatticeCoordinates_eq, Function.comp_def]
  let e₀ := latticeBasisVector basis 0
  let e₁ := latticeBasisVector basis 1
  have he₀ : ((basis 0 : Plane) : Torus basis) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr e₀.property
  have he₁ : ((basis 1 : Plane) : Torus basis) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr e₁.property
  have hPPer (r : ℝ) : P (r, 1) = P (r, 0) := by
    simp [P, q, realLatticeCoordinates_eq, QuotientAddGroup.mk_add, he₁]
  have hQPer (u : ℝ) : Q (1, u) = Q (0, u) := by
    simp [Q, q, realLatticeCoordinates_eq, QuotientAddGroup.mk_add, he₀]
  have hDet (p : ℝ × ℝ) : dQ p - dP p =
      signedLatticeArea basis * exteriorDerivativeCoefficient ω (q p) := by
    simpa only [dQ, dP, signedLatticeArea, parallelogramDet,
      exteriorDerivativeCoefficient] using
      alternating_apply_eq_det (testDerivative ω (q p)) (basis 0) (basis 1)
  have hMoment := integral_unitSquare_second_mul_curl_periodic hPc hdPc hdQc hP hQ hPPer hQPer
  simp only [hDet] at hMoment
  have hcell : (volume : Measure (ℝ × ℝ)).restrict (openLatticeCell 0 0) = μ.prod μ := by
    change ((volume : Measure ℝ).prod volume).restrict (openLatticeCell 0 0) = μ.prod μ
    rw [openLatticeCell, zero_add, ← Measure.prod_restrict]
    have hline : (volume : Measure ℝ).restrict (Ioo 0 1) = μ :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [hline]
  let hmp := measurePreserving_realLatticeCoordinates basis 0 0
  have hmap (f : Torus basis → ℝ) (hf : AEStronglyMeasurable f (latticeProbability basis)) :
      (∫ x, f x ∂latticeProbability basis) =
        ∫ p, f (q p) ∂(volume : Measure (ℝ × ℝ)).restrict (openLatticeCell 0 0) := by
    have hf' : AEStronglyMeasurable f
        (Measure.map q ((volume : Measure (ℝ × ℝ)).restrict (openLatticeCell 0 0))) := by
      rwa [hmp.map_eq]
    have h := integral_map hmp.measurable.aemeasurable hf'
    rw [hmp.map_eq] at h
    exact h
  have hcellmeas : MeasurableSet (openLatticeCell 0 0) := by
    simpa [openLatticeCell] using (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsaw :
      (fun p => latticeSawtoothFunction basis (basis 0) (q p) *
        exteriorDerivativeCoefficient ω (q p)) =ᵐ[
          (volume : Measure (ℝ × ℝ)).restrict (openLatticeCell 0 0)]
        fun p => (-latticeOrientation basis * p.2) * exteriorDerivativeCoefficient ω (q p) := by
    filter_upwards [ae_restrict_mem hcellmeas] with p hp
    rw [latticeSawtoothFunction_realLatticeCoordinates_of_mem (basis := basis) (basis 0) hp]
    simp
  have hscale :
      |signedLatticeArea basis| *
          (∫ p, (-latticeOrientation basis * p.2) * exteriorDerivativeCoefficient ω (q p)
            ∂μ.prod μ) =
        -(∫ p, p.2 * (signedLatticeArea basis * exteriorDerivativeCoefficient ω (q p))
          ∂μ.prod μ) := by
    rw [← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with p
    rw [latticeOrientation]
    field_simp [abs_ne_zero.mpr (signedLatticeArea_ne_zero basis)]
  have hmean :
      (∫ p, P p ∂μ.prod μ) = ∫ x, ω x (basis 0) ∂latticeProbability basis := by
    rw [← hcell]
    exact (hmap (fun x => ω x (basis 0))
      (ω.continuous.clm_apply continuous_const).aestronglyMeasurable).symm
  have href : (∫ r in (0 : ℝ)..1, P (r, 0)) =
      translatedReferenceLoopEval 0 (basis 0) ω := by
    simp [P, q, translatedReferenceLoopEval, realLatticeCoordinates_eq]
  calc
    (∫ x, latticeSawtoothFunction basis (basis 0) x * exteriorDerivativeCoefficient ω x
        ∂latticeArea basis) =
        |signedLatticeArea basis| *
          ∫ x, latticeSawtoothFunction basis (basis 0) x * exteriorDerivativeCoefficient ω x
            ∂latticeProbability basis := by
      rw [latticeArea, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
      rfl
    _ = |signedLatticeArea basis| *
        ∫ p, latticeSawtoothFunction basis (basis 0) (q p) *
          exteriorDerivativeCoefficient ω (q p)
          ∂(volume : Measure (ℝ × ℝ)).restrict (openLatticeCell 0 0) := by
      congr 1
      exact hmap _ ((measurable_latticeSawtoothFunction basis (basis 0)).mul
        (LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω).measurable).aestronglyMeasurable
    _ = |signedLatticeArea basis| *
        ∫ p, (-latticeOrientation basis * p.2) * exteriorDerivativeCoefficient ω (q p)
          ∂μ.prod μ := by
      rw [integral_congr_ae hsaw, hcell]
    _ = -(∫ p, p.2 * (signedLatticeArea basis * exteriorDerivativeCoefficient ω (q p))
          ∂μ.prod μ) := hscale
    _ = translatedReferenceLoopEval 0 (basis 0) ω -
        ∫ x, ω x (basis 0) ∂latticeProbability basis := by
      rw [hMoment, href, hmean]
      ring

/-- The swapped-coordinate sawtooth gives the analogous identity for the
second basis reference. -/
theorem integral_latticeSawtoothFunction_basis_one_mul_exteriorDerivative
    (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun x : Plane => ω (x : Torus basis))) :
    (∫ q, latticeSawtoothFunction basis (basis 1) q * exteriorDerivativeCoefficient ω q
      ∂latticeArea basis) =
      translatedReferenceLoopEval 0 (basis 1) ω -
        ∫ q, ω q (basis 1) ∂latticeProbability basis := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let e := latticeAxisOrder true
  let q := realLatticeCoordinates basis ∘ e
  let P (p : ℝ × ℝ) := ω (q p) (basis 1)
  let Q (p : ℝ × ℝ) := ω (q p) (basis 0)
  let dP (p : ℝ × ℝ) := testDerivative ω (q p) (basis 0) (basis 1)
  let dQ (p : ℝ × ℝ) := testDerivative ω (q p) (basis 1) (basis 0)
  have hq : Continuous q := by
    rw [show q = fun p : ℝ × ℝ => ((p.1 • basis 1 + p.2 • basis 0 : Plane) : Torus basis) by
      funext p; simp [q, e, latticeAxisOrder, realLatticeCoordinates_eq, add_comm]]
    exact QuotientAddGroup.continuous_mk.comp
      ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
  have hPc : Continuous P := (ω.continuous.comp hq).clm_apply continuous_const
  have hdPc : Continuous dP := (((continuous_testDerivative hω).comp hq).clm_apply
    continuous_const).clm_apply continuous_const
  have hdQc : Continuous dQ := (((continuous_testDerivative hω).comp hq).clm_apply
    continuous_const).clm_apply continuous_const
  have hP (r u : ℝ) : HasDerivAt (fun s : ℝ => P (r, s)) (dP (r, u)) u := by
    have hline : HasDerivAt (fun s : ℝ => r • basis 1 + s • basis 0) (basis 0) u := by
      simpa only [one_smul, id_eq] using
        (((hasDerivAt_id u).smul_const (basis 0)).const_add (r • basis 1))
    convert (((ContinuousLinearMap.apply ℝ ℝ (basis 1)).hasFDerivAt.comp _
      (hasFDerivAt_testDerivative hω _)).comp_hasDerivAt u hline) using 1 <;>
      simp [P, dP, q, e, latticeAxisOrder, realLatticeCoordinates_eq, Function.comp_def, add_comm]
  have hQ (r u : ℝ) : HasDerivAt (fun s : ℝ => Q (s, u)) (dQ (r, u)) r := by
    have hline : HasDerivAt (fun s : ℝ => s • basis 1 + u • basis 0) (basis 1) r := by
      simpa only [one_smul, id_eq] using
        (((hasDerivAt_id r).smul_const (basis 1)).add_const (u • basis 0))
    convert (((ContinuousLinearMap.apply ℝ ℝ (basis 0)).hasFDerivAt.comp _
      (hasFDerivAt_testDerivative hω _)).comp_hasDerivAt r hline) using 1 <;>
      simp [Q, dQ, q, e, latticeAxisOrder, realLatticeCoordinates_eq, Function.comp_def, add_comm]
  let e₀ := latticeBasisVector basis 0
  let e₁ := latticeBasisVector basis 1
  have he₀ : ((basis 0 : Plane) : Torus basis) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr e₀.property
  have he₁ : ((basis 1 : Plane) : Torus basis) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr e₁.property
  have hPPer (r : ℝ) : P (r, 1) = P (r, 0) := by
    simp [P, q, e, latticeAxisOrder, realLatticeCoordinates_eq,
      QuotientAddGroup.mk_add, he₀]
  have hQPer (u : ℝ) : Q (1, u) = Q (0, u) := by
    simp [Q, q, e, latticeAxisOrder, realLatticeCoordinates_eq,
      QuotientAddGroup.mk_add, he₁]
  have hDet (p : ℝ × ℝ) : dQ p - dP p =
      -signedLatticeArea basis * exteriorDerivativeCoefficient ω (q p) := by
    have h := alternating_apply_eq_det (testDerivative ω (q p)) (basis 1) (basis 0)
    rw [show parallelogramDet (basis 1) (basis 0) = -signedLatticeArea basis by
      simp only [parallelogramDet, signedLatticeArea]; ring] at h
    simpa only [dQ, dP, exteriorDerivativeCoefficient] using h
  have hMoment := integral_unitSquare_second_mul_curl_periodic hPc hdPc hdQc hP hQ hPPer hQPer
  simp only [hDet] at hMoment
  have hcell : (volume : Measure (ℝ × ℝ)).restrict (openLatticeCell 0 0) = μ.prod μ := by
    change ((volume : Measure ℝ).prod volume).restrict (openLatticeCell 0 0) = μ.prod μ
    rw [openLatticeCell, zero_add, ← Measure.prod_restrict]
    have hline : (volume : Measure ℝ).restrict (Ioo 0 1) = μ :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [hline]
  have hImage : e '' openLatticeCell 0 0 = openLatticeCell 0 0 := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.2, hx.1⟩
    · intro hp
      refine ⟨p.swap, ⟨hp.2, hp.1⟩, ?_⟩
      simp [e, latticeAxisOrder]
  have he : MeasurePreserving e
      ((volume : Measure (ℝ × ℝ)).restrict (openLatticeCell 0 0))
      ((volume : Measure (ℝ × ℝ)).restrict (openLatticeCell 0 0)) := by
    have he' := (measurePreserving_latticeAxisOrder true).restrict_image_emb
      e.measurableEmbedding (openLatticeCell 0 0)
    rwa [hImage] at he'
  let hmp := (measurePreserving_realLatticeCoordinates basis 0 0).comp he
  have hmap (f : Torus basis → ℝ) (hf : AEStronglyMeasurable f (latticeProbability basis)) :
      (∫ x, f x ∂latticeProbability basis) =
        ∫ p, f (q p) ∂(volume : Measure (ℝ × ℝ)).restrict (openLatticeCell 0 0) := by
    have hf' : AEStronglyMeasurable f
        (Measure.map q ((volume : Measure (ℝ × ℝ)).restrict (openLatticeCell 0 0))) := by
      rwa [hmp.map_eq]
    have h := integral_map hmp.measurable.aemeasurable hf'
    rw [hmp.map_eq] at h
    exact h
  have hcellmeas : MeasurableSet (openLatticeCell 0 0) := by
    simpa [openLatticeCell] using (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsaw :
      (fun p => latticeSawtoothFunction basis (basis 1) (q p) *
        exteriorDerivativeCoefficient ω (q p)) =ᵐ[
          (volume : Measure (ℝ × ℝ)).restrict (openLatticeCell 0 0)]
        fun p => (latticeOrientation basis * p.2) * exteriorDerivativeCoefficient ω (q p) := by
    filter_upwards [ae_restrict_mem hcellmeas] with p hp
    have hep : e p ∈ openLatticeCell 0 0 := by
      change p.swap ∈ openLatticeCell 0 0
      exact ⟨hp.2, hp.1⟩
    change latticeSawtoothFunction basis (basis 1) (realLatticeCoordinates basis (e p)) *
      exteriorDerivativeCoefficient ω (q p) = _
    rw [latticeSawtoothFunction_realLatticeCoordinates_of_mem (basis := basis) (basis 1) hep]
    simp [q, e, latticeAxisOrder]
  have hscale :
      |signedLatticeArea basis| *
          (∫ p, (latticeOrientation basis * p.2) * exteriorDerivativeCoefficient ω (q p)
            ∂μ.prod μ) =
        -(∫ p, p.2 * (-signedLatticeArea basis * exteriorDerivativeCoefficient ω (q p))
          ∂μ.prod μ) := by
    rw [← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with p
    rw [latticeOrientation]
    field_simp [abs_ne_zero.mpr (signedLatticeArea_ne_zero basis)]
  have hmean :
      (∫ p, P p ∂μ.prod μ) = ∫ x, ω x (basis 1) ∂latticeProbability basis := by
    rw [← hcell]
    exact (hmap (fun x => ω x (basis 1))
      (ω.continuous.clm_apply continuous_const).aestronglyMeasurable).symm
  have href : (∫ r in (0 : ℝ)..1, P (r, 0)) =
      translatedReferenceLoopEval 0 (basis 1) ω := by
    simp [P, q, e, latticeAxisOrder, translatedReferenceLoopEval, realLatticeCoordinates_eq]
  calc
    (∫ x, latticeSawtoothFunction basis (basis 1) x * exteriorDerivativeCoefficient ω x
        ∂latticeArea basis) =
        |signedLatticeArea basis| *
          ∫ x, latticeSawtoothFunction basis (basis 1) x * exteriorDerivativeCoefficient ω x
            ∂latticeProbability basis := by
      rw [latticeArea, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
      rfl
    _ = |signedLatticeArea basis| *
        ∫ p, latticeSawtoothFunction basis (basis 1) (q p) *
          exteriorDerivativeCoefficient ω (q p)
          ∂(volume : Measure (ℝ × ℝ)).restrict (openLatticeCell 0 0) := by
      congr 1
      exact hmap _ ((measurable_latticeSawtoothFunction basis (basis 1)).mul
        (LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω).measurable).aestronglyMeasurable
    _ = |signedLatticeArea basis| *
        ∫ p, (latticeOrientation basis * p.2) * exteriorDerivativeCoefficient ω (q p)
          ∂μ.prod μ := by
      rw [integral_congr_ae hsaw, hcell]
    _ = -(∫ p, p.2 * (-signedLatticeArea basis * exteriorDerivativeCoefficient ω (q p))
          ∂μ.prod μ) := hscale
    _ = translatedReferenceLoopEval 0 (basis 1) ω -
        ∫ x, ω x (basis 1) ∂latticeProbability basis := by
      rw [hMoment, href, hmean]
      ring

theorem latticeSawtoothFunction_eq_basis_sum (z : Plane) (q : Torus basis) :
    latticeSawtoothFunction basis z q =
      basis.repr z 0 * latticeSawtoothFunction basis (basis 0) q +
        basis.repr z 1 * latticeSawtoothFunction basis (basis 1) q := by
  simp [latticeSawtoothFunction]
  ring

/-- For every tangent vector, the linear lattice reference minus its
Haar-mean constant tangent density is the boundary of the explicit bounded
periodic sawtooth. -/
theorem integral_latticeSawtoothFunction_mul_exteriorDerivative (z : Plane)
    (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun x : Plane => ω (x : Torus basis))) :
    (∫ q, latticeSawtoothFunction basis z q * exteriorDerivativeCoefficient ω q
      ∂latticeArea basis) =
      latticeReferenceEval z ω - ∫ q, ω q z ∂latticeProbability basis := by
  let d : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
  have hInt (v : Plane) :
      Integrable (fun q => latticeSawtoothFunction basis v q * d q) (latticeArea basis) :=
    (integrable_latticeSawtoothFunction basis v).mul_bdd d.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall d.norm_coe_le_norm)
  have hSplit :
      (∫ q, latticeSawtoothFunction basis z q * d q ∂latticeArea basis) =
        basis.repr z 0 *
            ∫ q, latticeSawtoothFunction basis (basis 0) q * d q ∂latticeArea basis +
          basis.repr z 1 *
            ∫ q, latticeSawtoothFunction basis (basis 1) q * d q ∂latticeArea basis := by
    rw [show (fun q => latticeSawtoothFunction basis z q * d q) =
        fun q => basis.repr z 0 * (latticeSawtoothFunction basis (basis 0) q * d q) +
          basis.repr z 1 * (latticeSawtoothFunction basis (basis 1) q * d q) by
      funext q; rw [latticeSawtoothFunction_eq_basis_sum]; ring]
    rw [integral_add (Integrable.const_mul (hInt (basis 0)) _) (Integrable.const_mul (hInt (basis 1)) _),
      integral_const_mul, integral_const_mul]
  have hz : basis.repr z 0 • basis 0 + basis.repr z 1 • basis 1 = z :=
    (Fin.sum_univ_two (fun i => basis.repr z i • basis i)).symm.trans (basis.sum_repr z)
  have hMeanInt (i : Fin 2) : Integrable (fun q => ω q (basis i)) (latticeProbability basis) :=
    (ω.continuous.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hMean :
      (∫ q, ω q z ∂latticeProbability basis) =
        basis.repr z 0 * (∫ q, ω q (basis 0) ∂latticeProbability basis) +
          basis.repr z 1 * (∫ q, ω q (basis 1) ∂latticeProbability basis) := by
    conv_lhs => rw [← hz]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [integral_add (Integrable.const_mul (hMeanInt 0) _) (Integrable.const_mul (hMeanInt 1) _),
      integral_const_mul, integral_const_mul]
  change (∫ q, latticeSawtoothFunction basis z q * d q ∂latticeArea basis) = _
  rw [hSplit]
  change basis.repr z 0 *
      (∫ q, latticeSawtoothFunction basis (basis 0) q * exteriorDerivativeCoefficient ω q
        ∂latticeArea basis) +
    basis.repr z 1 *
      (∫ q, latticeSawtoothFunction basis (basis 1) q * exteriorDerivativeCoefficient ω q
        ∂latticeArea basis) = _
  rw [integral_latticeSawtoothFunction_basis_zero_mul_exteriorDerivative ω hω,
    integral_latticeSawtoothFunction_basis_one_mul_exteriorDerivative ω hω,
    latticeReferenceEval, hMean]
  ring

/-- `L¹` form of the nonzero-winding reference identity. -/
theorem areaDensityBoundary_latticeSawtoothDensity (z : Plane)
    (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun x : Plane => ω (x : Torus basis))) :
    areaDensityBoundary ω hω (latticeSawtoothDensity basis z) =
      latticeReferenceEval z ω - ∫ q, ω q z ∂latticeProbability basis := by
  rw [areaDensityBoundary_apply]
  rw [integral_congr_ae ((ae_latticeSawtoothDensity basis z).mono fun q hq =>
    congrArg (fun r => r * exteriorDerivativeCoefficient ω q) hq)]
  exact integral_latticeSawtoothFunction_mul_exteriorDerivative z ω hω

theorem latticeReferenceEval_eq_mean_add_areaDensityBoundary (z : Plane)
    (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun x : Plane => ω (x : Torus basis))) :
    latticeReferenceEval z ω =
      (∫ q, ω q z ∂latticeProbability basis) +
        areaDensityBoundary ω hω (latticeSawtoothDensity basis z) := by
  rw [areaDensityBoundary_latticeSawtoothDensity z ω hω]
  ring

end MinMax.FlatTorus
