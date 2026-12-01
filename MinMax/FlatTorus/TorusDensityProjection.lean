import MinMax.FlatTorus.ProjectedParallelogram
import Mathlib.MeasureTheory.Measure.Haar.Quotient
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Projection of planar densities to the flat torus

A measurable fundamental-domain section makes lattice periodization
measurable. A compactly supported planar density has only finitely many
nonzero translates at each torus point, so integer values are preserved.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal

variable (basis : LatticeBasis)

private theorem quotient_fract (x : Plane) :
    ((ZSpan.fract basis x : Plane) : Torus basis) = x := by
  have hzero : ((ZSpan.floor basis x : Plane) : Torus basis) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (ZSpan.floor basis x).property
  rw [ZSpan.fract_apply, QuotientAddGroup.mk_sub, hzero, sub_zero]

private theorem injective_fundamentalDomain_project :
    Injective (fun x : ZSpan.fundamentalDomain basis => ((x.val : Plane) : Torus basis)) := by
  intro x y h
  let z : lattice basis := ⟨y.val - x.val, (QuotientAddGroup.eq_iff_sub_mem.mp h.symm)⟩
  obtain ⟨l, hl, huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain basis x.val
  have hz : z +ᵥ x.val ∈ ZSpan.fundamentalDomain basis := by
    change (y.val - x.val + x.val) ∈ _
    simpa only [sub_add_cancel] using y.property
  have h0 : (0 : lattice basis) +ᵥ x.val ∈ ZSpan.fundamentalDomain basis := by
    rw [zero_vadd]
    exact x.property
  have he : z = 0 := (huniq z hz).trans (huniq 0 h0).symm
  apply Subtype.ext
  exact (sub_eq_zero.mp (congrArg Subtype.val he)).symm

/-- A Borel lift that selects the unique point in the half-open
fundamental parallelogram. -/
theorem exists_measurable_fundamentalDomain_section :
    ∃ F : Torus basis → Plane, Measurable F ∧
      (∀ q, F q ∈ ZSpan.fundamentalDomain basis) ∧ ∀ q, (F q : Torus basis) = q := by
  let D := ZSpan.fundamentalDomain basis
  let p (x : D) : Torus basis := (x.val : Plane)
  let _ : StandardBorelSpace D := (ZSpan.fundamentalDomain_measurableSet basis).standardBorel
  let _ : Nonempty D := ⟨⟨ZSpan.fract basis 0, ZSpan.fract_mem_fundamentalDomain basis 0⟩⟩
  have hp : Measurable p := QuotientAddGroup.continuous_mk.measurable.comp measurable_subtype_coe
  let hEmb := hp.measurableEmbedding (injective_fundamentalDomain_project basis)
  have hsurj : Surjective p := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨⟨ZSpan.fract basis x, ZSpan.fract_mem_fundamentalDomain basis x⟩, quotient_fract basis x⟩
  refine ⟨fun q => (hEmb.invFun q).val, measurable_subtype_coe.comp hEmb.measurable_invFun,
    fun q => (hEmb.invFun q).property, ?_⟩
  rintro q
  obtain ⟨x, rfl⟩ := hsurj q
  change p (hEmb.invFun (p x)) = p x
  rw [hEmb.leftInverse_invFun x]

private instance : Countable (lattice basis) :=
  (basis.restrictScalars ℤ).repr.injective.countable

private def latticeOppositeEquiv : lattice basis ≃ (lattice basis).toAddSubgroup.op where
  toFun z := ⟨AddOpposite.op (z : Plane), AddSubgroup.mem_op.mpr z.property⟩
  invFun z := ⟨AddOpposite.unop z.val, AddSubgroup.mem_op.mp z.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private instance : Countable (lattice basis).toAddSubgroup :=
  inferInstanceAs (Countable (lattice basis))

private instance : Countable (lattice basis).toAddSubgroup.op :=
  (latticeOppositeEquiv basis).symm.injective.countable

private theorem opposite_fundamentalDomain :
    IsAddFundamentalDomain (lattice basis).toAddSubgroup.op (ZSpan.fundamentalDomain basis)
      (volume : Measure Plane) := by
  apply IsAddFundamentalDomain.mk' (ZSpan.fundamentalDomain_measurableSet basis).nullMeasurableSet
  intro x
  obtain ⟨l, hl, huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain basis x
  let e := latticeOppositeEquiv basis
  refine ⟨e l, ?_, fun l' hl' => ?_⟩
  · change x + (l : Plane) ∈ ZSpan.fundamentalDomain basis
    change (l : Plane) + x ∈ ZSpan.fundamentalDomain basis at hl
    simpa only [add_comm] using hl
  · have hl'' : e.symm l' +ᵥ x ∈ ZSpan.fundamentalDomain basis := by
      change x + AddOpposite.unop l'.val ∈ ZSpan.fundamentalDomain basis at hl'
      change AddOpposite.unop l'.val + x ∈ ZSpan.fundamentalDomain basis
      rwa [add_comm]
    exact (e.apply_symm_apply l').symm.trans (congrArg e (huniq (e.symm l') hl''))

private theorem volume_euclidean_fundamentalDomain :
    (volume : Measure Plane) (ZSpan.fundamentalDomain basis) =
      ENNReal.ofReal |signedLatticeArea basis| := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have h₁ : (volume : Measure Plane) (ZSpan.fundamentalDomain e.toBasis) = 1 :=
    (measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)).trans
      e.volume_parallelepiped
  have hdet : e.toBasis.det basis = signedLatticeArea basis := by
    simp only [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply,
      e, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, signedLatticeArea]
    ring
  rw [ZSpan.measure_fundamentalDomain basis volume e.toBasis, h₁, hdet, mul_one]

/-- Flat area is the pushforward of plane volume on a half-open fundamental domain. -/
theorem latticeArea_eq_map_fundamentalDomain :
    latticeArea basis = Measure.map (fun x : Plane => (x : Torus basis))
      (volume.restrict (ZSpan.fundamentalDomain basis)) := by
  let F := ZSpan.fundamentalDomain basis
  let μ := latticeArea basis
  have hEq : μ univ = (volume : Measure Plane) F := by
    rw [latticeArea_univ, volume_euclidean_fundamentalDomain]
  let hF := opposite_fundamentalDomain basis
  let _ : HasAddFundamentalDomain (lattice basis).toAddSubgroup.op Plane (volume : Measure Plane) := ⟨F, hF⟩
  let _ : μ.IsAddLeftInvariant :=
    inferInstanceAs ((ENNReal.ofReal |signedLatticeArea basis| • latticeProbability basis).IsAddLeftInvariant)
  let _ : AddQuotientMeasureEqMeasurePreimage (volume : Measure Plane) μ :=
    leftInvariantIsAddQuotientMeasureEqMeasurePreimage (volume : Measure Plane) (μ := μ)
      (hF.covolume_eq_volume.trans hEq.symm)
  exact hF.addProjection_respects_measure μ

private theorem sectionProject_eq_self (F : Torus basis → Plane)
    (hD : ∀ q, F q ∈ ZSpan.fundamentalDomain basis) (hq : ∀ q, (F q : Torus basis) = q)
    {x : Plane} (hx : x ∈ ZSpan.fundamentalDomain basis) : F (x : Torus basis) = x := by
  have he : (⟨F (x : Torus basis), hD _⟩ : ZSpan.fundamentalDomain basis) = ⟨x, hx⟩ :=
    injective_fundamentalDomain_project basis (hq (x : Torus basis))
  exact congrArg Subtype.val he

/-- The Borel representative in the half-open fundamental parallelogram. -/
noncomputable def torusFractionalLift : Torus basis → Plane :=
  (exists_measurable_fundamentalDomain_section basis).choose

theorem measurable_torusFractionalLift : Measurable (torusFractionalLift basis) :=
  (exists_measurable_fundamentalDomain_section basis).choose_spec.1

theorem torusFractionalLift_mem_fundamentalDomain (q : Torus basis) :
    torusFractionalLift basis q ∈ ZSpan.fundamentalDomain basis :=
  (exists_measurable_fundamentalDomain_section basis).choose_spec.2.1 q

@[simp] theorem coe_torusFractionalLift (q : Torus basis) : (torusFractionalLift basis q : Torus basis) = q :=
  (exists_measurable_fundamentalDomain_section basis).choose_spec.2.2 q

theorem torusFractionalLift_coe (x : Plane) :
    torusFractionalLift basis (x : Torus basis) = ZSpan.fract basis x := by
  rw [← quotient_fract basis x]
  exact sectionProject_eq_self basis _ (torusFractionalLift_mem_fundamentalDomain basis)
    (coe_torusFractionalLift basis) (ZSpan.fract_mem_fundamentalDomain basis x)

theorem torusFractionalLift_coe_of_mem_fundamentalDomain {x : Plane}
    (hx : x ∈ ZSpan.fundamentalDomain basis) : torusFractionalLift basis (x : Torus basis) = x :=
  sectionProject_eq_self basis _ (torusFractionalLift_mem_fundamentalDomain basis) (coe_torusFractionalLift basis) hx

private theorem measurePreserving_fundamentalDomain_section (F : Torus basis → Plane) (hF : Measurable F)
    (hD : ∀ q, F q ∈ ZSpan.fundamentalDomain basis) (hq : ∀ q, (F q : Torus basis) = q) :
    MeasurePreserving F (latticeArea basis) (volume.restrict (ZSpan.fundamentalDomain basis)) := by
  refine ⟨hF, ?_⟩
  rw [latticeArea_eq_map_fundamentalDomain basis, Measure.map_map hF QuotientAddGroup.continuous_mk.measurable]
  have h : (F ∘ fun x : Plane => (x : Torus basis)) =ᵐ[volume.restrict (ZSpan.fundamentalDomain basis)] id := by
    filter_upwards [ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet basis)] with x hx
    exact sectionProject_eq_self basis F hD hq hx
  rw [Measure.map_congr h, Measure.map_id]

private theorem ae_all_lattice_translates (F : Torus basis → Plane) (hF : Measurable F)
    (hD : ∀ q, F q ∈ ZSpan.fundamentalDomain basis) (hq : ∀ q, (F q : Torus basis) = q)
    {p : Plane → Prop} (hp : ∀ᵐ x ∂(volume : Measure Plane), p x) :
    ∀ᵐ q ∂latticeArea basis, ∀ z : lattice basis, p ((z : Plane) + F q) := by
  have hmp := measurePreserving_fundamentalDomain_section basis F hF hD hq
  apply ae_all_iff.mpr
  intro z
  have htranslate := (measurePreserving_add_left (volume : Measure Plane) (z : Plane)).quasiMeasurePreserving
  exact (htranslate.comp (hmp.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous)).ae hp

/-- A plane property holding almost everywhere also holds on every lattice
translate of almost every fundamental-domain lift. -/
theorem ae_torusFractionalLift_all_lattice_translates {p : Plane → Prop}
    (hp : ∀ᵐ x ∂(volume : Measure Plane), p x) :
    ∀ᵐ q ∂latticeArea basis, ∀ z : lattice basis, p ((z : Plane) + torusFractionalLift basis q) :=
  ae_all_lattice_translates basis (torusFractionalLift basis) (measurable_torusFractionalLift basis)
    (torusFractionalLift_mem_fundamentalDomain basis) (coe_torusFractionalLift basis) hp

/-- Periodize a plane density by summing its lattice translates. -/
noncomputable def projectPlanarDensity (f : Plane → ℝ) : Torus basis → ℝ :=
  QuotientAddGroup.automorphize f

theorem projectPlanarDensity_coe (f : Plane → ℝ) (x : Plane) :
    projectPlanarDensity basis f (x : Torus basis) = ∑' z : lattice basis, f ((z : Plane) + x) := by
  change (∑' z : (lattice basis).toAddSubgroup.op, f (z +ᵥ x)) = _
  calc
    _ = ∑' z : (lattice basis).toAddSubgroup.op, f (((latticeOppositeEquiv basis).symm z : Plane) + x) := by
      congr 1
      funext z
      change f (x + AddOpposite.unop z.val) = f (AddOpposite.unop z.val + x)
      rw [add_comm]
    _ = _ := (latticeOppositeEquiv basis).symm.tsum_eq (fun z : lattice basis => f ((z : Plane) + x))

theorem measurable_projectPlanarDensity {f : Plane → ℝ} (hf : Measurable f) :
    Measurable (projectPlanarDensity basis f) := by
  obtain ⟨F, hF, _, hq⟩ := exists_measurable_fundamentalDomain_section basis
  have he : projectPlanarDensity basis f = fun x => ∑' z : lattice basis, f ((z : Plane) + F x) := by
    funext x
    rw [← projectPlanarDensity_coe basis f, hq]
  rw [he]
  exact Measurable.tsum fun z => hf.comp (measurable_const.add hF)

private theorem lintegral_sum_lattice_translates (f : Plane → ℝ≥0∞) (hf : Measurable f)
    (F : Torus basis → Plane) (hF : Measurable F)
    (hDomain : ∀ q, F q ∈ ZSpan.fundamentalDomain basis) (hq : ∀ q, (F q : Torus basis) = q) :
    (∫⁻ q, ∑' z : lattice basis, f ((z : Plane) + F q) ∂latticeArea basis) = ∫⁻ x : Plane, f x := by
  let D := ZSpan.fundamentalDomain basis
  have hm : Measurable (fun q => ∑' z : lattice basis, f ((z : Plane) + F q)) :=
    Measurable.tsum fun z => hf.comp (measurable_const.add hF)
  rw [latticeArea_eq_map_fundamentalDomain basis, lintegral_map hm QuotientAddGroup.continuous_mk.measurable]
  calc
    (∫⁻ x in D, ∑' z : lattice basis, f ((z : Plane) + F (x : Torus basis))) =
        ∫⁻ x in D, ∑' z : lattice basis, f ((z : Plane) + x) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet basis)] with x hx
      rw [sectionProject_eq_self basis F hDomain hq hx]
    _ = ∑' z : lattice basis, ∫⁻ x in D, f ((z : Plane) + x) := by
      exact lintegral_tsum (f := fun (z : lattice basis) x => f ((z : Plane) + x))
        (fun _ => (hf.comp (measurable_const.add measurable_id)).aemeasurable)
    _ = _ := by
      let _ : VAddInvariantMeasure (Submodule.span ℤ (range basis)) Plane (volume : Measure Plane) :=
        ⟨fun z _ hs => by
          have hp := measurePreserving_add_left (volume : Measure Plane) (z : Plane)
          change volume ((fun x : Plane => (z : Plane) + x) ⁻¹' _) = _
          rw [← Measure.map_apply hp.measurable hs, hp.map_eq]⟩
      exact ((ZSpan.isAddFundamentalDomain basis (volume : Measure Plane)).lintegral_eq_tsum'' f).symm

private theorem ae_summable_lattice_translates (f : Plane → ℝ) (hf : Measurable f)
    (hfi : Integrable f volume) (F : Torus basis → Plane) (hF : Measurable F)
    (hDomain : ∀ q, F q ∈ ZSpan.fundamentalDomain basis) (hq : ∀ q, (F q : Torus basis) = q) :
    ∀ᵐ q ∂latticeArea basis, Summable (fun z : lattice basis => f ((z : Plane) + F q)) := by
  have hmeas : Measurable (fun q => ∑' z : lattice basis, ‖f ((z : Plane) + F q)‖ₑ) :=
    Measurable.tsum fun _ => hf.enorm.comp (measurable_const.add hF)
  have hI : (∫⁻ q, ∑' z : lattice basis, ‖f ((z : Plane) + F q)‖ₑ ∂latticeArea basis) ≠ ∞ :=
    (lintegral_sum_lattice_translates basis (fun x => ‖f x‖ₑ) hf.enorm F hF hDomain hq).trans_ne
      (hasFiniteIntegral_iff_enorm.mp hfi.2).ne
  exact (ae_lt_top hmeas hI).mono fun q hq' => Summable.of_enorm hq'.ne

/-- Lattice projection respects equality almost everywhere. -/
theorem ae_projectPlanarDensity_congr {f g : Plane → ℝ}
    (h : f =ᵐ[(volume : Measure Plane)] g) :
    projectPlanarDensity basis f =ᵐ[latticeArea basis] projectPlanarDensity basis g := by
  obtain ⟨F, hF, hD, hq⟩ := exists_measurable_fundamentalDomain_section basis
  filter_upwards [ae_all_lattice_translates basis F hF hD hq h] with q hfg
  rw [← hq q, projectPlanarDensity_coe basis, projectPlanarDensity_coe basis]
  exact tsum_congr hfg

private theorem ae_projectPlanarDensity_add_of_measurable {f g : Plane → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f volume) (hgi : Integrable g volume) :
    projectPlanarDensity basis (f + g) =ᵐ[latticeArea basis]
      projectPlanarDensity basis f + projectPlanarDensity basis g := by
  obtain ⟨F, hF, hD, hq⟩ := exists_measurable_fundamentalDomain_section basis
  filter_upwards [ae_summable_lattice_translates basis f hf hfi F hF hD hq,
    ae_summable_lattice_translates basis g hg hgi F hF hD hq] with q hfq hgq
  change projectPlanarDensity basis (f + g) q = projectPlanarDensity basis f q + projectPlanarDensity basis g q
  rw [← hq q, projectPlanarDensity_coe basis, projectPlanarDensity_coe basis, projectPlanarDensity_coe basis]
  exact hfq.tsum_add hgq

/-- The lattice projection of integrable densities is additive almost everywhere. -/
theorem ae_projectPlanarDensity_add {f g : Plane → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    projectPlanarDensity basis (f + g) =ᵐ[latticeArea basis]
      projectPlanarDensity basis f + projectPlanarDensity basis g := by
  let f' := hf.aestronglyMeasurable.mk f
  let g' := hg.aestronglyMeasurable.mk g
  have he : f =ᵐ[(volume : Measure Plane)] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hg' : g =ᵐ[(volume : Measure Plane)] g' := hg.aestronglyMeasurable.ae_eq_mk
  exact (ae_projectPlanarDensity_congr basis (he.add hg')).trans
    ((ae_projectPlanarDensity_add_of_measurable basis
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hf.congr he) (hg.congr hg')).trans
      ((ae_projectPlanarDensity_congr basis he.symm).add (ae_projectPlanarDensity_congr basis hg'.symm)))

theorem projectPlanarDensity_const_mul (r : ℝ) (f : Plane → ℝ) :
    projectPlanarDensity basis (fun x => r * f x) = fun q => r * projectPlanarDensity basis f q := by
  funext q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  simp only [projectPlanarDensity_coe basis, tsum_mul_left]

/-- Lattice projection is mass-nonincreasing for every measurable
planar density, with the integral expressed in extended nonnegative reals. -/
theorem lintegral_enorm_projectPlanarDensity_le (f : Plane → ℝ) (hf : Measurable f) :
    (∫⁻ q, ‖projectPlanarDensity basis f q‖ₑ ∂latticeArea basis) ≤ ∫⁻ x : Plane, ‖f x‖ₑ := by
  obtain ⟨F, hF, hD, hq⟩ := exists_measurable_fundamentalDomain_section basis
  calc
    _ ≤ ∫⁻ q, ∑' z : lattice basis, ‖f ((z : Plane) + F q)‖ₑ ∂latticeArea basis := by
      apply lintegral_mono
      intro q
      have hEval : projectPlanarDensity basis f q = ∑' z : lattice basis, f ((z : Plane) + F q) := by
        rw [← projectPlanarDensity_coe basis f, hq]
      change ‖projectPlanarDensity basis f q‖ₑ ≤ ∑' z : lattice basis, ‖f ((z : Plane) + F q)‖ₑ
      rw [hEval]
      exact enorm_tsum_le_tsum_enorm
    _ = _ := lintegral_sum_lattice_translates basis (fun x => ‖f x‖ₑ) hf.enorm F hF hD hq

theorem integrable_projectPlanarDensity_of_integrable {f : Plane → ℝ}
    (hf : Measurable f) (hfi : Integrable f volume) :
    Integrable (projectPlanarDensity basis f) (latticeArea basis) := by
  refine ⟨(measurable_projectPlanarDensity basis hf).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  exact (lintegral_enorm_projectPlanarDensity_le basis f hf).trans_lt
    (hasFiniteIntegral_iff_enorm.mp hfi.2)

private theorem exists_finset_support_translates {f : Plane → ℝ} (hf : HasCompactSupport f) :
    ∃ s : Finset (lattice basis), ∀ x ∈ ZSpan.fundamentalDomain basis,
      ∀ z : lattice basis, z ∉ s → f ((z : Plane) + x) = 0 := by
  classical
  obtain ⟨R, hR⟩ := (ZSpan.fundamentalDomain_isBounded basis).subset_closedBall 0
  obtain ⟨S, hS⟩ := hf.isCompact.isBounded.subset_closedBall 0
  let hfinite := finite_lattice_inter basis (Metric.isBounded_closedBall (x := (0 : Plane)) (r := S + R))
  refine ⟨hfinite.toFinset, fun x hx z hz => ?_⟩
  by_contra! hne
  have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hzS : ‖(z : Plane) + x‖ ≤ S := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hS (subset_tsupport f hne)
  have hb : ‖(z : Plane)‖ ≤ S + R := by
    have h := norm_sub_le ((z : Plane) + x) x
    rw [add_sub_cancel_right] at h
    exact h.trans (add_le_add hzS hxR)
  exact hz (hfinite.mem_toFinset.mpr (by simpa only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] using hb))

/-- Bounded compactly supported planar densities give integrable periodized densities. -/
theorem integrable_projectPlanarDensity {f : Plane → ℝ} (hf : Measurable f) (hfc : HasCompactSupport f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : Integrable (projectPlanarDensity basis f) (latticeArea basis) :=
  integrable_projectPlanarDensity_of_integrable basis hf
    ((memLp_one_iff_integrable).mp (hfc.memLp_of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)))

/-- A compactly supported planar density periodizes by one finite sum
over the whole torus when evaluated at fundamental-domain lifts. -/
theorem exists_finset_projectPlanarDensity_eq_sum {f : Plane → ℝ} (hf : HasCompactSupport f) :
    ∃ s : Finset (lattice basis), ∀ q : Torus basis,
      projectPlanarDensity basis f q = ∑ z ∈ s, f ((z : Plane) + torusFractionalLift basis q) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_support_translates basis hf
  refine ⟨s, fun q => ?_⟩
  conv_lhs => rw [← coe_torusFractionalLift basis q, projectPlanarDensity_coe basis]
  exact tsum_eq_sum (fun z hz => hs _ (torusFractionalLift_mem_fundamentalDomain basis q) z hz)

/-- Periodization of an integer-valued compactly supported planar
density gives an integer-valued torus density. -/
theorem projectPlanarDensity_integer {f : Plane → ℝ} (hf : HasCompactSupport f)
    (hInt : ∀ x, ∃ n : ℤ, f x = n) (q : Torus basis) : ∃ n : ℤ, projectPlanarDensity basis f q = n := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_projectPlanarDensity_eq_sum basis hf
  choose n hn using hInt
  exact ⟨∑ z ∈ s, n ((z : Plane) + torusFractionalLift basis q), by
    rw [hs q]; simp only [hn, Int.cast_sum]⟩

/-- Integrating the periodization against a torus test pulls back the test
to the plane. This identity uses the unnormalized flat area. -/
theorem integral_projectPlanarDensity_mul {f : Plane → ℝ} (hf : Integrable f volume)
    (hmeas : Measurable f) (ψ : C(Torus basis, ℝ)) :
    (∫ q, projectPlanarDensity basis f q * ψ q ∂latticeArea basis) =
      ∫ x : Plane, f x * ψ (x : Torus basis) := by
  let F := ZSpan.fundamentalDomain basis
  let q (x : Plane) : Torus basis := (x : Torus basis)
  let μ := Measure.map q (volume.restrict F)
  have hμ : μ = latticeArea basis := (latticeArea_eq_map_fundamentalDomain basis).symm
  have hψ : AEStronglyMeasurable ψ μ := ψ.continuous.aestronglyMeasurable
  have hbound : essSup (fun x => (‖ψ x‖ₑ : ℝ≥0∞)) μ ≠ ∞ := by
    apply ne_top_of_le_ne_top (show ‖ψ‖ₑ < ∞ from enorm_lt_top).ne
    refine essSup_le_of_ae_le ‖ψ‖ₑ (Eventually.of_forall fun x => ?_)
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (ψ.norm_coe_le_norm x))
  have h := QuotientAddGroup.integral_mul_eq_integral_automorphize_mul
    (opposite_fundamentalDomain basis) hf hψ hbound
    (measurable_projectPlanarDensity basis hmeas).aestronglyMeasurable
  rw [← hμ]
  simpa only [mul_comm, projectPlanarDensity] using h.symm

/-- The total variation of a measurable integrable density cannot
increase when periodized onto the torus. -/
theorem integral_norm_projectPlanarDensity_le_of_integrable {f : Plane → ℝ} (hf : Measurable f)
    (hfi : Integrable f volume) :
    (∫ q, ‖projectPlanarDensity basis f q‖ ∂latticeArea basis) ≤ ∫ x : Plane, ‖f x‖ := by
  rw [integral_norm_eq_lintegral_enorm (measurable_projectPlanarDensity basis hf).aestronglyMeasurable,
    integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono (hasFiniteIntegral_iff_enorm.mp hfi.2).ne
    (lintegral_enorm_projectPlanarDensity_le basis f hf)

/-- The total variation of a bounded compactly supported density cannot
increase when periodized onto the torus. -/
theorem integral_norm_projectPlanarDensity_le {f : Plane → ℝ} (hf : Measurable f)
    (hfc : HasCompactSupport f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    (∫ q, ‖projectPlanarDensity basis f q‖ ∂latticeArea basis) ≤ ∫ x : Plane, ‖f x‖ :=
  integral_norm_projectPlanarDensity_le_of_integrable basis hf
    ((memLp_one_iff_integrable).mp (hfc.memLp_of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)))

private theorem integrable_projectPlanarDensity_ae {f : Plane → ℝ} (hf : Integrable f volume) :
    Integrable (projectPlanarDensity basis f) (latticeArea basis) := by
  let f' := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[(volume : Measure Plane)] f' := hf.aestronglyMeasurable.ae_eq_mk
  exact (integrable_projectPlanarDensity_of_integrable basis hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    (hf.congr he)).congr (ae_projectPlanarDensity_congr basis he.symm)

private theorem integral_norm_projectPlanarDensity_le_ae {f : Plane → ℝ} (hf : Integrable f volume) :
    (∫ q, ‖projectPlanarDensity basis f q‖ ∂latticeArea basis) ≤ ∫ x : Plane, ‖f x‖ := by
  let f' := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[(volume : Measure Plane)] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hp := ae_projectPlanarDensity_congr basis he
  rw [integral_congr_ae (hp.mono fun _ hx => congrArg norm hx),
    integral_congr_ae (he.mono fun _ hx => congrArg norm hx)]
  exact integral_norm_projectPlanarDensity_le_of_integrable basis
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hf.congr he)

private noncomputable def projectPlanarDensityToLp (u : Lp ℝ 1 (volume : Measure Plane)) :
    Lp ℝ 1 (latticeArea basis) :=
  ((memLp_one_iff_integrable).mpr (integrable_projectPlanarDensity_ae basis (L1.integrable_coeFn u))).toLp _

private theorem ae_projectPlanarDensityToLp (u : Lp ℝ 1 (volume : Measure Plane)) :
    projectPlanarDensityToLp basis u =ᵐ[latticeArea basis] projectPlanarDensity basis u :=
  MemLp.coeFn_toLp _

private theorem norm_projectPlanarDensityToLp_le (u : Lp ℝ 1 (volume : Measure Plane)) :
    ‖projectPlanarDensityToLp basis u‖ ≤ ‖u‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
    integral_congr_ae ((ae_projectPlanarDensityToLp basis u).mono fun _ hx => congrArg norm hx)]
  exact integral_norm_projectPlanarDensity_le_ae basis (L1.integrable_coeFn u)

/-- The covering projection gives a continuous linear, mass-nonincreasing
map from integrable planar densities to integrable torus densities. -/
noncomputable def projectPlanarDensityL1 :
    Lp ℝ 1 (volume : Measure Plane) →L[ℝ] Lp ℝ 1 (latticeArea basis) := by
  let L : Lp ℝ 1 (volume : Measure Plane) →ₗ[ℝ] Lp ℝ 1 (latticeArea basis) :=
    { toFun := projectPlanarDensityToLp basis
      map_add' := fun u v => by
        apply Lp.ext
        exact (ae_projectPlanarDensityToLp basis (u + v)).trans
          ((ae_projectPlanarDensity_congr basis (Lp.coeFn_add u v)).trans
          ((ae_projectPlanarDensity_add basis (L1.integrable_coeFn u) (L1.integrable_coeFn v)).trans
          (((ae_projectPlanarDensityToLp basis u).symm.add (ae_projectPlanarDensityToLp basis v).symm).trans
            (Lp.coeFn_add _ _).symm)))
      map_smul' := fun c u => by
        apply Lp.ext
        have he : (⇑(c • u) : Plane → ℝ) =ᵐ[(volume : Measure Plane)] fun x => c * u x := Lp.coeFn_smul c u
        exact (ae_projectPlanarDensityToLp basis (c • u)).trans
          ((ae_projectPlanarDensity_congr basis he).trans (by
            rw [projectPlanarDensity_const_mul]
            filter_upwards [ae_projectPlanarDensityToLp basis u, Lp.coeFn_smul c (projectPlanarDensityToLp basis u)]
              with q hu hs
            change c * projectPlanarDensity basis u q = (c • projectPlanarDensityToLp basis u) q
            rw [hs, Pi.smul_apply, hu, smul_eq_mul])) }
  refine L.mkContinuous 1 fun u => ?_
  change ‖projectPlanarDensityToLp basis u‖ ≤ 1 * ‖u‖
  simpa only [one_mul] using norm_projectPlanarDensityToLp_le basis u

/-- Lattice projection does not increase the mass of a planar density. -/
theorem norm_projectPlanarDensityL1_le (u : Lp ℝ 1 (volume : Measure Plane)) :
    ‖projectPlanarDensityL1 basis u‖ ≤ ‖u‖ := norm_projectPlanarDensityToLp_le basis u

theorem ae_projectPlanarDensityL1 (u : Lp ℝ 1 (volume : Measure Plane)) :
    projectPlanarDensityL1 basis u =ᵐ[latticeArea basis] projectPlanarDensity basis u :=
  ae_projectPlanarDensityToLp basis u

/-- Projection preserves almost-everywhere integer values. Absolute
summability and the discrete range imply that almost every sum is finite. -/
theorem ae_projectPlanarDensityL1_integer (u : Lp ℝ 1 (volume : Measure Plane))
    (hu : ∀ᵐ x ∂(volume : Measure Plane), ∃ n : ℤ, u x = n) :
    ∀ᵐ q ∂latticeArea basis, ∃ n : ℤ, projectPlanarDensityL1 basis u q = n := by
  classical
  have hInt := L1.integrable_coeFn u
  let f := hInt.aestronglyMeasurable.mk u
  have he : (u : Plane → ℝ) =ᵐ[(volume : Measure Plane)] f := hInt.aestronglyMeasurable.ae_eq_mk
  have hfi : Integrable f volume := hInt.congr he
  have hf := hInt.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  obtain ⟨F, hF, hD, hq⟩ := exists_measurable_fundamentalDomain_section basis
  have hi : ∀ᵐ q ∂latticeArea basis, ∀ z : lattice basis, ∃ n : ℤ, f ((z : Plane) + F q) = n :=
    ae_all_lattice_translates basis F hF hD hq (p := fun x => ∃ n : ℤ, f x = n) (by
      filter_upwards [hu, he] with x ⟨n, hn⟩ hx
      exact ⟨n, hx.symm.trans hn⟩)
  have hp := (ae_projectPlanarDensityL1 basis u).trans (ae_projectPlanarDensity_congr basis he)
  filter_upwards [hi, hp, ae_summable_lattice_translates basis f hf hfi F hF hD hq]
    with q hIq hpq hSum
  have hSmall : ∀ᶠ z : lattice basis in cofinite, ‖f ((z : Plane) + F q)‖ < 1 := by
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hSum.tendsto_cofinite_zero 1 zero_lt_one
  let s : Set (lattice basis) := {z | ¬ ‖f ((z : Plane) + F q)‖ < 1}
  have hFinite : s.Finite := mem_cofinite.mp hSmall
  choose n hn using hIq
  have hZero (z : lattice basis) (hz : z ∉ hFinite.toFinset) : f ((z : Plane) + F q) = 0 := by
    have hs : ‖f ((z : Plane) + F q)‖ < 1 := not_not.mp (fun h => hz (hFinite.mem_toFinset.mpr h))
    rw [hn z, Real.norm_eq_abs, abs_lt] at hs
    have h₁ : (-1 : ℤ) < n z := by exact_mod_cast hs.1
    have h₂ : n z < (1 : ℤ) := by exact_mod_cast hs.2
    rw [hn z, show n z = 0 by omega, Int.cast_zero]
  refine ⟨∑ z ∈ hFinite.toFinset, n z, ?_⟩
  have hEval : projectPlanarDensity basis f q = ∑ z ∈ hFinite.toFinset, f ((z : Plane) + F q) := by
    conv_lhs => rw [← hq q, projectPlanarDensity_coe basis]
    exact tsum_eq_sum hZero
  rw [hpq, hEval]
  simp only [hn, Int.cast_sum]

/-- The continuous linear projection pulls each torus test back to the plane. -/
theorem integral_projectPlanarDensityL1_mul (u : Lp ℝ 1 (volume : Measure Plane))
    (ψ : C(Torus basis, ℝ)) :
    (∫ q, projectPlanarDensityL1 basis u q * ψ q ∂latticeArea basis) =
      ∫ x : Plane, u x * ψ (x : Torus basis) := by
  have hInt := L1.integrable_coeFn u
  let f := hInt.aestronglyMeasurable.mk u
  have he : (u : Plane → ℝ) =ᵐ[(volume : Measure Plane)] f := hInt.aestronglyMeasurable.ae_eq_mk
  have hp := (ae_projectPlanarDensityL1 basis u).trans (ae_projectPlanarDensity_congr basis he)
  rw [integral_congr_ae (hp.mono fun _ hx => congrArg (· * ψ _) hx),
    integral_congr_ae (he.mono fun _ hx => congrArg (· * ψ _) hx)]
  exact integral_projectPlanarDensity_mul basis (hInt.congr he)
    hInt.aestronglyMeasurable.stronglyMeasurable_mk.measurable ψ

end MinMax.FlatTorus
