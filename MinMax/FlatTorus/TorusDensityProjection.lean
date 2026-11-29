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
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : Integrable (projectPlanarDensity basis f) (latticeArea basis) := by
  obtain ⟨s, hs⟩ := exists_finset_support_translates basis hfc
  obtain ⟨F, _, hF, hq⟩ := exists_measurable_fundamentalDomain_section basis
  refine (integrable_const ((s.card : ℝ) * C)).mono' (measurable_projectPlanarDensity basis hf).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [← hq q, projectPlanarDensity_coe basis, tsum_eq_sum (fun z hz => hs (F q) (hF q) z hz)]
  calc
    _ ≤ ∑ z ∈ s, ‖f ((z : Plane) + F q)‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ s, C := Finset.sum_le_sum fun z _ => hC ((z : Plane) + F q)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Periodization of an integer-valued compactly supported planar
density gives an integer-valued torus density. -/
theorem projectPlanarDensity_integer {f : Plane → ℝ} (hf : HasCompactSupport f)
    (hInt : ∀ x, ∃ n : ℤ, f x = n) (q : Torus basis) : ∃ n : ℤ, projectPlanarDensity basis f q = n := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_support_translates basis hf
  obtain ⟨F, _, hF, hq⟩ := exists_measurable_fundamentalDomain_section basis
  choose n hn using hInt
  refine ⟨∑ z ∈ s, n ((z : Plane) + F q), ?_⟩
  calc
    projectPlanarDensity basis f q = ∑ z ∈ s, f ((z : Plane) + F q) := by
      conv_lhs => rw [← hq q, projectPlanarDensity_coe basis]
      exact tsum_eq_sum (fun z hz => hs (F q) (hF q) z hz)
    _ = _ := by simp only [hn, Int.cast_sum]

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

/-- The total variation of a bounded compactly supported density cannot
increase when periodized onto the torus. -/
theorem integral_norm_projectPlanarDensity_le {f : Plane → ℝ} (hf : Measurable f) (hfc : HasCompactSupport f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    (∫ q, ‖projectPlanarDensity basis f q‖ ∂latticeArea basis) ≤ ∫ x : Plane, ‖f x‖ := by
  have hnormCompact : HasCompactSupport (fun x => ‖f x‖) := hfc.comp_left norm_zero
  have hnormF : Measurable (fun x => ‖f x‖) := hf.norm
  have hnormInt : Integrable (fun x => ‖f x‖) volume := (memLp_one_iff_integrable).mp
    (hnormCompact.memLp_of_bound hnormF.aestronglyMeasurable C
      (Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hC x))
  have hi := integral_projectPlanarDensity_mul basis hnormInt hnormF (1 : C(Torus basis, ℝ))
  simp only [ContinuousMap.one_apply, mul_one] at hi
  rw [← hi]
  apply integral_mono (integrable_projectPlanarDensity basis hf hfc hC).norm
    (integrable_projectPlanarDensity basis hnormF hnormCompact
      (fun x => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hC x))
  obtain ⟨s, hs⟩ := exists_finset_support_translates basis hfc
  obtain ⟨F, _, hF, hq⟩ := exists_measurable_fundamentalDomain_section basis
  intro q
  change ‖projectPlanarDensity basis f q‖ ≤ projectPlanarDensity basis (fun x => ‖f x‖) q
  rw [← hq q, projectPlanarDensity_coe basis, projectPlanarDensity_coe basis,
    tsum_eq_sum (fun z hz => hs (F q) (hF q) z hz),
    tsum_eq_sum (fun z hz => by rw [hs (F q) (hF q) z hz, norm_zero])]
  exact norm_sum_le _ _

end MinMax.FlatTorus
