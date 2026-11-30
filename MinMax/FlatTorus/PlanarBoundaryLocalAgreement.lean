import MinMax.FlatTorus.PlanarBoundaryMeasure

/-!
# Local uniqueness of planar distributional boundary measures

Two densities that agree almost everywhere on an open set have the same
vector-measure boundary and the same variation restricted to that set.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

/-- The distributional boundary of an integrable planar density is local. -/
theorem planarBoundary_restrict_eq_of_ae_local_agreement
    {u v : Lp ℝ 1 (volume : Measure Plane)} (U V : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : HasPlanarDensityBoundary u U) (hV : HasPlanarDensityBoundary v V)
    (O : Set Plane) (hO : IsOpen O)
    (hAgree : ∀ᵐ x ∂(volume : Measure Plane), x ∈ O → u x = v x) :
    U.restrict O = V.restrict O := by
  let : IsFiniteMeasure (U - V).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  let : IsFiniteMeasure (-V).variation := by rw [VectorMeasure.variation_neg]; infer_instance
  have hDiff : HasPlanarDensityBoundary (u - v) (U - V) := by
    intro ω hω hωCompact
    let d := planarExteriorDerivativeCoefficient ω
    have hd : Continuous d := continuous_planarExteriorDerivativeCoefficient hω
    obtain ⟨C, hC⟩ := (hasCompactSupport_planarExteriorDerivativeCoefficient hωCompact).exists_bound_of_continuous hd
    obtain ⟨D, hD⟩ := hωCompact.exists_bound_of_continuous hω.continuous
    have h (t : Lp ℝ 1 (volume : Measure Plane)) : Integrable (fun x => t x * d x) volume :=
      (L1.integrable_coeFn t).mul_bdd hd.aestronglyMeasurable (Eventually.of_forall hC)
    have he : (∫ x, (u - v) x * d x) = ∫ x, (u x * d x - v x * d x) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub u v] with x hx
      rw [hx, Pi.sub_apply, sub_mul]
    change (∫ x, (u - v) x * d x) = _
    rw [he, integral_sub (h u) (h v), hU ω hω hωCompact, hV ω hω hωCompact,
      show U - V = U + -V from sub_eq_add_neg _ _,
      vectorMeasureOneFormEval_add U (-V) hω.continuous.measurable hD,
      vectorMeasureOneFormEval_neg, sub_eq_add_neg]
  have hZero : (U - V).variation O = 0 := by
    rw [← compl_compl O]
    apply variation_planarDensityBoundary_compl_eq_zero hDiff hO.isClosed_compl
    filter_upwards [hAgree, Lp.coeFn_sub u v] with x h₁ h₂ hx
    have hx' : x ∈ O := not_not.mp hx
    rw [h₂, Pi.sub_apply, h₁ hx', sub_self]
  apply VectorMeasure.ext
  intro S hS
  rw [VectorMeasure.restrict_apply _ hO.measurableSet hS, VectorMeasure.restrict_apply _ hO.measurableSet hS]
  have h := (VectorMeasure.variation_apply_eq_zero (μ := U - V) (s := O) hO.measurableSet).mp
    hZero (S ∩ O) inter_subset_right (hS.inter hO.measurableSet)
  change U (S ∩ O) - V (S ∩ O) = 0 at h
  exact sub_eq_zero.mp h

end MinMax.FlatTorus
