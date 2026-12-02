import MinMax.FlatTorus.TorusPolygonalReferenceChains
import MinMax.FlatTorus.TorusAmbientPolyhedralCompletion

/-! # Finite polygonal approximation of loop currents in the ambient flat group -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set UniformSpace

variable {basis : LatticeBasis}

/-- An even-winding loop family converges to the ambient boundary of its
parity filling through finite polygonal loops of no greater total length. -/
theorem SupportedLoopFamily.exists_ambient_polygonal_approximation_of_even_winding
    {H : Set (Torus basis)} {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure U.variation] (hD : D.Represents U) (z : lattice basis) (hz : U univ = (2 : ℝ) • (z : Plane))
    (c : IndicatorFilling.ComplementQuotient (latticeArea basis)) (hc : HasTorusDensityParity U c)
    {ε : ℝ} (hε : 0 < ε) :
    letI := torusAmbientPolyhedralFlatGroup basis
    ∃ (J : Type) (_ : Fintype J) (P : J → TorusPolygonalLoop basis),
      (∑ j, (P j).winding) = U univ ∧ (∑ j, (P j).length) ≤ D.totalLength ∧
      dist (torusPolyhedralOneChainModTwo basis (∑ j, (P j).oneChain) : TorusAmbientFlatChains basis)
        (torusIndicatorBoundaryInAmbientCompletion basis c) < ε := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusIndicatorFlatMetric (basis := basis)
  obtain ⟨u, hu, hClass⟩ := hc
  obtain ⟨J, fJ, P, hWind, hLength, d, hdInt, hdNorm, hdTrace⟩ := D.exists_finite_polygonal_approximation hD hε
  let _ := fJ
  let V := ∑ j, (P j).oneChain
  let w := z + z
  let R := torusPolyhedralLatticeReference basis
  have hw : U univ = (w : Plane) := by
    rw [hz, two_smul]
    rfl
  have hEndpoint : torusPolyhedralEndpoint basis (V - R w) = 0 := by
    rw [map_sub, torusPolyhedralEndpoint_latticeReference, sub_zero, show V = _ from rfl, map_sum]
    simp only [TorusPolygonalLoop.endpoint_oneChain, Finset.sum_const_zero]
  have hTotal : (V - R w).val univ = 0 := by
    let T : torusPolyhedralOneChains basis →+ Plane := ⟨⟨fun U => U.val univ, rfl⟩, fun _ _ => rfl⟩
    change T (V - R w) = 0
    rw [map_sub, show V = _ from rfl, map_sum,
      show T (R w) = (w : Plane) from totalVector_torusPolyhedralLatticeReference w]
    simp only [show ∀ j, T (P j).oneChain = (P j).winding from fun j => (P j).totalVector_oneChain,
      hWind, hw, sub_self]
  obtain ⟨a, ha⟩ := (mem_torusPolyhedralBoundaries_iff_endpoint_and_totalVector_eq_zero _).mpr ⟨hEndpoint, hTotal⟩
  have hEval (ω : ContinuousOneForm basis) : vectorMeasureOneFormEval V.val ω = ∑ j, (P j).eval ω := by
    let T : torusPolyhedralOneChains basis →+ ℝ :=
      { toFun := fun U => vectorMeasureOneFormEval U.val ω
        map_zero' := vectorMeasureOneFormEval_zero _
        map_add' U W := vectorMeasureOneFormEval_add U.val W.val ω.continuous.measurable ω.norm_coe_le_norm }
    change T (∑ j, (P j).oneChain) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change vectorMeasureOneFormEval (P j).oneChain.val ω = _
    rw [(P j).oneChain_val, (P j).vectorMeasureOneFormEval_eq_eval]
  have hTrace (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property (u - d) = areaDensityBoundary ω.val ω.property a.val := by
    rw [map_sub, hu.2 ω.val ω.property, hdTrace ω.val ω.property, torusPolyhedralBoundary_apply a ω, ha]
    change _ = vectorMeasureOneFormEval (V.val - (R w).val) ω.val
    rw [vectorMeasureOneFormEval_sub, hEval, eval_torusPolyhedralLatticeReference, hw]
    ring
  let f := densityParityFilling (u - d) (ae_integerDensity_sub hu.1 hdInt)
  let f₀ := densityParityFilling u hu.1
  have hPar : IndicatorFilling.project _ f = torusPolyhedralParity a := by
    apply (densityParityFilling_project_eq_iff_even_areaDensityBoundary _ _
      (ae_integerDensity_sub hu.1 hdInt) (ae_integer_of_mem_torusPolyhedralDensities a.property)).mpr
    refine ⟨0, ?_, fun ω hω => ?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ 1 (latticeArea basis)] with x hx
      exact ⟨0, by simpa using hx⟩
    · rw [hTrace ⟨ω, hω⟩, sub_self, map_zero, mul_zero]
  let F := torusPolyhedralOneChainModTwo basis
  have hV : F V = F (torusPolyhedralBoundary basis a) := by
    have hW : V - torusPolyhedralBoundary basis a = R z + R z := by
      rw [ha, show R z + R z = R w from (R.map_add z z).symm]
      abel
    exact (torusPolyhedralOneChainModTwo_eq_iff _ _).mpr ⟨R z, hW⟩
  let I := torusIndicatorBoundaryInAmbientCompletion basis
  have hI : I (torusPolyhedralParity a) = (F V : TorusAmbientFlatChains basis) := by
    dsimp only [I]
    rw [← torusParityOfPolyhedralBoundary_boundaryModTwo a, torusIndicatorBoundaryInAmbientCompletion_polyhedral]
    change (torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis a) : TorusAmbientFlatChains basis) = _
    rw [torusPolyhedralBoundaryInclusion_boundaryModTwo, ← hV]
  refine ⟨J, fJ, P, hWind, hLength, ?_⟩
  change dist (F V : TorusAmbientFlatChains basis) (I c) < ε
  rw [← hI, ← hPar, ← hClass]
  dsimp only [I]
  rw [isometry_torusIndicatorBoundaryInAmbientCompletion.dist_eq]
  change torusFillingFlatCost f f₀ < ε
  apply ((torusFillingFlatCost_comparison f f₀).1.trans (min_le_left _ _)).trans_lt
  change ‖densityParity (u - d) - densityParity u‖ < ε
  have hLip := (lipschitzWith_densityParity (μ := latticeArea basis)).dist_le_mul (u - d) u
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, show u - d - u = -d by abel, norm_neg] at hLip
  exact hLip.trans_lt hdNorm

end MinMax.FlatTorus
