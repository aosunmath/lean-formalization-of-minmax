import MinMax.FlatTorus.TorusPolyhedralCycleWinding
import MinMax.FlatTorus.TorusAmbientPolyhedralFlatGroup
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Integer densities with polyhedral boundary -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology

variable {basis : LatticeBasis}

private def twiceDifferentiableTestAlgebra (basis : LatticeBasis) : Subalgebra ℝ C(Torus basis, ℝ) where
  carrier := {f | ContDiff ℝ 2 (fun y : Plane => f (y : Torus basis))}
  add_mem' {f g} hf hg := by
    change ContDiff ℝ 2 (fun p : Plane => f (p : Torus basis)) at hf
    change ContDiff ℝ 2 (fun p : Plane => g (p : Torus basis)) at hg
    exact hf.add hg
  mul_mem' {f g} hf hg := by
    change ContDiff ℝ 2 (fun p : Plane => f (p : Torus basis)) at hf
    change ContDiff ℝ 2 (fun p : Plane => g (p : Torus basis)) at hg
    exact hf.mul hg
  zero_mem' := by
    change ContDiff ℝ 2 (fun _ : Plane => (0 : ℝ))
    exact contDiff_const
  one_mem' := by
    change ContDiff ℝ 2 (fun _ : Plane => (1 : ℝ))
    exact contDiff_const
  algebraMap_mem' r := by
    change ContDiff ℝ 2 (fun _ : Plane => r)
    exact contDiff_const

private theorem dense_twiceDifferentiableTestAlgebra (basis : LatticeBasis) :
    Dense (twiceDifferentiableTestAlgebra basis : Set C(Torus basis, ℝ)) := by
  have hsep : (twiceDifferentiableTestAlgebra basis).SeparatesPoints := by
    intro x y hxy
    by_contra! h
    apply hxy
    apply eq_of_basisCharacters_eq
    intro i
    let z := latticeBasisVector basis i
    have hC : ContDiff ℝ 2 (fun p : Plane => torusCharacter basis z (p : Torus basis)) := by
      simp only [torusCharacter_coe]
      have hdet := (detInBasis basis z).toContinuousLinearMap.contDiff (n := 2)
      exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hdet)).mul contDiff_const)
    let re : C(Torus basis, ℝ) := ⟨fun x => (torusCharacter basis z x).re,
      Complex.continuous_re.comp (continuous_torusCharacter basis z)⟩
    let im : C(Torus basis, ℝ) := ⟨fun x => (torusCharacter basis z x).im,
      Complex.continuous_im.comp (continuous_torusCharacter basis z)⟩
    have hre : re ∈ twiceDifferentiableTestAlgebra basis := Complex.reCLM.contDiff.comp hC
    have him : im ∈ twiceDifferentiableTestAlgebra basis := Complex.imCLM.contDiff.comp hC
    exact Complex.ext (h re ⟨re, hre, rfl⟩) (h im ⟨im, him, rfl⟩)
  apply dense_iff_closure_eq.mpr
  exact congrArg (fun A : Subalgebra ℝ C(Torus basis, ℝ) => (A : Set C(Torus basis, ℝ)))
    (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep)

private theorem endpoint_eq_zero_of_density_boundary (U : torusPolyhedralOneChains basis)
    (u : Lp ℝ 1 (latticeArea basis)) (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U.val ω.val) :
    torusPolyhedralEndpoint basis U = 0 := by
  let d := torusPolyhedralEndpoint basis U
  have hCont : Continuous (fun ψ : C(Torus basis, ℝ) => endpointEval ψ d) := by
    change Continuous (fun ψ : C(Torus basis, ℝ) => ∑ q ∈ d.support, d q • ψ q)
    exact continuous_finsetSum _ (fun q _ => (continuous_eval_const q).const_smul (d q))
  have hZero (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ twiceDifferentiableTestAlgebra basis) : endpointEval ψ d = 0 := by
    let f (p : Plane) := ψ (p : Torus basis)
    have h₂ : ContDiff ℝ 2 f := hψ
    have h₁ : ContDiff ℝ 1 f := h₂.of_le (by norm_num)
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative h₁⟩
    have hLift : (fun p : Plane => ω (p : Torus basis)) = fderiv ℝ f := by
      funext p
      exact testDerivative_coe ψ p
    have hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) := hLift.symm ▸ h₂.fderiv_right le_rfl
    have hCurl (q : Torus basis) : exteriorDerivativeCoefficient ω q = 0 := by
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [exteriorDerivativeCoefficient, testDerivative_coe, hLift]
      have hs := h₂.contDiffAt.isSymmSndFDerivAt (x := p) (by simp)
      exact sub_eq_zero.mpr (hs.eq _ _)
    rw [← torusPolyhedralEndpoint_spec U ψ h₁]
    change vectorMeasureOneFormEval U.val ω = 0
    rw [← hU ⟨ω, hω⟩]
    rw [areaDensityBoundary_apply]
    simp only [hCurl, mul_zero, integral_zero]
  have hAll : univ ⊆ {ψ : C(Torus basis, ℝ) | endpointEval ψ d = 0} := by
    rw [← (dense_twiceDifferentiableTestAlgebra basis).closure_eq]
    exact closure_minimal hZero (isClosed_eq hCont continuous_const)
  apply (torusPolyhedralEndpoint_eq_iff U 0).mpr
  intro ψ hψ
  rw [torusPolyhedralEndpoint_spec U ψ hψ, map_zero]
  exact hAll (mem_univ ψ)

private theorem totalVector_eq_zero_of_density_boundary (U : torusPolyhedralOneChains basis)
    (u : Lp ℝ 1 (latticeArea basis)) (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U.val ω.val) : U.val univ = 0 := by
  ext i
  let ω : SmoothTorusOneForm basis :=
    ⟨ContinuousMap.const (Torus basis) (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i), contDiff_const⟩
  have hCurl (q : Torus basis) : exteriorDerivativeCoefficient ω.val q = 0 := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp [ω, exteriorDerivativeCoefficient, testDerivative_coe]
  have h := hU ω
  rw [areaDensityBoundary_apply] at h
  simp only [hCurl, mul_zero, integral_zero] at h
  change 0 = vectorMeasureOneFormEval U.val (fun _ : Torus basis => PiLp.proj 2 (fun _ : Fin 2 => ℝ) i) at h
  rw [vectorMeasureOneFormEval_coordinate] at h
  exact h.symm

/-- Every integer integrable density with polyhedral boundary is itself a
polyhedral density. The constant ambiguity consists of integer multiples of
the fundamental parallelogram. -/
theorem mem_torusPolyhedralDensities_of_areaDensityBoundary
    (u : Lp ℝ 1 (latticeArea basis)) (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (U : torusPolyhedralOneChains basis)
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U.val ω.val) :
    u ∈ torusPolyhedralDensities basis := by
  have hBound : U ∈ TorusPolyhedralBoundaries basis :=
    (mem_torusPolyhedralBoundaries_iff_endpoint_and_totalVector_eq_zero U).mpr
      ⟨endpoint_eq_zero_of_density_boundary U u hU, totalVector_eq_zero_of_density_boundary U u hU⟩
  obtain ⟨v, hv⟩ := hBound
  have hSame (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property u = areaDensityBoundary ω.val ω.property v.val := by
    rw [hU ω, torusPolyhedralBoundary_apply v ω, hv]
  obtain ⟨k, hk, _⟩ := exists_integerConstant_of_same_areaDensityBoundary hu
    (ae_integer_of_mem_torusPolyhedralDensities v.property) hSame
  rw [sub_eq_iff_eq_add.mp hk]
  exact add_mem (torusPolyhedralDensities_const_int k) v.property

/-- An integer density filling the difference of two polyhedral chains
bounds their ambient flat distance by its integrable norm. -/
theorem dist_polyhedralModTwo_le_norm_of_integer_density (P Q : torusPolyhedralOneChains basis)
    (u : Lp ℝ 1 (latticeArea basis)) (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval P.val ω.val -
        vectorMeasureOneFormEval Q.val ω.val) :
    letI := torusAmbientPolyhedralFlatGroup basis
    dist (torusPolyhedralOneChainModTwo basis P) (torusPolyhedralOneChainModTwo basis Q) ≤ ‖u‖ := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  have hSub (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval (P - Q).val ω.val := by
    rw [hU ω]
    exact (vectorMeasureOneFormEval_sub P.val Q.val ω.val).symm
  let v : torusPolyhedralDensities basis := ⟨u, mem_torusPolyhedralDensities_of_areaDensityBoundary u hu (P - Q) hSub⟩
  have hV : torusPolyhedralBoundary basis v = P - Q := by
    apply Subtype.ext
    apply torusVectorMeasure_ext_of_smooth_tests
    intro ω hω
    rw [← torusPolyhedralBoundary_apply v ⟨ω, hω⟩]
    exact hSub ⟨ω, hω⟩
  rw [dist_eq_norm, ← map_sub]
  change sInf (torusPolyhedralOneChainFlatCosts (torusPolyhedralOneChainModTwo basis (P - Q))) ≤ ‖u‖
  refine csInf_le ⟨0, ?_⟩ ⟨0, v, ?_, ?_⟩
  · rintro _ ⟨U, a, _, rfl⟩
    exact add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  · rw [zero_add, hV]
  · change ‖u‖ = (0 : VectorMeasure (Torus basis) Plane).variation.real univ + ‖u‖
    simp

end MinMax.FlatTorus
