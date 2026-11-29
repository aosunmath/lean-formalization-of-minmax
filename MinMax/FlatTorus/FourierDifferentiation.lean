import MinMax.FlatTorus.TorusFourierApproximation

/-!
# Differentiation of finite torus Fourier polynomials

A directional derivative multiplies the lattice character by a constant.
Thus directional derivatives of a finite Fourier polynomial remain in
the same frequency polygon.
-/

namespace MinMax.FlatTorus

open Set

variable {basis : LatticeBasis}

private theorem testDerivative_torusCharacter (z : lattice basis) (x : Torus basis) (v : Plane) :
    testDerivative (torusCharacter basis z : Torus basis → ℂ) x v =
      ((↑(2 * Real.pi * detInBasis basis z v) : ℂ) * Complex.I) * torusCharacter basis z x := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [testDerivative_coe]
  simp_rw [torusCharacter_coe]
  let D := (2 * Real.pi) • (detInBasis basis z).toContinuousLinearMap
  have hD : HasFDerivAt (fun y : Plane => (↑(2 * Real.pi * detInBasis basis z y) : ℂ))
      (Complex.ofRealCLM.comp D) p := by
    exact Complex.ofRealCLM.hasFDerivAt.comp p D.hasFDerivAt
  have h := (hD.mul_const Complex.I).cexp.fderiv
  rw [h]
  have he : (Complex.ofRealCLM.comp D) v = (↑(2 * Real.pi * detInBasis basis z v) : ℂ) := rfl
  rw [smul_apply, smul_apply, he, smul_eq_mul, smul_eq_mul]
  ring

private theorem testDerivative_complex_smul {f : Torus basis → ℂ}
    (hf : ContDiff ℝ 1 (fun y : Plane => f (y : Torus basis))) (c : ℂ) (x : Torus basis) :
    testDerivative (c • f) x = c • testDerivative f x := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [testDerivative_coe]
  exact ((hasFDerivAt_testDerivative hf p).const_smul c).fderiv

private theorem testDerivative_zero (x : Torus basis) :
    testDerivative (0 : Torus basis → ℂ) x = 0 := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [testDerivative_coe]
  exact congrFun (fderiv_const (𝕜 := ℝ) (E := Plane) (0 : ℂ)) p

/-- Complex Fourier spaces are closed under every directional derivative. -/
theorem LatticePolygon.testDerivative_mem_fourierSpace (P : LatticePolygon basis)
    {f : Torus basis → ℂ} (hf : f ∈ P.fourierSpace) (v : Plane) :
    (fun x => testDerivative f x v) ∈ P.fourierSpace := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨z, rfl⟩ := hf
    simp only [testDerivative_torusCharacter]
    exact P.fourierSpace.smul_mem _ (Submodule.subset_span ⟨z, rfl⟩)
  | zero =>
    simp only [testDerivative_zero, zero_apply]
    exact P.fourierSpace.zero_mem
  | add f g hf hg hF hG =>
    simp only [testDerivative_add (P.contDiff_of_mem_fourierSpace hf) (P.contDiff_of_mem_fourierSpace hg),
      add_apply]
    exact P.fourierSpace.add_mem hF hG
  | smul c f hf hF =>
    simp only [testDerivative_complex_smul (P.contDiff_of_mem_fourierSpace hf),
      smul_apply]
    exact P.fourierSpace.smul_mem _ hF

/-- A real Fourier polynomial has a smooth periodic lift. -/
theorem LatticePolygon.contDiff_continuousRealFourierSpace_order (P : LatticePolygon basis) {n : WithTop ENat}
    (f : P.continuousRealFourierSpace) :
    ContDiff ℝ n (fun x : Plane => f.val (x : Torus basis)) := by
  have hF := (P.mem_continuousRealFourierSpace_iff f.val).mp f.property
  have h := Complex.reCLM.contDiff.comp (P.contDiff_of_mem_fourierSpace_order (n := n) hF)
  change ContDiff ℝ n (fun x : Plane => ((f.val (x : Torus basis) : ℂ)).re) at h
  simpa only [Complex.ofReal_re] using h

theorem LatticePolygon.contDiff_continuousRealFourierSpace (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) :
    ContDiff ℝ 1 (fun x : Plane => f.val (x : Torus basis)) :=
  P.contDiff_continuousRealFourierSpace_order f

/-- A level is regular when its defining derivative is nonzero at each point of the level. -/
def IsRegularFourierLevel {P : LatticePolygon basis} (f : P.continuousRealFourierSpace) (s : ℝ) : Prop :=
  ∀ q, f.val q = s → testDerivative f.val q ≠ 0

private theorem testDerivative_ofReal (f : C(Torus basis, ℝ))
    (hf : ContDiff ℝ 1 (fun y : Plane => f (y : Torus basis))) (x : Torus basis) (v : Plane) :
    testDerivative (fun q => (f q : ℂ)) x v = (testDerivative f x v : ℂ) := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [testDerivative_coe]
  exact congrArg (fun L : Plane →L[ℝ] ℂ => L v)
    (Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_testDerivative hf p)).fderiv

/-- A directional derivative of a real Fourier polynomial remains in the same space. -/
noncomputable def LatticePolygon.fourierDirectionalDerivative (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (v : Plane) : P.continuousRealFourierSpace := by
  have hf := P.contDiff_continuousRealFourierSpace f
  let g : C(Torus basis, ℝ) := ⟨fun x => testDerivative f.val x v,
    (continuous_testDerivative hf).clm_apply continuous_const⟩
  refine ⟨g, (P.mem_continuousRealFourierSpace_iff g).mpr ?_⟩
  have hf' := (P.mem_continuousRealFourierSpace_iff f.val).mp f.property
  have hc := P.testDerivative_mem_fourierSpace hf' v
  exact (show (fun x => (g x : ℂ)) = (fun x => testDerivative (fun q => (f.val q : ℂ)) x v) from
    funext fun x => (testDerivative_ofReal f.val hf x v).symm) ▸ hc

@[simp] theorem LatticePolygon.fourierDirectionalDerivative_apply (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (v : Plane) (x : Torus basis) :
    (P.fourierDirectionalDerivative f v).val x = testDerivative f.val x v := rfl

end MinMax.FlatTorus
