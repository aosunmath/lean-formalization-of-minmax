import MinMax.FlatTorus.NodalSets
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# Differentiable tests on flat tori

A differentiable test is specified by its lattice-periodic pullback to the
covering plane. The derivative descends to the torus. Real and imaginary
parts of the characters of the two basis vectors separate points, so tests
with continuously differentiable pullbacks are dense in the uniform norm.
-/

namespace MinMax.FlatTorus

open Set

variable {basis : LatticeBasis}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the periodic pullback, evaluated at a lift of the torus point. -/
noncomputable def testDerivative (ψ : Torus basis → E) (x : Torus basis) : Plane →L[ℝ] E :=
  fderiv ℝ (fun y : Plane => ψ (y : Torus basis))
    (Function.surjInv QuotientAddGroup.mk_surjective x)

@[simp] theorem testDerivative_coe (ψ : Torus basis → E) (x : Plane) :
    testDerivative ψ (x : Torus basis) =
      fderiv ℝ (fun y : Plane => ψ (y : Torus basis)) x := by
  let y := Function.surjInv (QuotientAddGroup.mk_surjective
    (s := (lattice basis).toAddSubgroup)) (x : Torus basis)
  have hy : (y : Torus basis) = (x : Torus basis) :=
    Function.surjInv_eq QuotientAddGroup.mk_surjective _
  have hyx : ((y - x : Plane) : Torus basis) = 0 := by
    rw [QuotientAddGroup.mk_sub, hy, sub_self]
  let F : Plane → E := fun u => ψ (u : Torus basis)
  have hperiod : (fun u => F (u + (y - x))) = F := by
    funext u
    change ψ ((u + (y - x) : Plane) : Torus basis) = ψ (u : Torus basis)
    rw [QuotientAddGroup.mk_add, hyx, add_zero]
  have hshift := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := x) (y - x)
  rw [hperiod, show x + (y - x) = y by abel] at hshift
  exact hshift.symm

theorem continuous_testDerivative {ψ : Torus basis → E}
    (h : ContDiff ℝ 1 (fun y : Plane => ψ (y : Torus basis))) :
    Continuous (testDerivative ψ) := by
  apply (QuotientAddGroup.isQuotientMap_mk (lattice basis).toAddSubgroup).continuous_iff.mpr
  simpa only [Function.comp_def, testDerivative_coe] using h.continuous_fderiv one_ne_zero

theorem hasFDerivAt_testDerivative {ψ : Torus basis → E}
    (h : ContDiff ℝ 1 (fun y : Plane => ψ (y : Torus basis))) (x : Plane) :
    HasFDerivAt (fun y : Plane => ψ (y : Torus basis)) (testDerivative ψ (x : Torus basis)) x := by
  rw [testDerivative_coe]
  exact (h.differentiable one_ne_zero x).hasFDerivAt

theorem testDerivative_add {ψ φ : Torus basis → E}
    (hψ : ContDiff ℝ 1 (fun y : Plane => ψ (y : Torus basis)))
    (hφ : ContDiff ℝ 1 (fun y : Plane => φ (y : Torus basis))) (x : Torus basis) :
    testDerivative (ψ + φ) x = testDerivative ψ x + testDerivative φ x := by
  obtain ⟨y, rfl⟩ : ∃ y : Plane, (y : Torus basis) = x := QuotientAddGroup.mk_surjective x
  rw [testDerivative_coe]
  exact ((hasFDerivAt_testDerivative hψ y).add (hasFDerivAt_testDerivative hφ y)).fderiv

theorem testDerivative_smul {ψ : Torus basis → E}
    (hψ : ContDiff ℝ 1 (fun y : Plane => ψ (y : Torus basis))) (r : ℝ) (x : Torus basis) :
    testDerivative (r • ψ) x = r • testDerivative ψ x := by
  obtain ⟨y, rfl⟩ : ∃ y : Plane, (y : Torus basis) = x := QuotientAddGroup.mk_surjective x
  rw [testDerivative_coe]
  exact ((hasFDerivAt_testDerivative hψ y).const_smul r).fderiv

/-- Real tests whose periodic lifts to the plane are continuously differentiable. -/
def differentiableTestAlgebra (basis : LatticeBasis) : Subalgebra ℝ C(Torus basis, ℝ) where
  carrier := {ψ | ContDiff ℝ 1 (fun y : Plane => ψ (y : Torus basis))}
  mul_mem' {f g} hf hg := by
    change ContDiff ℝ 1 (fun y : Plane => f (y : Torus basis)) at hf
    change ContDiff ℝ 1 (fun y : Plane => g (y : Torus basis)) at hg
    exact hf.mul hg
  one_mem' := by
    change ContDiff ℝ 1 (fun _ : Plane => (1 : ℝ))
    exact contDiff_const
  add_mem' {f g} hf hg := by
    change ContDiff ℝ 1 (fun y : Plane => f (y : Torus basis)) at hf
    change ContDiff ℝ 1 (fun y : Plane => g (y : Torus basis)) at hg
    exact hf.add hg
  zero_mem' := by
    change ContDiff ℝ 1 (fun _ : Plane => (0 : ℝ))
    exact contDiff_const
  algebraMap_mem' r := by
    change ContDiff ℝ 1 (fun _ : Plane => r)
    exact contDiff_const

private theorem contDiff_torusCharacter (z : lattice basis) {n : WithTop ENat} :
    ContDiff ℝ n (fun y : Plane => torusCharacter basis z (y : Torus basis)) := by
  simp only [torusCharacter_coe]
  have hdet := (detInBasis basis z).toContinuousLinearMap.contDiff (n := n)
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hdet)).mul contDiff_const)

theorem LatticePolygon.contDiff_of_mem_fourierSpace_order (P : LatticePolygon basis) {n : WithTop ENat}
    {f : Torus basis → ℂ} (hf : f ∈ P.fourierSpace) :
    ContDiff ℝ n (fun y : Plane => f (y : Torus basis)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨z, rfl⟩ := hf
    exact contDiff_torusCharacter z.val
  | zero => exact contDiff_const
  | add _ _ _ _ hf hg => exact hf.add hg
  | smul _ _ _ hf => exact contDiff_const.smul hf

theorem LatticePolygon.contDiff_of_mem_fourierSpace (P : LatticePolygon basis)
    {f : Torus basis → ℂ} (hf : f ∈ P.fourierSpace) :
    ContDiff ℝ 1 (fun y : Plane => f (y : Torus basis)) :=
  P.contDiff_of_mem_fourierSpace_order hf

private theorem torusPhase_basis_zero (a b : ℝ) :
    torusPhase basis (latticeBasisVector basis 0)
      ((a • basis 0 + b • basis 1 : Plane) : Torus basis) = (b : UnitAddCircle) := by
  rw [torusPhase_coe]
  congr 1
  simp [latticeBasisVector, detInBasis_apply, smul_eq_mul]

private theorem torusPhase_basis_one (a b : ℝ) :
    torusPhase basis (latticeBasisVector basis 1)
      ((a • basis 0 + b • basis 1 : Plane) : Torus basis) = (-a : ℝ) := by
  rw [torusPhase_coe]
  congr 1
  simp [latticeBasisVector, detInBasis_apply, smul_eq_mul]

private theorem latticeCoordinates_real_lifts (s t : ℝ) :
    latticeCoordinates basis ((s : UnitAddCircle), (t : UnitAddCircle)) =
      ((s • basis 0 + t • basis 1 : Plane) : Torus basis) := by
  change latticeLine basis (latticeBasisVector basis 0) (s : UnitAddCircle) +
    latticeLine basis (latticeBasisVector basis 1) (t : UnitAddCircle) = _
  rw [latticeLine_coe, latticeLine_coe, ← QuotientAddGroup.mk_add]
  rfl

@[simp] theorem torusPhase_latticeCoordinates_zero (s t : UnitAddCircle) :
    torusPhase basis (latticeBasisVector basis 0) (latticeCoordinates basis (s, t)) = t := by
  let a : ℝ := AddCircle.equivIco (1 : ℝ) 0 s
  let b : ℝ := AddCircle.equivIco (1 : ℝ) 0 t
  rw [show s = (a : UnitAddCircle) from AddCircle.coe_equivIco.symm,
    show t = (b : UnitAddCircle) from AddCircle.coe_equivIco.symm,
    latticeCoordinates_real_lifts, torusPhase_basis_zero]

@[simp] theorem torusPhase_latticeCoordinates_one (s t : UnitAddCircle) :
    torusPhase basis (latticeBasisVector basis 1) (latticeCoordinates basis (s, t)) = -s := by
  let a : ℝ := AddCircle.equivIco (1 : ℝ) 0 s
  let b : ℝ := AddCircle.equivIco (1 : ℝ) 0 t
  rw [show s = (a : UnitAddCircle) from AddCircle.coe_equivIco.symm,
    show t = (b : UnitAddCircle) from AddCircle.coe_equivIco.symm,
    latticeCoordinates_real_lifts, torusPhase_basis_one, AddCircle.coe_neg]

/-- The characters of the two basis vectors distinguish torus points. -/
theorem eq_of_basisCharacters_eq {x y : Torus basis}
    (h : ∀ i, torusCharacter basis (latticeBasisVector basis i) x =
      torusCharacter basis (latticeBasisVector basis i) y) : x = y := by
  obtain ⟨⟨x₀, x₁⟩, rfl⟩ := latticeCoordinates_surjective basis x
  obtain ⟨⟨y₀, y₁⟩, rfl⟩ := latticeCoordinates_surjective basis y
  have hphase (i : Fin 2) : torusPhase basis (latticeBasisVector basis i)
      (latticeCoordinates basis (x₀, x₁)) =
        torusPhase basis (latticeBasisVector basis i) (latticeCoordinates basis (y₀, y₁)) := by
    apply AddCircle.injective_toCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
    exact Subtype.ext (h i)
  have h₀ := hphase 1
  have h₁ := hphase 0
  simp only [torusPhase_latticeCoordinates_zero, torusPhase_latticeCoordinates_one] at h₀ h₁
  rw [neg_inj.mp h₀, h₁]

/-- Periodic continuously differentiable tests are uniformly dense. -/
theorem dense_differentiableTestAlgebra (basis : LatticeBasis) :
    Dense (differentiableTestAlgebra basis : Set C(Torus basis, ℝ)) := by
  have hsep : (differentiableTestAlgebra basis).SeparatesPoints := by
    intro x y hxy
    by_contra! hall
    apply hxy
    apply eq_of_basisCharacters_eq
    intro i
    let z := latticeBasisVector basis i
    have hz := continuous_torusCharacter basis z
    let re : C(Torus basis, ℝ) := ⟨fun x => (torusCharacter basis z x).re, Complex.continuous_re.comp hz⟩
    let im : C(Torus basis, ℝ) := ⟨fun x => (torusCharacter basis z x).im, Complex.continuous_im.comp hz⟩
    have hre : re ∈ differentiableTestAlgebra basis :=
      Complex.reCLM.contDiff.comp (contDiff_torusCharacter (n := 1) z)
    have him : im ∈ differentiableTestAlgebra basis :=
      Complex.imCLM.contDiff.comp (contDiff_torusCharacter (n := 1) z)
    exact Complex.ext (hall re ⟨re, hre, rfl⟩) (hall im ⟨im, him, rfl⟩)
  apply dense_iff_closure_eq.mpr
  exact congrArg (fun A : Subalgebra ℝ C(Torus basis, ℝ) => (A : Set C(Torus basis, ℝ)))
    (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep)

/-- A compact subset of an open torus set admits a differentiable cutoff
equal to one on the compact subset and supported inside the open set. -/
theorem exists_differentiableCutoff {K U : Set (Torus basis)}
    (hK : IsCompact K) (hU : IsOpen U) (hsub : K ⊆ U) :
    ∃ χ : C(Torus basis, ℝ), χ ∈ differentiableTestAlgebra basis ∧
      tsupport (fun x => χ x) ⊆ U ∧ EqOn χ 1 K ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  have hdisj : Disjoint Uᶜ K := disjoint_left.mpr fun x hx hKx => hx (hsub hKx)
  obtain ⟨φ, hzero, hone, _⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK.isClosed hdisj
  obtain ⟨ψ, hψdist, hψ⟩ := (Metric.dense_iff.mp (dense_differentiableTestAlgebra basis)) φ (1 / 8) (by norm_num)
  have hdist : ‖ψ - φ‖ < 1 / 8 := by simpa only [Metric.mem_ball, dist_eq_norm] using hψdist
  have hpoint (x : Torus basis) : |ψ x - φ x| < 1 / 8 := by
    have h := ((ψ - φ).norm_coe_le_norm x).trans_lt hdist
    simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using h
  let χ : C(Torus basis, ℝ) := ⟨fun x => Real.smoothTransition (2 * (ψ x - 1 / 4)),
    Real.smoothTransition.continuous.comp (continuous_const.mul (ψ.continuous.sub continuous_const))⟩
  refine ⟨χ, ?_, ?_, ?_, fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  · have hψdiff : ContDiff ℝ 1 (fun y : Plane => ψ (y : Torus basis)) := hψ
    exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (hψdiff.sub contDiff_const))
  · have hlevel : tsupport (fun x => χ x) ⊆ {x | (1 / 4 : ℝ) ≤ ψ x} := by
      apply closure_minimal _ (isClosed_le continuous_const ψ.continuous)
      intro x hx
      have hn : Real.smoothTransition (2 * (ψ x - 1 / 4)) ≠ 0 := hx
      change (1 / 4 : ℝ) ≤ ψ x
      by_contra! h
      exact hn (Real.smoothTransition.zero_of_nonpos (by linarith))
    intro x hx
    by_contra hxu
    have hh₀ : φ x = 0 := hzero hxu
    have hh₁ : (1 / 4 : ℝ) ≤ ψ x := hlevel hx
    have hh₂ := (abs_lt.mp (hpoint x)).2
    linarith
  · intro x hx
    change Real.smoothTransition (2 * (ψ x - 1 / 4)) = 1
    have hh₁ : φ x = 1 := hone hx
    have hh₂ := (abs_lt.mp (hpoint x)).1
    exact Real.smoothTransition.one_of_one_le (by linarith)

end MinMax.FlatTorus
