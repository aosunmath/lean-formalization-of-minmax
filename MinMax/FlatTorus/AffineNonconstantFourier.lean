import MinMax.FlatTorus.AffinePerimeterSymmetry
import MinMax.FlatTorus.TorusFinitePerimeterPaths

/-!
# A nonconstant affine-invariant torus Fourier polynomial

Multiplying the affine translates of a Fourier polynomial that vanishes
at the origin produces an invariant polynomial. A finite union of null
zero sets cannot cover the torus.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Every finite affine action admits a nonconstant real invariant Fourier polynomial. -/
theorem exists_nonconstant_invariant_fourier :
    letI := A.torusMulAction
    ∃ (P : LatticePolygon basis) (f : P.continuousRealFourierSpace),
      (∀ t : ℝ, f.val ≠ ContinuousMap.const (Torus basis) t) ∧
      ∀ (g : G) (x : Torus basis), f.val (g • x) = f.val x := by
  classical
  let _ := A.torusMulAction
  let _ := Fintype.ofFinite G
  obtain ⟨Q, p, hp⟩ := exists_nonconstant_torus_fourier basis
  let q := -Q.fourierThreshold p (p.val 0)
  have hq0 : q.val (0 : Torus basis) = 0 := by simp [q, LatticePolygon.fourierThreshold]
  have hq : q ≠ 0 := by
    intro hz
    have h : ContinuousMap.const (Torus basis) (p.val 0) - p.val = 0 := by
      have hv := congrArg Subtype.val (neg_eq_zero.mp hz : Q.fourierThreshold p (p.val 0) = 0)
      exact hv
    exact hp _ (sub_eq_zero.mp h).symm
  let μ := latticeArea basis
  have hNonzero : ∀ᵐ x ∂μ, q.val x ≠ 0 := ae_iff.mpr (by
    simpa only [ne_eq, not_not] using Q.latticeArea_realNodal_eq_zero q hq)
  let T (g : G) : C(Torus basis, ℝ) := q.val.comp (A.smulHomeomorph g : C(Torus basis, Torus basis))
  let F := ∏ g : G, T g
  have hF (x : Torus basis) : F x = ∏ g : G, q.val (g • x) := by
    change (∏ g : G, T g) x = _
    rw [ContinuousMap.prod_apply]
    rfl
  have hInv (g : G) (x : Torus basis) : F (g • x) = F x := by
    simp only [hF, ← mul_smul]
    exact Equiv.prod_comp (Equiv.mulRight g) (fun k : G => q.val (k • x))
  have hAlg : F ∈ realFourierPolynomialAlgebra basis := by
    apply Subalgebra.prod_mem
    intro g _
    exact A.comp_smul_mem_realFourierPolynomialAlgebra g⁻¹ _
      (fun x => by rw [inv_inv]; rfl) (Q.mem_realFourierPolynomialAlgebra q)
  obtain ⟨P, hP⟩ := exists_latticePolygon_of_realFourierPolynomial hAlg
  refine ⟨P, ⟨F, hP⟩, ?_, hInv⟩
  have hAENonzero (g : G) : ∀ᵐ x ∂μ, q.val (g • x) ≠ 0 :=
    (A.measurePreserving_flatArea_torusMulAction g).quasiMeasurePreserving.ae hNonzero
  have hμ : μ ≠ 0 := by
    apply Measure.measure_univ_ne_zero.mp
    rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
    exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
  let : (ae μ).NeBot := ae_neBot.mpr hμ
  obtain ⟨x, hx⟩ := (ae_all_iff.mpr hAENonzero).exists
  have hFx : F x ≠ 0 := by
    rw [hF]
    exact Finset.prod_ne_zero_iff.mpr fun g _ => hx g
  have hF0 : F (0 : Torus basis) = 0 := by
    rw [hF]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by rw [one_smul, hq0])
  intro t ht
  have hAtZero := congrArg (fun k : C(Torus basis, ℝ) => k (0 : Torus basis)) ht
  have hAtX := congrArg (fun k : C(Torus basis, ℝ) => k x) ht
  change F 0 = t at hAtZero
  change F x = t at hAtX
  exact hFx (hAtX.trans (hAtZero.symm.trans hF0))

end MinMax.FlatTorus.AffineTorusAction
