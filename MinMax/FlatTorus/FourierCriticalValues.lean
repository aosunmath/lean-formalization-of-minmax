import MinMax.FlatTorus.FourierDifferentiation
import MinMax.FlatTorus.FourierGraphBoundary
import MinMax.FlatTorus.LoopMeasureEvaluation
import Mathlib.Topology.Compactness.Lindelof

/-!
# Critical values of a real Fourier polynomial

The sum of the two squared coordinate derivatives is a Fourier
polynomial. Its zero set is locally a differentiable graph away from a
finite set. The original function is constant along each such local
graph, giving countably many critical values.
-/

namespace MinMax.FlatTorus

open Filter Function Metric Set Topology

variable {basis : LatticeBasis}

private theorem critical_of_zero_coordinateDerivatives (L : Plane →L[ℝ] ℝ)
    (h₀ : L (coordinateVector 0) = 0) (h₁ : L (coordinateVector 1) = 0) : L = 0 := by
  ext v
  change L v = 0
  rw [oneForm_apply_eq_coordinate_sum, h₀, h₁]
  ring

set_option maxHeartbeats 1250000 in
private theorem local_const_of_criticalGraph
    (f G : C(Torus basis, ℝ)) (hf : ContDiff ℝ 1 (fun p : Plane => f (p : Torus basis)))
    (hCrit : ∀ x, G x = 0 ↔ testDerivative f x = 0)
    {x : Torus basis} (swapAxes : Bool) (s : ℝ) (g : ℝ → ℝ) (hg : ContDiffAt ℝ 2 g s)
    (hPoint : realLatticeCoordinates basis (latticeAxisOrder swapAxes (s, g s)) = x)
    (hNear : ∀ᶠ z in 𝓝 (s, g s),
      G (realLatticeCoordinates basis (latticeAxisOrder swapAxes z)) = 0 ↔ z.2 = g z.1) :
    ∃ U : Set (Torus basis), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, G y = 0 → f y = f x := by
  let q := realLatticeCoordinates basis ∘ latticeAxisOrder swapAxes
  let D := latticePlaneLift basis swapAxes
  let γ (t : ℝ) := D (t, g t)
  let F (t : ℝ) := f (γ t : Torus basis)
  have hL (t : ℝ) : (γ t : Torus basis) = q (t, g t) :=
    latticePlaneLift_coe basis swapAxes (t, g t)
  have hF₀ : F s = f x := congrArg f ((hL s).trans hPoint)
  have hLocalGraph : ∀ᶠ z in 𝓝 (s, g s), G (q z) = 0 ↔ z.2 = g z.1 := hNear
  obtain ⟨O, hO, hOpen, hIn⟩ := _root_.mem_nhds_iff.mp hLocalGraph
  have hC : ContinuousAt (fun t => (t, g t)) s := continuousAt_id.prodMk hg.continuousAt
  have hΓ : ∀ᶠ t in 𝓝 s, (t, g t) ∈ O := hC.eventually (hOpen.mem_nhds hIn)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hΓ.and (hg.eventually (by norm_num)))
  let I := Metric.ball s ε
  have htDeriv (t : ℝ) (ht : t ∈ I) : HasDerivAt F 0 t := by
    have hData := hBall ht
    have hgD : DifferentiableAt ℝ g t := hData.2.differentiableAt (by norm_num)
    have hγD : DifferentiableAt ℝ γ t :=
      D.differentiableAt.comp t (differentiableAt_id.prodMk hgD)
    have hZ : G (γ t : Torus basis) = 0 := by
      rw [hL]
      exact (hO hData.1).mpr rfl
    have hDeriv : fderiv ℝ (fun p : Plane => f (p : Torus basis)) (γ t) = 0 := by
      rw [← testDerivative_coe]
      exact (hCrit (γ t : Torus basis)).mp hZ
    have hF := (hf.differentiable one_ne_zero (γ t)).hasFDerivAt
    rw [hDeriv] at hF
    have h := hF.comp_hasDerivAt t hγD.hasDerivAt
    change HasDerivAt F ((0 : Plane →L[ℝ] ℝ) (deriv γ t)) t at h
    rw [zero_apply] at h
    exact h
  have hConst (t : ℝ) (ht : t ∈ I) : F t = F s :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s ε).isPreconnected
      (fun a ha => (htDeriv a ha).differentiableAt.differentiableWithinAt)
      (fun a ha => (htDeriv a ha).deriv) ht (Metric.mem_ball_self hε)
  have hQ : IsOpenMap q := (isOpenMap_realLatticeCoordinates basis).comp (latticeAxisOrder swapAxes).isOpenMap
  refine ⟨q '' (O ∩ Prod.fst ⁻¹' I), hQ _ (hOpen.inter (Metric.isOpen_ball.preimage continuous_fst)),
    ⟨(s, g s), ⟨hIn, Metric.mem_ball_self hε⟩, hPoint⟩, ?_⟩
  rintro y ⟨z, hz, rfl⟩ hG
  have he : z.2 = g z.1 := (hO hz.1).mp hG
  have hZ' : q z = (γ z.1 : Torus basis) := by
    rw [hL, ← he]
  exact (congrArg f hZ').trans ((hConst z.1 hz.2).trans hF₀)

set_option maxHeartbeats 1400000 in
/-- A real torus Fourier polynomial has countably many critical values. -/
theorem LatticePolygon.countable_criticalValues (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) :
    (f.val '' {x : Torus basis | testDerivative f.val x = 0}).Countable := by
  classical
  let d (i : Fin 2) := P.fourierDirectionalDerivative f (coordinateVector i)
  let G := (d 0).val ^ 2 + (d 1).val ^ 2
  have hG : G ∈ realFourierPolynomialAlgebra basis :=
    (realFourierPolynomialAlgebra basis).add_mem
      ((realFourierPolynomialAlgebra basis).pow_mem (P.mem_realFourierPolynomialAlgebra (d 0)) _)
      ((realFourierPolynomialAlgebra basis).pow_mem (P.mem_realFourierPolynomialAlgebra (d 1)) _)
  have hCrit (x : Torus basis) : G x = 0 ↔ testDerivative f.val x = 0 := by
    change testDerivative f.val x (coordinateVector 0) ^ 2 +
      testDerivative f.val x (coordinateVector 1) ^ 2 = 0 ↔ _
    constructor
    · intro h
      apply critical_of_zero_coordinateDerivatives <;>
        nlinarith only [h, sq_nonneg (testDerivative f.val x (coordinateVector 0)),
          sq_nonneg (testDerivative f.val x (coordinateVector 1))]
    · intro h
      simp [h]
  obtain ⟨Q, hQ⟩ := exists_latticePolygon_of_realFourierPolynomial hG
  let H : Q.continuousRealFourierSpace := ⟨G, hQ⟩
  have hf := P.contDiff_continuousRealFourierSpace f
  by_cases h0 : H = 0
  · have hZero (x : Torus basis) : testDerivative f.val x = 0 := (hCrit x).mp (by
      have h := congrArg (fun a : Q.continuousRealFourierSpace => a.val x) h0
      exact h)
    have hConst (x : Torus basis) : f.val x = f.val 0 := by
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
      have h := is_const_of_fderiv_eq_zero (hf.differentiable one_ne_zero)
        (fun q : Plane => (testDerivative_coe f.val q).symm ▸ hZero (q : Torus basis)) p 0
      exact h
    refine Set.Countable.mono ?_ (countable_singleton (f.val 0))
    rintro _ ⟨x, _, rfl⟩
    exact hConst x
  obtain ⟨bad, hBad, _, hGraph⟩ := Q.fourierRealNodal_localGraphs_realLatticeCoordinates H h0
  let S := {x : Torus basis | G x = 0} \ bad
  have hLocal (x : S) : ∃ U : Set (Torus basis), IsOpen U ∧ x.val ∈ U ∧
      ∀ y ∈ U, G y = 0 → f.val y = f.val x.val := by
    obtain ⟨s, _, _, u, g, hg, _, hx, hNear⟩ := hGraph x.val x.property.2 x.property.1
    exact local_const_of_criticalGraph f.val G hf hCrit s u g hg hx hNear
  choose U hOpen hMem hVal using hLocal
  have hCover : S ⊆ ⋃ x : S, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hMem ⟨x, hx⟩⟩
  obtain ⟨J, hJ, hSub⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hOpen hCover
  have hImage : (f.val '' S).Countable := Set.Countable.mono (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hSub hx)
    exact ⟨i, hi, (hVal i x hxi hx.1).symm⟩) (hJ.image (fun x : S => f.val x.val))
  refine Set.Countable.mono ?_ (hImage.union (hBad.countable.image f.val))
  rintro _ ⟨x, hx, rfl⟩
  by_cases hb : x ∈ bad
  · exact Or.inr (mem_image_of_mem _ hb)
  · exact Or.inl (mem_image_of_mem _ ⟨(hCrit x).mpr hx, hb⟩)

end MinMax.FlatTorus
