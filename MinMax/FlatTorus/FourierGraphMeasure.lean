import MinMax.FlatTorus.FourierGraphBoundary
import MinMax.FlatTorus.LocalSignedMeasure
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The boundary measures on regular nodal graphs

The local Green formula for supported one-forms determines each signed
coordinate of the boundary measure. The resulting measure is the weighted
pushforward of the graph velocity on the parameter interval.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped NNReal

variable {basis : LatticeBasis}

private noncomputable def coordinateOneForm (i : Fin 2) :
    C(Torus basis, ℝ) →L[ℝ] ContinuousOneForm basis :=
  ContinuousLinearMap.compLeftContinuous ℝ (Torus basis)
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i))

private theorem coordinateOneForm_apply (i : Fin 2) (φ : C(Torus basis, ℝ))
    (x : Torus basis) (w : Plane) : coordinateOneForm i φ x w = φ x * w i := rfl

private theorem tsupport_coordinateOneForm_subset (i : Fin 2) (φ : C(Torus basis, ℝ)) :
    tsupport (fun x => coordinateOneForm i φ x) ⊆ tsupport (fun x => φ x) := by
  apply closure_mono
  intro x hx
  change φ x ≠ 0
  intro hzero
  apply hx
  change coordinateOneForm i φ x = 0
  ext w
  simp [coordinateOneForm_apply, hzero]

private theorem contDiff_coordinateOneForm (i : Fin 2) (φ : C(Torus basis, ℝ))
    (hφ : φ ∈ differentiableTestAlgebra basis) :
    ContDiff ℝ 1 (fun y : Plane => coordinateOneForm i φ (y : Torus basis)) := by
  have hφ' : ContDiff ℝ 1 (fun y : Plane => φ (y : Torus basis)) := hφ
  exact hφ'.smul contDiff_const

private theorem formComponent_coordinateOneForm (i j : Fin 2) (φ : C(Torus basis, ℝ)) :
    formComponent j (coordinateOneForm i φ) = if j = i then φ else 0 := by
  ext x
  change coordinateOneForm i φ x (coordinateVector j) = _
  rw [coordinateOneForm_apply]
  fin_cases i <;> fin_cases j <;> simp [coordinateVector]

/-- The (i)-th signed coordinate of the Fourier boundary measure. -/
noncomputable def LatticePolygon.fourierBoundaryCoordinateMeasure (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (i : Fin 2) : SignedMeasure (Torus basis) :=
  signedRiesz ((P.fourierBoundaryCurrent f).comp (coordinateOneForm i))

/-- The signed coordinate measures recover the boundary on every continuous one-form. -/
theorem LatticePolygon.fourierBoundaryCurrent_eq_coordinateIntegrals (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (ω : ContinuousOneForm basis) :
    P.fourierBoundaryCurrent f ω =
      ∑ i : Fin 2, ∫ᵛ x, formComponent i ω x ∂<•(P.fourierBoundaryCoordinateMeasure f i) := by
  have hForm : ω = coordinateOneForm 0 (formComponent 0 ω) + coordinateOneForm 1 (formComponent 1 ω) := by
    ext x w
    have hw : w = w 0 • coordinateVector 0 + w 1 • coordinateVector 1 := by
      ext i
      fin_cases i <;> simp [coordinateVector, PiLp.smul_apply, PiLp.add_apply]
    change ω x w = coordinateOneForm 0 (formComponent 0 ω) x w + coordinateOneForm 1 (formComponent 1 ω) x w
    simp only [coordinateOneForm_apply]
    conv_lhs => rw [hw]
    change ω x (w 0 • coordinateVector 0 + w 1 • coordinateVector 1) =
      ω x (coordinateVector 0) * w 0 + ω x (coordinateVector 1) * w 1
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  rw [Fin.sum_univ_two, LatticePolygon.fourierBoundaryCoordinateMeasure,
    LatticePolygon.fourierBoundaryCoordinateMeasure, integral_signedRiesz, integral_signedRiesz]
  change P.fourierBoundaryCurrent f ω =
    P.fourierBoundaryCurrent f (coordinateOneForm 0 (formComponent 0 ω)) +
      P.fourierBoundaryCurrent f (coordinateOneForm 1 (formComponent 1 ω))
  rw [← map_add, ← hForm]

private noncomputable def boundaryRotation : Plane →L[ℝ] Plane :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (coordinateVector 1) -
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight (coordinateVector 0)

private theorem boundaryRotation_eq (w : Plane) : boundaryRotation w = -clockwiseQuarterTurn w := by
  ext i
  fin_cases i <;> simp [boundaryRotation, coordinateVector, clockwiseQuarterTurn, PiLp.smul_apply, PiLp.sub_apply]

/-- The plane-valued measure of the Fourier boundary in the flat tangent trivialization. -/
noncomputable def LatticePolygon.fourierBoundaryVectorMeasure (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) : VectorMeasure (Torus basis) Plane :=
  VectorMeasure.mapRangeL boundaryRotation (P.fourierGradientMeasure f)

private theorem mapRangeL_withDensityᵥ {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure X} {g : X → E} (D : E →L[ℝ] F) (hg : Integrable g μ) :
    VectorMeasure.mapRangeL D (μ.withDensityᵥ g) = μ.withDensityᵥ (fun x => D (g x)) := by
  ext s hs
  change D (μ.withDensityᵥ g s) = μ.withDensityᵥ (fun x => D (g x)) s
  rw [withDensityᵥ_apply hg hs, withDensityᵥ_apply (D.integrable_comp hg) hs,
    D.integral_comp_comm hg.integrableOn]

/-- The variation of the oriented boundary measure is the Fourier perimeter measure. -/
theorem LatticePolygon.variation_fourierBoundaryVectorMeasure (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) :
    (P.fourierBoundaryVectorMeasure f).variation = P.fourierPerimeterMeasure f := by
  obtain ⟨N, hN, hn, hmeasure⟩ := P.exists_fourierGradientMeasure_eq_withDensity_perimeter f
  have hInt : Integrable N (P.fourierPerimeterMeasure f) :=
    Integrable.of_bound hN.aestronglyMeasurable 1 (.of_forall fun x => (hn x).le)
  rw [LatticePolygon.fourierBoundaryVectorMeasure, hmeasure, mapRangeL_withDensityᵥ boundaryRotation hInt,
    Measure.variation_withDensityᵥ (boundaryRotation.integrable_comp hInt)]
  have hpoint (x : Torus basis) : ‖boundaryRotation (N x)‖ₑ = 1 := by
    have hw : ‖boundaryRotation (N x)‖ = 1 := by
      rw [boundaryRotation_eq, norm_neg, LatticePolygon.norm_clockwiseQuarterTurn, hn]
    rw [← ofReal_norm, hw, ENNReal.ofReal_one]
  simp [hpoint]

theorem LatticePolygon.fourierBoundaryCoordinateMeasure_apply (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (i : Fin 2) {s : Set (Torus basis)} (hs : MeasurableSet s) :
    P.fourierBoundaryCoordinateMeasure f i s = P.fourierBoundaryVectorMeasure f s i := by
  have hsign (k : Fin 2) : P.fourierSignedDerivative f (coordinateVector k) s =
      P.fourierGradientMeasure f s k := by
    have h := P.inner_fourierGradientMeasure f (coordinateVector k) hs
    simpa [coordinateVector, EuclideanSpace.inner_single_left] using h.symm
  have h0 : P.fourierBoundaryCoordinateMeasure f 0 = -P.fourierSignedDerivative f (coordinateVector 1) := by
    apply signedMeasure_eq_of_integral_eq
    intro φ
    rw [LatticePolygon.fourierBoundaryCoordinateMeasure, integral_signedRiesz, VectorMeasure.integral_neg_vectorMeasure]
    change P.fourierBoundaryCurrent f (coordinateOneForm 0 φ) = _
    simp [LatticePolygon.fourierBoundaryCurrent, formComponent_coordinateOneForm,
      LatticePolygon.fourierSignedDerivative]
    exact (integral_signedRiesz (P.fourierDerivative f (coordinateVector 1)) φ).symm
  have h1 : P.fourierBoundaryCoordinateMeasure f 1 = P.fourierSignedDerivative f (coordinateVector 0) := by
    apply signedMeasure_eq_of_integral_eq
    intro φ
    rw [LatticePolygon.fourierBoundaryCoordinateMeasure, integral_signedRiesz]
    change P.fourierBoundaryCurrent f (coordinateOneForm 1 φ) = _
    simp [LatticePolygon.fourierBoundaryCurrent, formComponent_coordinateOneForm,
      LatticePolygon.fourierSignedDerivative]
    exact (integral_signedRiesz (P.fourierDerivative f (coordinateVector 0)) φ).symm
  change P.fourierBoundaryCoordinateMeasure f i s = (boundaryRotation (P.fourierGradientMeasure f s)) i
  rw [boundaryRotation_eq]
  fin_cases i <;> simp [h0, h1, hsign, clockwiseQuarterTurn]

/-- The graph velocity in the flat tangent coordinates. -/
noncomputable def latticeGraphVelocity (basis : LatticeBasis) (swapAxes : Bool)
    (g : ℝ → ℝ) (a : ℝ) : Plane := latticePlaneLift basis swapAxes (1, deriv g a)

theorem continuousOn_latticeGraphVelocity (basis : LatticeBasis) (swapAxes : Bool)
    {g : ℝ → ℝ} {s : Set ℝ} (hg : ∀ a ∈ s, ContDiffAt ℝ 2 g a) :
    ContinuousOn (latticeGraphVelocity basis swapAxes g) s := by
  apply continuousOn_of_forall_continuousAt
  intro a ha
  have hd : ContinuousAt (deriv g) a := ((hg a ha).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  exact (latticePlaneLift basis swapAxes).continuous.continuousAt.comp (continuousAt_const.prodMk hd)

private theorem measurable_latticeGraphVelocity (basis : LatticeBasis) (swapAxes : Bool) (g : ℝ → ℝ) :
    Measurable (latticeGraphVelocity basis swapAxes g) :=
  (latticePlaneLift basis swapAxes).continuous.measurable.comp
    (measurable_const.prodMk (measurable_deriv g))

/-- The (i)-th signed graph measure with its oriented integer multiplicity. -/
noncomputable def latticeGraphCoordinateMeasure (basis : LatticeBasis) (swapAxes : Bool)
    (g : ℝ → ℝ) (u v : ℝ) (m : ℤ) (i : Fin 2) : SignedMeasure (Torus basis) :=
  ((volume.restrict (Icc u v)).withDensityᵥ
    (fun a => (m : ℝ) * latticeGraphVelocity basis swapAxes g a i)).map
      (fun a => latticeGraphChart basis swapAxes g (a, 0))

/-- The oriented graph measure is the pushforward of its weighted velocity. -/
noncomputable def latticeGraphVectorMeasure (basis : LatticeBasis) (swapAxes : Bool)
    (g : ℝ → ℝ) (u v : ℝ) (m : ℤ) : VectorMeasure (Torus basis) Plane :=
  ((volume.restrict (Icc u v)).withDensityᵥ
    (fun a => (m : ℝ) • latticeGraphVelocity basis swapAxes g a)).map
      (fun a => latticeGraphChart basis swapAxes g (a, 0))

private theorem apply_latticeGraphCoordinateMeasure (basis : LatticeBasis) (swapAxes : Bool)
    {g : ℝ → ℝ} (hgm : Measurable g) {u v : ℝ} (hg : ∀ a ∈ Icc u v, ContDiffAt ℝ 2 g a)
    (m : ℤ) (i : Fin 2) {s : Set (Torus basis)} (hs : MeasurableSet s) :
    latticeGraphCoordinateMeasure basis swapAxes g u v m i s =
      latticeGraphVectorMeasure basis swapAxes g u v m s i := by
  let γ (a : ℝ) := latticeGraphChart basis swapAxes g (a, 0)
  let w (a : ℝ) := (m : ℝ) • latticeGraphVelocity basis swapAxes g a
  let wᵢ (a : ℝ) := (m : ℝ) * latticeGraphVelocity basis swapAxes g a i
  let μ : Measure ℝ := volume.restrict (Icc u v)
  have hγ : Measurable γ :=
    (measurable_latticeGraphChart basis swapAxes hgm).comp (measurable_id.prodMk measurable_const)
  have hw : ContinuousOn w (Icc u v) :=
    (continuousOn_latticeGraphVelocity basis swapAxes hg).const_smul (m : ℝ)
  have hInt : Integrable w μ := hw.integrableOn_compact isCompact_Icc
  let pr : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have hIntᵢ : Integrable wᵢ μ := by
    simpa only [pr, Function.comp_apply, PiLp.proj_apply, wᵢ, w, PiLp.smul_apply, smul_eq_mul] using
      pr.integrable_comp hInt
  change (μ.withDensityᵥ wᵢ).map γ s = (μ.withDensityᵥ w).map γ s i
  rw [VectorMeasure.map_apply _ hγ hs, VectorMeasure.map_apply _ hγ hs,
    withDensityᵥ_apply hIntᵢ (hγ hs), withDensityᵥ_apply hInt (hγ hs)]
  exact pr.integral_comp_comm hInt.integrableOn

private theorem integral_latticeGraphCoordinateMeasure_of_bounded (basis : LatticeBasis) (swapAxes : Bool)
    {g : ℝ → ℝ} (hgm : Measurable g) {u v : ℝ}
    (hg : ∀ a ∈ Icc u v, ContDiffAt ℝ 2 g a) (m : ℤ) (i : Fin 2)
    {φ : Torus basis → ℝ} (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ᵛ x, φ x ∂<•latticeGraphCoordinateMeasure basis swapAxes g u v m i) =
      ∫ a in Icc u v, φ (latticeGraphChart basis swapAxes g (a, 0)) *
        ((m : ℝ) * latticeGraphVelocity basis swapAxes g a i) := by
  let γ (a : ℝ) := latticeGraphChart basis swapAxes g (a, 0)
  let w (a : ℝ) := latticeGraphVelocity basis swapAxes g a i
  let G (a : ℝ) := (m : ℝ) * w a
  let μ : Measure ℝ := volume.restrict (Icc u v)
  have hγ : Measurable γ :=
    (measurable_latticeGraphChart basis swapAxes hgm).comp (measurable_id.prodMk measurable_const)
  let pr : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have hGm : Measurable G := measurable_const.mul
    (pr.continuous.measurable.comp (measurable_latticeGraphVelocity basis swapAxes g))
  have hGint : Integrable G μ := by
    apply ContinuousOn.integrableOn_compact (K := Icc u v) (μ := volume) isCompact_Icc
    exact continuousOn_const.mul (pr.continuous.comp_continuousOn
      (continuousOn_latticeGraphVelocity basis swapAxes hg))
  have hφγ : Measurable (fun a => φ (γ a)) := hφ.comp hγ
  have hφint : (μ.withDensityᵥ G).Integrable (fun a => φ (γ a)) := by
    change Integrable (fun a => φ (γ a)) (μ.withDensityᵥ G).variation
    rw [Measure.variation_withDensityᵥ hGint]
    let _ : IsFiniteMeasure (μ.withDensity fun a => ‖G a‖ₑ) := isFiniteMeasure_withDensity hGint.2.ne
    exact Integrable.of_bound hφγ.aestronglyMeasurable C (.of_forall fun a => hbound (γ a))
  change (∫ᵛ x, φ x ∂<•(μ.withDensityᵥ G).map γ) = _
  rw [VectorMeasure.integral_map hγ hφ.aestronglyMeasurable hφint,
    LatticePolygon.integral_signedDensity_of_bounded_measurable hGint hGm hφγ (fun a => hbound (γ a))]

private theorem integral_latticeGraphCoordinateMeasure (basis : LatticeBasis) (swapAxes : Bool)
    {g : ℝ → ℝ} (hgm : Measurable g) {u v : ℝ} (huv : u ≤ v)
    (hg : ∀ a ∈ Icc u v, ContDiffAt ℝ 2 g a) (m : ℤ) (i : Fin 2) (φ : C(Torus basis, ℝ)) :
    (∫ᵛ x, φ x ∂<•latticeGraphCoordinateMeasure basis swapAxes g u v m i) =
      (m : ℝ) * ∫ a in u..v,
        φ (latticeGraphChart basis swapAxes g (a, 0)) * latticePlaneLift basis swapAxes (1, deriv g a) i := by
  rw [integral_latticeGraphCoordinateMeasure_of_bounded basis swapAxes hgm hg m i
      φ.continuous.measurable φ.norm_coe_le_norm,
    intervalIntegral.integral_of_le huv, setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  change φ (latticeGraphChart basis swapAxes g (x, 0)) * ((m : ℝ) * latticeGraphVelocity basis swapAxes g x i) = _
  unfold latticeGraphVelocity
  ring

/-- On a regular graph neighborhood, the coordinate measures are the
restrictions of the signed pushforwards of the graph velocity. -/
theorem LatticePolygon.fourierBoundaryCoordinateMeasure_locally_graphMeasure_off_finite
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) (hf : f ≠ 0) :
    ∃ bad : Set (Torus basis), bad.Finite ∧ P.fourierPerimeterMeasure f bad = 0 ∧
      ∀ x ∉ bad, f.val x = 0 →
        ∃ (swapAxes : Bool) (g : ℝ → ℝ) (u v t : ℝ) (m : ℤ),
          u < v ∧ 0 < t ∧ Measurable g ∧ (-1 ≤ m ∧ m ≤ 1) ∧
          (∀ a ∈ Icc u v, ContDiffAt ℝ 2 g a) ∧
          InjOn (latticeGraphChart basis swapAxes g) (Icc (u, -t) (v, t)) ∧
          (∀ a ∈ Icc u v, f.val (latticeGraphChart basis swapAxes g (a, 0)) = 0) ∧
          IsOpen (latticeGraphChart basis swapAxes g '' (Ioo u v ×ˢ Ioo (-t) t)) ∧
          x ∈ latticeGraphChart basis swapAxes g '' (Ioo u v ×ˢ Ioo (-t) t) ∧
          ∀ i : Fin 2, (P.fourierBoundaryCoordinateMeasure f i).restrict
              (latticeGraphChart basis swapAxes g '' (Ioo u v ×ˢ Ioo (-t) t)) =
            (latticeGraphCoordinateMeasure basis swapAxes g u v m i).restrict
              (latticeGraphChart basis swapAxes g '' (Ioo u v ×ˢ Ioo (-t) t)) := by
  obtain ⟨bad, hbad, hμ, hlocal⟩ := P.fourierBoundaryCurrent_locally_graphIntegral_off_finite f hf
  refine ⟨bad, hbad, hμ, fun x hx hz => ?_⟩
  obtain ⟨swapAxes, g, u, v, t, m, huv, ht, hgm, hm, hg, hInj, hNodal, hOpen, hxU, hformula⟩ := hlocal x hx hz
  refine ⟨swapAxes, g, u, v, t, m, huv, ht, hgm, hm, hg, hInj, hNodal, hOpen, hxU, fun i => ?_⟩
  apply signedMeasure_restrict_eq_of_differentiableTests hOpen
  intro φ hφ hsupp
  rw [LatticePolygon.fourierBoundaryCoordinateMeasure, integral_signedRiesz,
    integral_latticeGraphCoordinateMeasure basis swapAxes hgm huv.le hg m i φ]
  change P.fourierBoundaryCurrent f (coordinateOneForm i φ) = _
  rw [hformula (coordinateOneForm i φ) (contDiff_coordinateOneForm i φ hφ)
    ((tsupport_coordinateOneForm_subset i φ).trans hsupp)]
  simp only [coordinateOneForm_apply]

/-- An embedded graph together with its open neighborhood and orientation. -/
structure LatticeGraphPatch (basis : LatticeBasis) where
  swapAxes : Bool
  graph : ℝ → ℝ
  left : ℝ
  right : ℝ
  radius : ℝ
  multiplicity : ℤ
  left_lt_right : left < right
  radius_pos : 0 < radius
  measurable_graph : Measurable graph
  multiplicity_bound : -1 ≤ multiplicity ∧ multiplicity ≤ 1
  contDiffAt_graph : ∀ a ∈ Icc left right, ContDiffAt ℝ 2 graph a
  injective_on_box : InjOn (latticeGraphChart basis swapAxes graph) (Icc (left, -radius) (right, radius))
  isOpen_image : IsOpen (latticeGraphChart basis swapAxes graph '' (Ioo left right ×ˢ Ioo (-radius) radius))

namespace LatticeGraphPatch

/-- The open neighborhood of the graph. -/
noncomputable def neighborhood (p : LatticeGraphPatch basis) : Set (Torus basis) :=
  latticeGraphChart basis p.swapAxes p.graph '' (Ioo p.left p.right ×ˢ Ioo (-p.radius) p.radius)

/-- The zero-height curve of the graph patch. -/
noncomputable def curve (p : LatticeGraphPatch basis) (a : ℝ) : Torus basis :=
  latticeGraphChart basis p.swapAxes p.graph (a, 0)

/-- The lift of the graph to the Euclidean covering plane. -/
noncomputable def lift (p : LatticeGraphPatch basis) (a : ℝ) : Plane :=
  latticePlaneLift basis p.swapAxes (a, p.graph a)

@[simp] theorem coe_lift (p : LatticeGraphPatch basis) (a : ℝ) : (p.lift a : Torus basis) = p.curve a := by
  simp [lift, curve, latticeGraphChart]

theorem hasDerivAt_lift (p : LatticeGraphPatch basis) {a : ℝ} (ha : a ∈ Icc p.left p.right) :
    HasDerivAt p.lift (latticeGraphVelocity basis p.swapAxes p.graph a) a :=
  (latticePlaneLift basis p.swapAxes).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id' a).prodMk ((p.contDiffAt_graph a ha).differentiableAt (by norm_num)).hasDerivAt)

theorem exists_lipschitzOnWith_curve (p : LatticeGraphPatch basis) :
    ∃ K : ℝ≥0, LipschitzOnWith K p.curve (Icc p.left p.right) := by
  let w := latticeGraphVelocity basis p.swapAxes p.graph
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_latticeGraphVelocity basis p.swapAxes p.contDiffAt_graph)
  have hLip : LipschitzOnWith C.toNNReal p.lift (Icc p.left p.right) := by
    apply (convex_Icc p.left p.right).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := w) (fun a ha => (p.hasDerivAt_lift ha).hasDerivWithinAt)
    intro a ha
    change ((‖w a‖₊ : ℝ≥0) : ℝ) ≤ (C.toNNReal : ℝ)
    exact (hC a ha).trans (Real.le_coe_toNNReal _)
  have heq : ((lattice basis).toAddSubgroup.normedMk : Plane → Torus basis) ∘ p.lift = p.curve :=
    funext p.coe_lift
  rw [← heq]
  exact ⟨_, (lattice basis).toAddSubgroup.normedMk.lipschitz.comp_lipschitzOnWith hLip⟩

/-- The oriented vector measure induced by the graph. -/
noncomputable def vectorMeasure (p : LatticeGraphPatch basis) : VectorMeasure (Torus basis) Plane :=
  latticeGraphVectorMeasure basis p.swapAxes p.graph p.left p.right p.multiplicity

noncomputable def coordinateMeasure (p : LatticeGraphPatch basis) (i : Fin 2) : SignedMeasure (Torus basis) :=
  latticeGraphCoordinateMeasure basis p.swapAxes p.graph p.left p.right p.multiplicity i

theorem coordinateMeasure_apply (p : LatticeGraphPatch basis) (i : Fin 2)
    {s : Set (Torus basis)} (hs : MeasurableSet s) : p.coordinateMeasure i s = p.vectorMeasure s i :=
  apply_latticeGraphCoordinateMeasure basis p.swapAxes p.measurable_graph p.contDiffAt_graph p.multiplicity i hs

theorem measurable_curve (p : LatticeGraphPatch basis) : Measurable p.curve :=
  (measurable_latticeGraphChart basis p.swapAxes p.measurable_graph).comp (measurable_id.prodMk measurable_const)

/-- The parameter restriction of a graph measure gives the corresponding signed line integral. -/
theorem setIntegral_coordinateMeasure (p : LatticeGraphPatch basis) (i : Fin 2)
    {s : Set (Torus basis)} (hs : MeasurableSet s) (φ : C(Torus basis, ℝ)) :
    (∫ᵛ x in s, φ x ∂<•p.coordinateMeasure i) =
      ∫ a in p.curve ⁻¹' s ∩ Icc p.left p.right,
        φ (p.curve a) * ((p.multiplicity : ℝ) * latticeGraphVelocity basis p.swapAxes p.graph a i) := by
  have hbound (x : Torus basis) : ‖s.indicator (fun y => φ y) x‖ ≤ ‖φ‖ := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact φ.norm_coe_le_norm x
    · simp [indicator_of_notMem hx]
  rw [← VectorMeasure.integral_indicator hs, coordinateMeasure,
    integral_latticeGraphCoordinateMeasure_of_bounded basis p.swapAxes p.measurable_graph p.contDiffAt_graph
      p.multiplicity i (φ.continuous.measurable.indicator hs) hbound,
    ← Measure.restrict_restrict (p.measurable_curve hs), ← integral_indicator (p.measurable_curve hs)]
  apply integral_congr_ae
  filter_upwards with a
  change s.indicator (fun y => φ y) (p.curve a) * _ = _
  by_cases ha : p.curve a ∈ s <;> simp [ha]

/-- The variation of the oriented graph measure is the pushforward of
absolute multiplicity times speed on the parameter interval. -/
theorem variation_vectorMeasure (p : LatticeGraphPatch basis) :
    p.vectorMeasure.variation =
      ((volume.restrict (Icc p.left p.right)).withDensity
        (fun a => ‖(p.multiplicity : ℝ) • latticeGraphVelocity basis p.swapAxes p.graph a‖ₑ)).map p.curve := by
  let I := Icc p.left p.right
  let μ : Measure ℝ := volume.restrict I
  let ν : Measure I := (volume : Measure ℝ).comap Subtype.val
  let w (a : ℝ) := (p.multiplicity : ℝ) • latticeGraphVelocity basis p.swapAxes p.graph a
  let W := μ.withDensityᵥ w
  let W' := ν.withDensityᵥ (fun a : I => w a.val)
  let e (a : I) := p.curve a.val
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hsub := MeasurableEmbedding.subtype_coe (show MeasurableSet I from measurableSet_Icc)
  have hmp : MeasurePreserving (Subtype.val : I → ℝ) ν μ :=
    ⟨hsub.measurable, map_comap_subtype_coe measurableSet_Icc volume⟩
  have hcurve := p.measurable_curve
  have hC : Continuous e := by
    change Continuous (I.domRestrict p.curve)
    apply continuousOn_iff_continuous_domRestrict.mp
    apply continuousOn_of_forall_continuousAt
    intro a ha
    have heq : (QuotientAddGroup.mk : Plane → Torus basis) ∘ p.lift = p.curve := funext p.coe_lift
    rw [← heq]
    exact QuotientAddGroup.continuous_mk.continuousAt.comp (p.hasDerivAt_lift ha).continuousAt
  have hInj : Injective e := by
    intro x y h
    apply Subtype.ext
    have hh := p.injective_on_box
      (x₁ := (x.val, 0)) (x₂ := (y.val, 0))
      ⟨⟨x.property.1, neg_nonpos.mpr p.radius_pos.le⟩, ⟨x.property.2, p.radius_pos.le⟩⟩
      ⟨⟨y.property.1, neg_nonpos.mpr p.radius_pos.le⟩, ⟨y.property.2, p.radius_pos.le⟩⟩ h
    exact congrArg Prod.fst hh
  have hEmb := (hC.isClosedEmbedding hInj).measurableEmbedding
  have hw : ContinuousOn w I :=
    (continuousOn_latticeGraphVelocity basis p.swapAxes p.contDiffAt_graph).const_smul (p.multiplicity : ℝ)
  have hInt : Integrable w μ := hw.integrableOn_compact isCompact_Icc
  have hInt' : Integrable (fun a : I => w a.val) ν := (hmp.integrable_comp_emb hsub).mpr hInt
  have hMapSub : W'.map Subtype.val = W := by
    apply VectorMeasure.ext
    intro A hA
    rw [VectorMeasure.map_apply _ hsub.measurable hA]
    change ν.withDensityᵥ (fun a : I => w a.val) (Subtype.val ⁻¹' A) = μ.withDensityᵥ w A
    rw [withDensityᵥ_apply hInt' (hsub.measurable hA), withDensityᵥ_apply hInt hA]
    exact hmp.setIntegral_preimage_emb hsub w A
  have hMapGraph : p.vectorMeasure = W'.map e := by
    apply VectorMeasure.ext
    intro A hA
    change W.map p.curve A = W'.map e A
    rw [← hMapSub, VectorMeasure.map_apply _ hcurve hA,
      VectorMeasure.map_apply _ hsub.measurable (hcurve hA), VectorMeasure.map_apply _ hEmb.measurable hA]
    rfl
  change p.vectorMeasure.variation = (μ.withDensity fun a => ‖w a‖ₑ).map p.curve
  rw [hMapGraph, hEmb.variation_map]
  change W'.variation.map (p.curve ∘ (Subtype.val : I → ℝ)) = _
  rw [← Measure.map_map hcurve hsub.measurable, ← hsub.variation_map, hMapSub]
  exact congrArg (fun η : Measure ℝ => η.map p.curve) (Measure.variation_withDensityᵥ hInt)

theorem variation_vectorMeasure_apply (p : LatticeGraphPatch basis) {s : Set (Torus basis)} (hs : MeasurableSet s) :
    p.vectorMeasure.variation s = ∫⁻ a in p.curve ⁻¹' s ∩ Icc p.left p.right,
      ‖(p.multiplicity : ℝ) • latticeGraphVelocity basis p.swapAxes p.graph a‖ₑ := by
  have hcurve := p.measurable_curve
  rw [p.variation_vectorMeasure, Measure.map_apply hcurve hs,
    withDensity_apply _ (hcurve hs), Measure.restrict_restrict (hcurve hs)]

/-- A supported graph integral identifies the restriction of the full boundary measure. -/
theorem restrict_fourierBoundaryVectorMeasure_eq_of_current (p : LatticeGraphPatch basis)
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace)
    (hFormula : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun y : Plane => ω (y : Torus basis)) →
      tsupport (fun y => ω y) ⊆ p.neighborhood →
      P.fourierBoundaryCurrent f ω = (p.multiplicity : ℝ) * ∫ a in p.left..p.right,
        ω (p.curve a) (latticeGraphVelocity basis p.swapAxes p.graph a)) :
    (P.fourierBoundaryVectorMeasure f).restrict p.neighborhood = p.vectorMeasure.restrict p.neighborhood := by
  have hOpen : IsOpen p.neighborhood := p.isOpen_image
  have hEq (i : Fin 2) : (P.fourierBoundaryCoordinateMeasure f i).restrict p.neighborhood =
      (p.coordinateMeasure i).restrict p.neighborhood := by
    apply signedMeasure_restrict_eq_of_differentiableTests hOpen
    intro φ hφ hsupp
    rw [LatticePolygon.fourierBoundaryCoordinateMeasure, integral_signedRiesz, coordinateMeasure,
      integral_latticeGraphCoordinateMeasure basis p.swapAxes p.measurable_graph p.left_lt_right.le
        p.contDiffAt_graph p.multiplicity i φ]
    change P.fourierBoundaryCurrent f (coordinateOneForm i φ) = _
    rw [hFormula (coordinateOneForm i φ) (contDiff_coordinateOneForm i φ hφ)
      ((tsupport_coordinateOneForm_subset i φ).trans hsupp)]
    simp only [coordinateOneForm_apply]
    rfl
  have hU := hOpen.measurableSet
  ext s hs i
  rw [VectorMeasure.restrict_apply _ hU hs, VectorMeasure.restrict_apply _ hU hs,
    ← P.fourierBoundaryCoordinateMeasure_apply f i (hs.inter hU)]
  have h := congrArg (fun μ : SignedMeasure (Torus basis) => μ s) (hEq i)
  change (P.fourierBoundaryCoordinateMeasure f i).restrict p.neighborhood s =
    (p.coordinateMeasure i).restrict p.neighborhood s at h
  rw [VectorMeasure.restrict_apply _ hU hs, VectorMeasure.restrict_apply _ hU hs] at h
  exact h.trans (apply_latticeGraphCoordinateMeasure basis p.swapAxes p.measurable_graph p.contDiffAt_graph
    p.multiplicity i (hs.inter hU))

end LatticeGraphPatch

/-- The full oriented boundary measure agrees locally with integer-weighted
curve measure off a finite perimeter-null set. -/
theorem LatticePolygon.fourierBoundaryVectorMeasure_locally_graphMeasure_off_finite
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) (hf : f ≠ 0) :
    ∃ bad : Set (Torus basis), bad.Finite ∧ P.fourierPerimeterMeasure f bad = 0 ∧
      ∀ x ∉ bad, f.val x = 0 → ∃ p : LatticeGraphPatch basis,
        x ∈ p.neighborhood ∧ (∀ a ∈ Icc p.left p.right, f.val (p.curve a) = 0) ∧
        (P.fourierBoundaryVectorMeasure f).restrict p.neighborhood = p.vectorMeasure.restrict p.neighborhood := by
  obtain ⟨bad, hbad, hμ, hlocal⟩ := P.fourierBoundaryCoordinateMeasure_locally_graphMeasure_off_finite f hf
  refine ⟨bad, hbad, hμ, fun x hx hz => ?_⟩
  obtain ⟨sw, g, u, v, t, m, huv, ht, hgm, hm, hg, hInj, hNodal, hOpen, hxU, hformula⟩ := hlocal x hx hz
  let p : LatticeGraphPatch basis := ⟨sw, g, u, v, t, m, huv, ht, hgm, hm, hg, hInj, hOpen⟩
  refine ⟨p, hxU, hNodal, ?_⟩
  have hU : MeasurableSet p.neighborhood := p.isOpen_image.measurableSet
  ext s hs i
  rw [VectorMeasure.restrict_apply _ hU hs, VectorMeasure.restrict_apply _ hU hs,
    ← P.fourierBoundaryCoordinateMeasure_apply f i (hs.inter hU)]
  have hEq := congrArg (fun μ : SignedMeasure (Torus basis) => μ s) (hformula i)
  change (P.fourierBoundaryCoordinateMeasure f i).restrict p.neighborhood s =
    (latticeGraphCoordinateMeasure basis sw g u v m i).restrict p.neighborhood s at hEq
  rw [VectorMeasure.restrict_apply _ hU hs, VectorMeasure.restrict_apply _ hU hs] at hEq
  exact hEq.trans (apply_latticeGraphCoordinateMeasure basis sw hgm hg m i (hs.inter hU))

end MinMax.FlatTorus
