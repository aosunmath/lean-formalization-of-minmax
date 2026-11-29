import MinMax.FlatTorus.FourierCurrent
import MinMax.FlatTorus.FourierNodalCharts
import MinMax.VolumeSpectrum.GraphBoundary

/-!
# Boundary of a Fourier filling in a graph chart

The coordinate change contributes the oriented lattice determinant to the
pulled-back exterior derivative. After the shear flattens the nodal graph,
the signs of the filling on the two sides determine the local oriented jump.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

private noncomputable abbrev planeAxis (i : Fin 2) : Plane := EuclideanSpace.single i 1

/-- The lift of affine lattice coordinates before projecting to the torus. -/
noncomputable def latticePlaneLift (basis : LatticeBasis) (swapAxes : Bool) :
    (ℝ × ℝ) →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (if swapAxes then basis 1 else basis 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (if swapAxes then basis 0 else basis 1)

theorem latticePlaneLift_coe (basis : LatticeBasis) (swapAxes : Bool) (z : ℝ × ℝ) :
    ((latticePlaneLift basis swapAxes z : Plane) : Torus basis) =
      realLatticeCoordinates basis (latticeAxisOrder swapAxes z) := by
  rw [realLatticeCoordinates_eq]
  congr 1
  cases swapAxes <;> simp [latticePlaneLift, latticeAxisOrder, add_comm]

noncomputable def orientedLatticeArea (basis : LatticeBasis) (swapAxes : Bool) : ℝ :=
  if swapAxes then -signedLatticeArea basis else signedLatticeArea basis

private theorem abs_orientedLatticeArea (basis : LatticeBasis) (swapAxes : Bool) :
    |orientedLatticeArea basis swapAxes| = |signedLatticeArea basis| := by
  cases swapAxes <;> simp [orientedLatticeArea]

private theorem plane_eq_axis_expansion (v : Plane) : v = v 0 • planeAxis 0 + v 1 • planeAxis 1 := by
  ext i
  fin_cases i <;> simp [planeAxis, PiLp.add_apply, PiLp.smul_apply]

private theorem alternating_eval_eq_euclideanDet (D : Plane →L[ℝ] Plane →L[ℝ] ℝ) (u v : Plane) :
    D u v - D v u = (u 0 * v 1 - u 1 * v 0) * (D (planeAxis 0) (planeAxis 1) - D (planeAxis 1) (planeAxis 0)) := by
  conv_lhs => rw [plane_eq_axis_expansion u, plane_eq_axis_expansion v]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem exteriorDerivativeCoefficient_eq_zero_off_tsupport {basis : LatticeBasis}
    (ω : ContinuousOneForm basis) {x : Torus basis} (hx : x ∉ tsupport (fun y => ω y)) :
    exteriorDerivativeCoefficient ω x = 0 := by
  obtain ⟨y, rfl⟩ : ∃ y : Plane, (y : Torus basis) = x := QuotientAddGroup.mk_surjective x
  have hzero : (fun z : Plane => ω (z : Torus basis)) =ᶠ[𝓝 y] (fun _ => 0) :=
    (QuotientAddGroup.continuous_mk.continuousAt (x := y)).eventually
      (notMem_tsupport_iff_eventuallyEq.mp hx)
  rw [exteriorDerivativeCoefficient, testDerivative_coe, hzero.fderiv_eq]
  simp

private theorem planeExteriorDerivative_latticeGraphPullback {basis : LatticeBasis}
    (swapAxes : Bool) {g : ℝ → ℝ} (hgm : Measurable g) {z : ℝ × ℝ}
    (hg : ContDiffAt ℝ 2 g z.1) (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun y : Plane => ω (y : Torus basis))) :
    let H := latticePlaneLift basis swapAxes ∘ graphShear g hgm
    let ωLift := fun y : Plane => ω (y : Torus basis)
    planeExteriorDerivative (pulledBackFormComponent H ωLift (1, 0))
      (pulledBackFormComponent H ωLift (0, 1)) z =
      orientedLatticeArea basis swapAxes * exteriorDerivativeCoefficient ω (H z : Torus basis) := by
  let L := latticePlaneLift basis swapAxes
  let H := L ∘ graphShear g hgm
  let ωLift := fun y : Plane => ω (y : Torus basis)
  have hH : ContDiffAt ℝ 2 H z := L.contDiff.contDiffAt.comp z (contDiffAt_graphShear hgm hg)
  have hDH (v : ℝ × ℝ) : fderiv ℝ H z v = L (v.1, v.2 + v.1 * deriv g z.1) := by
    rw [show fderiv ℝ H z = L.comp (fderiv ℝ (graphShear g hgm) z) from
      (L.hasFDerivAt.comp z ((contDiffAt_graphShear hgm hg).differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    change L (fderiv ℝ (graphShear g hgm) z v) = _
    rw [fderiv_graphShear hgm (hg.differentiableAt (by norm_num))]
  change planeExteriorDerivative (pulledBackFormComponent H ωLift (1, 0))
    (pulledBackFormComponent H ωLift (0, 1)) z = _
  rw [planeExteriorDerivative_pulledBackForm hH hω.contDiffAt, hDH, hDH, alternating_eval_eq_euclideanDet]
  have hdet : (L (1, 0 + 1 * deriv g z.1)) 0 * (L (0, 1 + 0 * deriv g z.1)) 1 -
      (L (1, 0 + 1 * deriv g z.1)) 1 * (L (0, 1 + 0 * deriv g z.1)) 0 =
        orientedLatticeArea basis swapAxes := by
    cases swapAxes <;>
      simp [L, latticePlaneLift, orientedLatticeArea, signedLatticeArea, PiLp.add_apply, PiLp.smul_apply] <;> ring
  rw [hdet]
  simp only [exteriorDerivativeCoefficient, testDerivative_coe]
  rfl

/-- The coordinates in which the graph is the zero-height edge. -/
noncomputable def latticeGraphChart (basis : LatticeBasis) (swapAxes : Bool) (g : ℝ → ℝ)
    (z : ℝ × ℝ) : Torus basis :=
  (latticePlaneLift basis swapAxes (z.1, z.2 + g z.1) : Plane)

theorem measurable_latticeGraphChart (basis : LatticeBasis) (swapAxes : Bool)
    {g : ℝ → ℝ} (hgm : Measurable g) : Measurable (latticeGraphChart basis swapAxes g) :=
  QuotientAddGroup.continuous_mk.measurable.comp
    ((latticePlaneLift basis swapAxes).continuous.measurable.comp (graphShear g hgm).measurable)

private theorem injOn_latticeGraphChart {basis : LatticeBasis} (swapAxes : Bool)
    {g : ℝ → ℝ} (hgm : Measurable g) {a b : ℝ} {S : Set (ℝ × ℝ)}
    (hCell : graphShear g hgm '' S ⊆ openLatticeCell a b) :
    InjOn (latticeGraphChart basis swapAxes g) S := by
  let e := graphShear g hgm
  intro x hx y hy heq
  apply e.injective
  apply injOn_orderedRealLatticeCoordinates basis swapAxes a b
    (hCell (mem_image_of_mem e hx)) (hCell (mem_image_of_mem e hy))
  change realLatticeCoordinates basis (latticeAxisOrder swapAxes (e x)) =
    realLatticeCoordinates basis (latticeAxisOrder swapAxes (e y))
  rwa [← latticePlaneLift_coe, ← latticePlaneLift_coe]

/-- Signed multiplicity of a boundary graph, determined by its oriented lattice chart
and the two sides of the negative sublevel. -/
noncomputable def latticeGraphBoundaryMultiplicity (basis : LatticeBasis) (sw above below : Bool) : ℤ :=
  (if 0 < orientedLatticeArea basis sw then 1 else -1) * ((above.toNat : ℤ) - below.toNat)

/-- For a graph box where each side lies entirely inside or outside the
negative sublevel, the distributional boundary on forms supported in the
box is integration along the graph with multiplicity `-1`, `0`, or `1`. -/
theorem LatticePolygon.fourierBoundaryCurrent_eq_localGraphIntegral_with_orientation {basis : LatticeBasis}
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) (swapAxes : Bool)
    {g : ℝ → ℝ} (hgm : Measurable g) {a b u v t : ℝ} (huv : u ≤ v) (ht : 0 ≤ t)
    (hg : ∀ x ∈ Icc u v, ContDiffAt ℝ 2 g x)
    (hCell : graphShear g hgm '' Icc (u, -t) (v, t) ⊆ openLatticeCell a b)
    (above below : Bool)
    (hAbove : ∀ z ∈ Icc (u, 0) (v, t), 0 < z.2 →
      (f.val (latticeGraphChart basis swapAxes g z) < 0 ↔ above = true))
    (hBelow : ∀ z ∈ Icc (u, -t) (v, 0), z.2 < 0 →
      (f.val (latticeGraphChart basis swapAxes g z) < 0 ↔ below = true)) :
    let m := latticeGraphBoundaryMultiplicity basis swapAxes above below
    (-1 ≤ m ∧ m ≤ 1) ∧ ∀ (ω : ContinuousOneForm basis),
      ContDiff ℝ 1 (fun y : Plane => ω (y : Torus basis)) →
      tsupport (fun y => ω y) ⊆ latticeGraphChart basis swapAxes g '' (Ioo u v ×ˢ Ioo (-t) t) →
      P.fourierBoundaryCurrent f ω = (m : ℝ) * ∫ x in u..v,
        ω (latticeGraphChart basis swapAxes g (x, 0)) (latticePlaneLift basis swapAxes (1, deriv g x)) := by
  let L := latticePlaneLift basis swapAxes
  let e := graphShear g hgm
  let H := L ∘ e
  let q := realLatticeCoordinates basis ∘ latticeAxisOrder swapAxes
  let Q := latticeGraphChart basis swapAxes g
  let S : Set (ℝ × ℝ) := Icc (u, -t) (v, t)
  let I : Set (ℝ × ℝ) := Ioo u v ×ˢ Ioo (-t) t
  let d := orientedLatticeArea basis swapAxes
  let σ : ℤ := if 0 < d then 1 else -1
  let m := latticeGraphBoundaryMultiplicity basis swapAxes above below
  have hmSig : m = σ * ((above.toNat : ℤ) - below.toNat) := rfl
  have hd : d ≠ 0 := by
    cases swapAxes <;> simp [d, orientedLatticeArea, signedLatticeArea_ne_zero]
  have horient : (σ : ℝ) * d = |signedLatticeArea basis| := by
    rw [← abs_orientedLatticeArea basis swapAxes]
    change (σ : ℝ) * d = |d|
    by_cases h : 0 < d
    · simp [σ, h, abs_of_pos h]
    · have hdneg := lt_of_le_of_ne (le_of_not_gt h) hd
      simp [σ, h, abs_of_neg hdneg]
  refine ⟨?_, fun ω hω hsupp => ?_⟩
  · change -1 ≤ m ∧ m ≤ 1
    rw [hmSig]
    cases above <;> cases below <;> by_cases h : 0 < d <;> norm_num [σ, h]
  have hQ : Q = q ∘ e := funext fun z => latticePlaneLift_coe basis swapAxes (e z)
  have hQS (z : ℝ × ℝ) : Q z = (H z : Torus basis) := rfl
  have hIS : I ⊆ S := fun z hz => ⟨⟨hz.1.1.le, hz.2.1.le⟩, ⟨hz.1.2.le, hz.2.2.le⟩⟩
  have hInj : InjOn Q S := injOn_latticeGraphChart swapAxes hgm hCell
  have hzero (z : ℝ × ℝ) (hz : z ∈ S) (hzi : z ∉ I) : ω (Q z) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hzsup
    obtain ⟨w, hw, hwq⟩ := hsupp hzsup
    exact hzi (hInj (hIS hw) hz hwq ▸ hw)
  let ωLift := fun y : Plane => ω (y : Torus basis)
  let A := pulledBackFormComponent H ωLift (1, 0)
  let B := pulledBackFormComponent H ωLift (0, 1)
  let weight := fun z => negativeIndicator f.val (Q z)
  have hgs (z : ℝ × ℝ) (hz : z ∈ S) : ContDiffAt ℝ 2 g z.1 := hg z.1 ⟨hz.1.1, hz.2.1⟩
  have hcomp (z : ℝ × ℝ) (hz : z ∈ S) (w : ℝ × ℝ) :
      ContDiffAt ℝ 1 (pulledBackFormComponent H ωLift w) z :=
    contDiffAt_pulledBackFormComponent
      (L.contDiff.contDiffAt.comp z (contDiffAt_graphShear hgm (hgs z hz))) hω.contDiffAt w
  have hval {z : ℝ × ℝ} (hz : z ∈ S) (hzi : z ∉ I) (w : ℝ × ℝ) :
      pulledBackFormComponent H ωLift w z = 0 := by
    simp [pulledBackFormComponent, ωLift, ← hQS, hzero z hz hzi]
  have hHor (x : ℝ) (hx : x ∈ Icc u v) : A (x, -t) = 0 ∧ A (x, t) = 0 := by
    have ht' : -t ≤ t := by linarith
    exact ⟨hval (z := (x, -t)) ⟨⟨hx.1, le_rfl⟩, ⟨hx.2, ht'⟩⟩ (fun h => lt_irrefl _ h.2.1) _,
      hval (z := (x, t)) ⟨⟨hx.1, ht'⟩, ⟨hx.2, le_rfl⟩⟩ (fun h => lt_irrefl _ h.2.2) _⟩
  have hVert (y : ℝ) (hy : y ∈ Icc (-t) t) : B (u, y) = 0 ∧ B (v, y) = 0 :=
    ⟨hval (z := (u, y)) ⟨⟨le_rfl, hy.1⟩, ⟨huv, hy.2⟩⟩ (fun h => lt_irrefl _ h.1.1) _,
      hval (z := (v, y)) ⟨⟨huv, hy.1⟩, ⟨le_rfl, hy.2⟩⟩ (fun h => lt_irrefl _ h.1.2) _⟩
  have hweight (z : ℝ × ℝ) (side : Bool) (h : f.val (Q z) < 0 ↔ side = true) :
      weight z = (side.toNat : ℝ) := by
    cases side <;> simp [weight, negativeIndicator, h]
  have hstokes := integral_weight_mul_planeExteriorDerivative_of_halfRectangles (weight := weight) huv ht
    (fun z hz => hcomp z hz (1, 0)) (fun z hz => hcomp z hz (0, 1)) hHor hVert
    (above := (above.toNat : ℝ)) (below := (below.toNat : ℝ))
    (fun z hz hp => hweight z above (hAbove z hz hp))
    (fun z hz hn => hweight z below (hBelow z hz hn))
  have hArea : (ENNReal.ofReal |signedLatticeArea basis| • volume.restrict S).map Q =
      (latticeArea basis).restrict (Q '' S) := by
    have hq : Measurable q := ((measurePreserving_realLatticeCoordinates basis a b).measurable).comp
      (latticeAxisOrder swapAxes).measurable
    have he := (measurePreserving_graphShear g hgm).restrict_image_emb e.measurableEmbedding S
    have himage : MeasurableSet (e '' S) := e.measurableEmbedding.measurableSet_image.mpr measurableSet_Icc
    rw [hQ, ← Measure.map_map hq e.measurable, Measure.map_smul _ e.measurable.aemeasurable,
      he.map_eq, map_scaled_volume_restrict_orderedLatticeCell basis swapAxes himage hCell, image_image]
    rfl
  let V := fun x => negativeIndicator f.val x * exteriorDerivativeCoefficient ω x
  have hVmeas : Measurable V := by
    rw [show V = _ from negativeIndicator_mul_eq_indicator f.val (exteriorDerivativeCoefficient ω)]
    have hc := LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω
    exact hc.measurable.indicator (measurableSet_lt f.val.continuous.measurable measurable_const)
  have hQmeas : Measurable Q := measurable_latticeGraphChart basis swapAxes hgm
  have hbnd : P.fourierBoundaryCurrent f ω = |signedLatticeArea basis| * ∫ z in S, V (Q z) := by
    rw [P.fourierBoundaryCurrent_apply_of_contDiff f ω hω]
    change (∫ x, V x ∂latticeArea basis) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q '' S) (fun x hx => ?_),
      ← hArea, integral_map hQmeas.aemeasurable hVmeas.aestronglyMeasurable,
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
    have hnot : x ∉ tsupport (fun y => ω y) := fun hx' => hx (image_mono hIS (hsupp hx'))
    simp [V, exteriorDerivativeCoefficient_eq_zero_off_tsupport ω hnot]
  have hexterior : (∫ z in S, weight z * planeExteriorDerivative A B z) =
      d * ∫ z in S, V (Q z) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    change weight z * planeExteriorDerivative A B z = d * V (Q z)
    rw [show planeExteriorDerivative A B z = d * exteriorDerivativeCoefficient ω (Q z) from
      planeExteriorDerivative_latticeGraphPullback swapAxes hgm (hgs z hz) ω hω]
    dsimp [weight, V]
    ring
  have hcurve (x : ℝ) (hx : x ∈ uIcc u v) : A (x, 0) =
      ω (Q (x, 0)) (L (1, deriv g x)) := by
    have hxu : x ∈ Icc u v := uIcc_of_le huv ▸ hx
    have hDiff := (hg x hxu).differentiableAt (by norm_num : (2 : WithTop ENat) ≠ 0)
    have hD : fderiv ℝ H (x, 0) = L.comp (fderiv ℝ e (x, 0)) :=
      (L.hasFDerivAt.comp (x, 0)
        ((contDiffAt_graphShear hgm (hg x hxu)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    change ω (Q (x, 0)) (fderiv ℝ H (x, 0) (1, 0)) = _
    rw [hD, ContinuousLinearMap.comp_apply, fderiv_graphShear hgm hDiff]
    simp
  change (∫ z in S, weight z * planeExteriorDerivative A B z) =
    ((above.toNat : ℝ) - below.toNat) * ∫ x in u..v, A (x, 0) at hstokes
  change P.fourierBoundaryCurrent f ω = (m : ℝ) * ∫ x in u..v, ω (Q (x, 0)) (L (1, deriv g x))
  rw [hbnd, ← horient, mul_assoc, ← hexterior, hstokes, ← mul_assoc, intervalIntegral.integral_congr hcurve]
  simp [hmSig]

/-- The local graph formula with bounded integer multiplicity. -/
theorem LatticePolygon.fourierBoundaryCurrent_eq_localGraphIntegral {basis : LatticeBasis}
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) (swapAxes : Bool)
    {g : ℝ → ℝ} (hgm : Measurable g) {a b u v t : ℝ} (huv : u ≤ v) (ht : 0 ≤ t)
    (hg : ∀ x ∈ Icc u v, ContDiffAt ℝ 2 g x)
    (hCell : graphShear g hgm '' Icc (u, -t) (v, t) ⊆ openLatticeCell a b)
    (above below : Bool)
    (hAbove : ∀ z ∈ Icc (u, 0) (v, t), 0 < z.2 →
      (f.val (latticeGraphChart basis swapAxes g z) < 0 ↔ above = true))
    (hBelow : ∀ z ∈ Icc (u, -t) (v, 0), z.2 < 0 →
      (f.val (latticeGraphChart basis swapAxes g z) < 0 ↔ below = true)) :
    ∃ m : ℤ, (-1 ≤ m ∧ m ≤ 1) ∧ ∀ (ω : ContinuousOneForm basis),
      ContDiff ℝ 1 (fun y : Plane => ω (y : Torus basis)) →
      tsupport (fun y => ω y) ⊆ latticeGraphChart basis swapAxes g '' (Ioo u v ×ˢ Ioo (-t) t) →
      P.fourierBoundaryCurrent f ω = (m : ℝ) * ∫ x in u..v,
        ω (latticeGraphChart basis swapAxes g (x, 0)) (latticePlaneLift basis swapAxes (1, deriv g x)) := by
  exact ⟨_, P.fourierBoundaryCurrent_eq_localGraphIntegral_with_orientation f swapAxes hgm huv ht hg
    hCell above below hAbove hBelow⟩

private theorem isOpen_latticeGraphChart_rect {basis : LatticeBasis} (swapAxes : Bool)
    {g : ℝ → ℝ} (hgm : Measurable g) {u v t : ℝ}
    (hg : ∀ x ∈ Ioo u v, ContinuousAt g x) :
    IsOpen (latticeGraphChart basis swapAxes g '' (Ioo u v ×ˢ Ioo (-t) t)) := by
  let q := realLatticeCoordinates basis ∘ latticeAxisOrder swapAxes
  let e := graphShear g hgm
  have hQ : latticeGraphChart basis swapAxes g = q ∘ e :=
    funext fun z => latticePlaneLift_coe basis swapAxes (e z)
  rw [hQ, image_comp]
  apply ((isOpenMap_realLatticeCoordinates basis).comp (latticeAxisOrder swapAxes).isOpenMap)
  change IsOpen (e.toEquiv '' (Ioo u v ×ˢ Ioo (-t) t))
  rw [e.toEquiv.image_eq_preimage_symm]
  change IsOpen {z : ℝ × ℝ | z.1 ∈ Ioo u v ∧ z.2 - g z.1 ∈ Ioo (-t) t}
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have h₁ : ∀ᶠ w : ℝ × ℝ in 𝓝 z, w.1 ∈ Ioo u v :=
    continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hz.1)
  have hcont : ContinuousAt (fun w : ℝ × ℝ => w.2 - g w.1) z :=
    continuousAt_snd.sub ((hg z.1 hz.1).comp continuousAt_fst)
  have h₂ : ∀ᶠ w : ℝ × ℝ in 𝓝 z, w.2 - g w.1 ∈ Ioo (-t) t :=
    hcont.eventually (isOpen_Ioo.mem_nhds hz.2)
  exact h₁.and h₂

/-- A local zero graph gives a boundary integral with the signed side data of that graph. -/
theorem LatticePolygon.fourierBoundaryCurrent_locally_graphIntegral_of_graph {basis : LatticeBasis}
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) (swapAxes : Bool)
    {x : Torus basis} {a b c : ℝ} {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g c)
    (hcell : (c, g c) ∈ openLatticeCell a b)
    (hpoint : realLatticeCoordinates basis (latticeAxisOrder swapAxes (c, g c)) = x)
    (hnear : ∀ᶠ z in 𝓝 (c, g c),
      f.val (realLatticeCoordinates basis (latticeAxisOrder swapAxes z)) = 0 ↔ z.2 = g z.1) :
    ∃ (g' : ℝ → ℝ) (u v t : ℝ) (above below : Bool),
      let m := latticeGraphBoundaryMultiplicity basis swapAxes above below
      let Q := latticeGraphChart basis swapAxes g'
      let U := Q '' (Ioo u v ×ˢ Ioo (-t) t)
      u < v ∧ 0 < t ∧ Measurable g' ∧ (-1 ≤ m ∧ m ≤ 1) ∧
      (∀ a ∈ Icc u v, ContDiffAt ℝ 2 g' a) ∧
      InjOn Q (Icc (u, -t) (v, t)) ∧ IsOpen U ∧ x ∈ U ∧
      (∀ z ∈ Icc (u, -t) (v, t), (f.val (Q z) = 0 ↔ z.2 = 0) ∧
        (f.val (Q z) < 0 ↔ (0 < z.2 ∧ above = true) ∨ (z.2 < 0 ∧ below = true))) ∧
      ∀ (ω : ContinuousOneForm basis), ContDiff ℝ 1 (fun y : Plane => ω (y : Torus basis)) →
        tsupport (fun y => ω y) ⊆ U → P.fourierBoundaryCurrent f ω = (m : ℝ) * ∫ x in u..v,
          ω (Q (x, 0)) (latticePlaneLift basis swapAxes (1, deriv g' x)) := by
  classical
  let q := realLatticeCoordinates basis ∘ latticeAxisOrder swapAxes
  have hq : Continuous q :=
    (continuous_latticeCoordinates basis).comp
      (((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
        ((AddCircle.continuous_mk' 1).comp continuous_snd)) |>.comp (latticeAxisOrder swapAxes).continuous
  obtain ⟨r, s, above, below, hr, hs, hgOn, hsigns⟩ :=
    exists_constant_signs_near_zeroGraph (f.val.continuous.comp hq) hg hnear
  let T : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, z.2 + g z.1)
  have hT : ContinuousAt T (c, 0) :=
    continuousAt_fst.prodMk (continuousAt_snd.add (hg.continuousAt.comp continuousAt_fst))
  have hOpen : IsOpen (openLatticeCell a b) := isOpen_Ioo.prod isOpen_Ioo
  have hcell' : T (c, 0) ∈ openLatticeCell a b := by simpa [T] using hcell
  obtain ⟨U, hU, V, hV, hProd⟩ := mem_nhds_prod_iff.mp (hT (hOpen.mem_nhds hcell'))
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (Metric.ball_mem_nhds c hr))
  have hVertNhds : Ioo (-s) s ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hs) hs
  obtain ⟨S, hS, hSV⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hVertNhds)
  let u := c - R / 2
  let v := c + R / 2
  let t := S / 2
  have hcu : u < c := by dsimp [u]; linarith
  have hcv : c < v := by dsimp [v]; linarith
  have htp : 0 < t := by dsimp [t]; positivity
  have hsubX : Icc u v ⊆ Metric.ball c R := by
    intro p hp
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hp.1, show u = c - R / 2 from rfl],
      by linarith [hp.2, show v = c + R / 2 from rfl]⟩
  have hsubY : Icc (-t) t ⊆ Metric.ball 0 S := by
    intro p hp
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ⟨by linarith [hp.1, show t = S / 2 from rfl],
      by linarith [hp.2, show t = S / 2 from rfl]⟩
  let g' := (Metric.ball c r).indicator g
  have hgm : Measurable g' :=
    hgOn.continuousOn.measurable_piecewise continuous_zero.continuousOn measurableSet_ball
  have hX (p : ℝ) (hp : p ∈ Icc u v) : p ∈ Metric.ball c r := (hRU (hsubX hp)).2
  have hGeq (p : ℝ) (hp : p ∈ Icc u v) : g' p = g p := indicator_of_mem (hX p hp) _
  have hg' (p : ℝ) (hp : p ∈ Icc u v) : ContDiffAt ℝ 2 g' p := by
    apply (hgOn.contDiffAt (Metric.isOpen_ball.mem_nhds (hX p hp))).congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds (hX p hp)] with w hw
    exact indicator_of_mem hw _
  let e := graphShear g' hgm
  let Q := latticeGraphChart basis swapAxes g'
  have hQ (z : ℝ × ℝ) : Q z = q (e z) := latticePlaneLift_coe basis swapAxes (e z)
  have hCell : e '' Icc (u, -t) (v, t) ⊆ openLatticeCell a b := by
    rintro _ ⟨z, hz, rfl⟩
    have hp : z.1 ∈ Icc u v := ⟨hz.1.1, hz.2.1⟩
    have hq : z.2 ∈ Icc (-t) t := ⟨hz.1.2, hz.2.2⟩
    have hprod : z ∈ U ×ˢ V := ⟨(hRU (hsubX hp)).1, (hSV (hsubY hq)).1⟩
    have htz : T z ∈ openLatticeCell a b := hProd hprod
    change (z.1, z.2 + g' z.1) ∈ openLatticeCell a b
    rwa [hGeq z.1 hp]
  have hsign (z : ℝ × ℝ) (hp : z.1 ∈ Icc u v) (hq' : z.2 ∈ Icc (-t) t) :
      (f.val (Q z) = 0 ↔ z.2 = 0) ∧
      (f.val (Q z) < 0 ↔ (0 < z.2 ∧ above = true) ∨ (z.2 < 0 ∧ below = true)) := by
    rw [hQ]
    change (f.val (q (z.1, z.2 + g' z.1)) = 0 ↔ z.2 = 0) ∧
      (f.val (q (z.1, z.2 + g' z.1)) < 0 ↔ _)
    rw [hGeq z.1 hp, add_comm]
    exact hsigns z.1 (hX _ hp) z.2 (hSV (hsubY hq')).2
  obtain ⟨hm, hformula⟩ := P.fourierBoundaryCurrent_eq_localGraphIntegral_with_orientation f swapAxes hgm
    (hcu.trans hcv).le htp.le hg' hCell above below (fun z hz hp => by
      simpa [hp, hp.asymm] using (hsign z ⟨hz.1.1, hz.2.1⟩ ⟨(neg_nonpos.mpr htp.le).trans hz.1.2, hz.2.2⟩).2)
    (fun z hz hn => by
      simpa [hn, hn.asymm] using (hsign z ⟨hz.1.1, hz.2.1⟩ ⟨hz.1.2, hz.2.2.trans htp.le⟩).2)
  refine ⟨g', u, v, t, above, below, hcu.trans hcv, htp, hgm, hm, hg',
    injOn_latticeGraphChart swapAxes hgm hCell, isOpen_latticeGraphChart_rect swapAxes hgm (fun p hp =>
    (hg' p ⟨hp.1.le, hp.2.le⟩).continuousAt), ?_, fun z hz =>
      hsign z ⟨hz.1.1, hz.2.1⟩ ⟨hz.1.2, hz.2.2⟩, hformula⟩
  · refine ⟨(c, 0), ⟨⟨hcu, hcv⟩, ⟨neg_lt_zero.mpr htp, htp⟩⟩, ?_⟩
    change Q (c, 0) = x
    rw [hQ]
    change q (c, 0 + g' c) = x
    rw [zero_add, hGeq c ⟨hcu.le, hcv.le⟩]
    exact hpoint

/-- Off a finite set of zero perimeter, each real Fourier nodal point has
an open graph neighborhood on which the distributional boundary is an
oriented graph integral with integer multiplicity of absolute value at most one. -/
theorem LatticePolygon.fourierBoundaryCurrent_locally_graphIntegral_off_finite {basis : LatticeBasis}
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
          ∀ (ω : ContinuousOneForm basis), ContDiff ℝ 1 (fun y : Plane => ω (y : Torus basis)) →
          tsupport (fun y => ω y) ⊆ latticeGraphChart basis swapAxes g '' (Ioo u v ×ˢ Ioo (-t) t) →
          P.fourierBoundaryCurrent f ω = (m : ℝ) * ∫ a in u..v,
            ω (latticeGraphChart basis swapAxes g (a, 0)) (latticePlaneLift basis swapAxes (1, deriv g a)) := by
  obtain ⟨bad, hbad, hμ, hlocal⟩ := P.fourierRealNodal_localGraphs_realLatticeCoordinates f hf
  refine ⟨bad, hbad, hμ, fun x hx hz => ?_⟩
  obtain ⟨sw, a, b, c, g, hg, hcell, hpoint, hnear⟩ := hlocal x hx hz
  obtain ⟨g', u, v, t, above, below, huv, ht, hgm, hm, hg', hInj, hOpen, hxU, hSides, hFormula⟩ :=
    P.fourierBoundaryCurrent_locally_graphIntegral_of_graph f sw hg hcell hpoint hnear
  refine ⟨sw, g', u, v, t, latticeGraphBoundaryMultiplicity basis sw above below, huv, ht, hgm, hm,
    hg', hInj, fun a ha => ?_, hOpen, hxU, hFormula⟩
  exact ((hSides (a, 0) ⟨⟨ha.1, neg_nonpos.mpr ht.le⟩, ⟨ha.2, ht.le⟩⟩).1).mpr rfl

end MinMax.FlatTorus
