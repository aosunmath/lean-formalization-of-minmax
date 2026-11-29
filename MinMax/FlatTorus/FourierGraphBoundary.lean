import MinMax.FlatTorus.FourierCurrent
import MinMax.FlatTorus.FourierNodalCharts
import MinMax.FlatTorus.TorusAffineHeight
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

private theorem latticeHeight_graphJacobian (basis : LatticeBasis) (swapAxes : Bool)
    (z : lattice basis) (ω : Plane →L[ℝ] ℝ) (r : ℝ) :
    latticeHeight z (latticePlaneLift basis swapAxes (1, r)) *
          ω (latticePlaneLift basis swapAxes (0, 1)) -
        latticeHeight z (latticePlaneLift basis swapAxes (0, 1)) *
          ω (latticePlaneLift basis swapAxes (1, r)) =
      -(if swapAxes then -latticeOrientation basis else latticeOrientation basis) * ω z := by
  have hz := basis.sum_repr (z : Plane)
  conv_rhs =>
    rw [show (z : Plane) = ∑ i, basis.repr (z : Plane) i • basis i from hz.symm]
  simp only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul]
  cases swapAxes <;>
    simp [latticeHeight, latticePlaneLift, detInBasis_apply] <;> ring

noncomputable def orientedLatticeArea (basis : LatticeBasis) (swapAxes : Bool) : ℝ :=
  if swapAxes then -signedLatticeArea basis else signedLatticeArea basis

/-- Orientation sign of an ordered lattice chart. -/
noncomputable def latticeChartOrientation (basis : LatticeBasis) (swapAxes : Bool) : ℝ :=
  if swapAxes then -latticeOrientation basis else latticeOrientation basis

private theorem latticeChartOrientation_mul_orientedLatticeArea
    (basis : LatticeBasis) (swapAxes : Bool) :
    latticeChartOrientation basis swapAxes * orientedLatticeArea basis swapAxes =
      |signedLatticeArea basis| := by
  cases swapAxes <;>
    simp [latticeChartOrientation, latticeOrientation, orientedLatticeArea] <;>
    field_simp [abs_ne_zero.mpr (signedLatticeArea_ne_zero basis)] <;>
    exact (sq_abs (signedLatticeArea basis)).symm

private theorem latticeChartOrientation_sq (basis : LatticeBasis) (swapAxes : Bool) :
    latticeChartOrientation basis swapAxes * latticeChartOrientation basis swapAxes = 1 := by
  have habs := abs_latticeOrientation basis
  have hsq := sq_abs (latticeOrientation basis)
  have hsq' : latticeOrientation basis ^ 2 = 1 := by nlinarith
  cases swapAxes <;> simp [latticeChartOrientation, ← pow_two, hsq']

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

/-- Outside the topological support of a one-form its exterior derivative vanishes. -/
theorem exteriorDerivativeCoefficient_eq_zero_off_tsupport {basis : LatticeBasis}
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

theorem latticeGraphBoundaryMultiplicity_bounds (basis : LatticeBasis) (sw above below : Bool) :
    -1 ≤ latticeGraphBoundaryMultiplicity basis sw above below ∧
      latticeGraphBoundaryMultiplicity basis sw above below ≤ 1 := by
  unfold latticeGraphBoundaryMultiplicity
  cases above <;> cases below <;> split <;> norm_num

theorem latticeGraphBoundaryMultiplicity_cast (basis : LatticeBasis) (sw above below : Bool) :
    (latticeGraphBoundaryMultiplicity basis sw above below : ℝ) =
      latticeChartOrientation basis sw * ((above.toNat : ℝ) - below.toNat) := by
  let d := orientedLatticeArea basis sw
  have hd : d ≠ 0 := by
    cases sw <;> simp [d, orientedLatticeArea, signedLatticeArea_ne_zero]
  have hOrient : latticeChartOrientation basis sw * d = |d| := by
    rw [abs_orientedLatticeArea]
    exact latticeChartOrientation_mul_orientedLatticeArea basis sw
  have hCast : (((if 0 < d then 1 else -1) : ℤ) : ℝ) = latticeChartOrientation basis sw := by
    apply mul_right_cancel₀ hd
    rw [hOrient]
    by_cases h : 0 < d
    · simp [h, abs_of_nonneg h.le]
    · have hn : d < 0 := lt_of_le_of_ne (le_of_not_gt h) hd
      simp [h, abs_of_neg hn]
  unfold latticeGraphBoundaryMultiplicity
  rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hCast]

/-- Local Stokes formula for a density which is a constant minus an affine
height on each side of a lattice graph. The normalized constant-form pairing
cancels the affine height exactly. -/
theorem integral_affineWeight_mul_exteriorDerivative_eq_localGraphIntegral {basis : LatticeBasis}
    (swapAxes : Bool) {g : ℝ → ℝ} (hgm : Measurable g) {a b u v t : ℝ}
    (huv : u ≤ v) (ht : 0 ≤ t) (hg : ∀ x ∈ Icc u v, ContDiffAt ℝ 2 g x)
    (hCell : graphShear g hgm '' Icc (u, -t) (v, t) ⊆ openLatticeCell a b)
    (z : lattice basis) (weight : Torus basis → ℝ) (hweight : Measurable weight)
    (above below : ℝ)
    (hAbove : ∀ p ∈ Icc (u, 0) (v, t), 0 < p.2 →
      weight (latticeGraphChart basis swapAxes g p) =
        above - latticeHeight z (latticePlaneLift basis swapAxes (graphShear g hgm p)))
    (hBelow : ∀ p ∈ Icc (u, -t) (v, 0), p.2 < 0 →
      weight (latticeGraphChart basis swapAxes g p) =
        below - latticeHeight z (latticePlaneLift basis swapAxes (graphShear g hgm p)))
    (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun y : Plane => ω (y : Torus basis)))
    (hsupp : tsupport (fun y => ω y) ⊆
      latticeGraphChart basis swapAxes g '' (Ioo u v ×ˢ Ioo (-t) t)) :
    (∫ q, weight q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) +
        (∫ q, ω q (z : Plane) ∂latticeProbability basis) =
      latticeChartOrientation basis swapAxes * (above - below) * ∫ x in u..v,
        ω (latticeGraphChart basis swapAxes g (x, 0))
          (latticePlaneLift basis swapAxes (1, deriv g x)) := by
  let L := latticePlaneLift basis swapAxes
  let e := graphShear g hgm
  let H := L ∘ e
  let q := realLatticeCoordinates basis ∘ latticeAxisOrder swapAxes
  let Q := latticeGraphChart basis swapAxes g
  let S : Set (ℝ × ℝ) := Icc (u, -t) (v, t)
  let I : Set (ℝ × ℝ) := Ioo u v ×ˢ Ioo (-t) t
  let τ := latticeChartOrientation basis swapAxes
  let ℓ : Plane →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (latticeHeight z)
  let h : ℝ × ℝ → ℝ := fun p => ℓ (H p)
  have hQ : Q = q ∘ e := funext fun p => latticePlaneLift_coe basis swapAxes (e p)
  have hQS (p : ℝ × ℝ) : Q p = (H p : Torus basis) := rfl
  have hIS : I ⊆ S := fun p hp => ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2.le, hp.2.2.le⟩⟩
  have hInj : InjOn Q S := injOn_latticeGraphChart swapAxes hgm hCell
  have hzero (p : ℝ × ℝ) (hp : p ∈ S) (hpi : p ∉ I) : ω (Q p) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hps
    obtain ⟨r, hr, hrp⟩ := hsupp hps
    exact hpi (hInj (hIS hr) hp hrp ▸ hr)
  let ωLift := fun y : Plane => ω (y : Torus basis)
  let A := pulledBackFormComponent H ωLift (1, 0)
  let B := pulledBackFormComponent H ωLift (0, 1)
  have hgs (p : ℝ × ℝ) (hp : p ∈ S) : ContDiffAt ℝ 2 g p.1 :=
    hg p.1 ⟨hp.1.1, hp.2.1⟩
  have hH (p : ℝ × ℝ) (hp : p ∈ S) : ContDiffAt ℝ 2 H p :=
    L.contDiff.contDiffAt.comp p (contDiffAt_graphShear hgm (hgs p hp))
  have hDH (p : ℝ × ℝ) (hp : p ∈ S) (w : ℝ × ℝ) :
      fderiv ℝ H p w = L (w.1, w.2 + w.1 * deriv g p.1) := by
    rw [show fderiv ℝ H p = L.comp (fderiv ℝ e p) from
      (L.hasFDerivAt.comp p
        ((contDiffAt_graphShear hgm (hgs p hp)).differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    change L (fderiv ℝ e p w) = _
    rw [fderiv_graphShear hgm ((hgs p hp).differentiableAt (by norm_num))]
  have hcomp (p : ℝ × ℝ) (hp : p ∈ S) (w : ℝ × ℝ) :
      ContDiffAt ℝ 1 (pulledBackFormComponent H ωLift w) p :=
    contDiffAt_pulledBackFormComponent (hH p hp) hω.contDiffAt w
  have hh (p : ℝ × ℝ) (hp : p ∈ S) : ContDiffAt ℝ 1 h p :=
    ℓ.contDiff.contDiffAt.comp p ((hH p hp).of_le (by norm_num))
  have hhD (p : ℝ × ℝ) (hp : p ∈ S) (w : ℝ × ℝ) :
      fderiv ℝ h p w = latticeHeight z (L (w.1, w.2 + w.1 * deriv g p.1)) := by
    have hc := (ℓ.hasFDerivAt.comp p
      ((hH p hp).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    change fderiv ℝ h p w = _
    rw [show fderiv ℝ h p = ℓ.comp (fderiv ℝ H p) from hc,
      ContinuousLinearMap.comp_apply, hDH p hp w]
    rfl
  have hval {p : ℝ × ℝ} (hp : p ∈ S) (hpi : p ∉ I) (w : ℝ × ℝ) :
      pulledBackFormComponent H ωLift w p = 0 := by
    simp [pulledBackFormComponent, ωLift, ← hQS, hzero p hp hpi]
  have hHor (x : ℝ) (hx : x ∈ Icc u v) : A (x, -t) = 0 ∧ A (x, t) = 0 := by
    have ht' : -t ≤ t := by linarith
    exact ⟨hval (p := (x, -t)) ⟨⟨hx.1, le_rfl⟩, ⟨hx.2, ht'⟩⟩
        (fun hp => lt_irrefl _ hp.2.1) _,
      hval (p := (x, t)) ⟨⟨hx.1, ht'⟩, ⟨hx.2, le_rfl⟩⟩
        (fun hp => lt_irrefl _ hp.2.2) _⟩
  have hVert (y : ℝ) (hy : y ∈ Icc (-t) t) : B (u, y) = 0 ∧ B (v, y) = 0 :=
    ⟨hval (p := (u, y)) ⟨⟨le_rfl, hy.1⟩, ⟨huv, hy.2⟩⟩
        (fun hp => lt_irrefl _ hp.1.1) _,
      hval (p := (v, y)) ⟨⟨huv, hy.1⟩, ⟨le_rfl, hy.2⟩⟩
        (fun hp => lt_irrefl _ hp.1.2) _⟩
  have hAffineAbove (p : ℝ × ℝ) (hp : p ∈ Icc (u, 0) (v, t)) (hpos : 0 < p.2) :
      weight (Q p) + h p = above := by
    rw [hAbove p hp hpos]
    change above - latticeHeight z (H p) + latticeHeight z (H p) = above
    ring
  have hAffineBelow (p : ℝ × ℝ) (hp : p ∈ Icc (u, -t) (v, 0)) (hneg : p.2 < 0) :
      weight (Q p) + h p = below := by
    rw [hBelow p hp hneg]
    change below - latticeHeight z (H p) + latticeHeight z (H p) = below
    ring
  have hstokes := integral_weight_mul_planeExteriorDerivative_of_halfRectangles
    (weight := fun p => weight (Q p) + h p) huv ht
    (fun p hp => hcomp p hp (1, 0)) (fun p hp => hcomp p hp (0, 1)) hHor hVert
    hAffineAbove hAffineBelow
  let D := planeExteriorDerivative A B
  let U : Set (ℝ × ℝ) := Icc (u, 0) (v, t)
  let Lower : Set (ℝ × ℝ) := Icc (u, -t) (v, 0)
  have hDcont : ContinuousOn D S := by
    apply continuousOn_of_forall_continuousAt
    intro p hp
    exact (((hcomp p hp (0, 1)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).sub
      (((hcomp p hp (1, 0)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
  have hUsub : U ⊆ S := Icc_subset_Icc_left ⟨le_rfl, neg_nonpos.mpr ht⟩
  have hLsub : Lower ⊆ S := Icc_subset_Icc_right ⟨le_rfl, ht⟩
  have hunion : U ∪ Lower = S := by
    refine le_antisymm (union_subset hUsub hLsub) ?_
    intro p hp
    rcases le_total 0 p.2 with hpos | hneg
    · exact Or.inl ⟨⟨hp.1.1, hpos⟩, hp.2⟩
    · exact Or.inr ⟨hp.1, ⟨hp.2.1, hneg⟩⟩
  have hne : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 0 := by
    rw [ae_iff]
    have he : {p : ℝ × ℝ | ¬ p.2 ≠ 0} = univ ×ˢ {(0 : ℝ)} := by ext p; simp
    rw [he]
    change ((volume : Measure ℝ).prod volume) (univ ×ˢ {(0 : ℝ)}) = 0
    simp only [Measure.prod_prod, measure_singleton, mul_zero]
  have hPlusU : IntegrableOn (fun p => (weight (Q p) + h p) * D p) U := by
    have hEq : (fun p => (weight (Q p) + h p) * D p) =ᵐ[volume.restrict U]
        fun p => above * D p := by
      filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_Icc),
        ae_restrict_of_ae hne] with p hp hn
      rw [hAffineAbove p hp (lt_of_le_of_ne hp.1.2 hn.symm)]
    exact ((hDcont.mono hUsub).integrableOn_compact isCompact_Icc).const_mul above |>.congr hEq.symm
  have hPlusL : IntegrableOn (fun p => (weight (Q p) + h p) * D p) Lower := by
    have hEq : (fun p => (weight (Q p) + h p) * D p) =ᵐ[volume.restrict Lower]
        fun p => below * D p := by
      filter_upwards [ae_restrict_mem (show MeasurableSet Lower from measurableSet_Icc),
        ae_restrict_of_ae hne] with p hp hn
      rw [hAffineBelow p hp (lt_of_le_of_ne hp.2.2 hn)]
    exact ((hDcont.mono hLsub).integrableOn_compact isCompact_Icc).const_mul below |>.congr hEq.symm
  have hPlusInt : IntegrableOn (fun p => (weight (Q p) + h p) * D p) S := by
    rw [← hunion]
    exact hPlusU.union hPlusL
  have hHeightInt : IntegrableOn (fun p => h p * D p) S := by
    have hhcont : ContinuousOn h S :=
      continuousOn_of_forall_continuousAt fun p hp => (hh p hp).continuousAt
    exact (hhcont.mul hDcont).integrableOn_compact isCompact_Icc
  have hWeightInt : IntegrableOn (fun p => weight (Q p) * D p) S := by
    have hi := hPlusInt.sub hHeightInt
    apply hi.congr
    filter_upwards with p
    simp only [Pi.sub_apply]
    ring
  have hQmeas : Measurable Q := measurable_latticeGraphChart basis swapAxes hgm
  have hArea : (ENNReal.ofReal |signedLatticeArea basis| • volume.restrict S).map Q =
      (latticeArea basis).restrict (Q '' S) := by
    have hq : Measurable q := ((measurePreserving_realLatticeCoordinates basis a b).measurable).comp
      (latticeAxisOrder swapAxes).measurable
    have he := (measurePreserving_graphShear g hgm).restrict_image_emb e.measurableEmbedding S
    have himage : MeasurableSet (e '' S) := e.measurableEmbedding.measurableSet_image.mpr measurableSet_Icc
    rw [hQ, ← Measure.map_map hq e.measurable, Measure.map_smul _ e.measurable.aemeasurable,
      he.map_eq, map_scaled_volume_restrict_orderedLatticeCell basis swapAxes himage hCell, image_image]
    rfl
  have hProb : (volume.restrict S).map Q =
      (latticeProbability basis).restrict (Q '' S) := by
    have hq : Measurable q := ((measurePreserving_realLatticeCoordinates basis a b).measurable).comp
      (latticeAxisOrder swapAxes).measurable
    have he := (measurePreserving_graphShear g hgm).restrict_image_emb e.measurableEmbedding S
    have himage : MeasurableSet (e '' S) := e.measurableEmbedding.measurableSet_image.mpr measurableSet_Icc
    rw [hQ, ← Measure.map_map hq e.measurable, he.map_eq,
      map_volume_restrict_orderedLatticeCell basis swapAxes himage hCell, image_image]
    rfl
  let V := fun x => weight x * exteriorDerivativeCoefficient ω x
  have hVmeas : Measurable V := hweight.mul
    (LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω).measurable
  have hbnd : (∫ x, V x ∂latticeArea basis) =
      |signedLatticeArea basis| * ∫ p in S, V (Q p) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q '' S) (fun x hx => ?_),
      ← hArea, integral_map hQmeas.aemeasurable hVmeas.aestronglyMeasurable,
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
    have hnot : x ∉ tsupport (fun y => ω y) := fun hx' => hx (image_mono hIS (hsupp hx'))
    simp [V, exteriorDerivativeCoefficient_eq_zero_off_tsupport ω hnot]
  let W := fun x => ω x (z : Plane)
  have hWmeas : Measurable W := (ω.continuous.clm_apply continuous_const).measurable
  have hmean : (∫ x, W x ∂latticeProbability basis) = ∫ p in S, W (Q p) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q '' S) (fun x hx => ?_),
      ← hProb, integral_map hQmeas.aemeasurable hWmeas.aestronglyMeasurable]
    have hnot : x ∉ tsupport (fun y => ω y) := fun hx' => hx (image_mono hIS (hsupp hx'))
    simp [W, image_eq_zero_of_notMem_tsupport hnot]
  have hWInt : IntegrableOn (fun p => W (Q p)) S := by
    have hcont : ContinuousOn (fun p => W (Q p)) S := by
      apply continuousOn_of_forall_continuousAt
      intro p hp
      change ContinuousAt (fun r => ω (Q r) (z : Plane)) p
      rw [show (fun r => ω (Q r) (z : Plane)) =
          fun r => ωLift (H r) (z : Plane) by funext r; rw [hQS]]
      exact ((hω.contDiffAt.comp p ((hH p hp).of_le (by norm_num))).clm_apply
        contDiffAt_const).continuousAt
    exact hcont.integrableOn_compact isCompact_Icc
  have hexterior (p : ℝ × ℝ) (hp : p ∈ S) :
      planeExteriorDerivative A B p =
        orientedLatticeArea basis swapAxes * exteriorDerivativeCoefficient ω (Q p) := by
    exact planeExteriorDerivative_latticeGraphPullback swapAxes hgm (hgs p hp) ω hω
  let hA : ℝ × ℝ → ℝ := fun p => h p * A p
  let hB : ℝ × ℝ → ℝ := fun p => h p * B p
  have hProduct (p : ℝ × ℝ) (hp : p ∈ S) :
      planeExteriorDerivative hA hB p =
        h p * planeExteriorDerivative A B p - τ * W (Q p) := by
    have hAf := ((hh p hp).differentiableAt one_ne_zero).hasFDerivAt.mul
      ((hcomp p hp (1, 0)).differentiableAt one_ne_zero).hasFDerivAt
    have hBf := ((hh p hp).differentiableAt one_ne_zero).hasFDerivAt.mul
      ((hcomp p hp (0, 1)).differentiableAt one_ne_zero).hasFDerivAt
    rw [planeExteriorDerivative, show fderiv ℝ hB p = _ from hBf.fderiv,
      show fderiv ℝ hA p = _ from hAf.fderiv]
    change h p * fderiv ℝ B p (1, 0) + B p * fderiv ℝ h p (1, 0) -
        (h p * fderiv ℝ A p (0, 1) + A p * fderiv ℝ h p (0, 1)) = _
    rw [hhD p hp, hhD p hp]
    simp only [one_mul, zero_mul, zero_add, add_zero]
    have hAval : A p = ωLift (H p) (L (1, deriv g p.1)) := by
      change ωLift (H p) (fderiv ℝ H p (1, 0)) = _
      rw [hDH p hp]
      simp
    have hBval : B p = ωLift (H p) (L (0, 1)) := by
      change ωLift (H p) (fderiv ℝ H p (0, 1)) = _
      rw [hDH p hp]
      simp
    rw [hAval, hBval]
    have hcross := latticeHeight_graphJacobian basis swapAxes z (ωLift (H p)) (deriv g p.1)
    have hcross' :
        latticeHeight z (L (1, deriv g p.1)) * ωLift (H p) (L (0, 1)) -
          latticeHeight z (L (0, 1)) * ωLift (H p) (L (1, deriv g p.1)) =
        -τ * W (Q p) := by
      rw [show W (Q p) = ωLift (H p) (z : Plane) by simp [W, ωLift, hQS]]
      exact hcross
    change h p * fderiv ℝ B p (1, 0) +
        ωLift (H p) (L (0, 1)) * latticeHeight z (L (1, deriv g p.1)) -
        (h p * fderiv ℝ A p (0, 1) +
          ωLift (H p) (L (1, deriv g p.1)) * latticeHeight z (L (0, 1))) =
      h p * (fderiv ℝ B p (1, 0) - fderiv ℝ A p (0, 1)) - τ * W (Q p)
    linear_combination hcross'
  have hProdHor (x : ℝ) (hx : x ∈ Icc u v) : hA (x, -t) = 0 ∧ hA (x, t) = 0 := by
    simp [hA, (hHor x hx).1, (hHor x hx).2]
  have hProdVert (y : ℝ) (hy : y ∈ Icc (-t) t) : hB (u, y) = 0 ∧ hB (v, y) = 0 := by
    simp [hB, (hVert y hy).1, (hVert y hy).2]
  have hProdZero := integral_weight_mul_planeExteriorDerivative_of_halfRectangles
    (weight := fun _ : ℝ × ℝ => (1 : ℝ)) huv ht
    (fun p hp => (hh p hp).mul (hcomp p hp (1, 0)))
    (fun p hp => (hh p hp).mul (hcomp p hp (0, 1))) hProdHor hProdVert
    (above := 1) (below := 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hheight : τ * ∫ p in S, h p * planeExteriorDerivative A B p =
      ∫ p in S, W (Q p) := by
    have hzeroext : (∫ p in S, planeExteriorDerivative hA hB p) = 0 := by
      simpa only [one_mul, sub_self, zero_mul] using hProdZero
    have heq : (∫ p in S, h p * planeExteriorDerivative A B p) -
        τ * (∫ p in S, W (Q p)) = 0 := by
      rw [← integral_const_mul, ← integral_sub hHeightInt (hWInt.const_mul τ)]
      calc
        (∫ p in S, h p * planeExteriorDerivative A B p - τ * W (Q p)) =
            ∫ p in S, planeExteriorDerivative hA hB p :=
          setIntegral_congr_fun measurableSet_Icc (fun p hp => (hProduct p hp).symm)
        _ = 0 := hzeroext
    have hτ := latticeChartOrientation_sq basis swapAxes
    change τ * τ = 1 at hτ
    rw [sub_eq_zero] at heq
    calc
      τ * (∫ p in S, h p * planeExteriorDerivative A B p) =
          τ * (τ * ∫ p in S, W (Q p)) := by rw [heq]
      _ = ∫ p in S, W (Q p) := by rw [← mul_assoc, hτ, one_mul]
  have hcurve (x : ℝ) (hx : x ∈ uIcc u v) : A (x, 0) =
      ω (Q (x, 0)) (L (1, deriv g x)) := by
    have hxu : x ∈ Icc u v := uIcc_of_le huv ▸ hx
    change ω (Q (x, 0)) (fderiv ℝ H (x, 0) (1, 0)) = _
    rw [hDH (x, 0) ⟨⟨hxu.1, neg_nonpos.mpr ht⟩, ⟨hxu.2, ht⟩⟩]
    simp
  have hbndPlane : (∫ x, V x ∂latticeArea basis) =
      τ * ∫ p in S, weight (Q p) * planeExteriorDerivative A B p := by
    rw [hbnd, ← latticeChartOrientation_mul_orientedLatticeArea basis swapAxes,
      mul_assoc, ← integral_const_mul]
    apply congrArg (τ * ·)
    apply setIntegral_congr_fun measurableSet_Icc
    intro p hp
    change orientedLatticeArea basis swapAxes *
        (weight (Q p) * exteriorDerivativeCoefficient ω (Q p)) =
      weight (Q p) * planeExteriorDerivative A B p
    rw [hexterior p hp]
    ring
  change (∫ x, V x ∂latticeArea basis) + (∫ x, W x ∂latticeProbability basis) = _
  rw [hbndPlane, hmean, ← hheight]
  calc
    τ * (∫ p in S, weight (Q p) * planeExteriorDerivative A B p) +
          τ * (∫ p in S, h p * planeExteriorDerivative A B p) =
        τ * (∫ p in S, (weight (Q p) + h p) * planeExteriorDerivative A B p) := by
          rw [← mul_add, ← integral_add hWeightInt hHeightInt]
          apply congrArg (τ * ·)
          apply setIntegral_congr_fun measurableSet_Icc
          intro p _
          ring
    _ = _ := by
      rw [hstokes, intervalIntegral.integral_congr hcurve]
      ring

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

/-- A smooth local zero graph gives an embedded lattice graph rectangle
inside any prescribed neighborhood of its center. -/
theorem exists_latticeGraphChart_rectangle {basis : LatticeBasis} (swapAxes : Bool)
    {F : ℝ × ℝ → ℝ} (hF : Continuous F) {x : Torus basis} {a b c : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g c) (hcell : (c, g c) ∈ openLatticeCell a b)
    (hpoint : realLatticeCoordinates basis (latticeAxisOrder swapAxes (c, g c)) = x)
    (hnear : ∀ᶠ z in 𝓝 (c, g c), F z = 0 ↔ z.2 = g z.1)
    {scope : Set (ℝ × ℝ)} (hscope : scope ∈ 𝓝 (c, g c)) :
    ∃ (g' : ℝ → ℝ) (u v t : ℝ) (above below : Bool),
      let Q := latticeGraphChart basis swapAxes g'
      let U := Q '' (Ioo u v ×ˢ Ioo (-t) t)
      u < v ∧ 0 < t ∧ Measurable g' ∧ (∀ a ∈ Icc u v, ContDiffAt ℝ 2 g' a) ∧
      (fun z : ℝ × ℝ => (z.1, z.2 + g' z.1)) '' Icc (u, -t) (v, t) ⊆ openLatticeCell a b ∩ scope ∧
      InjOn Q (Icc (u, -t) (v, t)) ∧ IsOpen U ∧ x ∈ U ∧
      ∀ z ∈ Icc (u, -t) (v, t),
        (F (z.1, z.2 + g' z.1) = 0 ↔ z.2 = 0) ∧
        (F (z.1, z.2 + g' z.1) < 0 ↔ (0 < z.2 ∧ above = true) ∨ (z.2 < 0 ∧ below = true)) := by
  classical
  obtain ⟨r, s, above, below, hr, hs, hgOn, hsigns⟩ :=
    exists_constant_signs_near_zeroGraph hF hg hnear
  let T : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, z.2 + g z.1)
  have hT : ContinuousAt T (c, 0) :=
    continuousAt_fst.prodMk (continuousAt_snd.add (hg.continuousAt.comp continuousAt_fst))
  have hOpen : IsOpen (openLatticeCell a b) := isOpen_Ioo.prod isOpen_Ioo
  have hcell' : T (c, 0) ∈ openLatticeCell a b := by simpa [T] using hcell
  have hscope' : scope ∈ 𝓝 (T (c, 0)) := by simpa only [T, zero_add] using hscope
  obtain ⟨U, hU, V, hV, hProd⟩ := mem_nhds_prod_iff.mp (hT (inter_mem (hOpen.mem_nhds hcell') hscope'))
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
  let Q := latticeGraphChart basis swapAxes g'
  have hBox : (fun z : ℝ × ℝ => (z.1, z.2 + g' z.1)) '' Icc (u, -t) (v, t) ⊆
      openLatticeCell a b ∩ scope := by
    rintro _ ⟨z, hz, rfl⟩
    have hp : z.1 ∈ Icc u v := ⟨hz.1.1, hz.2.1⟩
    have hq : z.2 ∈ Icc (-t) t := ⟨hz.1.2, hz.2.2⟩
    have hprod : z ∈ U ×ˢ V := ⟨(hRU (hsubX hp)).1, (hSV (hsubY hq)).1⟩
    have htz : T z ∈ openLatticeCell a b ∩ scope := hProd hprod
    change (z.1, z.2 + g' z.1) ∈ openLatticeCell a b ∩ scope
    rwa [hGeq z.1 hp]
  have hCell : graphShear g' hgm '' Icc (u, -t) (v, t) ⊆ openLatticeCell a b :=
    hBox.trans inter_subset_left
  refine ⟨g', u, v, t, above, below, hcu.trans hcv, htp, hgm, hg', hBox,
    injOn_latticeGraphChart swapAxes hgm hCell, isOpen_latticeGraphChart_rect swapAxes hgm (fun p hp =>
    (hg' p ⟨hp.1.le, hp.2.le⟩).continuousAt), ?_, ?_⟩
  · refine ⟨(c, 0), ⟨⟨hcu, hcv⟩, ⟨neg_lt_zero.mpr htp, htp⟩⟩, ?_⟩
    rw [latticeGraphChart, latticePlaneLift_coe]
    change realLatticeCoordinates basis (latticeAxisOrder swapAxes (c, 0 + g' c)) = x
    rw [zero_add, hGeq c ⟨hcu.le, hcv.le⟩]
    exact hpoint
  · intro z hz
    have hp : z.1 ∈ Icc u v := ⟨hz.1.1, hz.2.1⟩
    have hq : z.2 ∈ Icc (-t) t := ⟨hz.1.2, hz.2.2⟩
    rw [hGeq z.1 hp, add_comm z.2]
    exact hsigns z.1 (hX _ hp) z.2 (hSV (hsubY hq)).2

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
  obtain ⟨g', u, v, t, above, below, huv, ht, hgm, hg', hBox, hInj, hOpen, hx, hSigns⟩ :=
    exists_latticeGraphChart_rectangle swapAxes (f.val.continuous.comp hq) hg hcell hpoint hnear
      (scope := univ) univ_mem
  have hCell : graphShear g' hgm '' Icc (u, -t) (v, t) ⊆ openLatticeCell a b :=
    hBox.trans inter_subset_left
  have hSigns' (z : ℝ × ℝ) (hz : z ∈ Icc (u, -t) (v, t)) :
      (f.val (latticeGraphChart basis swapAxes g' z) = 0 ↔ z.2 = 0) ∧
      (f.val (latticeGraphChart basis swapAxes g' z) < 0 ↔
        (0 < z.2 ∧ above = true) ∨ (z.2 < 0 ∧ below = true)) := by
    rw [latticeGraphChart, latticePlaneLift_coe]
    exact hSigns z hz
  obtain ⟨hm, hformula⟩ := P.fourierBoundaryCurrent_eq_localGraphIntegral_with_orientation f swapAxes hgm
    huv.le ht.le hg' hCell above below (fun z hz hp => by
      simpa [hp, hp.asymm] using (hSigns' z ⟨⟨hz.1.1, (neg_nonpos.mpr ht.le).trans hz.1.2⟩, hz.2⟩).2)
    (fun z hz hn => by
      simpa [hn, hn.asymm] using (hSigns' z ⟨hz.1, ⟨hz.2.1, hz.2.2.trans ht.le⟩⟩).2)
  exact ⟨g', u, v, t, above, below, huv, ht, hgm, hm, hg', hInj, hOpen, hx, hSigns', hformula⟩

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
