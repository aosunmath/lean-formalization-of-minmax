import MinMax.FlatTorus.FourierDifferentiation
import MinMax.FlatTorus.FourierGraphBoundary

/-!
# Graphs at regular Fourier levels

The implicit function theorem supplies a smooth graph around every
point of a regular level. Compactness gives a finite cover by bounded
Lipschitz graphs, hence finite one-dimensional Hausdorff measure.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {basis : LatticeBasis} {P : LatticePolygon basis}

/-- Every point on a regular level has a local graph in real lattice coordinates. -/
theorem exists_fourierLevel_latticeGraph (f : P.continuousRealFourierSpace) {s : ℝ}
    {x : Torus basis} (hx : f.val x = s) (hreg : testDerivative f.val x ≠ 0) :
    ∃ (sw : Bool) (c d a : ℝ) (g : ℝ → ℝ),
      ContDiffAt ℝ 2 g a ∧ (a, g a) ∈ openLatticeCell c d ∧
      realLatticeCoordinates basis (latticeAxisOrder sw (a, g a)) = x ∧
      ∀ᶠ z in 𝓝 (a, g a),
        f.val (realLatticeCoordinates basis (latticeAxisOrder sw z)) = s ↔ z.2 = g z.1 := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective x
  let p : ℝ × ℝ := (basis.repr y 0, basis.repr y 1)
  let L := latticePlaneLift basis false
  have hp : L p = y := by
    change (basis.repr y 0 • basis 0 + basis.repr y 1 • basis 1 : Plane) = y
    rw [← Fin.sum_univ_two (fun i => basis.repr y i • basis i)]
    exact basis.sum_repr y
  let Q := realLatticeCoordinates basis
  have hQ (z : ℝ × ℝ) : Q z = (L z : Torus basis) := (latticePlaneLift_coe basis false z).symm
  have hpx : Q p = x := by rw [hQ, hp, hy]
  let H : ℝ × ℝ → ℝ := fun z => f.val (Q z)
  have hH : ContDiff ℝ 2 H := by
    have he : H = (fun y : Plane => f.val (y : Torus basis)) ∘ L :=
      funext fun z => congrArg f.val (hQ z)
    rw [he]
    exact (P.contDiff_continuousRealFourierSpace_order f).comp L.contDiff
  have hDeriv : fderiv ℝ H p = (testDerivative f.val x).comp L := by
    have hc := (hasFDerivAt_testDerivative (P.contDiff_continuousRealFourierSpace f) (L p)).comp p
      L.hasFDerivAt
    have he : (fun y : Plane => f.val (y : Torus basis)) ∘ L = H :=
      funext fun z => (congrArg f.val (hQ z)).symm
    rw [he, ← hQ, hpx] at hc
    exact hc.fderiv
  have hNonzero : fderiv ℝ H p (1, 0) ≠ 0 ∨ fderiv ℝ H p (0, 1) ≠ 0 := by
    rw [hDeriv]
    simp only [ContinuousLinearMap.comp_apply]
    have h0 : L (1, 0) = basis 0 := by simp [L, latticePlaneLift]
    have h1 : L (0, 1) = basis 1 := by simp [L, latticePlaneLift]
    rw [h0, h1]
    by_contra! h
    apply hreg
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun (basis.ext fun i => by
      fin_cases i
      · exact h.1
      · exact h.2) v
  have hValue : H p = s := (congrArg f.val hpx).trans hx
  rcases exists_graph_of_regularEquation hH.contDiffAt (by norm_num) hNonzero with h | h
  · obtain ⟨g, hg, hg₀, hnear⟩ := h
    refine ⟨false, p.1 - 1 / 2, p.2 - 1 / 2, p.1, g, hg, ?_, ?_, ?_⟩
    · rw [hg₀]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [hg₀]
      exact hpx
    · rw [hg₀]
      filter_upwards [hnear] with z hz
      simpa only [H, Q, hValue, latticeAxisOrder, Homeomorph.refl_apply, id_eq] using hz
  · obtain ⟨g, hg, hg₀, hnear⟩ := h
    refine ⟨true, p.2 - 1 / 2, p.1 - 1 / 2, p.2, g, hg, ?_, ?_, ?_⟩
    · rw [hg₀]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [hg₀]
      exact hpx
    · rw [hg₀]
      have ht : Tendsto Prod.swap (𝓝 p.swap) (𝓝 p) := continuous_swap.continuousAt
      filter_upwards [ht.eventually hnear] with z hz
      change f.val (realLatticeCoordinates basis z.swap) = s ↔ z.2 = g z.1
      simpa only [H, Q, hValue, Prod.fst_swap, Prod.snd_swap] using hz

/-- A subset which is locally a smooth graph in lattice coordinates has finite
Hausdorff length in a neighborhood of the graph point. -/
theorem finite_hausdorffMeasure_near_of_latticeGraph (H : Set (Torus basis))
    {x : Torus basis} (sw : Bool) (a : ℝ) (g : ℝ → ℝ) (hg : ContDiffAt ℝ 2 g a)
    (hxg : realLatticeCoordinates basis (latticeAxisOrder sw (a, g a)) = x)
    (hGraph : ∀ᶠ z in 𝓝 (a, g a),
      realLatticeCoordinates basis (latticeAxisOrder sw z) ∈ H ↔ z.2 = g z.1) :
    ∃ U : Set (Torus basis), IsOpen U ∧ x ∈ U ∧
      (μH[1] : Measure (Torus basis)) (H ∩ U) < ⊤ := by
  let Q := realLatticeCoordinates basis ∘ latticeAxisOrder sw
  have hOpen : IsOpenMap Q := (isOpenMap_realLatticeCoordinates basis).comp (latticeAxisOrder sw).isOpenMap
  obtain ⟨W, hGraphW, hW, haW⟩ := eventually_nhds_iff.mp hGraph
  obtain ⟨r, hr, hgOn⟩ := Metric.mem_nhds_iff.mp (hg.eventually (by norm_num))
  let J := Icc (a - r / 2) (a + r / 2)
  let W' := W ∩ Prod.fst ⁻¹' Ioo (a - r / 2) (a + r / 2)
  let γ (t : ℝ) : Plane := latticePlaneLift basis sw (t, g t)
  have hSmooth (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ 2 γ t := by
    have ht' : t ∈ Metric.ball a r := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (latticePlaneLift basis sw).contDiff.contDiffAt.comp t (contDiffAt_id.prodMk (hgOn ht'))
  have hdc : ContinuousOn (deriv γ) J :=
    continuousOn_of_forall_continuousAt fun t ht => by
      change ContinuousAt (fun x => (fderiv ℝ γ x) (1 : ℝ)) t
      exact ((hSmooth t ht).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
  have hL : LipschitzOnWith C.toNNReal γ J := by
    apply (convex_Icc (a - r / 2) (a + r / 2)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => ((hSmooth t ht).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt)
    intro t ht
    exact (hC t ht).trans (Real.le_coe_toNNReal _)
  let q : Plane → Torus basis := (lattice basis).toAddSubgroup.normedMk
  have hLip := (lattice basis).toAddSubgroup.normedMk.lipschitz.comp_lipschitzOnWith hL
  have hFin : (μH[1] : Measure (Torus basis)) ((q ∘ γ) '' J) < ⊤ := by
    refine (hLip.hausdorffMeasure_image_le (d := 1) zero_le_one).trans_lt ?_
    rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  refine ⟨Q '' W', hOpen _ (hW.inter (isOpen_Ioo.preimage continuous_fst)),
    ⟨(a, g a), ⟨haW, by exact ⟨by linarith, by linarith⟩⟩, hxg⟩, ?_⟩
  refine (measure_mono ?_).trans_lt hFin
  rintro y ⟨hy, z, hz, rfl⟩
  have he : z.2 = g z.1 := (hGraphW z hz.1).mp hy
  refine ⟨z.1, ⟨hz.2.1.le, hz.2.2.le⟩, ?_⟩
  change ((latticePlaneLift basis sw (z.1, g z.1) : Plane) : Torus basis) = Q z
  rw [← he, latticePlaneLift_coe]
  rfl

private theorem finite_length_fourierLevel_near (f : P.continuousRealFourierSpace) {s : ℝ}
    {x : Torus basis} (hx : f.val x = s) (hreg : testDerivative f.val x ≠ 0) :
    ∃ U : Set (Torus basis), IsOpen U ∧ x ∈ U ∧ (μH[1] : Measure (Torus basis))
      ({q | f.val q = s} ∩ U) < ⊤ := by
  obtain ⟨sw, _, _, a, g, hg, _, hxg, hGraph⟩ := exists_fourierLevel_latticeGraph f hx hreg
  exact finite_hausdorffMeasure_near_of_latticeGraph {q | f.val q = s} sw a g hg hxg hGraph

/-- A regular Fourier level has finite length. -/
theorem measure_hausdorff_regularFourierLevel_lt_top (f : P.continuousRealFourierSpace) {s : ℝ}
    (hs : IsRegularFourierLevel f s) : (μH[1] : Measure (Torus basis)) {q | f.val q = s} < ⊤ := by
  let H := {q : Torus basis | f.val q = s}
  have hK : IsCompact H := (isClosed_eq f.val.continuous continuous_const).isCompact
  have hLocal (x : H) := finite_length_fourierLevel_near f x.property (hs x x.property)
  choose U ho hx hfin using hLocal
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U ho (fun x hx' => mem_iUnion.mpr ⟨⟨x, hx'⟩, hx ⟨x, hx'⟩⟩)
  have hCover : H ⊆ ⋃ x ∈ S, H ∩ U x := by
    intro x hx'
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hS hx')
    obtain ⟨hy', hU⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy', hx', hU⟩⟩
  exact (measure_mono hCover).trans_lt ((measure_biUnion_finset_le S (fun x => H ∩ U x)).trans_lt
    (ENNReal.sum_lt_top.mpr (fun x _ => hfin x)))

end MinMax.FlatTorus
