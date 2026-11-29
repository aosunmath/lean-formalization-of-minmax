import MinMax.FlatTorus.FourierRectifiability
import MinMax.FlatTorus.LatticeAreaCoordinates
import MinMax.VolumeSpectrum.RegularZeroGraphs

/-!
# Local graphs of Fourier nodal sets on a flat torus

Four translations of the product stereographic chart cover the torus.
Translation preserves the Fourier space, so each chart has only finitely
many possible failures of the regular defining equation.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped Topology

private noncomputable def normalizedArctan :
    ℝ ≃ₜ Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
  let arctanInInterval (x : ℝ) : Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
    ⟨Real.arctan x / Real.pi, by
      constructor
      · apply (lt_div_iff₀ Real.pi_pos).mpr
        linarith [Real.neg_pi_div_two_lt_arctan x]
      · apply (div_lt_iff₀ Real.pi_pos).mpr
        have heq : (-(1 / 2 : ℝ) + 1) * Real.pi = Real.pi / 2 := by ring
        rw [heq]
        exact Real.arctan_lt_pi_div_two x⟩
  apply (StrictMono.orderIsoOfSurjective arctanInInterval ?_ ?_).toHomeomorph
  · intro x y hxy
    exact div_lt_div_of_pos_right (Real.arctan_strictMono hxy) Real.pi_pos
  · intro t
    have ht : t.val * Real.pi ∈ range Real.arctan := by
      rw [Real.range_arctan]
      have hlo := mul_lt_mul_of_pos_right t.property.1 Real.pi_pos
      have hhi := mul_lt_mul_of_pos_right t.property.2 Real.pi_pos
      exact ⟨by linarith, by linarith⟩
    obtain ⟨x, hx⟩ := ht
    refine ⟨x, Subtype.ext ?_⟩
    change Real.arctan x / Real.pi = t.val
    exact (div_eq_iff Real.pi_ne_zero).mpr hx

private noncomputable def omittedCirclePoint : UnitAddCircle := (-(1 / 2 : ℝ) : UnitAddCircle)

private theorem omittedCirclePoint_ne_zero : omittedCirclePoint ≠ 0 := by
  intro h
  have h' : ((-(1 / 2 : ℝ) : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := h
  exact (by norm_num : -(1 / 2 : ℝ) ≠ 0)
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show -(1 / 2 : ℝ) ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) by norm_num)
      (show (0 : ℝ) ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) by norm_num)).mp h')

private theorem isOpenEmbedding_rationalCircleCoordinate : IsOpenEmbedding rationalCircleCoordinate := by
  exact ((AddCircle.openPartialHomeomorphCoe 1 (-(1 / 2 : ℝ))).isOpenEmbedding_restrict).comp
    normalizedArctan.isOpenEmbedding

private theorem exists_rationalCircleCoordinate_of_ne_omitted {u : UnitAddCircle}
    (hu : u ≠ omittedCirclePoint) : ∃ t : ℝ, rationalCircleCoordinate t = u := by
  let e := AddCircle.openPartialHomeomorphCoe 1 (-(1 / 2 : ℝ))
  have ht : u ∈ e.target := hu
  obtain ⟨t, ht'⟩ := normalizedArctan.surjective ⟨e.symm u, e.map_target ht⟩
  refine ⟨t, ?_⟩
  have he : rationalCircleCoordinate t = e (normalizedArctan t).val := rfl
  rw [he, ht']
  exact e.right_inv ht

/-- The product stereographic parametrization is an open embedding. -/
theorem isOpenEmbedding_torusRationalChart (basis : LatticeBasis) :
    IsOpenEmbedding (torusRationalChart basis) := by
  have h := (latticeCoordinateHomeomorph basis).isOpenEmbedding.comp
    (isOpenEmbedding_rationalCircleCoordinate.prodMap isOpenEmbedding_rationalCircleCoordinate)
  convert h using 1
  funext t
  exact torusRationalChart_eq basis t

private noncomputable def realChartShift : Bool → ℝ
  | false => 0
  | true => -(1 / 2 : ℝ)

private noncomputable def circleChartShift (i : Bool) : UnitAddCircle :=
  (realChartShift i : UnitAddCircle)

/-- Four half-period translations of the product chart. -/
noncomputable def torusNodalChart (basis : LatticeBasis) (i : Bool × Bool) (t : ℝ × ℝ) :
    Torus basis :=
  latticeCoordinates basis (circleChartShift i.1, circleChartShift i.2) + torusRationalChart basis t

theorem isOpenEmbedding_torusNodalChart (basis : LatticeBasis) (i : Bool × Bool) :
    IsOpenEmbedding (torusNodalChart basis i) := by
  let shift := latticeCoordinates basis (circleChartShift i.1, circleChartShift i.2)
  exact (Homeomorph.addLeft shift).isOpenEmbedding.comp (isOpenEmbedding_torusRationalChart basis)

private theorem exists_shift_rationalCircleCoordinate (u : UnitAddCircle) :
    ∃ (i : Bool) (t : ℝ), circleChartShift i + rationalCircleCoordinate t = u := by
  by_cases hu : u = omittedCirclePoint
  · obtain ⟨t, ht⟩ := exists_rationalCircleCoordinate_of_ne_omitted omittedCirclePoint_ne_zero.symm
    exact ⟨true, t, by rw [ht, add_zero, hu]; rfl⟩
  · obtain ⟨t, ht⟩ := exists_rationalCircleCoordinate_of_ne_omitted hu
    exact ⟨false, t, by change 0 + rationalCircleCoordinate t = u; rwa [zero_add]⟩

theorem exists_torusNodalChart_eq (basis : LatticeBasis) (x : Torus basis) :
    ∃ (i : Bool × Bool) (t : ℝ × ℝ), torusNodalChart basis i t = x := by
  obtain ⟨⟨u, v⟩, rfl⟩ := latticeCoordinates_surjective basis x
  obtain ⟨i, s, hs⟩ := exists_shift_rationalCircleCoordinate u
  obtain ⟨j, t, ht⟩ := exists_shift_rationalCircleCoordinate v
  refine ⟨(i, j), (s, t), ?_⟩
  rw [torusNodalChart, torusRationalChart_eq, ← map_add]
  exact congrArg (latticeCoordinates basis) (Prod.ext hs ht)

/-- Outside a finite set on the torus, each nodal point has a local `C²` graph
in one of the four open stereographic charts. -/
theorem LatticePolygon.fourierNodal_localGraphs_off_finite {basis : LatticeBasis}
    (P : LatticePolygon basis) {f : Torus basis → ℂ}
    (hf : f ∈ P.fourierSpace) (hf₀ : f ≠ 0) :
    ∃ bad : Set (Torus basis), bad.Finite ∧ ∀ x ∉ bad, f x = 0 →
      ∃ (i : Bool × Bool) (t : ℝ × ℝ), torusNodalChart basis i t = x ∧
        ((∃ g : ℝ → ℝ, ContDiffAt ℝ 2 g t.1 ∧ g t.1 = t.2 ∧
            ∀ᶠ u in 𝓝 t, f (torusNodalChart basis i u) = 0 ↔ u.2 = g u.1) ∨
         (∃ g : ℝ → ℝ, ContDiffAt ℝ 2 g t.2 ∧ g t.2 = t.1 ∧
            ∀ᶠ u in 𝓝 t, f (torusNodalChart basis i u) = 0 ↔ u.1 = g u.2)) := by
  let shift (i : Bool × Bool) := latticeCoordinates basis (circleChartShift i.1, circleChartShift i.2)
  let fᵢ (i : Bool × Bool) (x : Torus basis) := f (shift i + x)
  have htranslated (i : Bool × Bool) : fᵢ i ∈ P.fourierSpace := P.translate_mem_fourierSpace hf _
  have hnonzero (i : Bool × Bool) : fᵢ i ≠ 0 := by
    intro h
    apply hf₀
    funext x
    have h' := congrFun h (-shift i + x)
    simpa [fᵢ, ← add_assoc] using h'
  have hlocal (i : Bool × Bool) :=
    P.fourierNodal_regularEquation_rationalChart (htranslated i) (hnonzero i)
  choose bad hfin hreg using hlocal
  let E := ⋃ i, torusNodalChart basis i '' bad i
  refine ⟨E, finite_iUnion fun i => (hfin i).image _, fun x hx hd => ?_⟩
  obtain ⟨i, t, ht⟩ := exists_torusNodalChart_eq basis x
  have ht' : t ∉ bad i := by
    intro ht'
    exact hx (mem_iUnion.mpr ⟨i, t, ht', ht⟩)
  obtain ⟨F, hF, hzero, hderiv, hnear⟩ := hreg i t ht' (by
    change f (torusNodalChart basis i t) = 0
    rwa [ht])
  refine ⟨i, t, ht, ?_⟩
  rcases exists_graph_of_regularEquation (hF 2).contDiffAt (by norm_num) hderiv with h | h
  · obtain ⟨g, hg, hgt, hgraph⟩ := h
    refine Or.inl ⟨g, hg, hgt, ?_⟩
    filter_upwards [hnear, hgraph] with u hu hu'
    exact hu.trans (hzero ▸ hu')
  · obtain ⟨g, hg, hgt, hgraph⟩ := h
    refine Or.inr ⟨g, hg, hgt, ?_⟩
    filter_upwards [hnear, hgraph] with u hu hu'
    exact hu.trans (hzero ▸ hu')

/-- Near each regular nodal point, the negative Fourier sublevel is locally
described by a choice of sides of the graph. The finite exceptional set has
zero perimeter measure. -/
theorem LatticePolygon.fourierRealNodal_localSides_off_finite {basis : LatticeBasis}
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) (hf : f ≠ 0) :
    ∃ bad : Set (Torus basis), bad.Finite ∧ P.fourierPerimeterMeasure f bad = 0 ∧
      ∀ x ∉ bad, f.val x = 0 →
      ∃ (i : Bool × Bool) (chart : ℝ × ℝ → Torus basis) (a : ℝ) (g : ℝ → ℝ),
        (chart = torusNodalChart basis i ∨ chart = torusNodalChart basis i ∘ Prod.swap) ∧
        IsOpenEmbedding chart ∧ chart (a, g a) = x ∧
        ∃ (r s : ℝ) (above below : Bool), 0 < r ∧ 0 < s ∧ ContDiffOn ℝ 2 g (Metric.ball a r) ∧
          ∀ b ∈ Metric.ball a r, ∀ c ∈ Ioo (-s) s,
            (f.val (chart (b, g b + c)) = 0 ↔ c = 0) ∧
            (f.val (chart (b, g b + c)) < 0 ↔
              (0 < c ∧ above = true) ∨ (c < 0 ∧ below = true)) := by
  obtain ⟨G, hG, hG₀, heq⟩ := P.exists_complexFourier_sameNodalSet f hf
  obtain ⟨bad, hbad, hlocal⟩ := P.fourierNodal_localGraphs_off_finite hG hG₀
  refine ⟨bad, hbad, hbad.measure_zero _, fun x hx hd => ?_⟩
  obtain ⟨i, t, ht, hgraph | hgraph⟩ := hlocal x hx ((heq x).mp hd)
  · let chart := torusNodalChart basis i
    have ho := isOpenEmbedding_torusNodalChart basis i
    obtain ⟨g, hg, hg₀, hnear⟩ := hgraph
    refine ⟨i, chart, t.1, g, Or.inl rfl, ho, ?_, ?_⟩
    · rw [hg₀]
      exact ht
    · apply exists_constant_signs_near_zeroGraph (f.val.continuous.comp ho.continuous) hg
      rw [hg₀]
      exact hnear.mono fun y hy => (heq (chart y)).trans hy
  · let chart := torusNodalChart basis i ∘ Prod.swap
    have hs := (Homeomorph.prodComm ℝ ℝ).isOpenEmbedding
    have ho : IsOpenEmbedding chart := (isOpenEmbedding_torusNodalChart basis i).comp hs
    obtain ⟨g, hg, hg₀, hnear⟩ := hgraph
    refine ⟨i, chart, t.2, g, Or.inr rfl, ho, ?_, ?_⟩
    · rw [hg₀]
      exact ht
    · apply exists_constant_signs_near_zeroGraph (f.val.continuous.comp ho.continuous) hg
      rw [hg₀]
      have hswap : Tendsto Prod.swap (𝓝 t.swap) (𝓝 t) := hs.continuous.continuousAt
      exact (hswap.eventually hnear).mono fun y hy => (heq (chart y)).trans hy

private noncomputable def arctanCoordinate (a x : ℝ) : ℝ := a + Real.arctan x / Real.pi

private noncomputable def tanCoordinate (a y : ℝ) : ℝ := Real.tan ((y - a) * Real.pi)

private theorem tanCoordinate_arctanCoordinate (a x : ℝ) :
    tanCoordinate a (arctanCoordinate a x) = x := by
  unfold tanCoordinate arctanCoordinate
  rw [add_sub_cancel_left, div_mul_cancel₀ _ Real.pi_ne_zero, Real.tan_arctan]

private theorem arctanCoordinate_mem_interval (a x : ℝ) :
    arctanCoordinate a x ∈ Ioo (a - 1 / 2) (a + 1 / 2) := by
  have hx := (normalizedArctan x).property
  change Real.arctan x / Real.pi ∈ Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) at hx
  unfold arctanCoordinate
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem tanCoordinate_angle_mem (a y : ℝ) (hy : y ∈ Ioo (a - 1 / 2) (a + 1 / 2)) :
    (y - a) * Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hlow := mul_lt_mul_of_pos_right (show -1 / 2 < y - a by linarith [hy.1]) Real.pi_pos
  have hhigh := mul_lt_mul_of_pos_right (show y - a < 1 / 2 by linarith [hy.2]) Real.pi_pos
  exact ⟨by linarith, by linarith⟩

private theorem arctanCoordinate_tanCoordinate (a y : ℝ)
    (hy : y ∈ Ioo (a - 1 / 2) (a + 1 / 2)) : arctanCoordinate a (tanCoordinate a y) = y := by
  have h := tanCoordinate_angle_mem a y hy
  unfold arctanCoordinate tanCoordinate
  rw [Real.arctan_tan h.1 h.2, mul_div_cancel_right₀ _ Real.pi_ne_zero]
  ring

private theorem contDiff_arctanCoordinate (a : ℝ) : ContDiff ℝ 2 (arctanCoordinate a) :=
  contDiff_const.add (Real.contDiff_arctan.div_const _)

private theorem contDiffAt_tanCoordinate {a y : ℝ} (hy : y ∈ Ioo (a - 1 / 2) (a + 1 / 2)) :
    ContDiffAt ℝ 2 (tanCoordinate a) y :=
  (Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo (tanCoordinate_angle_mem a y hy)).ne').comp y
    ((contDiffAt_id.sub contDiffAt_const).mul contDiffAt_const)

private theorem torusNodalChart_eq_realLatticeCoordinates
    (basis : LatticeBasis) (i : Bool × Bool) (t : ℝ × ℝ) :
    torusNodalChart basis i t = realLatticeCoordinates basis
      (arctanCoordinate (realChartShift i.1) t.1, arctanCoordinate (realChartShift i.2) t.2) := by
  rw [torusNodalChart, torusRationalChart_eq, ← map_add]
  congr 1

private theorem transfer_local_graph_to_real_coordinates {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    {a b x : ℝ} (hg : ContDiffAt ℝ 2 g x)
    (hnear : ∀ᶠ y in 𝓝 (x, g x),
      f (arctanCoordinate a y.1, arctanCoordinate b y.2) = 0 ↔ y.2 = g y.1) :
    ∃ h : ℝ → ℝ, ContDiffAt ℝ 2 h (arctanCoordinate a x) ∧
      h (arctanCoordinate a x) = arctanCoordinate b (g x) ∧
      ∀ᶠ y in 𝓝 (arctanCoordinate a x, arctanCoordinate b (g x)), f y = 0 ↔ y.2 = h y.1 := by
  let u := arctanCoordinate a x
  let v := arctanCoordinate b (g x)
  let h := arctanCoordinate b ∘ g ∘ tanCoordinate a
  let inverse (y : ℝ × ℝ) := (tanCoordinate a y.1, tanCoordinate b y.2)
  have hu := arctanCoordinate_mem_interval a x
  have hv := arctanCoordinate_mem_interval b (g x)
  have hau : tanCoordinate a u = x := tanCoordinate_arctanCoordinate a x
  have hbv : tanCoordinate b v = g x := tanCoordinate_arctanCoordinate b (g x)
  have hiA := contDiffAt_tanCoordinate hu
  have hiB := contDiffAt_tanCoordinate hv
  have hg' : ContDiffAt ℝ 2 g (tanCoordinate a u) := hau.symm ▸ hg
  have hh : ContDiffAt ℝ 2 h u := (contDiff_arctanCoordinate b).contDiffAt.comp u (hg'.comp u hiA)
  refine ⟨h, hh, congrArg (arctanCoordinate b ∘ g) hau, ?_⟩
  have h₁ : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (u, v) := continuousAt_fst
  have h₂ : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (u, v) := continuousAt_snd
  have hcont : ContinuousAt inverse (u, v) :=
    (hiA.continuousAt.comp_of_eq h₁ rfl).prodMk (hiB.continuousAt.comp_of_eq h₂ rfl)
  have htend : Tendsto inverse (𝓝 (u, v)) (𝓝 (x, g x)) := by
    have heq : inverse (u, v) = (x, g x) := Prod.ext hau hbv
    rw [← heq]
    exact hcont
  have hbounds : ∀ᶠ y in 𝓝 (u, v),
      y.1 ∈ Ioo (a - 1 / 2) (a + 1 / 2) ∧ y.2 ∈ Ioo (b - 1 / 2) (b + 1 / 2) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hu, hv⟩
  filter_upwards [htend.eventually hnear, hbounds] with y hy hy'
  change (f (arctanCoordinate a (tanCoordinate a y.1), arctanCoordinate b (tanCoordinate b y.2)) = 0 ↔
    tanCoordinate b y.2 = g (tanCoordinate a y.1)) at hy
  have hyB := arctanCoordinate_tanCoordinate b y.2 hy'.2
  rw [arctanCoordinate_tanCoordinate a y.1 hy'.1, hyB] at hy
  refine hy.trans ⟨fun hz => ?_, fun hz => ?_⟩
  · exact hyB.symm.trans (congrArg (arctanCoordinate b) hz)
  · have hz' := congrArg (tanCoordinate b) hz
    exact hz'.trans (tanCoordinate_arctanCoordinate b _)

/-- Local nodal graphs of a real Fourier polynomial can be written in affine
lattice coordinates, with either axis serving as the graph parameter. -/
theorem LatticePolygon.fourierRealNodal_localGraphs_realLatticeCoordinates {basis : LatticeBasis}
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) (hf : f ≠ 0) :
    ∃ bad : Set (Torus basis), bad.Finite ∧ P.fourierPerimeterMeasure f bad = 0 ∧
      ∀ x ∉ bad, f.val x = 0 →
        ∃ (swapAxes : Bool) (c d u : ℝ) (g : ℝ → ℝ),
          ContDiffAt ℝ 2 g u ∧ (u, g u) ∈ openLatticeCell c d ∧
          realLatticeCoordinates basis (latticeAxisOrder swapAxes (u, g u)) = x ∧
          ∀ᶠ z in 𝓝 (u, g u),
            f.val (realLatticeCoordinates basis (latticeAxisOrder swapAxes z)) = 0 ↔ z.2 = g z.1 := by
  obtain ⟨G, hG, hG₀, heq⟩ := P.exists_complexFourier_sameNodalSet f hf
  obtain ⟨bad, hbad, hlocal⟩ := P.fourierNodal_localGraphs_off_finite hG hG₀
  refine ⟨bad, hbad, hbad.measure_zero _, fun x hx hz => ?_⟩
  have transfer (swapAxes : Bool) (a b s : ℝ) (g : ℝ → ℝ) (hg : ContDiffAt ℝ 2 g s)
      (hp : realLatticeCoordinates basis (latticeAxisOrder swapAxes
        (arctanCoordinate a s, arctanCoordinate b (g s))) = x)
      (hnear : ∀ᶠ y in 𝓝 (s, g s),
        f.val (realLatticeCoordinates basis (latticeAxisOrder swapAxes
          (arctanCoordinate a y.1, arctanCoordinate b y.2))) = 0 ↔ y.2 = g y.1) :
      ∃ (c d u : ℝ) (g : ℝ → ℝ),
        ContDiffAt ℝ 2 g u ∧ (u, g u) ∈ openLatticeCell c d ∧
        realLatticeCoordinates basis (latticeAxisOrder swapAxes (u, g u)) = x ∧
        ∀ᶠ z in 𝓝 (u, g u),
          f.val (realLatticeCoordinates basis (latticeAxisOrder swapAxes z)) = 0 ↔ z.2 = g z.1 := by
    obtain ⟨k, hk, hk₀, hlocal⟩ := transfer_local_graph_to_real_coordinates
      (f := fun z => f.val (realLatticeCoordinates basis (latticeAxisOrder swapAxes z))) hg hnear
    refine ⟨a - 1 / 2, b - 1 / 2, arctanCoordinate a s, k, hk, ?_, ?_, ?_⟩
    · rw [hk₀]
      unfold openLatticeCell
      have ha : a - 1 / 2 + 1 = a + 1 / 2 := by ring
      have hb : b - 1 / 2 + 1 = b + 1 / 2 := by ring
      rw [ha, hb]
      exact ⟨arctanCoordinate_mem_interval a s, arctanCoordinate_mem_interval b (g s)⟩
    · rwa [hk₀]
    · rwa [hk₀]
  obtain ⟨i, t, ht, hgraph | hgraph⟩ := hlocal x hx ((heq x).mp hz)
  · obtain ⟨g, hg, hg₀, hnear⟩ := hgraph
    refine ⟨false, transfer false (realChartShift i.1) (realChartShift i.2) t.1 g hg ?_ ?_⟩
    · rw [hg₀]
      simpa only [latticeAxisOrder, Homeomorph.refl_apply, id_eq,
        ← torusNodalChart_eq_realLatticeCoordinates] using ht
    · rw [hg₀]
      filter_upwards [hnear] with y hy
      simpa only [latticeAxisOrder, Homeomorph.refl_apply, id_eq,
        ← torusNodalChart_eq_realLatticeCoordinates] using (heq (torusNodalChart basis i y)).trans hy
  · obtain ⟨g, hg, hg₀, hnear⟩ := hgraph
    refine ⟨true, transfer true (realChartShift i.2) (realChartShift i.1) t.2 g hg ?_ ?_⟩
    · rw [hg₀]
      change realLatticeCoordinates basis
        (arctanCoordinate (realChartShift i.1) t.1, arctanCoordinate (realChartShift i.2) t.2) = x
      rwa [← torusNodalChart_eq_realLatticeCoordinates]
    · rw [hg₀]
      have hswap : Tendsto Prod.swap (𝓝 t.swap) (𝓝 t) := continuous_swap.continuousAt
      filter_upwards [hswap.eventually hnear] with y hy
      change f.val (realLatticeCoordinates basis
        (arctanCoordinate (realChartShift i.1) y.2, arctanCoordinate (realChartShift i.2) y.1)) = 0 ↔
          y.2 = g y.1
      simpa only [torusNodalChart_eq_realLatticeCoordinates, Prod.fst_swap, Prod.snd_swap] using
        (heq (torusNodalChart basis i y.swap)).trans hy

end MinMax.FlatTorus
