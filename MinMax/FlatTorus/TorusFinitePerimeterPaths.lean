import Mathlib.Topology.Connected.PathConnected
import MinMax.FlatTorus.TorusFourierThresholds
import MinMax.FlatTorus.TorusIndicatorIntersection

/-!
# Flat paths through finite-perimeter indicator fillings

Fourier superlevels range continuously from the entire torus to the
empty set. Intersecting with a fixed finite-perimeter indicator gives
a path whose every member has finite perimeter.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal unitInterval

/-- The finite-perimeter part of the torus indicator space. -/
abbrev FinitePerimeterFilling (basis : LatticeBasis) :=
  {f : IndicatorFilling (latticeArea basis) // torusAreaDensityPerimeter f.val ≠ ∞}

/-- The empty finite-perimeter filling. -/
noncomputable def emptyFinitePerimeterFilling (basis : LatticeBasis) : FinitePerimeterFilling basis := by
  let z : IndicatorFilling (latticeArea basis) := ⟨0, by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 1) (μ := latticeArea basis)] with x hx
    exact Or.inl (by simpa using hx)⟩
  let U : VectorMeasure (Torus basis) Plane := 0
  have hFin : IsFiniteMeasure U.variation := by
    change IsFiniteMeasure (0 : VectorMeasure (Torus basis) Plane).variation
    rw [VectorMeasure.variation_zero]
    infer_instance
  exact ⟨z, (torusAreaDensityPerimeter_ne_top_iff z.val).mpr ⟨U, hFin, fun ω => by
    change areaDensityBoundary ω.val ω.property 0 = vectorMeasureOneFormEval 0 ω.val
    rw [map_zero, vectorMeasureOneFormEval_zero]⟩⟩

/-- Some real lattice Fourier polynomial is nonconstant. -/
theorem exists_nonconstant_torus_fourier (basis : LatticeBasis) :
    ∃ (P : LatticePolygon basis) (f : P.continuousRealFourierSpace),
      ∀ t : ℝ, f.val ≠ ContinuousMap.const (Torus basis) t := by
  obtain ⟨P, hP⟩ := LatticePolygon.exists_count_ge basis 2
  refine ⟨P, ?_⟩
  by_contra! h
  let eval : P.continuousRealFourierSpace →ₗ[ℝ] ℝ :=
    ⟨⟨fun f => f.val 0, by intro f g; rfl⟩, by intro c f; rfl⟩
  have hInj : Injective eval := by
    intro f g he
    obtain ⟨t, ht⟩ := h f
    obtain ⟨s, hs⟩ := h g
    have hts : t = s := by
      change f.val (0 : Torus basis) = g.val (0 : Torus basis) at he
      rwa [ht, hs] at he
    apply Subtype.ext
    rw [ht, hs, hts]
  have hDim := LinearMap.finrank_le_finrank_of_injective hInj
  rw [P.finrank_continuousRealFourierSpace, Module.finrank_self] at hDim
  omega

set_option maxHeartbeats 1000000 in
/-- A nonconstant Fourier polynomial gives a path to the empty filling by
intersecting the original filling with its successive superlevels. -/
theorem finitePerimeterFilling_exists_fourier_path {basis : LatticeBasis} (f : FinitePerimeterFilling basis)
    (P : LatticePolygon basis) (p : P.continuousRealFourierSpace)
    (hp : ∀ t : ℝ, p.val ≠ ContinuousMap.const (Torus basis) t) :
    ∃ γ : Path f (emptyFinitePerimeterFilling basis), ∀ s, ∃ t : ℝ, (γ s).val =
      f.val.inter (negativeIndicatorFilling (latticeArea basis) (P.fourierThreshold p t).val) := by
  let μ := latticeArea basis
  obtain ⟨U, hUfin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff f.val.val).mp f.property
  let _ := hUfin
  let a (t : ℝ) : C(Torus basis, ℝ) := (P.fourierThreshold p t).val
  let B (t : ℝ) : IndicatorFilling μ := negativeIndicatorFilling μ (a t)
  have haCont : Continuous a := by
    have hc : Continuous (fun t : ℝ => t • (1 : C(Torus basis, ℝ)) - p.val) :=
      (continuous_id.smul continuous_const).sub continuous_const
    apply hc.congr
    intro t
    ext x
    simp [a, LatticePolygon.fourierThreshold]
  have haNe (t : ℝ) : P.fourierThreshold p t ≠ 0 := by
    intro h
    have h' := congrArg Subtype.val h
    change ContinuousMap.const (Torus basis) t - p.val = 0 at h'
    exact hp t (sub_eq_zero.mp h').symm
  have hB : Continuous B := by
    have hRaw : Continuous (fun t => negativeFilling μ (a t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hNull := P.latticeArea_realNodal_eq_zero (P.fourierThreshold p t) (haNe t)
      exact (continuousAt_negativeFilling μ (a t) hNull).comp haCont.continuousAt
    exact hRaw.subtype_mk _
  let V (t : ℝ) := P.fourierBoundaryVectorMeasure (P.fourierThreshold p t)
  have hVfin (t : ℝ) : IsFiniteMeasure (V t).variation := by
    change IsFiniteMeasure (P.fourierBoundaryVectorMeasure (P.fourierThreshold p t)).variation
    rw [P.variation_fourierBoundaryVectorMeasure]
    infer_instance
  let F (t : ℝ) : FinitePerimeterFilling basis :=
    ⟨IndicatorFilling.inter f.val (B t), by
      let _ := hVfin t
      refine ne_top_of_le_ne_top ?_ (torusAreaDensityPerimeter_inter_le f.val (B t) U (V t) hU
        (P.areaDensityBoundary_negativeFilling (P.fourierThreshold p t)))
      exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩⟩
  have hCont : Continuous F := ((IndicatorFilling.continuous_inter_right f.val).comp hB).subtype_mk _
  let M := ‖p.val‖ + 1
  have hLo (x : Torus basis) : -M < p.val x := by
    have h := p.val.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h
    have hx := (abs_le.mp h).1
    dsimp [M]
    linarith
  have hHi (x : Torus basis) : p.val x < M := by
    have h := p.val.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h
    have hx := (abs_le.mp h).2
    dsimp [M]
    linarith
  have hNeg (t : ℝ) : negativeSet (a t) = {x | t < p.val x} := by
    ext x
    change t - p.val x < 0 ↔ t < p.val x
    exact sub_lt_zero
  have hAE (t : ℝ) : (⇑(B t).val : Torus basis → ℝ) =ᵐ[μ]
      (negativeSet (a t)).indicator (fun _ => (1 : ℝ)) := by
    exact indicatorConstLp_coeFn (p := 1) (μ := μ)
      (hs := measurableSet_negativeSet (a t)) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
  have hStart : F (-M) = f := by
    apply Subtype.ext
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [IndicatorFilling.coeFn_inter f.val (B (-M)), hAE (-M)] with x hx ht
    change (IndicatorFilling.inter f.val (B (-M))).val x = f.val.val x
    rw [hx, show (B (-M)).val x = _ from ht, indicator_of_mem (show x ∈ negativeSet (a (-M)) by
      rw [hNeg]; exact hLo x), mul_one]
  have hEnd : F M = emptyFinitePerimeterFilling basis := by
    apply Subtype.ext
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [IndicatorFilling.coeFn_inter f.val (B M), hAE M,
      Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ)] with x hx ht hzero
    change (IndicatorFilling.inter f.val (B M)).val x = (0 : Lp ℝ 1 μ) x
    rw [hx, show (B M).val x = _ from ht, indicator_of_notMem (show x ∉ negativeSet (a M) by
      rw [hNeg]; exact not_lt_of_ge (hHi x).le), mul_zero, hzero, Pi.zero_apply]
  let t (s : I) : ℝ := -M + (2 * M) * s.val
  have ht : Continuous t := continuous_const.add (continuous_const.mul continuous_subtype_val)
  have hs : F (t 0) = f := by
    rw [show t 0 = -M by simp [t], hStart]
  have he : F (t 1) = emptyFinitePerimeterFilling basis := by
    rw [show t 1 = M by simp [t]; ring, hEnd]
  exact ⟨⟨⟨F ∘ t, hCont.comp ht⟩, hs, he⟩, fun s => ⟨t s, rfl⟩⟩

/-- Every finite-perimeter indicator can be joined to the empty filling
by an `L¹`-continuous path of finite-perimeter indicators. -/
theorem finitePerimeterFilling_joined_empty {basis : LatticeBasis} (f : FinitePerimeterFilling basis) :
    Joined f (emptyFinitePerimeterFilling basis) := by
  obtain ⟨P, p, hp⟩ := exists_nonconstant_torus_fourier basis
  obtain ⟨γ, _⟩ := finitePerimeterFilling_exists_fourier_path f P p hp
  exact ⟨γ⟩

instance finitePerimeterFilling_pathConnectedSpace (basis : LatticeBasis) :
    PathConnectedSpace (FinitePerimeterFilling basis) :=
  ⟨⟨emptyFinitePerimeterFilling basis⟩, fun f g =>
    (finitePerimeterFilling_joined_empty f).trans (finitePerimeterFilling_joined_empty g).symm⟩

/-- The torus complement classes of finite-perimeter indicators form a
path-connected set in the density flat topology. -/
theorem isPathConnected_finitePerimeterFillingClasses (basis : LatticeBasis) :
    IsPathConnected {q : IndicatorFilling.ComplementQuotient (latticeArea basis) |
      ∃ f : FinitePerimeterFilling basis, IndicatorFilling.project (latticeArea basis) f.val = q} := by
  let q : FinitePerimeterFilling basis → IndicatorFilling.ComplementQuotient (latticeArea basis) :=
    fun f => IndicatorFilling.project (latticeArea basis) f.val
  change IsPathConnected (range q)
  exact isPathConnected_range (continuous_quotient_mk'.comp continuous_subtype_val)

end MinMax.FlatTorus
