import MinMax.FlatTorus.TorusAreaNormalization
import MinMax.FlatTorus.TorusParityRepresentatives

/-!
# Area change on inessential disagreement carriers

At a fixed lattice label and a fixed indicator filling, the phase
change between two relative densities is the exponential of the
canonical signed area of their half-difference. On a common
inessential carrier these signed areas add as a real cocycle.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The half-area phase of a density measured with flat area. -/
noncomputable def torusAreaHalfPhase (u : Lp ℝ 1 (latticeArea basis)) : Circle :=
  densityHalfAreaPhase basis (areaProbabilityDensity basis u)

private theorem ae_integer_areaProbabilityDensity (u : Lp ℝ 1 (latticeArea basis))
    (h : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, u x = k) :
    ∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, areaProbabilityDensity basis u x = k := by
  rw [ae_latticeArea_eq_probability] at h
  filter_upwards [coeFn_areaProbabilityDensity u, h] with x hx ⟨k, hk⟩
  exact ⟨k, hx.trans hk⟩

/-- Half-area phases converge when the flat-area boundary evaluations
and the `L¹` parities converge under a common variation bound. -/
theorem tendsto_torusAreaHalfPhase_of_boundary_and_parity {ι : Type*} {l : Filter ι}
    (u : ι → Lp ℝ 1 (latticeArea basis)) (v : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ i, ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, u i x = k)
    (hv : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, v x = k)
    {B : ℝ} (hB : 0 ≤ B)
    (hUVar : ∀ i, TorusVariationBound (areaProbabilityDensity basis (u i)) B)
    (hVVar : TorusVariationBound (areaProbabilityDensity basis v) B)
    (hBoundary : ∀ ω : SmoothTorusOneForm basis,
      Tendsto (fun i => areaDensityBoundary ω.val ω.property (u i)) l (𝓝 (areaDensityBoundary ω.val ω.property v)))
    (hParity : Tendsto (densityParity ∘ u) l (𝓝 (densityParity v))) :
    Tendsto (torusAreaHalfPhase ∘ u) l (𝓝 (torusAreaHalfPhase v)) := by
  obtain ⟨θ, hθ⟩ := exists_continuous_densityHalfAreaPhase (basis := basis) B hB
  let N := areaProbabilityDensity basis
  let data (a : Lp ℝ 1 (latticeArea basis)) := (densityBoundaryTrace basis (N a), densityParity (N a))
  choose hU hUE using fun i => hθ (N (u i)) (ae_integer_areaProbabilityDensity (u i) (hu i)) (hUVar i)
  obtain ⟨hV, hVE⟩ := hθ (N v) (ae_integer_areaProbabilityDensity v hv) hVVar
  let d (i : ι) : range (densityAreaData basis B) := ⟨data (u i), hU i⟩
  let e : range (densityAreaData basis B) := ⟨data v, hV⟩
  have hTrace (ω : SmoothTorusOneForm basis) :
      Tendsto (fun i => densityBoundaryTrace basis (N (u i)) ω) l (𝓝 (densityBoundaryTrace basis (N v) ω)) := by
    have hEval (a : Lp ℝ 1 (latticeArea basis)) :
        areaDensityBoundary ω.val ω.property a / |signedLatticeArea basis| = densityBoundaryTrace basis (N a) ω := by
      rw [areaDensityBoundary_eq_normalized, mul_comm, mul_div_cancel_right₀ _ (abs_ne_zero.mpr
        (signedLatticeArea_ne_zero basis))]
    simpa only [hEval] using (hBoundary ω).div_const |signedLatticeArea basis|
  have hP : Tendsto (fun i => densityParity (N (u i))) l (𝓝 (densityParity (N v))) := by
    have h := ((continuous_areaProbabilityDensity basis).tendsto (densityParity v)).comp hParity
    change Tendsto (fun i => N (densityParity (u i))) l (𝓝 (N (densityParity v))) at h
    simpa only [N, areaProbabilityDensity_densityParity] using h
  have hD : Tendsto d l (𝓝 e) := tendsto_subtype_rng.mpr ((tendsto_pi_nhds.mpr hTrace).prodMk_nhds hP)
  have h := (θ.continuous.tendsto e).comp hD
  have he : θ ∘ d = torusAreaHalfPhase ∘ u := funext hUE
  rwa [he, hVE] at h

/-- The canonical density of a represented half-difference gives the
phase correction between same-parity integral representatives. -/
theorem torusAreaHalfPhase_eq_mul_canonicalHalfDifference
    (U V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hLabel : U univ = V univ)
    (u v : Lp ℝ 1 (latticeArea basis)) (hu : HasTorusRelativeDensity U u)
    (hv : HasTorusRelativeDensity V v) (hParity : densityParity u = densityParity v)
    {H : Set (Torus basis)} (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    (hD : ∃ D : SupportedLoopFamily H, D.Represents ((1 / 2 : ℝ) • (U - V))) :
    torusAreaHalfPhase u =
      areaExp (canonicalLoopFamilyArea hH hI hD) * torusAreaHalfPhase v := by
  let a := canonicalLoopFamilyFilling hH hI hD
  have hArea (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property (u - (2 : ℝ) • a) = areaDensityBoundary ω.val ω.property v := by
    have ha : areaDensityBoundary ω.val ω.property a = vectorMeasureOneFormEval ((1 / 2 : ℝ) • (U - V)) ω.val :=
      canonicalLoopFamilyFilling_boundary hH hI hD ω.val ω.property
    rw [map_sub, map_smul, smul_eq_mul, hu.2 ω.val ω.property, hv.2 ω.val ω.property, hLabel, ha,
      vectorMeasureOneFormEval_smul, vectorMeasureOneFormEval_sub]
    ring
  have hTrace : densityBoundaryTrace basis (areaProbabilityDensity basis u - (2 : ℝ) • areaProbabilityDensity basis a) =
      densityBoundaryTrace basis (areaProbabilityDensity basis v) := by
    funext ω
    have h := (areaDensityBoundary_eq_normalized (u - (2 : ℝ) • a) ω).symm.trans
      ((hArea ω).trans (areaDensityBoundary_eq_normalized v ω))
    simp only [map_sub, map_smul] at h
    exact (mul_left_cancel₀ (abs_ne_zero.mpr (signedLatticeArea_ne_zero basis))) h
  have hP := congrArg (areaProbabilityDensity basis) hParity
  rw [areaProbabilityDensity_densityParity, areaProbabilityDensity_densityParity] at hP
  have h := densityHalfAreaPhase_eq_mul_of_half_difference
    (ae_integer_areaProbabilityDensity u hu.1) (ae_integer_areaProbabilityDensity v hv.1)
    (ae_integer_areaProbabilityDensity a (canonicalLoopFamilyFilling_ae_integer hH hI hD)) hTrace hP
  simpa only [torusAreaHalfPhase, integral_areaProbabilityDensity, a, canonicalLoopFamilyArea] using h

private theorem canonicalLoopFamilyArea_congr {H : Set (Torus basis)}
    (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    {D E : VectorMeasure (Torus basis) Plane} (h : D = E)
    (hD : ∃ F : SupportedLoopFamily H, F.Represents D) (hE : ∃ F : SupportedLoopFamily H, F.Represents E) :
    canonicalLoopFamilyArea hH hI hD = canonicalLoopFamilyArea hH hI hE := by
  subst E
  rfl

/-- The canonical half-difference areas form a real cocycle whenever
the three half-differences are represented on the same inessential carrier. -/
theorem canonicalHalfDifferenceArea_cocycle {H : Set (Torus basis)}
    (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    (U V W : VectorMeasure (Torus basis) Plane)
    (hUV : ∃ D : SupportedLoopFamily H, D.Represents ((1 / 2 : ℝ) • (U - V)))
    (hVW : ∃ D : SupportedLoopFamily H, D.Represents ((1 / 2 : ℝ) • (V - W)))
    (hUW : ∃ D : SupportedLoopFamily H, D.Represents ((1 / 2 : ℝ) • (U - W))) :
    canonicalLoopFamilyArea hH hI hUV + canonicalLoopFamilyArea hH hI hVW =
      canonicalLoopFamilyArea hH hI hUW := by
  let hAdd : ∃ D : SupportedLoopFamily H, D.Represents ((1 / 2 : ℝ) • (U - V) + (1 / 2 : ℝ) • (V - W)) :=
    ⟨hUV.choose.concat hVW.choose, SupportedLoopFamily.represents_concat hUV.choose_spec hVW.choose_spec⟩
  have hDiff : (1 / 2 : ℝ) • (U - V) + (1 / 2 : ℝ) • (V - W) = (1 / 2 : ℝ) • (U - W) := by
    apply VectorMeasure.ext
    intro s hs
    simp only [add_apply, smul_apply, sub_apply, ← smul_add]
    congr 1
    abel
  exact (canonicalLoopFamilyArea_add hH hI hUV hVW).symm.trans
    (canonicalLoopFamilyArea_congr hH hI hDiff hAdd hUW)

end MinMax.FlatTorus
