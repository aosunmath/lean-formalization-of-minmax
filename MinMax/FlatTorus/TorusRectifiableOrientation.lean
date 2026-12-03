import MinMax.FlatTorus.TorusDominatedDensity
import MinMax.FlatTorus.TorusOpenArcPolarTangents
import MinMax.FlatTorus.TorusRectifiableCarrierChains

/-! # Measurable choices of unit tangent on rectifiable torus carriers -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A measurable unit field that agrees up to sign with each embedded arc's
unit polar field almost everywhere on the arc's overlap with the carrier. -/
structure IsTorusRectifiableOrientation (S : Set (Torus basis)) (v : Torus basis → Plane) : Prop where
  measurable : Measurable v
  unit : ∀ q, ‖v q‖ = 1
  aligned (γ : EmbeddedTorusArc basis) (w : Torus basis → Plane)
    (hI : Integrable w (torusPathVectorMeasure γ.initialLift γ.path γ.projects).variation)
    (hD : (torusPathVectorMeasure γ.initialLift γ.path γ.projects).variation.withDensityᵥ w =
      torusPathVectorMeasure γ.initialLift γ.path γ.projects) (hU : ∀ q, ‖w q‖ = 1) :
    ∀ᵐ q ∂((μH[1] : Measure (Torus basis)).restrict (S ∩ range γ.path)), w q = v q ∨ w q = -v q

theorem IsTorusRectifiableOrientation.mono {S T : Set (Torus basis)} {v : Torus basis → Plane}
    (hv : IsTorusRectifiableOrientation S v) (hTS : T ⊆ S) : IsTorusRectifiableOrientation T v :=
  ⟨hv.measurable, hv.unit, fun γ w hI hD hU =>
    ae_mono (Measure.restrict_mono (inter_subset_inter_left _ hTS) le_rfl) (hv.aligned γ w hI hD hU)⟩

/-- An embedded torus arc has a measurable unit polar field, with a unit
extension to the whole torus. -/
theorem exists_unit_torusArc_polar (γ : EmbeddedTorusArc basis) :
    let U := torusPathVectorMeasure γ.initialLift γ.path γ.projects
    ∃ w : Torus basis → Plane,
      Measurable w ∧ Integrable w U.variation ∧ U.variation.withDensityᵥ w = U ∧ ∀ q, ‖w q‖ = 1 := by
  classical
  intro U
  let _ := isFiniteMeasure_variation_torusPathVectorMeasure γ.initialLift γ.path γ.projects γ.lipschitz
  obtain ⟨w, hw, hI, hD, hU⟩ := exists_planeVectorMeasure_polar U
  let E := {q | ‖w q‖ = 1}
  let e : Plane := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp only [e, EuclideanSpace.single, PiLp.norm_single, norm_one]
  let v := E.piecewise w (fun _ => e)
  have hE : MeasurableSet E := measurableSet_eq_fun hw.norm measurable_const
  have hEq : w =ᵐ[U.variation] v := by
    filter_upwards [hU] with q hq
    exact (piecewise_eq_of_mem E w _ hq).symm
  refine ⟨v, hw.piecewise hE measurable_const, hI.congr hEq, (WithDensityᵥEq.congr_ae hEq).symm.trans hD, ?_⟩
  intro q
  by_cases hq : q ∈ E
  · rw [show v q = w q from piecewise_eq_of_mem E w _ hq]
    exact hq
  · rw [show v q = e from piecewise_eq_of_notMem E w _ hq]
    exact he

/-- A unit polar field of an embedded arc is an orientation of its trace. -/
theorem EmbeddedTorusArc.isTorusRectifiableOrientation_of_polar (γ : EmbeddedTorusArc basis)
    {v : Torus basis → Plane} (hv : Measurable v) (hU : ∀ q, ‖v q‖ = 1)
    (hI : Integrable v (torusPathVectorMeasure γ.initialLift γ.path γ.projects).variation)
    (hD : (torusPathVectorMeasure γ.initialLift γ.path γ.projects).variation.withDensityᵥ v =
      torusPathVectorMeasure γ.initialLift γ.path γ.projects) :
    IsTorusRectifiableOrientation (range γ.path) v := by
  refine ⟨hv, hU, fun η w hwI hwD hwU => ?_⟩
  exact (ae_parallelogramDet_polar_eq_zero_on_common_torusPaths γ.initialLift η.initialLift γ.path η.path
    γ.projects η.projects γ.lipschitz η.lipschitz γ.injective.injOn η.injective.injOn hI hwI hD hwD).mono
    fun q hq => unit_eq_or_neg_of_parallelogramDet_eq_zero (hU q) (hwU q) hq

/-- A measurable carrier covered by countably many embedded arcs up to
length zero admits a measurable choice of unit tangent. -/
theorem TorusArcRectifiableCarrier.exists_rectifiableOrientation {S : Set (Torus basis)}
    (hRect : TorusArcRectifiableCarrier S) (hS : MeasurableSet S) :
    ∃ v : Torus basis → Plane, IsTorusRectifiableOrientation S v := by
  classical
  let μ := (μH[1] : Measure (Torus basis))
  obtain ⟨γ, hCover⟩ := hRect
  choose w hW hWI hWD hWU using fun n => exists_unit_torusArc_polar (γ n)
  let R (n : ℕ) := range (γ n).path
  let D (n : ℕ) := disjointed R n
  have hR (n : ℕ) : MeasurableSet (R n) := (isCompact_range (γ n).path.continuous).isClosed.measurableSet
  have hD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed hR n
  have hDis : Pairwise (Disjoint on D) := disjoint_disjointed R
  have hUnion : (⋃ n, D n) = ⋃ n, R n := iUnion_disjointed
  let e : Plane := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp only [e, EuclideanSpace.single, PiLp.norm_single, norm_one]
  let v (q : Torus basis) := if h : ∃ n, q ∈ D n then w h.choose q else e
  have hOn (n : ℕ) (q : Torus basis) (hq : q ∈ D n) : v q = w n q := by
    have h : ∃ i, q ∈ D i := ⟨n, hq⟩
    have heq : h.choose = n := by
      by_contra hne
      exact Set.disjoint_left.mp (hDis hne) h.choose_spec hq
    change (if h : ∃ i, q ∈ D i then w h.choose q else e) = _
    rw [dite_eq_left h, heq]
  have hOff (q : Torus basis) (hq : q ∉ ⋃ n, D n) : v q = e :=
    dite_eq_right (fun h => hq (mem_iUnion.mpr h))
  have hV : Measurable v := by
    intro T hT
    have hPre : v ⁻¹' T = (⋃ n, D n ∩ w n ⁻¹' T) ∪ ((⋃ n, D n)ᶜ ∩ (fun _ => e) ⁻¹' T) := by
      ext q
      constructor
      · intro hq
        by_cases h : q ∈ ⋃ n, D n
        · obtain ⟨n, hn⟩ := mem_iUnion.mp h
          exact Or.inl (mem_iUnion.mpr ⟨n, hn, by simpa only [mem_preimage, ← hOn n q hn] using hq⟩)
        · exact Or.inr ⟨h, by simpa only [mem_preimage, hOff q h] using hq⟩
      · rintro (hq | ⟨hq, hEq⟩)
        · obtain ⟨n, hn, hp⟩ := mem_iUnion.mp hq
          simpa only [mem_preimage, hOn n q hn] using hp
        · simpa only [mem_preimage, hOff q hq] using hEq
    rw [hPre]
    exact (MeasurableSet.iUnion fun n => (hD n).inter (hW n hT)).union
      ((MeasurableSet.iUnion hD).compl.inter (measurable_const hT))
  refine ⟨v, hV, ?_, ?_⟩
  · intro q
    by_cases hq : q ∈ ⋃ n, D n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hq
      rw [hOn n q hn, hWU n]
    · rw [hOff q hq, he]
  · intro η u huI huD huNorm
    let T := range η.path
    have hT : MeasurableSet T := (isCompact_range η.path.continuous).isClosed.measurableSet
    have hAligned (n : ℕ) : ∀ᵐ q ∂μ, q ∈ R n ∩ T → u q = w n q ∨ u q = -w n q := by
      apply (ae_restrict_iff' ((hR n).inter hT)).mp
      exact (ae_parallelogramDet_polar_eq_zero_on_common_torusPaths (γ n).initialLift η.initialLift
        (γ n).path η.path (γ n).projects η.projects (γ n).lipschitz η.lipschitz (γ n).injective.injOn
        η.injective.injOn (hWI n) huI (hWD n) huD).mono fun q hq =>
        unit_eq_or_neg_of_parallelogramDet_eq_zero (hWU n q) (huNorm q) hq
    have hMiss : ∀ᵐ q ∂μ, q ∉ S \ ⋃ n, D n := by
      rw [hUnion]
      exact ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hCover)
    apply (ae_restrict_iff' (hS.inter hT)).mpr
    filter_upwards [ae_all_iff.mpr hAligned, hMiss] with q hA hMiss
    intro hq
    have hMem : q ∈ ⋃ n, D n := by by_contra h; exact hMiss ⟨hq.1, h⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hMem
    rw [hOn n q hn]
    exact hA n ⟨disjointed_subset R n hn, hq.2⟩

/-- Two measurable choices of orientation agree up to sign almost everywhere
on the overlap when the first carrier is countably rectifiable. -/
theorem IsTorusRectifiableOrientation.ae_eq_or_eq_neg {S T : Set (Torus basis)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hRect : TorusArcRectifiableCarrier S)
    {v w : Torus basis → Plane} (hv : IsTorusRectifiableOrientation S v) (hw : IsTorusRectifiableOrientation T w) :
    ∀ᵐ q ∂((μH[1] : Measure (Torus basis)).restrict (S ∩ T)), w q = v q ∨ w q = -v q := by
  let μ := (μH[1] : Measure (Torus basis))
  obtain ⟨γ, hCover⟩ := hRect
  have hAligned (n : ℕ) : ∀ᵐ q ∂μ, q ∈ (S ∩ T) ∩ range (γ n).path → w q = v q ∨ w q = -v q := by
    obtain ⟨u, _, hI, hD, hU⟩ := exists_unit_torusArc_polar (γ n)
    have hR : MeasurableSet (range (γ n).path) := (isCompact_range (γ n).path.continuous).isClosed.measurableSet
    filter_upwards [(ae_restrict_iff' (hS.inter hR)).mp (hv.aligned (γ n) u hI hD hU),
      (ae_restrict_iff' (hT.inter hR)).mp (hw.aligned (γ n) u hI hD hU)] with q hV hW
    intro hq
    rcases hV ⟨hq.1.1, hq.2⟩ with h | h <;> rcases hW ⟨hq.1.2, hq.2⟩ with h' | h'
    · exact Or.inl (h'.symm.trans h)
    · exact Or.inr (by simpa only [neg_neg] using congrArg Neg.neg (h'.symm.trans h))
    · exact Or.inr (h'.symm.trans h)
    · exact Or.inl (neg_injective (h'.symm.trans h))
  have hMiss : ∀ᵐ q ∂μ, q ∉ S \ ⋃ n, range (γ n).path :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hCover)
  apply (ae_restrict_iff' (hS.inter hT)).mpr
  filter_upwards [ae_all_iff.mpr hAligned, hMiss] with q hA hMiss
  intro hq
  have hMem : q ∈ ⋃ n, range (γ n).path := by by_contra h; exact hMiss ⟨hq.1, h⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hMem
  exact hA n ⟨hq, hn⟩

end MinMax.FlatTorus
