import MinMax.FlatTorus.QuotientRegularRectifiableLifts
import MinMax.FlatTorus.QuotientGeodesicSegments
import MinMax.FlatTorus.QuotientRelativeCarrierTransfer
import MinMax.FlatTorus.QuotientRelativeMassRelaxation

/-! # Relative classes of rectifiable carriers in the regular quotient -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set UniformSpace unitInterval
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A regular quotient carrier represents a relative class if a measurable
single-sheet lift represents an ambient rectifiable class projecting to it. -/
def HasQuotientRegularCarrierClass :
    letI := A.torusMulAction
    Set (TorusOrbit G basis) → Completion A.RelativePolyhedralOneChains → Prop := by
  let _ := A.torusMulAction
  intro S x
  exact ∃ (V : Set (Torus basis)) (z : TorusAmbientFlatChains basis),
    MeasurableSet V ∧ (μH[1] : Measure (Torus basis)) V < ∞ ∧
    Set.InjOn (torusOrbitProjection G basis) V ∧ torusOrbitProjection G basis '' V = S ∧
    S ⊆ A.regularOrbitLocus ∧ HasTorusRectifiableCarrierClass V z ∧
    A.projectRelativePolyhedralOneCompletion z = x

theorem HasQuotientRegularCarrierClass.unique :
    letI := A.torusMulAction
    ∀ {S : Set (TorusOrbit G basis)} {x y : Completion A.RelativePolyhedralOneChains},
      A.HasQuotientRegularCarrierClass S x → A.HasQuotientRegularCarrierClass S y → x = y := by
  let _ := A.torusMulAction
  rintro S x y ⟨V, z, hV, hVL, hVInj, hVImg, hReg, hz, rfl⟩
    ⟨W, w, hW, hWL, hWInj, hWImg, _, hw, rfl⟩
  exact A.projectRelativeCarrier_eq_of_regular_sheet_choices hV hW hVL hWL hz hw
    hVInj hWInj (hVImg.trans hWImg.symm) (hVImg.symm ▸ hReg)

/-- A rectifiable lift gives a countable Lipschitz cover of the projected
carrier, with only a length-null subset omitted. -/
theorem HasQuotientRegularCarrierClass.exists_lipschitz_cover :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ {S : Set (TorusOrbit G basis)} {x : Completion A.RelativePolyhedralOneChains},
      A.HasQuotientRegularCarrierClass S x →
      S ⊆ A.regularOrbitLocus ∧ (μH[1] : Measure (TorusOrbit G basis)) S < ∞ ∧
      ∃ (γ : ℕ → C(I, TorusOrbit G basis)) (K : ℕ → ℝ≥0),
        (∀ n, LipschitzWith (K n) (γ n)) ∧
        (μH[1] : Measure (TorusOrbit G basis)) (S \ ⋃ n, range (γ n)) = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  rintro S x ⟨V, z, _, hVL, _, hImg, hReg, hz, rfl⟩
  let q := torusOrbitProjection G basis
  have hq : LipschitzWith 1 q := A.lipschitzWith_orbitProjection
  have hLength (D : Set (Torus basis)) :
      (μH[1] : Measure (TorusOrbit G basis)) (q '' D) ≤ (μH[1] : Measure (Torus basis)) D := by
    simpa using hq.hausdorffMeasure_image_le (d := 1) zero_le_one D
  obtain ⟨α, hα⟩ := hz.arcRectifiableCarrier
  let γ (n : ℕ) : C(I, TorusOrbit G basis) := ⟨q ∘ (α n).path, hq.continuous.comp (α n).path.continuous⟩
  refine ⟨hReg, (hImg ▸ hLength V).trans_lt hVL, γ, fun n => (α n).lipConstant, ?_, ?_⟩
  · intro n
    change LipschitzWith (α n).lipConstant (q ∘ (α n).path)
    simpa only [one_mul] using hq.comp (α n).lipschitz
  · have hSub : S \ (⋃ n, range (γ n)) ⊆ q '' (V \ ⋃ n, range (α n).path) := by
      rintro y ⟨hy, hNo⟩
      obtain ⟨p, hp, rfl⟩ := (show y ∈ q '' V from hImg.symm ▸ hy)
      refine mem_image_of_mem q ⟨hp, fun h => ?_⟩
      obtain ⟨n, t, rfl⟩ := mem_iUnion.mp h
      exact hNo (mem_iUnion.mpr ⟨n, mem_range_self t⟩)
    exact measure_mono_null hSub (le_antisymm ((hLength _).trans_eq hα) zero_le)

/-- A measurable carrier of finite length covered almost everywhere by
countably many Lipschitz paths determines a relative class. Its relaxed mass
is at most the carrier length. -/
theorem exists_hasQuotientRegularCarrierClass :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (S : Set (TorusOrbit G basis)), MeasurableSet S → S ⊆ A.regularOrbitLocus →
      (μH[1] : Measure (TorusOrbit G basis)) S < ∞ →
      ∀ (γ : ℕ → C(I, TorusOrbit G basis)) (K : ℕ → ℝ≥0),
        (∀ n, LipschitzWith (K n) (γ n)) →
        (μH[1] : Measure (TorusOrbit G basis)) (S \ ⋃ n, range (γ n)) = 0 →
        ∃ x, A.HasQuotientRegularCarrierClass S x ∧
          A.HasRelativePolyhedralMassBound x ((μH[1] : Measure (TorusOrbit G basis)) S).toReal := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro S hS hReg hL γ K hγ hNull
  let q := torusOrbitProjection G basis
  obtain ⟨F, hF, hFInj, hFImg, hLen, hRect⟩ := A.exists_borel_regularOrbit_sheet_rectifiable_lifts
  let V := q ⁻¹' S ∩ F
  have hV : MeasurableSet V := (hS.preimage (continuous_torusOrbitProjection G basis).measurable).inter hF
  have hVLen : (μH[1] : Measure (Torus basis)) V = (μH[1] : Measure (TorusOrbit G basis)) S :=
    hLen S hS hReg
  have hVL : (μH[1] : Measure (Torus basis)) V < ∞ := hVLen.trans_lt hL
  have hVInj : Set.InjOn q V := hFInj.mono inter_subset_right
  have hVImg : q '' V = S := by
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.1
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (show y ∈ q '' F from hFImg.symm ▸ hReg hy)
      exact ⟨x, ⟨hy, hx⟩, rfl⟩
  obtain ⟨z, hz, hMass⟩ := (hRect S hS hReg γ K hγ hNull).exists_hasTorusRectifiableCarrierClass hV hVL
  refine ⟨A.projectRelativePolyhedralOneCompletion z, ⟨V, z, hV, hVL, hVInj, hVImg, hReg, hz, rfl⟩, ?_⟩
  have h := A.hasRelativePolyhedralMassBound_project hMass
  change A.HasRelativePolyhedralMassBound (A.projectRelativePolyhedralOneCompletion z)
    ((μH[1] : Measure (Torus basis)) V).toReal at h
  rwa [hVLen] at h

theorem HasQuotientRegularCarrierClass.massBound :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ {S : Set (TorusOrbit G basis)} {x : Completion A.RelativePolyhedralOneChains},
      A.HasQuotientRegularCarrierClass S x → MeasurableSet S →
      A.HasRelativePolyhedralMassBound x ((μH[1] : Measure (TorusOrbit G basis)) S).toReal := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro S x hx hS
  obtain ⟨hReg, hL, γ, K, hγ, hNull⟩ := hx.exists_lipschitz_cover A
  obtain ⟨y, hy, hBound⟩ := A.exists_hasQuotientRegularCarrierClass S hS hReg hL γ K hγ hNull
  exact (hx.unique A hy).symm ▸ hBound

/-- The transferred torus class of a regular quotient carrier has the
full inverse image as its carrier. -/
theorem HasQuotientRegularCarrierClass.transfer :
    letI := A.torusMulAction
    ∀ {S : Set (TorusOrbit G basis)} {x : Completion A.RelativePolyhedralOneChains},
      A.HasQuotientRegularCarrierClass S x →
      HasTorusRectifiableCarrierClass (torusOrbitProjection G basis ⁻¹' S)
        (A.relativePolyhedralTransferOneCompletion x) := by
  let _ := A.torusMulAction
  rintro S x ⟨V, z, hV, hVL, hVInj, rfl, hReg, hz, rfl⟩
  exact (A.relativeCarrierTransfer_of_regular_sheet hV hVL hz hVInj hReg).1

end MinMax.FlatTorus.AffineTorusAction
