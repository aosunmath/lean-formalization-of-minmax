import MinMax.FlatTorus.TorusMeasurableArcChartIndependence

/-! # Mod-two flat representatives for countably covered rectifiable carriers -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open scoped ENNReal symmDiff

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- An embedded Lipschitz torus arc with a chosen initial lift. -/
structure EmbeddedTorusArc (basis : LatticeBasis) where
  source : Torus basis
  target : Torus basis
  path : Path source target
  initialLift : Plane
  projects : (initialLift : Torus basis) = source
  lipConstant : NNReal
  lipschitz : LipschitzWith lipConstant path
  injective : Injective path

/-- An arc-rectifiable carrier is covered by countably many embedded Lipschitz
arcs up to a set of zero one-dimensional Hausdorff measure. -/
def TorusArcRectifiableCarrier (S : Set (Torus basis)) : Prop :=
  ∃ γ : ℕ → EmbeddedTorusArc basis,
    (μH[1] : Measure (Torus basis)) (S \ ⋃ n, range (γ n).path) = 0

/-- Flat summation of measurable restrictions on a disjoint chart
partition of a carrier, with the omitted set of length zero. -/
def HasTorusRectifiableCarrierClass (S : Set (Torus basis)) (y : TorusAmbientFlatChains basis) : Prop :=
  ∃ (γ : ℕ → EmbeddedTorusArc basis) (P : ℕ → Set (Torus basis)) (z : ℕ → TorusAmbientFlatChains basis),
    (∀ n, MeasurableSet (P n)) ∧ Pairwise (Disjoint on P) ∧ (∀ n, P n ⊆ S ∩ range (γ n).path) ∧
    (μH[1] : Measure (Torus basis)) (S \ ⋃ n, P n) = 0 ∧
    (∀ n, HasTorusMeasurableArcRestriction (γ n).initialLift (γ n).path (γ n).projects
      ((γ n).path ⁻¹' P n) (z n)) ∧ HasSum z y

/-- A finite-length measurable arc carrier admits a flat representative
whose relaxed mass is at most its Hausdorff length. -/
theorem TorusArcRectifiableCarrier.exists_hasTorusRectifiableCarrierClass
    {S : Set (Torus basis)} (hS : MeasurableSet S) (hLength : (μH[1] : Measure (Torus basis)) S < ∞)
    (hRect : TorusArcRectifiableCarrier S) :
    ∃ y : TorusAmbientFlatChains basis, HasTorusRectifiableCarrierClass S y ∧
      HasTorusAmbientMassBound y ((μH[1] : Measure (Torus basis)).real S) := by
  obtain ⟨γ, hCover⟩ := hRect
  let μ := (μH[1] : Measure (Torus basis))
  let P (n : ℕ) := disjointed (fun n => S ∩ range (γ n).path) n
  have hRange (n : ℕ) : MeasurableSet (range (γ n).path) :=
    (isCompact_range (γ n).path.continuous).isClosed.measurableSet
  have hP (n : ℕ) : MeasurableSet (P n) :=
    MeasurableSet.disjointed (fun n => hS.inter (hRange n)) n
  have hD : Pairwise (Disjoint on P) := disjoint_disjointed _
  have hSub (n : ℕ) : P n ⊆ S ∩ range (γ n).path := disjointed_subset _ _
  have hEq : (⋃ n, P n) = S ∩ ⋃ n, range (γ n).path := by
    change (⋃ n, disjointed (fun n => S ∩ range (γ n).path) n) = _
    rw [iUnion_disjointed, inter_iUnion]
  have hMiss : μ (S \ ⋃ n, P n) = 0 := by
    convert hCover using 2
    rw [hEq]
    ext p
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hUnionSub : (⋃ n, P n) ⊆ S := hEq ▸ inter_subset_left
  have hAE : (⋃ n, P n) =ᵐ[μ] S := ae_eq_set.mpr
    ⟨by simp [sdiff_eq_empty.mpr hUnionSub], hMiss⟩
  have hSum : (∑' n, μ (P n)) = μ S := (measure_iUnion hD hP).symm.trans (measure_congr hAE)
  have hEach (n : ℕ) : μ (P n) ≠ ∞ := ((measure_mono ((hSub n).trans inter_subset_left)).trans_lt hLength).ne
  have hTot : (∑' n, μ (P n)) ≠ ∞ := hSum.trans_ne hLength.ne
  have hRealSum : HasSum (fun n => μ.real (P n)) (μ.real S) := by
    change HasSum (fun n => (μ (P n)).toReal) (μ S).toReal
    rw [← hSum, ENNReal.tsum_toReal_eq hEach]
    exact ENNReal.hasSum_toReal hTot
  choose z hz _ using fun n => existsUnique_torusMeasurableArcRestriction (γ n).initialLift (γ n).path
    (γ n).projects (γ n).lipschitz (γ n).injective ((hP n).preimage (γ n).path.continuous.measurable)
  have hZ (n : ℕ) : HasTorusAmbientMassBound (z n) (μ.real (P n)) := by
    have h := (hz n).hasTorusAmbientMassBound (γ n).lipschitz (γ n).injective
    rw [measureReal_def, torusArcParameterVariation_preimage_eq_hausdorff (γ n).initialLift (γ n).path
      (γ n).projects (γ n).lipschitz (γ n).injective (hP n) ((hSub n).trans inter_subset_right)] at h
    exact h
  obtain ⟨_, hSumZ, hMass⟩ := hasTorusAmbientMassBound_tsum z (fun n => μ.real (P n)) hZ
    (fun _ => measureReal_nonneg) hRealSum.summable
  exact ⟨∑' n, z n, ⟨γ, P, z, hP, hD, hSub, hMiss, hz, hSumZ.hasSum⟩,
    hRealSum.tsum_eq ▸ hMass⟩

/-- A disjoint measurable partition of a subset of one arc, up to a
length-null remainder, preserves its flat restriction under summation. -/
theorem EmbeddedTorusArc.hasSum_of_carrier_partition (γ : EmbeddedTorusArc basis)
    {S : Set (Torus basis)} (hS : MeasurableSet S) (hSub : S ⊆ range γ.path)
    (P : ℕ → Set (Torus basis)) (hP : ∀ n, MeasurableSet (P n)) (hDis : Pairwise (Disjoint on P))
    (hInside : ∀ n, P n ⊆ S) (hMiss : (μH[1] : Measure (Torus basis)) (S \ ⋃ n, P n) = 0)
    (z : ℕ → TorusAmbientFlatChains basis)
    (hz : ∀ n, HasTorusMeasurableArcRestriction γ.initialLift γ.path γ.projects (γ.path ⁻¹' P n) (z n))
    {y : TorusAmbientFlatChains basis}
    (hy : HasTorusMeasurableArcRestriction γ.initialLift γ.path γ.projects (γ.path ⁻¹' S) y) : HasSum z y := by
  let U := ⋃ n, P n
  have hU : MeasurableSet U := MeasurableSet.iUnion hP
  have hUS : U ⊆ S := iUnion_subset hInside
  obtain ⟨u, hu, _⟩ := existsUnique_torusMeasurableArcRestriction γ.initialLift γ.path γ.projects
    γ.lipschitz γ.injective (hU.preimage γ.path.continuous.measurable)
  have hEqual : y = u := by
    apply hy.eq_of_ae_eq γ.lipschitz γ.injective hu
    apply measure_symmDiff_eq_zero_iff.mp
    rw [symmDiff_of_ge (preimage_mono hUS), ← preimage_sdiff,
      torusArcParameterVariation_preimage_eq_hausdorff γ.initialLift γ.path γ.projects
        γ.lipschitz γ.injective (hS.diff hU) (sdiff_subset.trans hSub)]
    exact hMiss
  rw [hEqual]
  exact (HasTorusMeasurableArcRestriction.hasSum_of_disjoint γ.lipschitz γ.injective
    (fun n => γ.path ⁻¹' P n) (fun n => (hP n).preimage γ.path.continuous.measurable)
    (fun _ _ hne => (hDis hne).preimage γ.path) z hz (by rw [← preimage_iUnion]; exact hu)).1

end MinMax.FlatTorus
