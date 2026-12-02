import MinMax.FlatTorus.TorusRectifiableCarrierAlgebra

/-! # Insensitivity of carrier classes to length-null sets -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open scoped ENNReal symmDiff

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Replacing the carrier by a measurable set equal almost everywhere for
Hausdorff length preserves its mod-two flat representative. -/
theorem HasTorusRectifiableCarrierClass.of_ae_eq {S T : Set (Torus basis)}
    {z : TorusAmbientFlatChains basis} (hZ : HasTorusRectifiableCarrierClass S z)
    (hT : MeasurableSet T) (hST : S =ᵐ[(μH[1] : Measure (Torus basis))] T) :
    HasTorusRectifiableCarrierClass T z := by
  let μ := (μH[1] : Measure (Torus basis))
  obtain ⟨γ, P, u, hP, hDis, hSub, hMiss, hu, hSum⟩ := hZ
  obtain ⟨hST, hTS⟩ := ae_eq_set.mp hST
  let Q (n : ℕ) := P n ∩ T
  have hQ (n : ℕ) : MeasurableSet (Q n) := (hP n).inter hT
  have hSubQ (n : ℕ) : Q n ⊆ T ∩ range (γ n).path :=
    subset_inter inter_subset_right (inter_subset_left.trans ((hSub n).trans inter_subset_right))
  have hCov : μ (T \ ⋃ n, Q n) = 0 := by
    apply measure_mono_null _ (measure_union_null hTS hMiss)
    intro p hp
    by_cases hpS : p ∈ S
    · right
      refine ⟨hpS, ?_⟩
      intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact hp.2 (mem_iUnion.mpr ⟨n, hn, hp.1⟩)
    · exact Or.inl ⟨hp.1, hpS⟩
  have hR (n : ℕ) : HasTorusMeasurableArcRestriction (γ n).initialLift (γ n).path (γ n).projects
      ((γ n).path ⁻¹' Q n) (u n) := by
    let a := γ n
    obtain ⟨v, hv, _⟩ := existsUnique_torusMeasurableArcRestriction a.initialLift a.path a.projects
      a.lipschitz a.injective ((hQ n).preimage a.path.continuous.measurable)
    have hAE : a.path ⁻¹' P n =ᵐ[torusArcParameterVariation a.initialLift a.path a.projects] a.path ⁻¹' Q n := by
      apply measure_symmDiff_eq_zero_iff.mp
      rw [symmDiff_of_ge (preimage_mono inter_subset_left), ← preimage_sdiff,
        torusArcParameterVariation_preimage_eq_hausdorff a.initialLift a.path a.projects a.lipschitz a.injective
          ((hP n).diff (hQ n)) (sdiff_subset.trans ((hSub n).trans inter_subset_right))]
      apply measure_mono_null _ hST
      rintro p ⟨hp, hpQ⟩
      exact ⟨(hSub n hp).1, fun hpT => hpQ ⟨hp, hpT⟩⟩
    have hEq := (hu n).eq_of_ae_eq a.lipschitz a.injective hv hAE
    rwa [hEq]
  exact ⟨γ, Q, u, hQ, fun _ _ hne => (hDis hne).mono inter_subset_left inter_subset_left,
    hSubQ, hCov, hR, hSum⟩

/-- An overlap of Hausdorff length zero can be discarded when adding two
carrier classes. -/
theorem HasTorusRectifiableCarrierClass.union_of_ae_disjoint {S T : Set (Torus basis)}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hTL : (μH[1] : Measure (Torus basis)) T < ∞)
    (hDis : AEDisjoint (μH[1] : Measure (Torus basis)) S T)
    {z w : TorusAmbientFlatChains basis}
    (hZ : HasTorusRectifiableCarrierClass S z) (hW : HasTorusRectifiableCarrierClass T w) :
    HasTorusRectifiableCarrierClass (S ∪ T) (z + w) := by
  apply (hZ.symmDiff hS hT hSL hTL hW).of_ae_eq (hS.union hT)
  apply ae_eq_set.mpr
  refine ⟨by rw [sdiff_eq_empty.mpr symmDiff_subset_union, measure_empty], ?_⟩
  apply measure_mono_null _ hDis
  rintro p ⟨hp | hp, hpOff⟩
  · exact ⟨hp, not_not.mp fun hn => hpOff (Or.inl ⟨hp, hn⟩)⟩
  · exact ⟨not_not.mp fun hn => hpOff (Or.inr ⟨hp, hn⟩), hp⟩

end MinMax.FlatTorus
