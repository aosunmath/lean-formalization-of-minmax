import MinMax.FlatTorus.QuotientRegularCarrierClass

/-! # Addition of relative classes of regular quotient carriers -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set Topology UniformSpace
open scoped ENNReal symmDiff

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem sheet_preimage_symmDiff {X Y : Type*} (q : X → Y) (F : Set X) (S T : Set Y) :
    (q ⁻¹' S ∩ F) ∆ (q ⁻¹' T ∩ F) = q ⁻¹' (S ∆ T) ∩ F := by
  ext x
  simp only [mem_symmDiff, mem_inter_iff, mem_preimage]
  tauto

private theorem exists_regularSheet_for_carrierClasses :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let q := torusOrbitProjection G basis
    ∃ F : Set (Torus basis), MeasurableSet F ∧ Set.InjOn q F ∧ q '' F = A.regularOrbitLocus ∧
      (∀ (D : Set (TorusOrbit G basis)), MeasurableSet D → D ⊆ A.regularOrbitLocus →
        (μH[1] : Measure (Torus basis)) (q ⁻¹' D ∩ F) = (μH[1] : Measure (TorusOrbit G basis)) D) ∧
      ∀ {D : Set (TorusOrbit G basis)} {y : Completion A.RelativePolyhedralOneChains},
        MeasurableSet D → A.HasQuotientRegularCarrierClass D y →
        ∃ z : TorusAmbientFlatChains basis, HasTorusRectifiableCarrierClass (q ⁻¹' D ∩ F) z ∧
          A.projectRelativePolyhedralOneCompletion z = y := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  obtain ⟨F, hF, hFInj, hFImg, hLen, hRect⟩ := A.exists_borel_regularOrbit_sheet_rectifiable_lifts
  refine ⟨F, hF, hFInj, hFImg, hLen, fun {D y} hD hy => ?_⟩
  obtain ⟨hReg, hFinite, γ, K, hγ, hCover⟩ := hy.exists_lipschitz_cover A
  let V := q ⁻¹' D ∩ F
  have hV : MeasurableSet V := (hD.preimage (continuous_torusOrbitProjection G basis).measurable).inter hF
  have hVL : (μH[1] : Measure (Torus basis)) V < ∞ := (hLen D hD hReg).trans_lt hFinite
  have hImg : q '' V = D := by
    change q '' (q ⁻¹' D ∩ F) = D
    rw [inter_comm, image_inter_preimage, hFImg, inter_eq_right.mpr hReg]
  obtain ⟨z, hz, _⟩ := (hRect D hD hReg γ K hγ hCover).exists_hasTorusRectifiableCarrierClass hV hVL
  have hzClass : A.HasQuotientRegularCarrierClass D (A.projectRelativePolyhedralOneCompletion z) :=
    ⟨V, z, hV, hVL, hFInj.mono inter_subset_right, hImg, hReg, hz, rfl⟩
  exact ⟨z, hz, hzClass.unique A hy⟩

/-- The symmetric difference of regular quotient carriers represents the
sum of their relative flat classes. -/
theorem HasQuotientRegularCarrierClass.symmDiff :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ {S T : Set (TorusOrbit G basis)} {x y : Completion A.RelativePolyhedralOneChains},
      MeasurableSet S → MeasurableSet T →
      A.HasQuotientRegularCarrierClass S x → A.HasQuotientRegularCarrierClass T y →
      A.HasQuotientRegularCarrierClass (S ∆ T) (x + y) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro S T x y hS hT hx hy
  let q := torusOrbitProjection G basis
  let μ := (μH[1] : Measure (Torus basis))
  obtain ⟨F, hF, hFInj, hFImg, hLen, hLift⟩ := A.exists_regularSheet_for_carrierClasses
  let V (D : Set (TorusOrbit G basis)) := q ⁻¹' D ∩ F
  obtain ⟨hRegS, hLengthS, _⟩ := hx.exists_lipschitz_cover A
  obtain ⟨hRegT, hLengthT, _⟩ := hy.exists_lipschitz_cover A
  obtain ⟨z, hz, hX⟩ := hLift hS hx
  obtain ⟨w, hw, hY⟩ := hLift hT hy
  have hVmeas {D : Set (TorusOrbit G basis)} (hD : MeasurableSet D) : MeasurableSet (V D) :=
    (hD.preimage (continuous_torusOrbitProjection G basis).measurable).inter hF
  have hVL : μ (V S) < ∞ := (hLen S hS hRegS).trans_lt hLengthS
  have hWL : μ (V T) < ∞ := (hLen T hT hRegT).trans_lt hLengthT
  have hD : V S ∆ V T = V (S ∆ T) := sheet_preimage_symmDiff q F S T
  have hReg : S ∆ T ⊆ A.regularOrbitLocus := by
    exact (symmDiff_subset_union : S ∆ T ⊆ S ∪ T).trans (union_subset hRegS hRegT)
  have hImg : q '' V (S ∆ T) = S ∆ T := by
    change q '' (q ⁻¹' (S ∆ T) ∩ F) = _
    rw [inter_comm, image_inter_preimage, hFImg, inter_eq_right.mpr hReg]
  have hLenD : μ (V (S ∆ T)) < ∞ := by
    rw [← hD]
    exact (measure_mono symmDiff_subset_union).trans_lt (measure_union_lt_top hVL hWL)
  refine ⟨V (S ∆ T), z + w, hVmeas (hS.symmDiff hT), hLenD,
    hFInj.mono inter_subset_right, hImg, hReg, ?_, by rw [map_add, hX, hY]⟩
  rw [← hD]
  exact hz.symmDiff (hVmeas hS) (hVmeas hT) hVL hWL hw

/-- Changes on a set of quotient length zero preserve the relative flat class. -/
theorem HasQuotientRegularCarrierClass.of_ae_eq :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ {S T : Set (TorusOrbit G basis)} {x : Completion A.RelativePolyhedralOneChains},
      MeasurableSet S → MeasurableSet T → T ⊆ A.regularOrbitLocus →
      A.HasQuotientRegularCarrierClass S x → S =ᵐ[(μH[1] : Measure (TorusOrbit G basis))] T →
      A.HasQuotientRegularCarrierClass T x := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro S T x hS hT hTreg hx hEq
  let q := torusOrbitProjection G basis
  let μ := (μH[1] : Measure (Torus basis))
  obtain ⟨F, hF, hFInj, hFImg, hLen, hLift⟩ := A.exists_regularSheet_for_carrierClasses
  let V (D : Set (TorusOrbit G basis)) := q ⁻¹' D ∩ F
  obtain ⟨hSreg, hSL, _⟩ := hx.exists_lipschitz_cover A
  obtain ⟨z, hz, hX⟩ := hLift hS hx
  have hV : MeasurableSet (V T) := (hT.preimage (continuous_torusOrbitProjection G basis).measurable).inter hF
  have hD : V S ∆ V T = V (S ∆ T) := sheet_preimage_symmDiff q F S T
  have hReg : S ∆ T ⊆ A.regularOrbitLocus :=
    (symmDiff_subset_union : S ∆ T ⊆ S ∪ T).trans (union_subset hSreg hTreg)
  have hVEq : V S =ᵐ[μ] V T := by
    apply measure_symmDiff_eq_zero_iff.mp
    rw [hD, hLen _ (hS.symmDiff hT) hReg]
    exact measure_symmDiff_eq_zero_iff.mpr hEq
  have hVL : μ (V T) < ∞ := by
    rw [← measure_congr hVEq, hLen S hS hSreg]
    exact hSL
  have hImg : q '' V T = T := by
    change q '' (q ⁻¹' T ∩ F) = _
    rw [inter_comm, image_inter_preimage, hFImg, inter_eq_right.mpr hTreg]
  exact ⟨V T, z, hV, hVL, hFInj.mono inter_subset_right, hImg, hTreg, hz.of_ae_eq hV hVEq, hX⟩

/-- Every measurable subset of a regular rectifiable carrier has a
relative class with the corresponding length upper bound. -/
theorem HasQuotientRegularCarrierClass.exists_restriction :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ {S T : Set (TorusOrbit G basis)} {x : Completion A.RelativePolyhedralOneChains},
      A.HasQuotientRegularCarrierClass S x → MeasurableSet T → T ⊆ S →
      ∃ y, A.HasQuotientRegularCarrierClass T y ∧
        A.HasRelativePolyhedralMassBound y ((μH[1] : Measure (TorusOrbit G basis)).real T) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro S T x hx hT hSub
  obtain ⟨hReg, hFin, γ, K, hLip, hNull⟩ := hx.exists_lipschitz_cover A
  exact A.exists_hasQuotientRegularCarrierClass T hT (hSub.trans hReg) ((measure_mono hSub).trans_lt hFin)
    γ K hLip (measure_mono_null (sdiff_subset_sdiff_left hSub) hNull)

/-- The relative flat distance between two regular carriers is at most
the quotient Hausdorff length of their symmetric difference. -/
theorem dist_quotientRegularCarrierClasses_le :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ {S T : Set (TorusOrbit G basis)} {x y : Completion A.RelativePolyhedralOneChains},
      MeasurableSet S → MeasurableSet T →
      A.HasQuotientRegularCarrierClass S x → A.HasQuotientRegularCarrierClass T y →
      dist x y ≤ (μH[1] : Measure (TorusOrbit G basis)).real (S ∆ T) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro S T x y hS hT hx hy
  let q := torusOrbitProjection G basis
  let μ := (μH[1] : Measure (Torus basis))
  obtain ⟨F, hF, _, _, hLen, hLift⟩ := A.exists_regularSheet_for_carrierClasses
  let V (D : Set (TorusOrbit G basis)) := q ⁻¹' D ∩ F
  obtain ⟨hRegS, hLengthS, _⟩ := hx.exists_lipschitz_cover A
  obtain ⟨hRegT, hLengthT, _⟩ := hy.exists_lipschitz_cover A
  obtain ⟨z, hz, hX⟩ := hLift hS hx
  obtain ⟨w, hw, hY⟩ := hLift hT hy
  have hMeas {D : Set (TorusOrbit G basis)} (hD : MeasurableSet D) : MeasurableSet (V D) :=
    (hD.preimage (continuous_torusOrbitProjection G basis).measurable).inter hF
  have hVL : μ (V S) < ∞ := (hLen S hS hRegS).trans_lt hLengthS
  have hWL : μ (V T) < ∞ := (hLen T hT hRegT).trans_lt hLengthT
  have hReg : S ∆ T ⊆ A.regularOrbitLocus :=
    (symmDiff_subset_union : S ∆ T ⊆ S ∪ T).trans (union_subset hRegS hRegT)
  have hLength : μ.real (V S ∆ V T) = (μH[1] : Measure (TorusOrbit G basis)).real (S ∆ T) := by
    change (μ (V S ∆ V T)).toReal = ((μH[1] : Measure (TorusOrbit G basis)) (S ∆ T)).toReal
    rw [sheet_preimage_symmDiff q F S T, hLen _ (hS.symmDiff hT) hReg]
  have hBound := dist_torusRectifiableCarrierClasses_le (hMeas hS) (hMeas hT) hVL hWL hz hw
  rw [hLength] at hBound
  refine le_trans ?_ hBound
  rw [← hX, ← hY, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact A.norm_projectRelativePolyhedralOneCompletion_le _

/-- An increasing measurable exhaustion of a regular carrier up to length
zero converges to its relative class in the flat topology. -/
theorem tendsto_quotientRegularCarrierClasses_of_exhaustion :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ {T : Set (TorusOrbit G basis)} {y : Completion A.RelativePolyhedralOneChains},
      MeasurableSet T → A.HasQuotientRegularCarrierClass T y →
      ∀ (S : ℕ → Set (TorusOrbit G basis)) (x : ℕ → Completion A.RelativePolyhedralOneChains),
        (∀ n, MeasurableSet (S n)) → Monotone S → (∀ n, S n ⊆ T) →
        (∀ n, A.HasQuotientRegularCarrierClass (S n) (x n)) →
        (μH[1] : Measure (TorusOrbit G basis)) (T \ ⋃ n, S n) = 0 → Tendsto x atTop (𝓝 y) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T y hT hy S x hS hMono hSub hx hNull
  let μ := (μH[1] : Measure (TorusOrbit G basis))
  obtain ⟨_, hFin, _⟩ := hy.exists_lipschitz_cover A
  have hMeasure : Tendsto (fun n => μ (T \ S n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => T \ S n)
      (fun n => (hT.diff (hS n)).nullMeasurableSet)
      (fun _ _ hn => sdiff_subset_sdiff_right (hMono hn))
      ⟨0, measure_ne_top_of_subset sdiff_subset hFin.ne⟩
    rw [← sdiff_iUnion, show μ (T \ ⋃ n, S n) = 0 from hNull] at h
    exact h
  have hReal : Tendsto (fun n => μ.real (T \ S n)) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hMeasure
    change Tendsto (fun n => μ.real (T \ S n)) atTop (𝓝 ((0 : ℝ≥0∞).toReal)) at h
    simpa only [ENNReal.toReal_zero] using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hReal
  have h := A.dist_quotientRegularCarrierClasses_le (hS n) hT (hx n) hy
  rwa [symmDiff_of_le (hSub n)] at h

end MinMax.FlatTorus.AffineTorusAction
