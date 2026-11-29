import MinMax.FlatTorus.CanonicalFillingContinuity
import MinMax.FlatTorus.TorusInessentialFillingSelection
import MinMax.VolumeSpectrum.FillingSection

/-!
# Continuity of canonical parity in the zero-polygon case

Compactness extracts a weak limit of any subsequence of mass-attaining
representatives. Canonical fillings converge on that further subsequence,
and their parity is independent of the representative of the limit class.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

set_option maxHeartbeats 600000 in
/-- Canonical parity fillings converge in `L¹` at a zero-polygon limit
when parity classes and masses converge. -/
theorem tendsto_densityParity_familyFilling_of_zero_polygon_limit
    (U : ℕ → VectorMeasure (Torus basis) Plane)
    (σ : ℕ → IndicatorFilling.ComplementQuotient (latticeArea basis)) (m : ℕ → ℝ)
    (hU : ∀ n, IsTorusDensityRepresentative (U n) (σ n) (m n))
    {H : ℕ → Set (Torus basis)} (D : ∀ n, SupportedLoopFamily (H n))
    (hD : ∀ n, (D n).Represents (U n)) (hHL : ∀ n, (μH[1] : Measure (Torus basis)) (H n) < ∞)
    (hHI : ∀ n, ArcInessential (H n)) (hDL : ∀ n, (D n).totalLength = m n)
    (f₀ : IndicatorFilling (latticeArea basis)) (W₀ : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W₀.variation]
    (hW₀ : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f₀.val =
      vectorMeasureOneFormEval W₀ ω.val)
    (hσ : Tendsto σ atTop (𝓝 (IndicatorFilling.project (latticeArea basis) f₀)))
    (hm : Tendsto m atTop (𝓝 (W₀.variation.real univ)))
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hCarrier : W₀.variation = (μH[1] : Measure (Torus basis)).restrict S)
    (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ V : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative V (IndicatorFilling.project (latticeArea basis) f₀)
        (W₀.variation.real univ) ∧ V univ = (2 : ℝ) • (z : Plane))
    (hZero : P.carrier = {0})
    (U₀ : VectorMeasure (Torus basis) Plane)
    (hU₀ : IsTorusDensityRepresentative U₀ (IndicatorFilling.project (latticeArea basis) f₀)
      (W₀.variation.real univ))
    {H₀ : Set (Torus basis)} (hH₀ : MeasurableSet H₀)
    (hH₀L : (μH[1] : Measure (Torus basis)) H₀ < ∞) (hH₀I : MeasuredArcInessential H₀)
    (D₀ : SupportedLoopFamily H₀) (hD₀ : D₀.Represents U₀) :
    Tendsto (fun n => densityParity ((D n).filling (hHL n) (hHI n))) atTop
      (𝓝 (densityParity (D₀.filling hH₀L hH₀I.arcInessential))) := by
  let _ := hU₀.finiteVariation
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨V, k, _, hk, hV, _, hWeak, _, _, _⟩ :=
    exists_subseq_torusDensityRepresentatives_of_mass_limit (U ∘ r) (σ ∘ r) (m ∘ r)
      (fun n => hU (r n)) f₀ W₀ hW₀ (hσ.comp hr) (hm.comp hr)
  let _ := hV.finiteVariation
  obtain ⟨K, hKM, hKL, hKI, A, B, hA, hB, _, _, hParity, _⟩ :=
    exists_common_canonicalParityFilling_of_zero_polygon f₀ W₀ hW₀ hS hCarrier P hP hZero V U₀ hV hU₀
  have hD₀Eq : B.filling hKL hKI.arcInessential = D₀.filling hH₀L hH₀I.arcInessential := by
    let hBR : ∃ D : SupportedLoopFamily K, D.Represents U₀ := ⟨B, hB⟩
    let hDR : ∃ D : SupportedLoopFamily H₀, D.Represents U₀ := ⟨D₀, hD₀⟩
    exact (canonicalLoopFamilyFilling_eq hKL hKI.arcInessential hBR hB).symm.trans
      ((canonicalLoopFamilyFilling_eq_of_measuredInessentialCarriers hKM hH₀ hKL hH₀L hKI hH₀I hBR hDR).trans
        (canonicalLoopFamilyFilling_eq hH₀L hH₀I.arcInessential hDR hD₀))
  have hLen : Tendsto (fun n => (D (r (k n))).totalLength) atTop (𝓝 (V.variation.real univ)) := by
    simpa only [hDL, hV.mass, Function.comp_def] using hm.comp (hr.comp hk.tendsto_atTop)
  have hLim := tendsto_familyFilling_of_weak_tendsto_measuredCarrier
    (fun n => D (r (k n))) (fun n => U (r (k n))) (fun n => hD (r (k n)))
    (fun n => hHL (r (k n))) (fun n => hHI (r (k n))) hKM A V hA hKL hKI hLen (fun ω _ => hWeak ω)
  have hParityLim := (lipschitzWith_densityParity.continuous.tendsto _).comp hLim
  rw [hD₀Eq] at hParity
  exact ⟨k, hParity ▸ hParityLim⟩

/-- A continuous family of density parity classes with continuous mass
and zero associated polygons has a continuous choice of its two fillings. -/
theorem exists_continuous_fillingSection_of_zero_polygons
    {X : Type*} [TopologicalSpace X] [SequentialSpace X]
    (σ : C(X, IndicatorFilling.ComplementQuotient (latticeArea basis)))
    (f : X → IndicatorFilling (latticeArea basis))
    (hσ : ∀ x, IndicatorFilling.project (latticeArea basis) (f x) = σ x)
    (W : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (W x).variation]
    (hW : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (W x) ω.val)
    (hm : Continuous fun x => (W x).variation.real univ)
    (S : X → Set (Torus basis)) (hS : ∀ x, MeasurableSet (S x))
    (hCarrier : ∀ x, (W x).variation = (μH[1] : Measure (Torus basis)).restrict (S x))
    (P : X → LatticePolygon basis)
    (hP : ∀ x z, z ∈ (P x).generators ↔ ∃ V : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative V (IndicatorFilling.project (latticeArea basis) (f x))
        ((W x).variation.real univ) ∧ V univ = (2 : ℝ) • (z : Plane))
    (hZero : ∀ x, (P x).carrier = {0}) :
    ∃ b : C(X, IndicatorFilling (latticeArea basis)),
      ∀ x, IndicatorFilling.project (latticeArea basis) (b x) = σ x := by
  have hRep (x : X) : IsTorusDensityRepresentative (W x)
      (IndicatorFilling.project (latticeArea basis) (f x)) ((W x).variation.real univ) :=
    (isTorusDensityRepresentative_of_indicatorBoundary (f x) (W x) (hW x)).1
  have hExist (x : X) := exists_common_canonicalParityFilling_of_zero_polygon
    (f x) (W x) (hW x) (hS x) (hCarrier x) (P x) (hP x) (hZero x) (W x) (W x) (hRep x) (hRep x)
  choose H hHM hHL hHI D _ hD _ hDL _ _ hClass using hExist
  let b (x : X) : IndicatorFilling (latticeArea basis) :=
    densityParityFilling ((D x).filling (hHL x) (hHI x).arcInessential)
      ((D x).ae_integer_filling (hHL x) (hHI x).arcInessential)
  have hContinuous : Continuous b := by
    apply SeqContinuous.continuous
    intro u x hu
    apply tendsto_subtype_rng.mpr
    have hClassLim : Tendsto (fun n => σ (u n)) atTop
        (𝓝 (IndicatorFilling.project (latticeArea basis) (f x))) := by
      rw [hσ x]
      exact (σ.continuous.tendsto x).comp hu
    have hMassLim := (hm.tendsto x).comp hu
    have hSeqRep (n : ℕ) : IsTorusDensityRepresentative (W (u n)) (σ (u n))
        ((W (u n)).variation.real univ) := hσ (u n) ▸ hRep (u n)
    exact tendsto_densityParity_familyFilling_of_zero_polygon_limit
      (fun n => W (u n)) (fun n => σ (u n)) (fun n => (W (u n)).variation.real univ) hSeqRep
      (fun n => D (u n)) (fun n => hD (u n)) (fun n => hHL (u n))
      (fun n => (hHI (u n)).arcInessential) (fun n => hDL (u n))
      (f x) (W x) (hW x) hClassLim hMassLim (hS x) (hCarrier x) (P x) (hP x) (hZero x)
      (W x) (hRep x) (hHM x) (hHL x) (hHI x) (D x) (hD x)
  exact ⟨⟨b, hContinuous⟩, fun x => (hClass x).trans (hσ x)⟩

/-- A continuous choice of filling provides an odd unit sign on the
pullback of the torus complement cover. -/
theorem exists_odd_sign_map_of_torus_filling_choice
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (σ : C(X, IndicatorFilling.ComplementQuotient (latticeArea basis)))
    (b : C(X, IndicatorFilling (latticeArea basis)))
    (hb : ∀ x, IndicatorFilling.project (latticeArea basis) (b x) = σ x) :
    let μ := latticeArea basis
    let Z := {z : X × IndicatorFilling μ // IndicatorFilling.project μ z.2 = σ z.1}
    ∃ ψ : C(Z, ℝ), (∀ z, ‖ψ z‖ = 1) ∧ ∀ z w : Z,
      w.val.1 = z.val.1 → w.val.2 = IndicatorFilling.complement μ z.val.2 → ψ w = -ψ z := by
  intro μ Z
  have hμ : μ univ ≠ 0 := by
    change latticeArea basis univ ≠ 0
    rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
    exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
  let π : C(Z, X) := ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩
  let s : C(X, Z) := ⟨fun x => ⟨(x, b x), hb x⟩,
    (continuous_id.prodMk b.continuous).subtype_mk hb⟩
  have hComp (a : IndicatorFilling μ) :
      IndicatorFilling.project μ (IndicatorFilling.complement μ a) = IndicatorFilling.project μ a :=
    (IndicatorFilling.project_eq_iff μ).mpr (Or.inr rfl)
  let τ (z : Z) : Z := ⟨(z.val.1, IndicatorFilling.complement μ z.val.2), (hComp z.val.2).trans z.property⟩
  have hτ : Continuous τ := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((IndicatorFilling.isometry_complement μ).continuous.comp (continuous_snd.comp continuous_subtype_val))
  have hInv : Function.Involutive τ := fun z =>
    Subtype.ext (Prod.ext rfl (IndicatorFilling.complement_complement μ z.val.2))
  have hFree (z : Z) : τ z ≠ z := fun h =>
    IndicatorFilling.ne_complement μ hμ z.val.2 ((congrArg (fun w : Z => w.val.2) h).symm)
  have hFiber {z w : Z} (h : π z = π w) : z = w ∨ z = τ w := by
    have he := (IndicatorFilling.project_eq_iff μ).mp
      (z.property.trans ((congrArg σ h).trans w.property.symm))
    exact he.imp (fun ha => Subtype.ext (Prod.ext h ha)) (fun ha => Subtype.ext (Prod.ext h ha))
  obtain ⟨ψ, hNorm, hOdd⟩ := EquivariantSphere.exists_odd_sign_map_of_section (π := π) s
    (fun _ => rfl) hτ hInv hFree (fun _ => rfl) hFiber
  refine ⟨ψ, hNorm, fun z w hFirst hSecond => ?_⟩
  have hw : w = τ z := Subtype.ext (Prod.ext hFirst hSecond)
  rw [hw, hOdd]

end MinMax.FlatTorus
