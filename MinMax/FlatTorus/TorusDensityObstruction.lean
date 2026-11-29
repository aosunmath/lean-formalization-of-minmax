import MinMax.FlatTorus.TorusObstruction
import MinMax.FlatTorus.Spectrum
import MinMax.FlatTorus.TorusDensityCircleMap
import MinMax.FlatTorus.TorusInessentialFillingContinuity
import MinMax.FlatTorus.TorusDensityPolygonPerimeter
import MinMax.VolumeSpectrum.CoverPowerVanishing

/-!
# The stratified lower obstruction for torus density families

Closed half-label loci and the two local maps give a global odd sphere
map whenever all associated polygons have too few lattice points.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

variable {basis : LatticeBasis}

set_option maxHeartbeats 1500000 in
/-- The density-model lower obstruction for a compact metrizable parity
family with continuous mass and its compact filling cover. -/
theorem exists_odd_unit_map_of_torusDensity_polygon_count
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (π : C(Z, X)) (τ : Z → Z) (hτ : Continuous τ) (hInv : Involutive τ)
    (hProj : ∀ z, π (τ z) = π z)
    (f : X → IndicatorFilling (latticeArea basis))
    (hClass : Continuous fun x => IndicatorFilling.project (latticeArea basis) (f x))
    (E : C(Z, IndicatorFilling (latticeArea basis)))
    (hE : ∀ z, IndicatorFilling.project (latticeArea basis) (E z) =
      IndicatorFilling.project (latticeArea basis) (f (π z)))
    (hComp : ∀ z, E (τ z) = IndicatorFilling.complement (latticeArea basis) (E z))
    (W : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (W x).variation]
    (hW : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (W x) ω.val)
    (hm : Continuous fun x => (W x).variation.real univ)
    (S : X → Set (Torus basis)) (hS : ∀ x, MeasurableSet (S x))
    (hCarrier : ∀ x, (W x).variation = (μH[1] : Measure (Torus basis)).restrict (S x))
    (P : X → LatticePolygon basis)
    (hP : ∀ x k, k ∈ (P x).generators ↔ ∃ V : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative V (IndicatorFilling.project (latticeArea basis) (f x))
        ((W x).variation.real univ) ∧ V univ = (2 : ℝ) • (k : Plane))
    {p : ℕ} (hCount : ∀ x, (P x).latticePointCount ≤ p) :
    ∃ F : C(Z, EuclideanSpace ℝ (Fin p)), (∀ z, ‖F z‖ = 1) ∧ ∀ z, F (τ z) = -F z := by
  classical
  obtain ⟨B, hB⟩ := (isCompact_range hm).bddAbove
  obtain ⟨classes, all, hBound, hZero, hNeg, hMem, hClosed, _, _, _⟩ :=
    exists_torusDensity_homologyStrata f W hW hClass hm (fun x => hB (mem_range_self x))
  have hGen (x : X) (a : lattice basis) : a ∈ (P x).generators ↔ a = 0 ∨ a ∈ classes x := by
    by_cases ha : a = 0
    · subst a
      obtain ⟨hRep, hL⟩ := isTorusDensityRepresentative_of_indicatorBoundary (f x) (W x) (hW x)
      have h0 := (hP x 0).mpr ⟨W x, hRep, by simpa only [Submodule.coe_zero, smul_zero] using hL⟩
      simp only [h0, true_or]
    · simpa only [ha, false_or, ne_eq, not_false_eq_true, true_and, hP x a] using (hMem x a).symm
  have hLattice (x : X) (a : lattice basis) (ha : a ∈ classes x) : a ∈ (P x).latticePoints := by
    change (a : Plane) ∈ (P x).carrier
    exact subset_convexHull ℝ _ ⟨a, (hGen x a).mpr (Or.inr ha), rfl⟩
  have hLocal (T : Finset (lattice basis)) (K : Set X) (hK : IsClosed K)
      (hKClass : ∀ x ∈ K, classes x = T) :
      ∃ g : C(π ⁻¹' K, EuclideanSpace ℝ (Fin (if T.Nonempty then 2 else 1))),
        (∀ z, ‖g z‖ = 1) ∧ ∀ z : π ⁻¹' K, g ⟨τ z.val, by
          change π (τ z.val) ∈ K
          rw [hProj]
          exact z.property⟩ = -g z := by
    let ZK := π ⁻¹' K
    let KType := ↥K
    let : CompactSpace KType := isCompact_iff_compactSpace.mp hK.isCompact
    let : CompactSpace ↥ZK := isCompact_iff_compactSpace.mp (hK.preimage π.continuous).isCompact
    let πK : C(ZK, KType) := ⟨fun z => ⟨π z.val, z.property⟩,
      (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let τK (z : ZK) : ZK := ⟨τ z.val, by
      change π (τ z.val) ∈ K
      rw [hProj]
      exact z.property⟩
    have hProjK (z : ZK) : πK (τK z) = πK z := Subtype.ext (hProj z.val)
    let σK : C(KType, IndicatorFilling.ComplementQuotient (latticeArea basis)) :=
      ⟨fun x => IndicatorFilling.project (latticeArea basis) (f x.val), hClass.comp continuous_subtype_val⟩
    let EK : C(ZK, IndicatorFilling (latticeArea basis)) :=
      ⟨fun z => E z.val, E.continuous.comp continuous_subtype_val⟩
    let WK (x : KType) := W x.val
    let _ : ∀ x : KType, IsFiniteMeasure (WK x).variation := fun x =>
      inferInstanceAs (IsFiniteMeasure (W x.val).variation)
    let localOdd (d : ℕ) : Prop := ∃ g : C(ZK, EuclideanSpace ℝ (Fin d)),
      (∀ z, ‖g z‖ = 1) ∧ ∀ z, g (τK z) = -g z
    change localOdd (if T.Nonempty then 2 else 1)
    by_cases hT : T.Nonempty
    · rw [ite_eq_left hT]
      by_cases hKN : K.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hKN
        let P₀ := P x₀
        obtain ⟨a, ha⟩ := P₀.isCompact_carrier.extremePoints_nonempty
          ⟨0, P₀.zero_mem_carrier⟩
        obtain ⟨k, _, rfl⟩ := P₀.exists_generator_of_mem_extremePoints ha
        have hPK (x : KType) : (P x.val).carrier = P₀.carrier := by
          have he : (P x.val).generators = P₀.generators := by
            ext i
            rw [hGen x.val i, hGen x₀ i, hKClass x.val x.property, hKClass x₀ hx₀]
          simp only [LatticePolygon.carrier, he]
        exact exists_odd_plane_map_of_torusDensity_extreme_label πK τK hProjK σK
          (fun x => f x.val) (fun _ => rfl) EK (fun z => hE z.val) (fun z => hComp z.val)
          WK (fun x => hW x.val) (hm.comp continuous_subtype_val) (fun x => S x.val)
          (fun x => hS x.val) (fun x => hCarrier x.val) (fun x => P x.val) (fun x => hP x.val)
          k (fun x => hPK x ▸ ha)
      · refine ⟨0, fun z => ?_, fun z => ?_⟩ <;> exact (hKN ⟨π z.val, z.property⟩).elim
    · rw [ite_eq_right hT]
      have hZeroK (x : KType) : (P x.val).carrier = {0} := by
        have he : (P x.val).generators = {0} := by
          ext a
          rw [hGen x.val a, hKClass x.val x.property, Finset.not_nonempty_iff_eq_empty.mp hT]
          simp
        simp [LatticePolygon.carrier, he]
      obtain ⟨b, hb⟩ := exists_continuous_fillingSection_of_zero_polygons σK (fun x => f x.val)
        (fun _ => rfl) WK (fun x => hW x.val) (hm.comp continuous_subtype_val)
        (fun x => S x.val) (fun x => hS x.val) (fun x => hCarrier x.val)
        (fun x => P x.val) (fun x => hP x.val) hZeroK
      obtain ⟨ψ, hNorm, hOdd⟩ := exists_odd_sign_map_of_torus_filling_choice σK b hb
      let Q (z : ZK) :
          {a : KType × IndicatorFilling (latticeArea basis) //
            IndicatorFilling.project (latticeArea basis) a.2 = σK a.1} :=
        ⟨(πK z, EK z), hE z.val⟩
      have hQ : Continuous Q := (πK.continuous.prodMk EK.continuous).subtype_mk _
      let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      have hMap (r : ℝ) : e r = EuclideanSpace.single (0 : Fin 1) r := by
        ext i
        fin_cases i
        simp [e, EuclideanSpace.single, PiLp.smul_apply]
      refine ⟨⟨fun z => e (ψ (Q z)), e.continuous.comp (ψ.continuous.comp hQ)⟩, ?_, ?_⟩
      · intro z
        change ‖e (ψ (Q z))‖ = 1
        rw [hMap]
        simpa using hNorm (Q z)
      · intro z
        change e (ψ (Q (τK z))) = -e (ψ (Q z))
        rw [hOdd (Q z) (Q (τK z)) (hProjK z) (hComp z.val), map_neg]

  obtain ⟨F, hF, hNorm, hOdd⟩ := HomologyStrata.exists_odd_unit_map_of_homology_strata
    π.continuous π.continuous.isClosedMap hτ hInv hProj classes all hBound hClosed hZero hNeg P
    hLattice hCount hLocal
  exact ⟨⟨F, hF⟩, hNorm, hOdd⟩

/-- A compact density family that detects the degree `n + 1` filling-cover
power has a slice with mass at least the corresponding polygon width. -/
theorem exists_polygonWidth_le_mass_of_torusDensity_detection
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [AddAction (ZMod 2) Z]
    (π : C(Z, X)) (hπ : IsAddQuotientCoveringMap π (ZMod 2)) (n : ℕ)
    (hDetect : ProjectiveSignSimplices.DetectsCoverPower hπ n (ContinuousMap.id X))
    (f : X → IndicatorFilling (latticeArea basis))
    (hClass : Continuous fun x => IndicatorFilling.project (latticeArea basis) (f x))
    (E : C(Z, IndicatorFilling (latticeArea basis)))
    (hE : ∀ z, IndicatorFilling.project (latticeArea basis) (E z) =
      IndicatorFilling.project (latticeArea basis) (f (π z)))
    (hComp : ∀ z, E ((1 : ZMod 2) +ᵥ z) = IndicatorFilling.complement (latticeArea basis) (E z))
    (W : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (W x).variation]
    (hW : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (W x) ω.val)
    (hm : Continuous fun x => (W x).variation.real univ)
    (S : X → Set (Torus basis)) (hS : ∀ x, MeasurableSet (S x))
    (hCarrier : ∀ x, (W x).variation = (μH[1] : Measure (Torus basis)).restrict (S x)) :
    ∃ x, polygonWidth basis (n + 1) ≤ (W x).variation univ := by
  choose P hPerim hP using fun x => exists_torusDensity_associatedPolygon (f x) (W x) (hW x)
  have hN : ∃ x, n + 2 ≤ (P x).latticePointCount := by
    by_contra! hCount
    let τ (z : Z) := (1 : ZMod 2) +ᵥ z
    have hτ : Continuous τ := hπ.continuous_const_vadd 1
    have hInv : Involutive τ := fun z => by
      simp only [τ, ← add_vadd, show (1 : ZMod 2) + 1 = 0 by decide, zero_vadd]
    obtain ⟨F, hF, hOdd⟩ := exists_odd_unit_map_of_torusDensity_polygon_count π τ hτ hInv
      (fun _ => hπ.map_vadd (1 : ZMod 2)) f hClass E hE hComp W hW hm S hS hCarrier P hP
      (p := n + 1) (fun x => by have := hCount x; omega)
    exact (EquivariantSphere.not_detectsCoverPower_of_odd_unit_map hπ n F.continuous hF hOdd _) hDetect
  obtain ⟨x, hx⟩ := hN
  refine ⟨x, le_trans ?_ (hPerim x)⟩
  exact iInf_le
    (fun Q : {Q : LatticePolygon basis // n + 2 ≤ Q.latticePointCount} => Q.val.halfPerimeter) ⟨P x, hx⟩

end MinMax.FlatTorus
