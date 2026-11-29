import MinMax.FlatTorus.AffineAssociatedPolygon
import MinMax.FlatTorus.QuotientObstruction
import MinMax.FlatTorus.TorusDensityObstruction

/-!
# The quotient obstruction for invariant density families

Closed inclusion strata of the realized polygons carry the zero-polygon,
reversing-frequency, or circle-valued local map. The compatible orbit count
then bounds the dimension of their global odd map.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

variable {basis : LatticeBasis} {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

set_option maxHeartbeats 2500000 in
/-- Invariant density families with at most `p` compatible orbits on each
slice admit an odd unit map into `p` real coordinates. -/
theorem exists_odd_unit_map_of_invariantDensity_orbit_count
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (π : C(Z, X)) (τ : Z → Z) (hτ : Continuous τ) (hInv : Involutive τ)
    (hProj : ∀ z, π (τ z) = π z)
    (f : X → IndicatorFilling (latticeArea basis))
    (hfInv : ∀ x (g : G), ∀ᵐ q ∂latticeArea basis,
      (f x).val (A.smulHomeomorph g⁻¹ q) = (f x).val q)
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
    {p : ℕ} (hCount : letI := A.frequencyMulAction; ∀ x,
      (A.invariantPolygon_of_density (f x) (hfInv x) _ (P x) (hP x)).orbitCount A.frequencyPhase ≤ p) :
    ∃ F : C(Z, EuclideanSpace ℝ (Fin p)), (∀ z, ‖F z‖ = 1) ∧ ∀ z, F (τ z) = -F z := by
  classical
  let := A.frequencyMulAction
  let μ := latticeArea basis
  obtain ⟨B, hB⟩ := (isCompact_range hm).bddAbove
  obtain ⟨classes, all, hBound, _, _, hMem, hClosed, _, _, _⟩ :=
    exists_torusDensity_homologyStrata f W hW hClass hm (fun x => hB (mem_range_self x))
  have hGen (x : X) : ((P x).generators : Set (lattice basis)) = insert 0 (classes x : Set (lattice basis)) := by
    ext a
    change a ∈ (P x).generators ↔ a = 0 ∨ a ∈ classes x
    by_cases ha : a = 0
    · subst a
      obtain ⟨hRep, hL⟩ := isTorusDensityRepresentative_of_indicatorBoundary (f x) (W x) (hW x)
      have h0 := (hP x 0).mpr ⟨W x, hRep, by simpa only [Submodule.coe_zero, smul_zero] using hL⟩
      simp only [h0, true_or]
    · simpa only [ha, false_or, ne_eq, not_false_eq_true, true_and, hP x a] using (hMem x a).symm
  let carrier (x : X) := (P x).carrier
  let I := range carrier
  let hull (t : Finset (lattice basis)) : Set Plane :=
    convexHull ℝ (Subtype.val '' insert (0 : lattice basis) (t : Set (lattice basis)))
  have hFinite : I.Finite := by
    apply ((all.powerset : Set (Finset (lattice basis))).toFinite.image hull).subset
    rintro _ ⟨x, rfl⟩
    refine ⟨classes x, Finset.mem_powerset.mpr (hBound x), ?_⟩
    exact congrArg (fun t : Set (lattice basis) => convexHull ℝ (Subtype.val '' t)) (hGen x).symm
  let : Fintype I := hFinite.fintype
  let label (x : X) : I := ⟨carrier x, mem_range_self x⟩
  let sample (i : I) : X := i.property.choose
  let Q (i : I) : InvariantPolygon G basis :=
    A.invariantPolygon_of_density (f (sample i)) (hfInv (sample i)) _ (P (sample i)) (hP (sample i))
  have hQ (i : I) : (Q i).polygon.carrier = i.val := i.property.choose_spec
  have hProper (i j : I) (hij : i < j) : (Q i).polygon.carrier ⊂ (Q j).polygon.carrier := by
    rw [hQ i, hQ j]
    exact hij
  have hClosedStrata (i : I) : IsClosed {x | i ≤ label x} := by
    change IsClosed {x | i.val ⊆ (P x).carrier}
    rw [← hQ i]
    exact isClosed_polygon_containment_of_realized_classes classes all hBound hClosed P hGen (Q i).polygon
  have hCompat (i : I) (k : lattice basis) (hk : (k : Plane) ∈ (Q i).polygon.carrier.extremePoints ℝ) :
      A.frequencyPhase.Compatible k :=
    A.compatible_of_extreme_density_polygon (f (sample i)) (hfInv (sample i)) (W (sample i)) (hW (sample i))
      (S (sample i)) (hS (sample i)) (hCarrier (sample i)) (P (sample i)) (hP (sample i)) k hk
  have hLocal (i : I) (K : Set X) (hK : IsClosed K) (hLabel : ∀ x ∈ K, label x = i) :
      ∃ g : C(π ⁻¹' K, EuclideanSpace ℝ (Fin (Q i).obstructionBlockSize)),
        (∀ z, ‖g z‖ = 1) ∧ ∀ z : π ⁻¹' K, g ⟨τ z.val, by
          change π (τ z.val) ∈ K
          rw [hProj]
          exact z.property⟩ = -g z := by
    let ZK := π ⁻¹' K
    let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK.isCompact
    let : CompactSpace ↥ZK := isCompact_iff_compactSpace.mp (hK.preimage π.continuous).isCompact
    let πK : C(ZK, K) := ⟨fun z => ⟨π z.val, z.property⟩,
      (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let τK (z : ZK) : ZK := ⟨τ z.val, by
      change π (τ z.val) ∈ K
      rw [hProj]
      exact z.property⟩
    have hProjK (z : ZK) : πK (τK z) = πK z := Subtype.ext (hProj z.val)
    let σK : C(K, IndicatorFilling.ComplementQuotient μ) :=
      ⟨fun x => IndicatorFilling.project μ (f x.val), hClass.comp continuous_subtype_val⟩
    let EK : C(ZK, IndicatorFilling μ) := ⟨fun z => E z.val, E.continuous.comp continuous_subtype_val⟩
    let WK (x : K) := W x.val
    let _ : ∀ x : K, IsFiniteMeasure (WK x).variation := fun x =>
      inferInstanceAs (IsFiniteMeasure (W x.val).variation)
    have hPK (x : K) : (P x.val).carrier = (Q i).polygon.carrier :=
      (congrArg Subtype.val (hLabel x.val x.property)).trans (hQ i).symm
    let localOdd (d : ℕ) : Prop := ∃ g : C(ZK, EuclideanSpace ℝ (Fin d)),
      (∀ z, ‖g z‖ = 1) ∧ ∀ z, g (τK z) = -g z
    have hSign (ψ : C(ZK, ℝ)) (hNorm : ∀ z, ‖ψ z‖ = 1) (hOdd : ∀ z, ψ (τK z) = -ψ z) : localOdd 1 := by
      let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      have he (r : ℝ) : e r = EuclideanSpace.single (0 : Fin 1) r := by
        ext j
        fin_cases j
        simp [e, EuclideanSpace.single, PiLp.smul_apply]
      refine ⟨⟨fun z => e (ψ z), e.continuous.comp ψ.continuous⟩, ?_, ?_⟩
      · intro z
        change ‖e (ψ z)‖ = 1
        rw [he]
        simpa using hNorm z
      · intro z
        change e (ψ (τK z)) = -e (ψ z)
        rw [hOdd, map_neg]
    change localOdd (Q i).obstructionBlockSize
    unfold InvariantPolygon.obstructionBlockSize
    split_ifs with hOne
    · rcases hOne with hZero | ⟨k, _, hk, g, hg⟩
      · obtain ⟨b, hb⟩ := exists_continuous_fillingSection_of_zero_polygons σK (fun x => f x.val)
          (fun _ => rfl) WK (fun x => hW x.val) (hm.comp continuous_subtype_val)
          (fun x => S x.val) (fun x => hS x.val) (fun x => hCarrier x.val)
          (fun x => P x.val) (fun x => hP x.val) (fun x => (hPK x).trans hZero)
        obtain ⟨ψ, hNorm, hOdd⟩ := exists_odd_sign_map_of_torus_filling_choice σK b hb
        let pair (z : ZK) :
            {a : K × IndicatorFilling μ // IndicatorFilling.project μ a.2 = σK a.1} :=
          ⟨(πK z, EK z), hE z.val⟩
        have hPair : Continuous pair := (πK.continuous.prodMk EK.continuous).subtype_mk _
        exact hSign ⟨fun z => ψ (pair z), ψ.continuous.comp hPair⟩ (fun z => hNorm (pair z))
          (fun z => hOdd (pair z) (pair (τK z)) (hProjK z) (hComp z.val))
      · by_cases hZ : Nonempty ZK
        · let := hZ
          obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
          have hEig : A.linear g (frequencyDirection basis (k : Plane)) =
              (-1 : ℝ) • frequencyDirection basis (k : Plane) := by
            rw [A.linear_frequencyDirection_smul, hg, Submodule.coe_neg, ← neg_one_smul ℝ (k : Plane),
              frequencyDirection_smul]
          have hEK (z : ZK) : ∀ᵐ q ∂μ, (EK z).val (A.smulHomeomorph g⁻¹ q) = (EK z).val q := by
            change ∀ᵐ q ∂μ, (E z.val).val (A.smulHomeomorph g⁻¹ q) = (E z.val).val q
            rcases (IndicatorFilling.project_eq_iff μ).mp (hE z.val) with h | h <;> rw [h]
            · exact hfInv (π z.val) g
            · exact A.ae_affineInvariant_complement g (f (π z.val)) (hfInv (π z.val) g)
          obtain ⟨ψ, hNorm, hOdd⟩ := (A.fixed_translation_and_reversing_sign_of_density_extreme_label
            πK τK hProjK σK (fun x => f x.val) (fun _ => rfl) EK (fun z => hE z.val) (fun z => hComp z.val)
            WK (fun x => hW x.val) (hm.comp continuous_subtype_val) (fun x => S x.val)
            (fun x => hS x.val) (fun x => hCarrier x.val) (fun x => P x.val) (fun x => hP x.val)
            k (fun x => hPK x ▸ hk) g ht (-1) (Or.inr rfl) hEig (fun x => hfInv x.val g) hEK).2 rfl
          exact hSign ψ hNorm hOdd
        · exact ⟨0, fun z => (hZ ⟨z⟩).elim, fun z => (hZ ⟨z⟩).elim⟩
    · let P₀ := (Q i).polygon
      obtain ⟨a, ha⟩ := P₀.isCompact_carrier.extremePoints_nonempty ⟨0, P₀.zero_mem_carrier⟩
      obtain ⟨k, _, rfl⟩ := P₀.exists_generator_of_mem_extremePoints ha
      exact exists_odd_plane_map_of_torusDensity_extreme_label πK τK hProjK σK
        (fun x => f x.val) (fun _ => rfl) EK (fun z => hE z.val) (fun z => hComp z.val)
        WK (fun x => hW x.val) (hm.comp continuous_subtype_val) (fun x => S x.val)
        (fun x => hS x.val) (fun x => hCarrier x.val) (fun x => P x.val) (fun x => hP x.val)
        k (fun x => hPK x ▸ ha)
  obtain ⟨F, hF, hNorm, hOdd⟩ := A.exists_odd_unit_map_of_polygon_strata
    π.continuous π.continuous.isClosedMap hτ hInv hProj Q hProper label hClosedStrata hCompat
    (fun i => hCount (sample i)) hLocal
  exact ⟨⟨F, hF⟩, hNorm, hOdd⟩

/-- An invariant density family detecting degree `n + 1` has a slice
whose upstairs mass divided by the group order reaches the quotient polygon width. -/
theorem exists_quotientPolygonWidth_le_scaled_mass_of_invariantDensity_detection
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [AddAction (ZMod 2) Z]
    (π : C(Z, X)) (hπ : IsAddQuotientCoveringMap π (ZMod 2)) (n : ℕ)
    (hDetect : ProjectiveSignSimplices.DetectsCoverPower hπ n (ContinuousMap.id X))
    (f : X → IndicatorFilling (latticeArea basis))
    (hfInv : ∀ x (g : G), ∀ᵐ q ∂latticeArea basis,
      (f x).val (A.smulHomeomorph g⁻¹ q) = (f x).val q)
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
    letI := A.frequencyMulAction
    ∃ x, quotientPolygonWidth A.frequencyPhase (n + 1) ≤ (W x).variation univ / (Nat.card G : ℝ≥0∞) := by
  classical
  let := A.frequencyMulAction
  choose P hPerim hP using fun x => exists_torusDensity_associatedPolygon (f x) (W x) (hW x)
  let Q (x : X) := A.invariantPolygon_of_density (f x) (hfInv x) _ (P x) (hP x)
  have hN : ∃ x, n + 2 ≤ (Q x).orbitCount A.frequencyPhase := by
    by_contra! hCount
    let τ (z : Z) := (1 : ZMod 2) +ᵥ z
    have hτ : Continuous τ := hπ.continuous_const_vadd 1
    have hInv : Involutive τ := fun z => by
      simp only [τ, ← add_vadd, show (1 : ZMod 2) + 1 = 0 by decide, zero_vadd]
    obtain ⟨F, hF, hOdd⟩ := A.exists_odd_unit_map_of_invariantDensity_orbit_count π τ hτ hInv
      (fun _ => hπ.map_vadd (1 : ZMod 2)) f hfInv hClass E hE hComp W hW hm S hS hCarrier P hP
      (p := n + 1) (fun x => by
        have := hCount x
        change (Q x).orbitCount A.frequencyPhase ≤ n + 1
        omega)
    exact (EquivariantSphere.not_detectsCoverPower_of_odd_unit_map hπ n F.continuous hF hOdd _) hDetect
  obtain ⟨x, hx⟩ := hN
  refine ⟨x, le_trans ?_ (ENNReal.div_le_div_right (hPerim x) _)⟩
  exact iInf_le (fun R : {R : InvariantPolygon G basis // n + 2 ≤ R.orbitCount A.frequencyPhase} =>
    R.val.quotientCost) ⟨Q x, hx⟩

end MinMax.FlatTorus.AffineTorusAction
