import MinMax.FlatTorus.TorusDensityResolution
import MinMax.FlatTorus.TorusExtremeAreaContinuity
import MinMax.FlatTorus.TorusRepresentativePhase

/-!
# The local circle map on a fixed extreme class

The real area cocycle and the half-area phase of a density representative
give the continuous odd map on the filling cover. The compact weak
representative space is supplied by the density closed-graph theorem.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

variable {basis : LatticeBasis}

set_option maxHeartbeats 1300000 in
/-- A weakly continuous resolution by density representatives of one
extreme label supplies the real cocycle and odd half-area phase. -/
theorem exists_torusRepresentativeAreaPhase_of_extreme_label_with_formulas
    {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [TopologicalSpace Z]
    (p : C(Y, X)) (π : C(Z, X)) (τ : Z → Z) (hτ : ∀ z, π (τ z) = π z)
    (f : X → IndicatorFilling (latticeArea basis))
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
    (k : lattice basis) (hk : ∀ x, (k : Plane) ∈ (P x).carrier.extremePoints ℝ)
    (U : Y → VectorMeasure (Torus basis) Plane)
    (hU : ∀ y, IsTorusDensityRepresentative (U y) (IndicatorFilling.project (latticeArea basis) (f (p y)))
      ((W (p y)).variation.real univ))
    (hLabel : ∀ y, U y univ = (2 : ℝ) • (k : Plane))
    (hEval : ∀ ω : SmoothTorusOneForm basis, Continuous fun y => vectorMeasureOneFormEval (U y) ω.val) :
    ∃ D : RepresentativeAreaPhase p π τ hτ,
      (∀ y : FiberPair p, ∀ {H : Set (Torus basis)} (_ : MeasurableSet H)
        (hL : (μH[1] : Measure (Torus basis)) H < ∞) (hI : MeasuredArcInessential H)
        (hD : ∃ F : SupportedLoopFamily H,
          F.Represents ((1 / 2 : ℝ) • (U y.val.1 - U y.val.2))),
        D.cocycle y = canonicalLoopFamilyArea hL hI.arcInessential hD) ∧
      ∀ (y : RepresentativeFilling p π) (u : Lp ℝ 1 (latticeArea basis)),
        HasTorusRelativeDensity (U y.val.1) u → densityParity u = (E y.val.2).val →
          D.phase y = torusAreaHalfPhase u := by
  let _ : ∀ y, IsFiniteMeasure (U y).variation := fun y => (hU y).finiteVariation
  let q : C(FiberPair p, X) := ⟨fun y => p y.val.1, p.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩
  let _ : ∀ y : FiberPair p, IsFiniteMeasure ((W ∘ q) y).variation := fun y =>
    inferInstanceAs (IsFiniteMeasure (W (q y)).variation)
  let U₁ (y : FiberPair p) := U y.val.1
  let U₂ (y : FiberPair p) := U y.val.2
  have hU₂ (y : FiberPair p) : IsTorusDensityRepresentative (U₂ y)
      (IndicatorFilling.project (latticeArea basis) (f (q y))) ((W (q y)).variation.real univ) := by
    change IsTorusDensityRepresentative (U y.val.2) (IndicatorFilling.project (latticeArea basis) (f (p y.val.1)))
      ((W (p y.val.1)).variation.real univ)
    rw [y.property]
    exact hU y.val.2
  obtain ⟨c, hc⟩ := exists_continuous_canonicalHalfDifferenceArea_of_extreme_label
    (f ∘ q) (W ∘ q) (fun y => hW (q y)) (hm.comp q.continuous)
    (S ∘ q) (fun y => hS (q y)) (fun y => hCarrier (q y)) (P ∘ q) (fun y => hP (q y)) k (fun y => hk (q y))
    U₁ U₂ (fun y => hU y.val.1) hU₂ (fun y => hLabel y.val.1) (fun y => hLabel y.val.2)
    (fun ω => (hEval ω).comp (continuous_fst.comp continuous_subtype_val))
    (fun ω => (hEval ω).comp (continuous_snd.comp continuous_subtype_val))
  have hCommon {m : ℕ} (hm' : 0 < m) (x : X) (a : Fin m → Y) (ha : ∀ i, p (a i) = x) :
      ∃ H : Set (Torus basis), MeasurableSet H ∧ (μH[1] : Measure (Torus basis)) H < ∞ ∧
        MeasuredArcInessential H ∧ ∀ i j, ∃ D : SupportedLoopFamily H,
          D.Represents ((1 / 2 : ℝ) • (U (a i) - U (a j))) := by
    have hRep (i : Fin m) : IsTorusDensityRepresentative (U (a i))
        (IndicatorFilling.project (latticeArea basis) (f x)) ((W x).variation.real univ) :=
      ha i ▸ hU (a i)
    obtain ⟨H, hHM, hHL, hHI, hFam⟩ := exists_common_inessentialCarrier_of_extreme_halfDifferences
      (f x) (W x) (hW x) (hS x) (hCarrier x) (P x) (hP x) k (hk x) hm' (U ∘ a) hRep (fun i => hLabel (a i))
    exact ⟨H, hHM, hHL, hHI, fun i j => ⟨(hFam i j).choose, (hFam i j).choose_spec.1⟩⟩
  have hCoc : FiberPair.IsCocycle p c := by
    intro u v w huv hvw
    let a : Fin 3 → Y := ![u, v, w]
    have ha (i : Fin 3) : p (a i) = p u := by
      fin_cases i
      · rfl
      · exact huv.symm
      · exact (huv.trans hvw).symm
    obtain ⟨H, hHM, hHL, hHI, hF⟩ := hCommon (by decide) (p u) a ha
    rw [hc (FiberPair.ofEq p u v huv) hHM hHL hHI (hF 0 1),
      hc (FiberPair.ofEq p v w hvw) hHM hHL hHI (hF 1 2),
      hc (FiberPair.ofEq p u w (huv.trans hvw)) hHM hHL hHI (hF 0 2)]
    exact canonicalHalfDifferenceArea_cocycle hHL hHI.arcInessential _ _ _ (hF 0 1) (hF 1 2) (hF 0 2)
  let Q : C(RepresentativeFilling p π, IndicatorFilling (latticeArea basis)) :=
    ⟨fun a => E a.val.2, E.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  let G (a : RepresentativeFilling p π) := U a.val.1
  have hG (a : RepresentativeFilling p π) : HasTorusDensityParity (G a)
      (IndicatorFilling.project (latticeArea basis) (Q a)) := by
    change HasTorusDensityParity (U a.val.1) (IndicatorFilling.project (latticeArea basis) (E a.val.2))
    rw [hE, ← a.property]
    exact (hU a.val.1).parity
  obtain ⟨B, hB⟩ := (isCompact_range hm).bddAbove
  obtain ⟨θ, hθ⟩ := exists_continuous_torusRepresentativeHalfAreaPhase Q G k (fun a => hLabel a.val.1) hG
    (B := max B 0) (le_max_right _ _) (fun a => (hU a.val.1).mass.trans_le
      ((hB (mem_range_self _)).trans (le_max_left _ _)))
    (fun ω => (hEval ω).comp (continuous_fst.comp continuous_subtype_val))
  refine ⟨⟨c, hCoc, θ, ?_, ?_⟩, hc, hθ⟩
  · intro u v z hu hv
    let a : RepresentativeFilling p π := ⟨(u, z), hu⟩
    let b : RepresentativeFilling p π := ⟨(v, z), hv⟩
    let ab : FiberPair p := FiberPair.ofEq p u v (hu.trans hv.symm)
    obtain ⟨ρ, hρ, hpρ⟩ := exists_hasTorusRelativeDensity_of_chosenFilling (E z) (hG a)
    obtain ⟨η, hη, hpη⟩ := exists_hasTorusRelativeDensity_of_chosenFilling (E z) (hG b)
    let F : Fin 2 → Y := ![u, v]
    have hF (i : Fin 2) : p (F i) = p u := by
      fin_cases i
      · rfl
      · exact hv.trans hu.symm
    obtain ⟨H, hHM, hHL, hHI, hFam⟩ := hCommon (by decide) (p u) F hF
    have he := torusAreaHalfPhase_eq_mul_canonicalHalfDifference (U u) (U v)
      ((hLabel u).trans (hLabel v).symm) ρ η hρ hη (hpρ.trans hpη.symm) hHL hHI.arcInessential (hFam 0 1)
    change θ a = areaExp (c ab) * θ b
    rw [hθ a ρ hρ hpρ, hθ b η hη hpη, hc ab hHM hHL hHI (hFam 0 1)]
    exact he
  · intro u z hu
    let a : RepresentativeFilling p π := ⟨(u, z), hu⟩
    let b : RepresentativeFilling p π := ⟨(u, τ z), hu.trans (hτ z).symm⟩
    obtain ⟨ρ, hρ, hpρ⟩ := exists_hasTorusRelativeDensity_of_chosenFilling (E z) (hG a)
    obtain ⟨η, hη, hpη⟩ := exists_hasTorusRelativeDensity_of_chosenFilling (E (τ z)) (hG b)
    change θ b = -θ a
    rw [hθ a ρ hρ hpρ, hθ b η hη hpη]
    exact torusAreaHalfPhase_eq_neg_of_complementary_fillings hρ hη (E z) hpρ
      (hpη.trans (congrArg Subtype.val (hComp z)))

/-- A weakly continuous resolution by one extreme label gives a continuous
area cocycle and odd half-area phase. -/
theorem exists_torusRepresentativeAreaPhase_of_extreme_label
    {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [TopologicalSpace Z]
    (p : C(Y, X)) (π : C(Z, X)) (τ : Z → Z) (hτ : ∀ z, π (τ z) = π z)
    (f : X → IndicatorFilling (latticeArea basis))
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
    (k : lattice basis) (hk : ∀ x, (k : Plane) ∈ (P x).carrier.extremePoints ℝ)
    (U : Y → VectorMeasure (Torus basis) Plane)
    (hU : ∀ y, IsTorusDensityRepresentative (U y) (IndicatorFilling.project (latticeArea basis) (f (p y)))
      ((W (p y)).variation.real univ))
    (hLabel : ∀ y, U y univ = (2 : ℝ) • (k : Plane))
    (hEval : ∀ ω : SmoothTorusOneForm basis, Continuous fun y => vectorMeasureOneFormEval (U y) ω.val) :
    Nonempty (RepresentativeAreaPhase p π τ hτ) := by
  obtain ⟨D, _, _⟩ := exists_torusRepresentativeAreaPhase_of_extreme_label_with_formulas
    p π τ hτ f E hE hComp W hW hm S hS hCarrier P hP k hk U hU hLabel hEval
  exact ⟨D⟩

/-- Over a compact metrizable family with one common extreme lattice label,
a continuous filling cover admits an odd unit map into the plane. -/
theorem exists_odd_plane_map_of_torusDensity_extreme_label
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (π : C(Z, X)) (τ : Z → Z) (hτ : ∀ z, π (τ z) = π z)
    (σ : C(X, IndicatorFilling.ComplementQuotient (latticeArea basis)))
    (f : X → IndicatorFilling (latticeArea basis))
    (hσ : ∀ x, IndicatorFilling.project (latticeArea basis) (f x) = σ x)
    (E : C(Z, IndicatorFilling (latticeArea basis)))
    (hE : ∀ z, IndicatorFilling.project (latticeArea basis) (E z) = σ (π z))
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
    (k : lattice basis) (hk : ∀ x, (k : Plane) ∈ (P x).carrier.extremePoints ℝ) :
    ∃ ψ : C(Z, Plane), (∀ z, ‖ψ z‖ = 1) ∧ ∀ z, ψ (τ z) = -ψ z := by
  have hRealized (x : X) : ∃ V : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative V (σ x) ((W x).variation.real univ) ∧
      V univ = (2 : ℝ) • (k : Plane) := by
    obtain ⟨a, ha, hak⟩ := (P x).exists_generator_of_mem_extremePoints (hk x)
    have ha' : k ∈ (P x).generators := Subtype.ext hak ▸ ha
    rw [← hσ x]
    exact (hP x k).mp ha'
  obtain ⟨Y, t, hCompact, hT2, hMetric, p, U, hSurj, hU, hLabel, hEval⟩ :=
    exists_compact_torusDensityRepresentativeResolution σ f hσ W hW hm k hRealized
  let := t
  let := hCompact
  let := hT2
  let := hMetric
  obtain ⟨D⟩ := exists_torusRepresentativeAreaPhase_of_extreme_label p π τ hτ f E
    (fun z => (hE z).trans (hσ (π z)).symm) hComp W hW hm S hS hCarrier P hP k hk U
    (fun y => (hσ (p y)).symm ▸ hU y) hLabel (fun ω => hEval ω.val)
  exact D.exists_odd_plane_map hSurj

end MinMax.FlatTorus
