import MinMax.FlatTorus.TorusDensityClosedGraph
import MinMax.FlatTorus.TorusVectorMeasureCompactness
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Basic

/-!
# Compact spaces of fixed-label density representatives

Countably many dense tests encode weak convergence on uniformly
mass-bounded torus measures. The density closed-graph and compactness
theorem makes the space of realized fixed-label codes compact.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

universe u

variable {basis : LatticeBasis}

private theorem continuous_vectorMeasureOneFormEval_in_form (U : VectorMeasure (Torus basis) Plane) :
    Continuous fun ω : ContinuousOneForm basis => vectorMeasureOneFormEval U ω := by
  have h (i : Fin 2) := (continuous_integral_signedMeasure (vectorMeasureCoordinate U i)).comp
    (formComponent (basis := basis) i).continuous
  simp only [vectorMeasureOneFormEval]
  exact (h 0).add (h 1)

set_option maxHeartbeats 800000 in
private theorem torusVectorMeasure_ext_of_dense_forms {S : Set (ContinuousOneForm basis)} (hS : Dense S)
    {U V : VectorMeasure (Torus basis) Plane}
    (h : ∀ ω ∈ S, vectorMeasureOneFormEval U ω = vectorMeasureOneFormEval V ω) : U = V := by
  have hClosed : IsClosed {ω : ContinuousOneForm basis | vectorMeasureOneFormEval U ω = vectorMeasureOneFormEval V ω} :=
    isClosed_eq (continuous_vectorMeasureOneFormEval_in_form U) (continuous_vectorMeasureOneFormEval_in_form V)
  apply torusVectorMeasure_ext_of_smooth_tests
  intro ω _
  exact (closure_minimal h hClosed) (hS ω)

set_option maxHeartbeats 1200000 in
/-- Over a compact metrizable family with continuous density class and
mass, the fixed realized label admits a compact metrizable representative
space with weakly continuous evaluation and a continuous surjection. -/
theorem exists_compact_torusDensityRepresentativeResolution_with_endomorphisms
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    (σ : C(X, IndicatorFilling.ComplementQuotient (latticeArea basis)))
    (f : X → IndicatorFilling (latticeArea basis))
    (hσ : ∀ x, IndicatorFilling.project (latticeArea basis) (f x) = σ x)
    (W : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (W x).variation]
    (hW : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (W x) ω.val)
    (hm : Continuous fun x => (W x).variation.real univ)
    (z : lattice basis)
    (hRealized : ∀ x, ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (σ x) ((W x).variation.real univ) ∧ U univ = (2 : ℝ) • (z : Plane)) :
    ∃ (Y : Type u) (t : TopologicalSpace Y), letI := t
      CompactSpace Y ∧ T2Space Y ∧ PseudoMetrizableSpace Y ∧
      ∃ (p : C(Y, X)) (U : Y → VectorMeasure (Torus basis) Plane), Surjective p ∧
        (∀ y, IsTorusDensityRepresentative (U y) (σ (p y)) ((W (p y)).variation.real univ)) ∧
        (∀ y, U y univ = (2 : ℝ) • (z : Plane)) ∧
        (∀ ω : ContinuousOneForm basis, Continuous fun y => vectorMeasureOneFormEval (U y) ω) ∧
        Injective (fun y => (p y, U y)) ∧
        ∀ V : Y → VectorMeasure (Torus basis) Plane,
          (∀ y, IsTorusDensityRepresentative (V y) (σ (p y)) ((W (p y)).variation.real univ)) →
          (∀ y, V y univ = (2 : ℝ) • (z : Plane)) →
          (∀ ω : ContinuousOneForm basis, Continuous fun y => vectorMeasureOneFormEval (V y) ω) →
          ∃ T : C(Y, Y), (∀ y, p (T y) = p y) ∧ ∀ y, U (T y) = V y := by
  obtain ⟨S, hS, hDense⟩ := TopologicalSpace.exists_countable_dense (ContinuousOneForm basis)
  let : Countable S := hS.to_subtype
  let code (U : VectorMeasure (Torus basis) Plane) (j : S) := vectorMeasureOneFormEval U j.val
  let Y₀ := X × (S → ℝ)
  let C₀ : Set Y₀ := {y | ∃ U : VectorMeasure (Torus basis) Plane,
    IsTorusDensityRepresentative U (σ y.1) ((W y.1).variation.real univ) ∧
      U univ = (2 : ℝ) • (z : Plane) ∧ code U = y.2}
  have hC : IsCompact C₀ := by
    apply IsSeqCompact.isCompact
    intro F hF
    choose U hU hLabel hCode using hF
    have hSeq (n : ℕ) : (F n).1 ∈ (univ : Set X) := mem_univ _
    obtain ⟨x, _, k, hk, hx⟩ := (isCompact_univ (X := X)).isSeqCompact hSeq
    have hSig : Tendsto (fun n => σ (F (k n)).1) atTop (𝓝 (IndicatorFilling.project (latticeArea basis) (f x))) :=
      (hσ x).symm ▸ (σ.continuous.tendsto x).comp hx
    obtain ⟨V, j, _, hj, hV, hjLabel, hWeak, _, _, _⟩ := exists_subseq_torusDensityRepresentatives_of_mass_limit
      (fun n => U (k n)) (fun n => σ (F (k n)).1) (fun n => (W (F (k n)).1).variation.real univ)
      (fun n => hU (k n)) (f x) (W x) (hW x) hSig ((hm.tendsto x).comp hx)
    have hVL : V univ = (2 : ℝ) • (z : Plane) := (hjLabel 0).symm.trans (hLabel (k (j 0)))
    refine ⟨(x, code V), ⟨V, hσ x ▸ hV, hVL, rfl⟩, k ∘ j, hk.comp hj, ?_⟩
    apply Tendsto.prodMk_nhds (hx.comp hj.tendsto_atTop)
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [← hCode, code, Function.comp_def] using hWeak i.val
  let Y := C₀
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hC
  let p : C(Y, X) := ⟨fun y => y.val.1, continuous_fst.comp continuous_subtype_val⟩
  choose U hU hLabel hCode using fun y : Y => y.property
  have hSurj : Surjective p := by
    intro x
    obtain ⟨V, hV, hL⟩ := hRealized x
    exact ⟨⟨(x, code V), V, hV, hL, rfl⟩, rfl⟩
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, p, U, hSurj, hU, hLabel, ?_, ?_, ?_⟩
  · intro ω
    apply SeqContinuous.continuous
    intro F y hy
    obtain ⟨B, hB⟩ := (isCompact_range hm).bddAbove
    let : ∀ n, IsFiniteMeasure (U (F n)).variation := fun n => (hU (F n)).finiteVariation
    have hBound (n : ℕ) : (U (F n)).variation.real univ ≤ B :=
      (hU (F n)).mass.trans_le (hB (mem_range_self _))
    apply tendsto_of_subseq_tendsto
    intro r hr
    obtain ⟨V, k, hV, hk, _, hWeak⟩ := exists_subseq_torusVectorMeasure_weak (fun n => U (F (r n)))
      (fun n => hBound (r n))
    have hEq : V = U y := by
      apply torusVectorMeasure_ext_of_dense_forms hDense
      intro η hη
      let i : S := ⟨η, hη⟩
      let ev (w : Y) := w.val.2 i
      have hEv : Continuous ev := (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
      have hEvEq (w : Y) : ev w = vectorMeasureOneFormEval (U w) η := (congrFun (hCode w) i).symm
      have hLim := ((hEv.tendsto y).comp hy).comp (hr.comp hk.tendsto_atTop)
      rw [show ev y = _ from hEvEq y] at hLim
      have hLim' : Tendsto (fun n => vectorMeasureOneFormEval (U (F (r (k n)))) η) atTop
          (𝓝 (vectorMeasureOneFormEval (U y) η)) := by
        simpa only [Function.comp_def, hEvEq] using hLim
      exact tendsto_nhds_unique (hWeak η) hLim'
    rw [hEq] at hWeak
    exact ⟨k, hWeak ω⟩
  · intro y z hyz
    change (p y, U y) = (p z, U z) at hyz
    have hBase : p y = p z := congrArg (fun w : X × VectorMeasure (Torus basis) Plane => w.1) hyz
    have hRep : U y = U z := congrArg (fun w : X × VectorMeasure (Torus basis) Plane => w.2) hyz
    apply Subtype.ext
    refine Prod.ext hBase ?_
    rw [← hCode y, ← hCode z, hRep]
  · intro V hV hVL hVE
    let T (y : Y) : Y := ⟨(p y, code (V y)), V y, hV y, hVL y, rfl⟩
    have hCodeV : Continuous (fun y : Y => code (V y)) :=
      continuous_pi fun i : S => hVE i.val
    have hT : Continuous T := by
      apply Continuous.subtype_mk
      exact p.continuous.prodMk hCodeV
    refine ⟨⟨T, hT⟩, fun _ => rfl, fun y => ?_⟩
    apply torusVectorMeasure_ext_of_dense_forms hDense
    intro ω hω
    exact congrFun (hCode (T y)) ⟨ω, hω⟩

/-- A compact metrizable density family has a compact weak resolution
by representatives of any label realized throughout the family. -/
theorem exists_compact_torusDensityRepresentativeResolution
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    (σ : C(X, IndicatorFilling.ComplementQuotient (latticeArea basis)))
    (f : X → IndicatorFilling (latticeArea basis))
    (hσ : ∀ x, IndicatorFilling.project (latticeArea basis) (f x) = σ x)
    (W : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (W x).variation]
    (hW : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (W x) ω.val)
    (hm : Continuous fun x => (W x).variation.real univ)
    (z : lattice basis)
    (hRealized : ∀ x, ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (σ x) ((W x).variation.real univ) ∧ U univ = (2 : ℝ) • (z : Plane)) :
    ∃ (Y : Type u) (t : TopologicalSpace Y), letI := t
      CompactSpace Y ∧ T2Space Y ∧ PseudoMetrizableSpace Y ∧
      ∃ (p : C(Y, X)) (U : Y → VectorMeasure (Torus basis) Plane), Surjective p ∧
        (∀ y, IsTorusDensityRepresentative (U y) (σ (p y)) ((W (p y)).variation.real univ)) ∧
        (∀ y, U y univ = (2 : ℝ) • (z : Plane)) ∧
        ∀ ω : ContinuousOneForm basis, Continuous fun y => vectorMeasureOneFormEval (U y) ω := by
  obtain ⟨Y, t, hC, hT2, hM, p, U, hP, hU, hZ, hE, _, _⟩ :=
    exists_compact_torusDensityRepresentativeResolution_with_endomorphisms σ f hσ W hW hm z hRealized
  exact ⟨Y, t, hC, hT2, hM, p, U, hP, hU, hZ, hE⟩

end MinMax.FlatTorus
