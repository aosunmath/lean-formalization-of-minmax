import MinMax.FlatTorus.IndicatorMassConcentration
import MinMax.FlatTorus.TorusAmbientCycleVarifold
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Uniform absence of mass concentration for varifold-continuous cycles -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

/-- A weakly continuous family of atomless finite measures indexed by a
compact space has uniformly small masses on sufficiently small balls. -/
theorem exists_radius_measure_ball_lt_of_weaklyContinuous
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : C(X, FiniteMeasure Y)) (hAtomless : ∀ x, NullSingletonClass (μ x : Measure Y))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x q, (μ x : Measure Y) (ball q δ) < ε := by
  have hLocal (p : X × Y) : ∃ (r : ℝ) (O : Set X), 0 < r ∧ IsOpen O ∧ p.1 ∈ O ∧
      ∀ x ∈ O, (μ x : Measure Y) (closedBall p.2 (r + r)) < ε := by
    let _ := hAtomless p.1
    obtain ⟨ρ, hρ, hBall⟩ := exists_radius_measure_ball_lt (μ p.1 : Measure Y) hε
    let r := ρ / 4
    have hr : 0 < r := by dsimp [r]; positivity
    have hLess : r + r < ρ := by dsimp [r]; linarith only [hρ]
    have hClosedBall := (measure_mono (closedBall_subset_ball hLess)).trans_lt (hBall p.2)
    have hLimsup := FiniteMeasure.limsup_measure_closed_le_of_tendsto
      (μ.continuous.tendsto p.1) (F := closedBall p.2 (r + r)) isClosed_closedBall
    have hEventually := eventually_lt_of_limsup_lt (hLimsup.trans_lt hClosedBall)
    obtain ⟨O, hSub, hO, hp⟩ := _root_.mem_nhds_iff.mp hEventually
    exact ⟨r, O, hr, hO, hp, fun x hx => hSub hx⟩
  choose r O hr hOpen hMem hMass using hLocal
  let U (p : X × Y) : Set (X × Y) := O p ×ˢ ball p.2 (r p)
  have hCover : (univ : Set (X × Y)) ⊆ ⋃ p, U p := fun p _ =>
    mem_iUnion.mpr ⟨p, hMem p, mem_ball_self (hr p)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U (fun p => (hOpen p).prod isOpen_ball) hCover
  by_cases h : s.Nonempty
  · obtain ⟨p, hp, hMin⟩ := s.exists_min_image r h
    refine ⟨r p, hr p, fun x q => ?_⟩
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hs (mem_univ (x, q)))
    obtain ⟨hws, hx, hq⟩ := mem_iUnion.mp hw
    have hSub : ball q (r p) ⊆ closedBall w.2 (r w + r w) := by
      intro y hy
      exact (dist_triangle y q w.2).trans (add_le_add (hy.le.trans (hMin w hws)) hq.le)
    exact (measure_mono hSub).trans_lt (hMass w x hx)
  · refine ⟨1, one_pos, fun x q => ?_⟩
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hs (mem_univ (x, q)))
    exact (h ⟨w, (mem_iUnion.mp hw).1⟩).elim

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The base mass measure of a completed finite-mass torus cycle. -/
noncomputable def TorusFiniteMassAmbientCycle.massMeasure (x : TorusFiniteMassAmbientCycle basis) :
    FiniteMeasure (Torus basis) := x.varifold.map Prod.fst

/-- The mass of a completed finite-mass cycle cannot concentrate at a point. -/
theorem TorusFiniteMassAmbientCycle.nullSingletonClass_massMeasure (x : TorusFiniteMassAmbientCycle basis) :
    NullSingletonClass (x.massMeasure : Measure (Torus basis)) := by
  obtain ⟨R, hR, hClass, hMass⟩ := x.exists_minimizing_representative
  have hMin : R.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound R.modTwoClass b} := by
    rw [hClass, hMass]
  change NullSingletonClass ((x.varifold : Measure (Torus basis × (Fin 2 → Fin 2 → ℝ))).map Prod.fst)
  rw [x.varifold_eq_of_minimizing_representative R hR hClass hMass, R.map_fst_tangentLineMeasure,
    R.variation_eq_restrict_oddCarrier_of_ambientMass_minimal hMin]
  let _ := Measure.nullSingletonClass_hausdorff (Torus basis) (d := 1) (by norm_num : 0 < (1 : ℝ))
  infer_instance

/-- Every compact varifold-continuous family of finite-mass torus cycles
has uniform absence of mass concentration. -/
theorem exists_radius_massMeasure_ball_lt_of_torusVarifoldFamily
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : X → TorusFiniteMassAmbientCycle basis) (hVar : Continuous fun x => (f x).varifold)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x q, ((f x).massMeasure : Measure (Torus basis)) (ball q δ) < ε := by
  let μ : C(X, FiniteMeasure (Torus basis)) :=
    ⟨fun x => (f x).massMeasure, (FiniteMeasure.continuous_map continuous_fst).comp hVar⟩
  exact exists_radius_measure_ball_lt_of_weaklyContinuous μ (fun x => (f x).nullSingletonClass_massMeasure) hε

end MinMax.FlatTorus
