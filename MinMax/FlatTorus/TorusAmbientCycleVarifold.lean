import MinMax.FlatTorus.TorusRectifiableVarifold

/-! # Varifolds and flat convergence of finite-mass completed torus cycles -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Completed mod-two torus cycles with finite relaxed mass. -/
abbrev TorusFiniteMassAmbientCycle (basis : LatticeBasis) :=
  {x : TorusAmbientFlatChains basis // torusAmbientEndpoint basis x = 0 ∧ ∃ B, HasTorusAmbientMassBound x B}

/-- A completed finite-mass cycle admits a closed rectifiable representative
attaining the relaxed mass. -/
theorem TorusFiniteMassAmbientCycle.exists_minimizing_representative (x : TorusFiniteMassAmbientCycle basis) :
    ∃ R : TorusIntegerRectifiableOne basis,
      HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧ R.modTwoClass = x.val ∧
      R.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound x.val b} := by
  obtain ⟨B, hB⟩ := x.property.2
  obtain ⟨R, hClosed, hClass, hMass, _⟩ := exists_rectifiable_cycle_attaining_ambientMass x.val x.property.1 hB
  exact ⟨R, hClosed, hClass, hMass⟩

/-- The canonical varifold of a finite-mass completed mod-two cycle. -/
noncomputable def TorusFiniteMassAmbientCycle.varifold (x : TorusFiniteMassAmbientCycle basis) :
    FiniteMeasure (Torus basis × (Fin 2 → Fin 2 → ℝ)) :=
  x.exists_minimizing_representative.choose.tangentLineMeasure

theorem TorusFiniteMassAmbientCycle.varifold_eq_of_minimizing_representative
    (x : TorusFiniteMassAmbientCycle basis) (R : TorusIntegerRectifiableOne basis)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0) (hClass : R.modTwoClass = x.val)
    (hMass : R.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound x.val b}) :
    x.varifold = R.tangentLineMeasure := by
  let S := x.exists_minimizing_representative.choose
  obtain ⟨hS, hSClass, hSMass⟩ := x.exists_minimizing_representative.choose_spec
  exact S.tangentLineMeasure_eq_of_modTwoClass_eq R hS hR (hSClass.trans hClass.symm)
    (by rw [hSClass, hSMass]) (by rw [hClass, hMass])

/-- The mass of the canonical varifold is the ambient relaxed mass. -/
theorem TorusFiniteMassAmbientCycle.real_mass_varifold (x : TorusFiniteMassAmbientCycle basis) :
    (x.varifold.mass : ℝ) = sInf {b | HasTorusAmbientMassBound x.val b} := by
  obtain ⟨R, hR, hClass, hMass⟩ := x.exists_minimizing_representative
  rw [x.varifold_eq_of_minimizing_representative R hR hClass hMass, ← hMass]
  simpa only [measureReal_def, ENNReal.coe_toReal] using congrArg ENNReal.toReal R.ennreal_mass_tangentLineMeasure

/-- A sequence of completed finite-mass torus cycles converges in the flat
and varifold topology exactly when its flat classes and masses converge. -/
theorem tendsto_torusCycle_flatVarifold_iff_flat_and_mass
    (x : ℕ → TorusFiniteMassAmbientCycle basis) (y : TorusFiniteMassAmbientCycle basis) :
    Tendsto (fun n => ((x n).val, (x n).varifold)) atTop (𝓝 (y.val, y.varifold)) ↔
      Tendsto (fun n => (x n).val) atTop (𝓝 y.val) ∧
      Tendsto (fun n => sInf {b | HasTorusAmbientMassBound (x n).val b}) atTop
        (𝓝 (sInf {b | HasTorusAmbientMassBound y.val b})) := by
  choose R hR hClass hMass using fun n => (x n).exists_minimizing_representative
  obtain ⟨S, hS, hSClass, hSMass⟩ := y.exists_minimizing_representative
  have hVar (n : ℕ) := (x n).varifold_eq_of_minimizing_representative (R n) (hR n) (hClass n) (hMass n)
  have hSVar := y.varifold_eq_of_minimizing_representative S hS hSClass hSMass
  have hMin : S.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound S.modTwoClass b} := by
    rw [hSClass, hSMass]
  simpa only [hClass, hSClass, hMass, hSMass, ← hVar, ← hSVar] using
    tendsto_torusFlatVarifold_iff_flat_and_mass R S hR hS hMin

set_option maxHeartbeats 900000 in
/-- The graph of closed mass-attaining representatives is closed over
cycles converging in the flat and varifold topology. The winding of the
oriented representatives eventually equals the winding of their weak limit. -/
theorem exists_minimizing_representative_of_flatVarifold_and_weak
    (x : ℕ → TorusFiniteMassAmbientCycle basis) (y : TorusFiniteMassAmbientCycle basis)
    (hFlatVarifold : Tendsto (fun n => ((x n).val, (x n).varifold)) atTop (𝓝 (y.val, y.varifold)))
    (R : ℕ → TorusIntegerRectifiableOne basis)
    (hClosed : ∀ n, HasTorusFiniteOrientedBoundary (R n).toVectorMeasure 0)
    (hClass : ∀ n, (R n).modTwoClass = (x n).val)
    (hMass : ∀ n, (R n).toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound (x n).val b})
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (R n).toVectorMeasure ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    ∃ S : TorusIntegerRectifiableOne basis, S.toVectorMeasure = V ∧
      HasTorusFiniteOrientedBoundary S.toVectorMeasure 0 ∧ S.modTwoClass = y.val ∧
      S.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound y.val b} ∧
      ∀ᶠ n in atTop, (R n).toVectorMeasure univ = S.toVectorMeasure univ := by
  obtain ⟨hFlat, hLimit⟩ := (tendsto_torusCycle_flatVarifold_iff_flat_and_mass x y).mp hFlatVarifold
  have hMassLimit : Tendsto (fun n => (R n).toVectorMeasure.variation.real univ) atTop
      (𝓝 (sInf {b | HasTorusAmbientMassBound y.val b})) := by
    simpa only [hMass] using hLimit
  obtain ⟨B, hB⟩ := hMassLimit.bddAbove_range
  obtain ⟨S, k, _, hk, hS, _, _, hSubWeak, _, _, hSubFlat⟩ :=
    exists_subseq_rectifiableCycles_with_integral_flatFillings R hClosed (fun n => hB (mem_range_self n))
  have hSClass : S.modTwoClass = y.val := by
    apply tendsto_nhds_unique hSubFlat
    simpa only [hClass, Function.comp_def] using hFlat.comp hk.tendsto_atTop
  have hEq : S.toVectorMeasure = V := by
    apply torusVectorMeasure_ext_of_smooth_tests
    intro ω hω
    exact tendsto_nhds_unique (hSubWeak ω) ((hWeak ω hω).comp hk.tendsto_atTop)
  have hUpper : S.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound y.val b} := by
    rw [hEq]
    exact torusVectorMeasure_variation_le_of_weak_convergence (fun n => (R n).toVectorMeasure) V
      (fun _ => le_rfl) hMassLimit hWeak
  have hLower : sInf {b | HasTorusAmbientMassBound y.val b} ≤ S.toVectorMeasure.variation.real univ := by
    rw [← hSClass]
    exact csInf_le (bddBelow_torusAmbientMassBounds _) S.hasAmbientMassBound_modTwoClass
  refine ⟨S, hEq, hS, hSClass, hUpper.antisymm hLower, ?_⟩
  apply eventually_eq_of_tendsto_lattice (fun n => ((R n).exists_relativeDensity_of_cycle (hClosed n)).1)
    (S.exists_relativeDensity_of_cycle hS).1
  rw [hEq]
  exact tendsto_torusVectorMeasure_total_of_weak hWeak

end MinMax.FlatTorus
