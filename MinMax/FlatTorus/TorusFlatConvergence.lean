import MinMax.FlatTorus.CanonicalFillingContinuity

/-!
# Flat estimates and lattice labels for torus boundary measures

A flat decomposition into a small vector measure and the boundary of a
small `L¹` density gives weak convergence on smooth one-forms. The total
vector of a closed-loop representation is a lattice vector, so under
such convergence the lattice label eventually stabilizes.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A decomposition into a residual measure and a density boundary
with both masses tending to zero gives weak convergence on smooth forms. -/
theorem tendsto_oneFormEval_of_flat_decompositions
    {U : ℕ → VectorMeasure (Torus basis) Plane} {V : VectorMeasure (Torus basis) Plane}
    (R : ℕ → VectorMeasure (Torus basis) Plane) [∀ n, IsFiniteMeasure (R n).variation]
    (u : ℕ → Lp ℝ 1 (latticeArea basis))
    (hR : Tendsto (fun n => (R n).variation.real univ) atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 0))
    (hDecomp : ∀ (n : ℕ) (ω : ContinuousOneForm basis), ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      vectorMeasureOneFormEval (U n) ω - vectorMeasureOneFormEval V ω =
        vectorMeasureOneFormEval (R n) ω + ∫ q, u n q * exteriorDerivativeCoefficient ω q ∂latticeArea basis)
    (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
    Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω)) := by
  let ψ : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
  let Λ := integralAgainstBoundedTest (latticeArea basis) ψ ψ.continuous.aestronglyMeasurable
    (Eventually.of_forall ψ.norm_coe_le_norm)
  have hA : Tendsto (fun n => vectorMeasureOneFormEval (R n) ω) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (by simpa only [mul_zero] using hR.const_mul ‖ω‖)
    intro n
    rw [Real.norm_eq_abs]
    exact abs_vectorMeasureOneFormEval_le (R n) ω.continuous.measurable ω.norm_coe_le_norm
  have hB : Tendsto (fun n => Λ (u n)) atTop (𝓝 0) := by
    rw [← map_zero Λ]
    exact (Λ.continuous.tendsto 0).comp hu
  apply tendsto_sub_nhds_zero_iff.mp
  have he (n : ℕ) : vectorMeasureOneFormEval (U n) ω - vectorMeasureOneFormEval V ω =
      vectorMeasureOneFormEval (R n) ω + Λ (u n) := hDecomp n ω hω
  simpa only [he, add_zero] using hA.add hB

/-- Constant coordinate one-forms recover the total vector of a measure. -/
theorem vectorMeasureOneFormEval_coordinate {X : Type*} [MeasurableSpace X]
    (U : VectorMeasure X Plane) [IsFiniteMeasure U.variation] (i : Fin 2) :
    vectorMeasureOneFormEval U (fun _ => PiLp.proj 2 (fun _ : Fin 2 => ℝ) i) = U univ i := by
  let : ∀ j, IsFiniteMeasure (vectorMeasureCoordinate U j).variation := fun j =>
    isFiniteMeasure_of_le _ (variation_vectorMeasureCoordinate_le U j)
  unfold vectorMeasureOneFormEval
  rw [VectorMeasure.integral_const, VectorMeasure.integral_const]
  simp only [vectorMeasureCoordinate_apply]
  fin_cases i <;> simp [coordinateVector]

/-- Weak convergence on smooth periodic forms implies convergence of the total vectors. -/
theorem tendsto_torusVectorMeasure_total_of_weak {U : ℕ → VectorMeasure (Torus basis) Plane}
    {V : VectorMeasure (Torus basis) Plane} [∀ n, IsFiniteMeasure (U n).variation] [IsFiniteMeasure V.variation]
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    Tendsto (fun n => U n univ) atTop (𝓝 (V univ)) := by
  have h : Tendsto (fun (n : ℕ) (i : Fin 2) => U n univ i) atTop (𝓝 (fun i => V univ i)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    let ω : ContinuousOneForm basis := ⟨fun _ => PiLp.proj 2 (fun _ : Fin 2 => ℝ) i, continuous_const⟩
    simpa only [ω, ContinuousMap.coe_mk, vectorMeasureOneFormEval_coordinate] using hWeak ω contDiff_const
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto _).comp h

/-- The total vector of a countable torus loop representation belongs to the period lattice. -/
theorem SupportedLoopFamily.totalVector_mem_lattice {H : Set (Torus basis)}
    {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane} (hD : D.Represents U) :
    U univ ∈ lattice basis := by
  have hClosed : IsClosed ((lattice basis).toAddSubgroup : Set Plane) :=
    (lattice basis).toAddSubgroup.isClosed_of_discreteTopology
  apply hClosed.mem_of_tendsto (hD univ MeasurableSet.univ)
  refine Eventually.of_forall fun s => ?_
  apply (lattice basis).sum_mem
  intro j _
  rw [SupportedLoopFamily.loopMeasure, torusPathVectorMeasure_univ (D.initialLift j) (D.loop j)
    (D.initialLift_coe j) (D.lipschitz j)]
  have he := (coe_liftTorusPath_one basis (D.initialLift j) (D.loop j) (D.initialLift_coe j)).trans
    (D.initialLift_coe j).symm
  exact QuotientAddGroup.eq_iff_sub_mem.mp he

/-- A convergent sequence of period lattice vectors has an eventually constant value. -/
theorem eventually_eq_of_tendsto_lattice {a : ℕ → Plane} {b : Plane}
    (ha : ∀ n, a n ∈ lattice basis) (hb : b ∈ lattice basis) (h : Tendsto a atTop (𝓝 b)) :
    ∀ᶠ n in atTop, a n = b := by
  let a' (n : ℕ) : (lattice basis).toAddSubgroup := ⟨a n, ha n⟩
  let b' : (lattice basis).toAddSubgroup := ⟨b, hb⟩
  have h' : Tendsto a' atTop (𝓝 b') := tendsto_subtype_rng.mpr h
  rw [nhds_discrete, tendsto_pure] at h'
  exact h'.mono fun n hn => congrArg Subtype.val hn

/-- The lattice labels of weakly converging loop-represented measures eventually stabilize. -/
theorem eventually_totalVector_eq_of_weak_loopFamilies {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) {U : ℕ → VectorMeasure (Torus basis) Plane}
    [∀ n, IsFiniteMeasure (U n).variation] (hD : ∀ n, (D n).Represents (U n))
    {S : Set (Torus basis)} (D₀ : SupportedLoopFamily S) {V : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure V.variation] (hD₀ : D₀.Represents V)
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    ∀ᶠ n in atTop, U n univ = V univ :=
  eventually_eq_of_tendsto_lattice (fun n => SupportedLoopFamily.totalVector_mem_lattice (hD n))
    (SupportedLoopFamily.totalVector_mem_lattice hD₀) (tendsto_torusVectorMeasure_total_of_weak hWeak)

/-- Flat decompositions give the weak convergence required for continuity
of canonical fillings on finite-length measurable inessential carriers. -/
theorem tendsto_familyFilling_of_flat_decompositions {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) (U : ℕ → VectorMeasure (Torus basis) Plane)
    (hD : ∀ n, (D n).Represents (U n)) (hH : ∀ n, (μH[1] : Measure (Torus basis)) (H n) < ∞)
    (hI : ∀ n, ArcInessential (H n)) {S : Set (Torus basis)} (hS : MeasurableSet S)
    (D₀ : SupportedLoopFamily S) (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    (hD₀ : D₀.Represents V) (hSFinite : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : MeasuredArcInessential S)
    (hLen : Tendsto (fun n => (D n).totalLength) atTop (𝓝 (V.variation.real univ)))
    (R : ℕ → VectorMeasure (Torus basis) Plane) [∀ n, IsFiniteMeasure (R n).variation]
    (u : ℕ → Lp ℝ 1 (latticeArea basis))
    (hR : Tendsto (fun n => (R n).variation.real univ) atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 0))
    (hDecomp : ∀ (n : ℕ) (ω : ContinuousOneForm basis), ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      vectorMeasureOneFormEval (U n) ω - vectorMeasureOneFormEval V ω =
        vectorMeasureOneFormEval (R n) ω + ∫ q, u n q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) :
    Tendsto (fun n => (D n).filling (hH n) (hI n)) atTop (𝓝 (D₀.filling hSFinite hSI.arcInessential)) :=
  tendsto_familyFilling_of_weak_tendsto_measuredCarrier D U hD hH hI hS D₀ V hD₀ hSFinite hSI hLen
    (tendsto_oneFormEval_of_flat_decompositions R u hR hu hDecomp)

end MinMax.FlatTorus
