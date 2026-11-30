import MinMax.FlatTorus.QuotientMassMetric

/-!
# Descending mass-continuous families to a finite quotient

A continuous torus family in the image of the quotient lift has a
continuous inverse family in the normalized quotient mass metric.
-/

namespace MinMax.FlatTorus

open Filter Metric Set Topology

variable {basis : LatticeBasis} {G : Type*} [Group G] [Finite G] [MulAction G (Torus basis)]

/-- The inverse of the quotient lift on its image takes mass-continuous
families to mass-continuous families. -/
theorem exists_continuous_quotientMassDescent_of_range {X : Type*} [TopologicalSpace X] :
    letI := torusIndicatorMassMetric (basis := basis)
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∀ b : C(X, FinitePerimeterIndicatorClass basis),
      (∀ x, b x ∈ range (liftQuotientMassClass (G := G) (basis := basis))) →
      ∃ q : C(X, FinitePerimeterQuotientIndicatorClass G basis), ∀ x, liftQuotientMassClass (q x) = b x := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  intro b hb
  choose q hq using hb
  have hDist (x y : X) : dist (q x) (q y) = dist (b x) (b y) / (Nat.card G : ℝ) := by
    change torusIndicatorMassDist (liftQuotientMassClass (q x)) (liftQuotientMassClass (q y)) / _ = _
    rw [hq, hq]
    rfl
  have hCont : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h : Tendsto (fun y => dist (b y) (b x)) (𝓝 x) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp b.continuous.continuousAt
    simpa only [hDist, zero_div] using h.div_const (Nat.card G : ℝ)
  exact ⟨⟨q, hCont⟩, hq⟩

/-- A mass path in the lifted quotient range descends with its prescribed
endpoints and the normalized mass distance. -/
theorem exists_quotientMass_path_of_lifted_path_in_range
    (a b : FinitePerimeterQuotientIndicatorClass G basis) :
    letI := torusIndicatorMassMetric (basis := basis)
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∀ γ : Path (liftQuotientMassClass a) (liftQuotientMassClass b),
      (∀ t, γ t ∈ range (liftQuotientMassClass (G := G) (basis := basis))) →
      ∃ p : Path a b, (∀ t, liftQuotientMassClass (p t) = γ t) ∧
        ∀ s t, dist (p s) (p t) = dist (γ s) (γ t) / (Nat.card G : ℝ) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  intro γ hγ
  obtain ⟨q, hq⟩ := exists_continuous_quotientMassDescent_of_range γ.toContinuousMap hγ
  have h₀ : q 0 = a := liftQuotientMassClass_injective ((hq 0).trans γ.source)
  have h₁ : q 1 = b := liftQuotientMassClass_injective ((hq 1).trans γ.target)
  refine ⟨⟨q, h₀, h₁⟩, hq, fun s t => ?_⟩
  change torusIndicatorMassDist (liftQuotientMassClass (q s)) (liftQuotientMassClass (q t)) / _ = _
  rw [hq, hq]
  rfl

end MinMax.FlatTorus
