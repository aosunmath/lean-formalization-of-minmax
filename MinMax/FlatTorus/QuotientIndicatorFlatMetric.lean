import MinMax.FlatTorus.QuotientFillingLift
import MinMax.FlatTorus.TorusParityFlatComparison

/-!
# The flat metric induced by lifting quotient indicators

The quotient filling cover embeds into the torus filling cover. The
normalized pullback of the torus flat distance controls the minimum
quotient filling distance and gives the original quotient topology.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set Topology

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} [MulAction G (Torus basis)]

/-- The flat distance between lifted classes divided by the order of the group. -/
noncomputable def quotientLiftedIndicatorFlatDist
    (a b : IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)) : ℝ :=
  torusIndicatorFlatDist (liftTorusOrbitFillingClass a) (liftTorusOrbitFillingClass b) / (Nat.card G : ℝ)

/-- The normalized lifted distance is a metric inducing the quotient topology. -/
@[instance_reducible]
noncomputable def quotientLiftedIndicatorFlatMetric :
    MetricSpace (IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)) := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  let F := liftTorusOrbitFillingClass (G := G) (basis := basis)
  let J := isEmbedding_liftTorusOrbitFillingClass (G := G) (basis := basis)
  let _ := J.comapMetricSpace F
  let c : ℝ := Nat.card G
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast Nat.card_pos (α := G)
  refine MetricSpace.ofDistTopology (quotientLiftedIndicatorFlatDist (G := G) (basis := basis))
    ?_ ?_ ?_ ?_ ?_
  · intro a
    change dist a a / c = 0
    rw [dist_self, zero_div]
  · intro a b
    change dist a b / c = dist b a / c
    rw [dist_comm]
  · intro a b d
    change dist a d / c ≤ dist a b / c + dist b d / c
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hc.le
  · intro S
    rw [Metric.isOpen_iff]
    constructor
    · intro h a ha
      obtain ⟨ε, hε, hBall⟩ := h a ha
      refine ⟨ε / c, div_pos hε hc, fun b hb => hBall (mem_ball.mpr ?_)⟩
      change dist a b / c < ε / c at hb
      exact (dist_comm b a).trans_lt ((div_lt_div_iff_of_pos_right hc).mp hb)
    · intro h a ha
      obtain ⟨ε, hε, hBall⟩ := h a ha
      refine ⟨ε * c, mul_pos hε hc, fun b hb => hBall b ?_⟩
      change dist a b / c < ε
      exact (div_lt_iff₀ hc).mpr ((dist_comm a b).trans_lt (mem_ball.mp hb))
  · intro a b h
    change dist a b / c = 0 at h
    exact dist_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hc.ne')

/-- The normalized lifted distance and the smaller of the two quotient
filling distances bound each other by the torus comparison constants. -/
theorem quotientLiftedIndicatorFlatDist_comparison
    (f g : IndicatorFilling (torusOrbitArea G basis)) :
    let δ := min (dist f g) (dist f (IndicatorFilling.complement (torusOrbitArea G basis) g))
    let D := quotientLiftedIndicatorFlatDist (IndicatorFilling.project (torusOrbitArea G basis) f)
      (IndicatorFilling.project (torusOrbitArea G basis) g)
    D ≤ δ ∧ δ ≤ (max 1 (torusFillingPoincareConstant basis)) * D := by
  dsimp only
  let ν := torusOrbitArea G basis
  let μ := latticeArea basis
  let L := liftTorusOrbitFilling (G := G) (basis := basis)
  let d : ℝ := Nat.card G
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Nat.card_pos (α := G)
  have hDist : torusFillingDistance (L f) (L g) =
      d * min (dist f g) (dist f (IndicatorFilling.complement ν g)) := by
    have he₁ : ‖(L f).val - (L g).val‖ = dist (L f) (L g) := by rw [Subtype.dist_eq, dist_eq_norm]
    have he₂ : ‖(L f).val - (IndicatorFilling.complement μ (L g)).val‖ =
        dist (L f) (L (IndicatorFilling.complement ν g)) := by
      have he : L (IndicatorFilling.complement ν g) = IndicatorFilling.complement μ (L g) :=
        liftTorusOrbitFilling_complement g
      rw [he, Subtype.dist_eq, dist_eq_norm]
    rw [torusFillingDistance, he₁, he₂, dist_liftTorusOrbitFilling, dist_liftTorusOrbitFilling,
      mul_min_of_nonneg _ _ hd.le]
  have h := torusFillingFlatCost_comparison (L f) (L g)
  rw [hDist] at h
  simp only [quotientLiftedIndicatorFlatDist, liftTorusOrbitFillingClass_project, torusIndicatorFlatDist_project]
  exact ⟨(div_le_iff₀ hd).mpr (h.1.trans_eq (mul_comm _ _)), by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hd).mpr
    exact (mul_comm _ d).trans_le h.2⟩

end MinMax.FlatTorus
