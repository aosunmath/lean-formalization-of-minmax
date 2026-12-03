import MinMax.FlatTorus.TorusIntegralFlatPolyhedralComparison

/-! # The mass-defined flat seminorm on integral-flat presentations -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem torusIntegralFlatOneCosts_nonempty (x : TorusIntegralFlatOneModTwo basis) :
    (torusIntegralFlatOneCosts x).Nonempty := by
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨_, P, rfl, rfl⟩

private theorem torusIntegralFlatOneCosts_bddBelow (x : TorusIntegralFlatOneModTwo basis) :
    BddBelow (torusIntegralFlatOneCosts x) :=
  ⟨0, by rintro t ⟨P, _, rfl⟩; exact add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)⟩

private theorem torusIntegralFlatOneCosts_neg (x : TorusIntegralFlatOneModTwo basis) :
    torusIntegralFlatOneCosts (-x) = torusIntegralFlatOneCosts x := by
  have h (y : TorusIntegralFlatOneModTwo basis) : torusIntegralFlatOneCosts y ⊆ torusIntegralFlatOneCosts (-y) := by
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨-P, ?_, ?_⟩
    · change (QuotientAddGroup.mk' (torusEvenFlatPresentationRelations basis)) (-P) = -y
      change (QuotientAddGroup.mk' (torusEvenFlatPresentationRelations basis)) P = y at hP
      rw [map_neg, hP]
    · change _ = (-P.1.val).variation.real univ + ‖-P.2.val‖
      rw [VectorMeasure.variation_neg, norm_neg]
  exact Subset.antisymm (by simpa only [neg_neg] using h (-x)) (h x)

private theorem exists_torusIntegralFlatOneCost_add_le
    {x y : TorusIntegralFlatOneModTwo basis} {r s : ℝ}
    (hr : r ∈ torusIntegralFlatOneCosts x) (hs : s ∈ torusIntegralFlatOneCosts y) :
    ∃ t ∈ torusIntegralFlatOneCosts (x + y), t ≤ r + s := by
  obtain ⟨P, hP, rfl⟩ := hr
  obtain ⟨Q, hQ, rfl⟩ := hs
  refine ⟨_, ⟨P + Q, ?_, rfl⟩, ?_⟩
  · change (QuotientAddGroup.mk' (torusEvenFlatPresentationRelations basis)) (P + Q) = x + y
    change (QuotientAddGroup.mk' (torusEvenFlatPresentationRelations basis)) P = x at hP
    change (QuotientAddGroup.mk' (torusEvenFlatPresentationRelations basis)) Q = y at hQ
    rw [map_add, hP, hQ]
  · have hMass : (P.1.val + Q.1.val).variation.real univ ≤
        P.1.val.variation.real univ + Q.1.val.variation.real univ := by
      have h := ENNReal.toReal_mono (measure_ne_top (P.1.val.variation + Q.1.val.variation) univ)
        (VectorMeasure.variation_add_le (μ := P.1.val) (ν := Q.1.val) univ)
      rwa [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    change (P.1.val + Q.1.val).variation.real univ + ‖P.2.val + Q.2.val‖ ≤ _
    linarith only [hMass, norm_add_le P.2.val Q.2.val]

/-- The infimum of the total masses of all flat presentations is a seminorm. -/
noncomputable def torusIntegralFlatOneSeminorm (basis : LatticeBasis) :
    AddGroupSeminorm (TorusIntegralFlatOneModTwo basis) where
  toFun x := sInf (torusIntegralFlatOneCosts x)
  map_zero' := by
    refine le_antisymm (csInf_le (torusIntegralFlatOneCosts_bddBelow _) ?_)
      (le_csInf (torusIntegralFlatOneCosts_nonempty _) ?_)
    · refine ⟨0, (QuotientAddGroup.mk' (torusEvenFlatPresentationRelations basis)).map_zero, ?_⟩
      change 0 = (0 : VectorMeasure (Torus basis) Plane).variation.real univ + ‖(0 : Lp ℝ 1 (latticeArea basis))‖
      simp
    · rintro _ ⟨P, _, rfl⟩
      exact add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  add_le' x y := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r, hr, hR⟩ := exists_lt_of_csInf_lt (torusIntegralFlatOneCosts_nonempty x)
      (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨s, hs, hS⟩ := exists_lt_of_csInf_lt (torusIntegralFlatOneCosts_nonempty y)
      (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨t, ht, hT⟩ := exists_torusIntegralFlatOneCost_add_le hr hs
    linarith only [csInf_le (torusIntegralFlatOneCosts_bddBelow (x + y)) ht, hT, hR, hS]
  neg' x := congrArg sInf (torusIntegralFlatOneCosts_neg x)

/-- The seminormed group of integral-flat torus presentations modulo two. -/
@[instance_reducible] noncomputable def torusIntegralFlatOneMetric (basis : LatticeBasis) :
    SeminormedAddCommGroup (TorusIntegralFlatOneModTwo basis) :=
  (torusIntegralFlatOneSeminorm basis).toSeminormedAddCommGroup

theorem norm_torusIntegralFlatOne_mk_le (P : TorusIntegerFlatPresentation basis) :
    letI := torusIntegralFlatOneMetric basis
    ‖(QuotientAddGroup.mk P : TorusIntegralFlatOneModTwo basis)‖ ≤
      P.1.val.variation.real univ + ‖P.2.val‖ :=
  csInf_le (torusIntegralFlatOneCosts_bddBelow _) ⟨P, rfl, rfl⟩

theorem norm_torusIntegralFlatOneAmbientComparison_le (x : TorusIntegralFlatOneModTwo basis) :
    letI := torusIntegralFlatOneMetric basis
    ‖torusIntegralFlatOneAmbientComparison basis x‖ ≤ ‖x‖ := by
  let _ := torusIntegralFlatOneMetric basis
  apply le_csInf (torusIntegralFlatOneCosts_nonempty x)
  rintro _ ⟨P, hP, rfl⟩
  rw [← hP]
  exact norm_torusIntegralFlatOneAmbientComparison_mk_le P

theorem isometry_torusPolyhedralToIntegralFlatOne :
    letI := torusIntegralFlatOneMetric basis
    Isometry (torusPolyhedralToIntegralFlatOne basis) := by
  let _ := torusIntegralFlatOneMetric basis
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← (torusPolyhedralToIntegralFlatOne basis).map_sub]
  exact sInf_torusIntegralFlatOneCosts_polyhedral (x - y)

end MinMax.FlatTorus
