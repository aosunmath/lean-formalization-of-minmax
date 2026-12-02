import MinMax.FlatTorus.TorusAmbientPolyhedralFlatCost
import MinMax.FlatTorus.TorusPolyhedralAmbientParity

/-! # The flat seminorm on all mod-two polyhedral torus chains -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Even oriented segment chains. -/
noncomputable def evenTorusPolyhedralOneChains (basis : LatticeBasis) :
    AddSubgroup (torusPolyhedralOneChains basis) :=
  (nsmulAddMonoidHom (2 : ℕ) : torusPolyhedralOneChains basis →+ torusPolyhedralOneChains basis).range

/-- All torus polyhedral one-chains with coefficients modulo two. -/
abbrev TorusPolyhedralOneChainsModTwo (basis : LatticeBasis) :=
  torusPolyhedralOneChains basis ⧸ evenTorusPolyhedralOneChains basis

/-- Reduction of a segment chain modulo twice an oriented segment chain. -/
noncomputable def torusPolyhedralOneChainModTwo (basis : LatticeBasis) :
    torusPolyhedralOneChains basis →+ TorusPolyhedralOneChainsModTwo basis :=
  QuotientAddGroup.mk' (evenTorusPolyhedralOneChains basis)

theorem torusPolyhedralOneChainModTwo_eq_iff (U V : torusPolyhedralOneChains basis) :
    torusPolyhedralOneChainModTwo basis U = torusPolyhedralOneChainModTwo basis V ↔
      ∃ W : torusPolyhedralOneChains basis, U - V = W + W := by
  change (QuotientAddGroup.mk U : TorusPolyhedralOneChainsModTwo basis) = QuotientAddGroup.mk V ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem]
  simp only [evenTorusPolyhedralOneChains, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, two_nsmul, eq_comm]

theorem add_self_torusPolyhedralOneChainsModTwo (x : TorusPolyhedralOneChainsModTwo basis) :
    x + x = 0 := by
  obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective x
  let F := torusPolyhedralOneChainModTwo basis
  change F U + F U = 0
  rw [← map_add, ← F.map_zero]
  exact (torusPolyhedralOneChainModTwo_eq_iff _ _).mpr ⟨U, sub_zero _⟩

/-- Include mod-two boundaries into all mod-two polyhedral segment chains. -/
noncomputable def torusPolyhedralBoundaryInclusion (basis : LatticeBasis) :
    TorusPolyhedralBoundariesModTwo basis →+ TorusPolyhedralOneChainsModTwo basis :=
  QuotientAddGroup.map _ _ (TorusPolyhedralBoundaries basis).subtype (by
    rintro U ⟨V, rfl⟩
    exact ⟨V.val, rfl⟩)

theorem torusPolyhedralBoundaryInclusion_injective :
    Function.Injective (torusPolyhedralBoundaryInclusion basis) := by
  intro x y h
  obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨V, rfl⟩ := QuotientAddGroup.mk_surjective y
  change torusPolyhedralOneChainModTwo basis U.val = torusPolyhedralOneChainModTwo basis V.val at h
  rw [QuotientAddGroup.eq_iff_sub_mem, evenTorusPolyhedralBoundary_iff_even_oneChain]
  exact (torusPolyhedralOneChainModTwo_eq_iff _ _).mp h

@[simp] theorem torusPolyhedralBoundaryInclusion_boundaryModTwo (a : torusPolyhedralDensities basis) :
    torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis a) =
      torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis a) := rfl

/-- The residual mass plus filling area costs for a mod-two segment chain. -/
noncomputable def torusPolyhedralOneChainFlatCosts (x : TorusPolyhedralOneChainsModTwo basis) : Set ℝ :=
  {r | ∃ (U : torusPolyhedralOneChains basis) (v : torusPolyhedralDensities basis),
    x = torusPolyhedralOneChainModTwo basis (U + torusPolyhedralBoundary basis v) ∧
    r = U.val.variation.real univ + ‖v.val‖}

private theorem torusPolyhedralOneChainFlatCosts_nonempty (x : TorusPolyhedralOneChainsModTwo basis) :
    (torusPolyhedralOneChainFlatCosts x).Nonempty := by
  obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨_, ⟨U, 0, ?_, rfl⟩⟩
  rw [map_zero, add_zero]
  rfl

private theorem torusPolyhedralOneChainFlatCosts_bddBelow (x : TorusPolyhedralOneChainsModTwo basis) :
    BddBelow (torusPolyhedralOneChainFlatCosts x) :=
  ⟨0, by rintro _ ⟨U, v, _, rfl⟩; exact add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)⟩

private theorem torusPolyhedralOneChainFlatCosts_neg (x : TorusPolyhedralOneChainsModTwo basis) :
    torusPolyhedralOneChainFlatCosts (-x) = torusPolyhedralOneChainFlatCosts x := by
  have h (y : TorusPolyhedralOneChainsModTwo basis) :
      torusPolyhedralOneChainFlatCosts y ⊆ torusPolyhedralOneChainFlatCosts (-y) := by
    rintro _ ⟨U, v, hEq, rfl⟩
    refine ⟨-U, -v, ?_, ?_⟩
    · rw [map_neg, ← neg_add, map_neg, hEq]
    · change _ = (-U.val).variation.real univ + ‖-v.val‖
      rw [VectorMeasure.variation_neg, norm_neg]
  exact Subset.antisymm (by simpa only [neg_neg] using h (-x)) (h x)

private theorem exists_torusPolyhedralOneChainFlatCost_add_le
    {x y : TorusPolyhedralOneChainsModTwo basis} {r s : ℝ}
    (hr : r ∈ torusPolyhedralOneChainFlatCosts x) (hs : s ∈ torusPolyhedralOneChainFlatCosts y) :
    ∃ t ∈ torusPolyhedralOneChainFlatCosts (x + y), t ≤ r + s := by
  obtain ⟨U, u, hU, rfl⟩ := hr
  obtain ⟨V, v, hV, rfl⟩ := hs
  refine ⟨_, ⟨U + V, u + v, ?_, rfl⟩, ?_⟩
  · rw [hU, hV, ← (torusPolyhedralOneChainModTwo basis).map_add, (torusPolyhedralBoundary basis).map_add]
    apply congrArg (torusPolyhedralOneChainModTwo basis)
    abel
  · have hMass : (U.val + V.val).variation.real univ ≤ U.val.variation.real univ + V.val.variation.real univ := by
      have h := ENNReal.toReal_mono (measure_ne_top (U.val.variation + V.val.variation) univ)
        (VectorMeasure.variation_add_le (μ := U.val) (ν := V.val) univ)
      rwa [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    change (U.val + V.val).variation.real univ + ‖u.val + v.val‖ ≤ _
    linarith only [hMass, norm_add_le u.val v.val]

/-- The flat seminorm given by all oriented polyhedral residuals and fillings. -/
noncomputable def torusPolyhedralFlatSeminorm (basis : LatticeBasis) :
    AddGroupSeminorm (TorusPolyhedralOneChainsModTwo basis) where
  toFun x := sInf (torusPolyhedralOneChainFlatCosts x)
  map_zero' := by
    refine le_antisymm (csInf_le (torusPolyhedralOneChainFlatCosts_bddBelow _) ?_)
      (le_csInf (torusPolyhedralOneChainFlatCosts_nonempty _) ?_)
    · refine ⟨0, 0, by simp, ?_⟩
      change 0 = (0 : VectorMeasure (Torus basis) Plane).variation.real univ + ‖(0 : Lp ℝ 1 (latticeArea basis))‖
      simp
    · rintro _ ⟨U, v, _, rfl⟩
      exact add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  add_le' x y := by
    have hB := torusPolyhedralOneChainFlatCosts_bddBelow (x + y)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r, hr, hR⟩ := exists_lt_of_csInf_lt (torusPolyhedralOneChainFlatCosts_nonempty x)
      (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨s, hs, hS⟩ := exists_lt_of_csInf_lt (torusPolyhedralOneChainFlatCosts_nonempty y)
      (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨t, ht, hT⟩ := exists_torusPolyhedralOneChainFlatCost_add_le hr hs
    linarith only [csInf_le hB ht, hT, hR, hS]
  neg' x := congrArg sInf (torusPolyhedralOneChainFlatCosts_neg x)

private theorem torusPolyhedralOneChainFlatCosts_boundary_sub (a b : torusPolyhedralDensities basis) :
    torusPolyhedralOneChainFlatCosts
      (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis a - torusPolyhedralBoundary basis b)) =
      torusAmbientPolyhedralFlatCosts a b := by
  ext r
  constructor
  · rintro ⟨U, v, h, rfl⟩
    obtain ⟨W, hW⟩ := (torusPolyhedralOneChainModTwo_eq_iff _ _).mp h
    exact ⟨U, W, v, by rw [sub_eq_iff_eq_add.mp hW]; abel, rfl⟩
  · rintro ⟨U, W, v, h, rfl⟩
    refine ⟨U, v, (torusPolyhedralOneChainModTwo_eq_iff _ _).mpr ⟨W, ?_⟩, rfl⟩
    rw [h]
    abel

/-- The ambient flat seminorm defines the usual translation-invariant pseudometric on polyhedral chains. -/
@[instance_reducible] noncomputable def torusAmbientPolyhedralFlatGroup (basis : LatticeBasis) :
    SeminormedAddCommGroup (TorusPolyhedralOneChainsModTwo basis) :=
  (torusPolyhedralFlatSeminorm basis).toSeminormedAddCommGroup

/-- Mod-two polyhedral boundaries embed without changing their flat distance. -/
theorem isometry_torusPolyhedralBoundaryInclusion :
    letI := torusAmbientPolyhedralFlatGroup basis
    letI := torusOrientedPolyhedralFlatMetric basis
    Isometry (torusPolyhedralBoundaryInclusion basis) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusOrientedPolyhedralFlatMetric basis
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨⟨_, a, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨⟨_, b, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
  change dist (torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis a))
    (torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis b)) =
      dist (torusPolyhedralBoundaryModTwo basis a) (torusPolyhedralBoundaryModTwo basis b)
  rw [torusPolyhedralBoundaryInclusion_boundaryModTwo, torusPolyhedralBoundaryInclusion_boundaryModTwo,
    dist_torusPolyhedralBoundaryModTwo_eq_inf_ambient, dist_eq_norm]
  change sInf (torusPolyhedralOneChainFlatCosts (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis a) -
    torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis b))) = _
  rw [← map_sub, torusPolyhedralOneChainFlatCosts_boundary_sub]

end MinMax.FlatTorus
