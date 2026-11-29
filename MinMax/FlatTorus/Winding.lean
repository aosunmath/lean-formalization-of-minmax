import MinMax.FlatTorus.NodalSets
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Homotopy.Lifting

/-!
# Winding on the flat torus

The covering plane identifies the fundamental group with the period
lattice. The projection preserves the distance between sufficiently
close lifts.
-/

namespace MinMax.FlatTorus

open Set Topology unitInterval
open scoped ENNReal NNReal

variable (basis : LatticeBasis)

private theorem isDiscrete_lattice : IsDiscrete ((lattice basis).toAddSubgroup : Set Plane) := by
  let _ : DiscreteTopology ((lattice basis).toAddSubgroup : Set Plane) :=
    inferInstanceAs (DiscreteTopology (lattice basis).toAddSubgroup)
  exact DiscreteTopology.isDiscrete

/-- The quotient projection from the plane is a covering with deck group
the lattice of translations. -/
theorem torusProjection_isAddQuotientCoveringMap :
    IsAddQuotientCoveringMap (fun x : Plane => (x : Torus basis)) (lattice basis).toAddSubgroup :=
  (lattice basis).toAddSubgroup.isAddQuotientCoveringMap_of_comm (isDiscrete_lattice basis)

/-- The winding equivalence obtained by lifting based loops. -/
noncomputable def fundamentalGroupEquivLattice (x : Plane) :
    FundamentalGroup (Torus basis) (x : Torus basis) ≃*
      (Multiplicative (lattice basis).toAddSubgroup)ᵐᵒᵖ :=
  (torusProjection_isAddQuotientCoveringMap basis).fundamentalGroupEquiv ⟨x, rfl⟩

private theorem exists_lattice_norm_lowerBound :
    ∃ r : ℝ, 0 < r ∧ ∀ z : lattice basis, (z : Plane) ≠ 0 → r ≤ ‖(z : Plane)‖ := by
  have hs : IsDiscrete (lattice basis : Set Plane) :=
    isDiscrete_lattice basis
  obtain ⟨r, hr, hball⟩ :=
    Metric.exists_ball_inter_eq_singleton_of_mem_discrete hs (show (0 : Plane) ∈ lattice basis from
      (lattice basis).zero_mem)
  refine ⟨r, hr, fun z hz => le_of_not_gt fun hn => hz ?_⟩
  have hm : (z : Plane) ∈ Metric.ball (0 : Plane) r ∩ (lattice basis : Set Plane) :=
    ⟨Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hn), z.property⟩
  simpa only [hball, mem_singleton_iff] using hm

/-- There is a uniform radius of injectivity for distances between lifts. -/
theorem exists_torusProjection_edist_eq_of_lt :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : Plane, dist x y < r →
      edist (x : Torus basis) (y : Torus basis) = edist x y := by
  obtain ⟨r, hr, hlattice⟩ := exists_lattice_norm_lowerBound basis
  refine ⟨r / 2, by positivity, fun x y hxy => ?_⟩
  have hn : ‖x - y‖ < r / 2 := by simpa only [dist_eq_norm] using hxy
  have hnorm : ‖((x - y : Plane) : Torus basis)‖ = ‖x - y‖ := by
    apply le_antisymm QuotientAddGroup.norm_mk_le_norm
    apply QuotientAddGroup.le_norm_iff.mpr
    intro z hz
    let w : Plane := z - (x - y)
    have hw : w ∈ lattice basis := by
      change w ∈ (lattice basis).toAddSubgroup
      apply (QuotientAddGroup.eq_zero_iff (N := (lattice basis).toAddSubgroup) w).mp
      change ((z - (x - y) : Plane) : Torus basis) = 0
      rw [QuotientAddGroup.mk_sub, hz, sub_self]
    by_cases hw₀ : w = 0
    · have he : z = x - y := sub_eq_zero.mp hw₀
      rw [he]
    · have h₁ : r ≤ ‖w‖ := hlattice ⟨w, hw⟩ hw₀
      have h₂ : ‖w‖ ≤ ‖z‖ + ‖x - y‖ := norm_sub_le _ _
      linarith
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub, hnorm]

/-- The length of a projected path bounds the displacement of the chosen
lift in the covering plane. -/
theorem edist_le_eVariationOn_projectedPath (F : C(I, Plane)) :
    edist (F 0) (F 1) ≤ eVariationOn (fun t : I => (F t : Torus basis)) univ := by
  obtain ⟨r, hr, hlocal⟩ := exists_torusProjection_edist_eq_of_lt basis
  have hF := CompactSpace.uniformContinuous_of_continuous F.continuous
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuous_iff.mp hF r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let N := n + 1
  have hnN : 1 / (N : ℝ) < δ := by simpa [N] using hn
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  let u (j : ℕ) : I := ⟨min ((j : ℝ) / N) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hu : Monotone u := by
    intro i j hij
    change min ((i : ℝ) / N) 1 ≤ min ((j : ℝ) / N) 1
    exact min_le_min_right _ (div_le_div_of_nonneg_right (by exact_mod_cast hij) hN.le)
  have hval (j : ℕ) (hj : j ≤ N) : (u j : ℝ) = (j : ℝ) / N :=
    min_eq_left ((div_le_iff₀ hN).mpr (by simpa only [one_mul] using (show (j : ℝ) ≤ N by exact_mod_cast hj)))
  have hu₀ : u 0 = 0 := by apply Subtype.ext; simp [u]
  have hu₁ : u N = 1 := by apply Subtype.ext; rw [hval N le_rfl, div_self hN.ne']; rfl
  have hdist (j : ℕ) (hj : j < N) : dist (u j) (u (j + 1)) = 1 / (N : ℝ) := by
    have hd : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
    rw [dist_comm, Subtype.dist_eq, Real.dist_eq, hval _ (Nat.succ_le_of_lt hj),
      hval _ hj.le, ← sub_div, hd, abs_of_pos (one_div_pos.mpr hN)]
  calc
    _ ≤ ∑ i ∈ Finset.range N, edist (F (u i)) (F (u (i + 1))) := by
      simpa only [Function.comp_apply, hu₀, hu₁] using edist_le_range_sum_edist (F ∘ u) N
    _ = ∑ i ∈ Finset.range N, edist (F (u (i + 1)) : Torus basis) (F (u i) : Torus basis) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [edist_comm (F (u (i + 1)) : Torus basis)]
      exact (hlocal _ _ (hnear (hdist i (Finset.mem_range.mp hi) ▸ hnN))).symm
    _ ≤ _ := eVariationOn.sum_le (n := N) (f := fun t : I => (F t : Torus basis))
      hu (fun _ => mem_univ _)

private theorem edist_le_eVariationOn_projectedPath_Icc (F : C(I, Plane)) {s t : I} (hst : s ≤ t) :
    edist (F s) (F t) ≤ eVariationOn (fun u : I => (F u : Torus basis)) (Icc s t) := by
  let φ : C(I, I) := ⟨Icc.convexComb s t, Icc.continuous_convexComb s t⟩
  have hm : Monotone φ := by
    intro a b hab
    change (Icc.convexComb s t a : ℝ) ≤ (Icc.convexComb s t b : ℝ)
    simp only [Icc.coe_convexComb]
    have he : 0 ≤ ((b : ℝ) - a) * ((t : ℝ) - s) := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hst)
    nlinarith
  have hmaps : MapsTo φ univ (Icc s t) :=
    fun u _ => ⟨Icc.le_convexComb hst u, Icc.convexComb_le hst u⟩
  calc
    _ ≤ eVariationOn (fun u : I => (F (φ u) : Torus basis)) univ := by
      simpa only [ContinuousMap.comp_apply, φ, ContinuousMap.coe_mk, Icc.convexComb_zero,
        Icc.convexComb_one] using edist_le_eVariationOn_projectedPath basis (F.comp φ)
    _ ≤ _ := eVariationOn.comp_le_of_monotoneOn (fun u : I => (F u : Torus basis)) φ (hm.monotoneOn _) hmaps

/-- The plane projection preserves the variation of a continuous path on
every order-connected subset of its parameter interval. -/
theorem eVariationOn_projectedPath_eq_on (F : C(I, Plane)) {s : Set I} (hs : s.OrdConnected) :
    eVariationOn (fun t : I => (F t : Torus basis)) s = eVariationOn F s := by
  let q : I → Torus basis := fun t => (F t : Torus basis)
  have hp : LipschitzWith 1 (fun x : Plane => (x : Torus basis)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  apply le_antisymm
  · change eVariationOn ((fun x : Plane => (x : Torus basis)) ∘ (F : I → Plane)) s ≤ _
    simpa only [ENNReal.coe_one, one_mul] using
      hp.lipschitzOnWith.comp_eVariationOn_le (s := s) (g := F) (fun _ _ => mem_univ _)
  · unfold eVariationOn
    apply iSup_le
    rintro ⟨n, u, hu, hmem⟩
    change (∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i))) ≤ eVariationOn q s
    calc
      _ ≤ ∑ i ∈ Finset.range n, eVariationOn q (Icc (u i) (u (i + 1))) := by
        apply Finset.sum_le_sum
        intro i _
        rw [edist_comm]
        exact edist_le_eVariationOn_projectedPath_Icc basis F (hu (Nat.le_succ i))
      _ = eVariationOn q (Icc (u 0) (u n)) := eVariationOn.sum' q hu
      _ ≤ _ := eVariationOn.mono q (hs.out (hmem 0) (hmem n))

/-- A path has exactly the same length as its projection to the flat torus. -/
theorem eVariationOn_projectedPath_eq (F : C(I, Plane)) :
    eVariationOn (fun t : I => (F t : Torus basis)) univ = eVariationOn F univ :=
  eVariationOn_projectedPath_eq_on basis F ordConnected_univ

/-- A continuous lift has the same Lipschitz bound as its projection. -/
theorem lipschitzWith_of_projectedPath (F : C(I, Plane)) {K : ℝ≥0}
    (hF : LipschitzWith K (fun t : I => (F t : Torus basis))) : LipschitzWith K F := by
  suffices h : ∀ s t : I, s ≤ t → edist (F s) (F t) ≤ K * edist s t by
    intro s t
    rcases le_total s t with hst | hts
    · exact h s t hst
    · rw [edist_comm (F s), edist_comm s]
      exact h t s hts
  intro s t hst
  have hvar : eVariationOn (id : I → I) (Icc s t) = edist s t := by
    calc
      _ = eVariationOn ((id : ℝ → ℝ) ∘ (Subtype.val : I → ℝ)) (Icc s t) := rfl
      _ = _ := by
        have hm : MonotoneOn (Subtype.val : I → ℝ) (Icc s t) := fun _ _ _ _ h => h
        have hst' : (s : ℝ) ≤ (t : ℝ) := hst
        rw [eVariationOn.comp_eq_of_monotoneOn _ _ hm, image_subtype_val_Icc,
          eVariationOn_id_Icc, edist_dist, Subtype.dist_eq, dist_comm, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr hst')]
  calc
    _ ≤ eVariationOn (fun u : I => (F u : Torus basis)) (Icc s t) :=
      edist_le_eVariationOn_projectedPath_Icc basis F hst
    _ ≤ K * eVariationOn (id : I → I) (Icc s t) :=
      hF.lipschitzOnWith.comp_eVariationOn_le (g := id) (fun _ _ => mem_univ _)
    _ = _ := by rw [hvar]

/-- The lift of a torus path from a specified point over its source. -/
noncomputable def liftTorusPath (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) :
    C(I, Plane) :=
  (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap.liftPath γ x (γ.source.trans hx.symm)

theorem liftTorusPath_lifts (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) :
    (fun t : I => (liftTorusPath basis x γ hx t : Torus basis)) = γ :=
  (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap.liftPath_lifts γ x _

@[simp] theorem liftTorusPath_zero (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) :
    liftTorusPath basis x γ hx 0 = x :=
  (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap.liftPath_zero γ x _

theorem coe_liftTorusPath_one (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) :
    (liftTorusPath basis x γ hx 1 : Torus basis) = b :=
  (congrFun (liftTorusPath_lifts basis x γ hx) 1).trans γ.target

/-- A torus path and its lift have equal length. -/
theorem eVariationOn_liftTorusPath (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) :
    eVariationOn (liftTorusPath basis x γ hx) univ = eVariationOn γ univ := by
  rw [← eVariationOn_projectedPath_eq basis, liftTorusPath_lifts]

theorem lipschitzWith_liftTorusPath (x : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    LipschitzWith K (liftTorusPath basis x γ hx) :=
  lipschitzWith_of_projectedPath basis (liftTorusPath basis x γ hx) (by rwa [liftTorusPath_lifts])

/-- The endpoint of a lifted concatenation is given by lifting its second
path from the endpoint of the first lift. -/
theorem liftTorusPath_trans_one (x : Plane) {a b c : Torus basis} (γ : Path a b) (δ : Path b c)
    (hx : (x : Torus basis) = a) :
    liftTorusPath basis x (γ.trans δ) hx 1 =
      liftTorusPath basis (liftTorusPath basis x γ hx 1) δ (coe_liftTorusPath_one basis x γ hx) 1 := by
  let cov := (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap
  let e : (fun p : Plane => (p : Torus basis)) ⁻¹' {a} := ⟨x, hx⟩
  have he := cov.monodromy_trans_apply (Path.Homotopic.Quotient.mk γ) (Path.Homotopic.Quotient.mk δ) e
  rw [← Path.Homotopic.Quotient.mk_trans] at he
  exact congrArg Subtype.val he

@[simp] theorem liftTorusPath_refl_one (x : Plane) {a : Torus basis} (hx : (x : Torus basis) = a) :
    liftTorusPath basis x (Path.refl a) hx 1 = x := by
  let cov := (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap
  let e : (fun p : Plane => (p : Torus basis)) ⁻¹' {a} := ⟨x, hx⟩
  have he := congrFun (cov.monodromy_refl (x := a)) e
  rw [← Path.Homotopic.Quotient.mk_refl] at he
  exact congrArg Subtype.val he

/-- Following a lifted path by its reverse restores the initial point. -/
theorem liftTorusPath_reverse_one (x : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) :
    liftTorusPath basis (liftTorusPath basis x γ hx 1) γ.symm (coe_liftTorusPath_one basis x γ hx) 1 = x := by
  let cov := (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap
  let e : (fun p : Plane => (p : Torus basis)) ⁻¹' {a} := ⟨x, hx⟩
  have he := cov.monodromy_trans_apply (Path.Homotopic.Quotient.mk γ) (Path.Homotopic.Quotient.mk γ.symm) e
  rw [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm, cov.monodromy_refl,
    ← Path.Homotopic.Quotient.mk_symm] at he
  exact (congrArg Subtype.val he).symm

theorem liftTorusPath_cast (x : Plane) {a b a' b' : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) (ha : a' = a) (hb : b' = b) :
    liftTorusPath basis x (γ.cast ha hb) (hx.trans ha.symm) = liftTorusPath basis x γ hx := by
  subst a' b'
  rfl

/-- Changing the initial lift translates the entire lifted path by the
same lattice vector. -/
theorem liftTorusPath_add_of_same_source (x y : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) (hy : (y : Torus basis) = a) (t : I) :
    liftTorusPath basis y γ hy t = liftTorusPath basis x γ hx t + (y - x) := by
  let F := liftTorusPath basis x γ hx
  let G : C(I, Plane) := ⟨fun u => F u + (y - x), F.continuous.add continuous_const⟩
  let cov := (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap
  have hz : ((y - x : Plane) : Torus basis) = 0 := by rw [QuotientAddGroup.mk_sub, hy, hx, sub_self]
  have hG : G = liftTorusPath basis y γ hy := by
    apply (cov.eq_liftPath_iff' _).mpr
    refine ⟨funext fun u => ?_, ?_⟩
    · change ((F u + (y - x) : Plane) : Torus basis) = γ u
      rw [QuotientAddGroup.mk_add, hz, add_zero]
      exact congrFun (liftTorusPath_lifts basis x γ hx) u
    · change F 0 + (y - x) = y
      rw [show F 0 = x from liftTorusPath_zero basis x γ hx]
      abel
  exact congrArg (fun Q : C(I, Plane) => Q t) hG.symm

/-- The lift of a torus loop starting at a specified lift of its base point. -/
noncomputable def liftTorusLoop (x : Plane) (γ : Path (x : Torus basis) (x : Torus basis)) :
    C(I, Plane) := liftTorusPath basis x γ rfl

theorem liftTorusLoop_lifts (x : Plane) (γ : Path (x : Torus basis) (x : Torus basis)) :
    (fun t : I => (liftTorusLoop basis x γ t : Torus basis)) = γ :=
  liftTorusPath_lifts basis x γ rfl

@[simp] theorem liftTorusLoop_zero (x : Plane) (γ : Path (x : Torus basis) (x : Torus basis)) :
    liftTorusLoop basis x γ 0 = x :=
  liftTorusPath_zero basis x γ rfl

/-- A based torus loop and its lift have equal length. -/
theorem eVariationOn_liftTorusLoop (x : Plane) (γ : Path (x : Torus basis) (x : Torus basis)) :
    eVariationOn (liftTorusLoop basis x γ) univ = eVariationOn γ univ :=
  eVariationOn_liftTorusPath basis x γ rfl

theorem lipschitzWith_liftTorusLoop (x : Plane) (γ : Path (x : Torus basis) (x : Torus basis))
    {K : ℝ≥0} (hγ : LipschitzWith K γ) : LipschitzWith K (liftTorusLoop basis x γ) :=
  lipschitzWith_liftTorusPath basis x γ rfl hγ

/-- A loop's lifted displacement is a lattice vector. -/
noncomputable def torusLoopWinding (x : Plane) (γ : Path (x : Torus basis) (x : Torus basis)) :
    lattice basis :=
  ⟨liftTorusLoop basis x γ 1 - x, by
    change liftTorusLoop basis x γ 1 - x ∈ (lattice basis).toAddSubgroup
    apply (QuotientAddGroup.eq_zero_iff _).mp
    have h := congrFun (liftTorusLoop_lifts basis x γ) 1
    rw [QuotientAddGroup.mk_sub, h, γ.target, sub_self]⟩

/-- The norm of the winding vector is bounded by the length of the loop. -/
theorem torusLoopWinding_norm_le_eVariationOn (x : Plane)
    (γ : Path (x : Torus basis) (x : Torus basis)) :
    ENNReal.ofReal ‖(torusLoopWinding basis x γ : Plane)‖ ≤ eVariationOn γ univ := by
  have h := edist_le_eVariationOn_projectedPath basis (liftTorusLoop basis x γ)
  rw [liftTorusLoop_lifts, liftTorusLoop_zero, edist_comm, edist_dist, dist_eq_norm] at h
  exact h

theorem torusLoopWinding_eq_fundamentalGroupEquiv (x : Plane)
    (γ : Path (x : Torus basis) (x : Torus basis)) :
    torusLoopWinding basis x γ =
      (fundamentalGroupEquivLattice basis x (.fromPath (.mk γ))).unop.toAdd := by
  let h := torusProjection_isAddQuotientCoveringMap basis
  let e : (fun x : Plane => (x : Torus basis)) ⁻¹' {(x : Torus basis)} := ⟨x, rfl⟩
  have he := h.unop_fundamentalGroupToMulOpposite_smul
    (e := e) (γ := FundamentalGroup.fromPath (.mk γ))
  apply Subtype.ext
  change (((fundamentalGroupEquivLattice basis x (.fromPath (.mk γ))).unop.toAdd : Plane) + x) =
    liftTorusLoop basis x γ 1 at he
  exact (eq_sub_iff_add_eq.mpr he).symm

private def linearLift (x : Plane) (z : lattice basis) : C(I, Plane) :=
  ⟨fun t => x + (t : ℝ) • (z : Plane),
    continuous_const.add (continuous_subtype_val.smul continuous_const)⟩

/-- The loop obtained by projecting the segment from a lift to the lift
translated by a lattice vector. -/
def latticeGeodesicLoop (x : Plane) (z : lattice basis) : Path (x : Torus basis) (x : Torus basis) where
  toFun t := (linearLift basis x z t : Torus basis)
  continuous_toFun := QuotientAddGroup.continuous_mk.comp (linearLift basis x z).continuous
  source' := by
    change ((x + (0 : ℝ) • (z : Plane) : Plane) : Torus basis) = _
    rw [zero_smul, add_zero]
  target' := by
    change ((x + (1 : ℝ) • (z : Plane) : Plane) : Torus basis) = _
    rw [one_smul, QuotientAddGroup.mk_add,
      (QuotientAddGroup.eq_zero_iff (N := (lattice basis).toAddSubgroup) (z : Plane)).mpr z.property,
      add_zero]

theorem torusLoopWinding_latticeGeodesicLoop (x : Plane) (z : lattice basis) :
    torusLoopWinding basis x (latticeGeodesicLoop basis x z) = z := by
  let q := torusProjection_isAddQuotientCoveringMap basis
  let γ := latticeGeodesicLoop basis x z
  have he : linearLift basis x z = liftTorusLoop basis x γ :=
    (q.isCoveringMap.eq_liftPath_iff' (γ := γ) (e := x) γ.source).mpr ⟨rfl, by
      change x + (0 : ℝ) • (z : Plane) = x
      rw [zero_smul, add_zero]⟩
  apply Subtype.ext
  change liftTorusLoop basis x γ 1 - x = (z : Plane)
  rw [← he]
  change x + (1 : ℝ) • (z : Plane) - x = (z : Plane)
  rw [one_smul, add_sub_cancel_left]

private theorem eVariationOn_unitInterval_val : eVariationOn (Subtype.val : I → ℝ) univ = 1 := by
  have hv := eVariationOn.comp_eq_of_monotoneOn (t := (univ : Set I)) (id : ℝ → ℝ)
    (Subtype.val : I → ℝ) (fun _ _ _ _ h => h)
  have hrange : (Subtype.val : I → ℝ) '' univ = Icc 0 1 := by
    rw [image_univ, Subtype.range_coe]
  rw [hrange, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one] at hv
  exact hv

/-- The projected straight segment attains the winding length bound. -/
theorem eVariationOn_latticeGeodesicLoop (x : Plane) (z : lattice basis) :
    eVariationOn (latticeGeodesicLoop basis x z) univ = ENNReal.ofReal ‖(z : Plane)‖ := by
  apply le_antisymm
  · let f : ℝ → Torus basis := fun t => ((x + t • (z : Plane) : Plane) : Torus basis)
    have hf : LipschitzWith ‖(z : Plane)‖₊ f := by
      apply LipschitzWith.of_dist_le_mul
      intro t s
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
      have h : (x + t • (z : Plane)) - (x + s • (z : Plane)) = (t - s) • (z : Plane) := by
        rw [sub_smul]
        abel
      change ‖(((x + t • (z : Plane)) - (x + s • (z : Plane)) : Plane) : Torus basis)‖ ≤ _
      rw [h, Real.dist_eq]
      exact QuotientAddGroup.norm_mk_le_norm.trans_eq (by simp [norm_smul, Real.norm_eq_abs, mul_comm])
    have h := hf.lipschitzOnWith.comp_eVariationOn_le (s := (univ : Set I))
      (g := (Subtype.val : I → ℝ)) (fun _ _ => mem_univ _)
    rw [eVariationOn_unitInterval_val, mul_one] at h
    change eVariationOn (f ∘ Subtype.val) univ ≤ _
    rw [ofReal_norm]
    exact h
  · simpa only [torusLoopWinding_latticeGeodesicLoop] using
      torusLoopWinding_norm_le_eVariationOn basis x (latticeGeodesicLoop basis x z)

end MinMax.FlatTorus
