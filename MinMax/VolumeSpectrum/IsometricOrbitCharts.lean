import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Homeomorph.Quotient

/-!
# Local models for finite isometric orbit quotients

A small ball about a point only meets its own translates by elements of
the stabilizer. Its image in the orbit quotient is therefore the quotient
of that ball by the stabilizer.
-/

namespace MinMax

open Function MulAction Set Topology

variable (G X : Type*) [Group G] [MulAction G X]

/-- The canonical map to the orbit quotient. -/
def orbitQuotientProjection : X → MulAction.orbitRel.Quotient G X :=
  @Quotient.mk' X (MulAction.orbitRel G X)

theorem isOpenMap_orbitQuotientProjection [TopologicalSpace X]
    (hcont : ∀ g : G, Continuous (fun x : X => g • x)) :
    IsOpenMap (orbitQuotientProjection G X) := by
  intro s hs
  let q := orbitQuotientProjection G X
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  apply hq.isCoinducing.isOpen_preimage.mp
  have he : q ⁻¹' (q '' s) = ⋃ g : G, (fun x : X => g • x) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hrel : MulAction.orbitRel G X y x := Quotient.exact' hyx
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
      exact mem_iUnion.mpr ⟨g, hy⟩
    · intro hx
      obtain ⟨g, hg⟩ := mem_iUnion.mp hx
      exact ⟨g • x, hg, Quotient.sound' (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))⟩
  rw [he]
  exact isOpen_iUnion fun g => hs.preimage (hcont g)

variable [MetricSpace X]

/-- The point stabilizer acts on every metric ball around the point. -/
def stabilizerBall (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (x : X) (r : ℝ) :
    SubMulAction (MulAction.stabilizer G x) X where
  carrier := Metric.ball x r
  smul_mem' g {y} hy := by
    change dist (g.val • y) x < r
    have hx : g.val • x = x := g.property
    calc
      dist (g.val • y) x = dist (g.val • y) (g.val • x) := congrArg (dist (g.val • y)) hx.symm
      _ = dist y x := (hiso g.val).dist_eq y x
      _ < r := hy

/-- A sufficiently small ball is separated from translates whose centers differ. -/
theorem exists_radius_of_orbit_separation [Finite G] (x : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : G, g • x ≠ x → 2 * r ≤ dist (g • x) x := by
  let S : Set G := {g | g • x ≠ x}
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, zero_lt_one, fun g hg => False.elim ((Set.notMem_empty g) (h ▸ hg))⟩
  · obtain ⟨g₀, hg₀, hMin⟩ := Set.exists_min_image S (fun g => dist (g • x) x) (Set.toFinite S) h
    have hd : 0 < dist (g₀ • x) x := dist_pos.mpr hg₀
    refine ⟨dist (g₀ • x) x / 3, by positivity, fun g hg => ?_⟩
    have hh := hMin g hg
    linarith

/-- A neighborhood of the orbit of a point is homeomorphic to a ball
quotiented by the point stabilizer. -/
theorem exists_stabilizerBall_orbitHomeomorph [Finite G]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ IsOpen ((orbitQuotientProjection G X) '' Metric.ball x r) ∧
      Nonempty (MulAction.orbitRel.Quotient (MulAction.stabilizer G x) (stabilizerBall G X hiso x r) ≃ₜ
        ((orbitQuotientProjection G X) '' Metric.ball x r)) := by
  obtain ⟨r₀, hr₀, hsep₀⟩ := exists_radius_of_orbit_separation G X x
  let r := min r₀ (ε / 2)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hrε : r < ε := (min_le_right _ _).trans_lt (by linarith)
  have hsep (g : G) (hg : g • x ≠ x) : 2 * r ≤ dist (g • x) x :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans (hsep₀ g hg)
  let U := stabilizerBall G X hiso x r
  let H := MulAction.stabilizer G x
  let q := orbitQuotientProjection G X
  let qU := orbitQuotientProjection H U
  let q₀ (z : U) : q '' Metric.ball x r := ⟨q z.val, ⟨z.val, z.property, rfl⟩⟩
  have hQopen : IsOpenMap q := isOpenMap_orbitQuotientProjection G X fun g => (hiso g).continuous
  have hQcont : Continuous q := continuous_quotient_mk'
  have hrel (u v : U) : MulAction.orbitRel H U u v ↔ q u.val = q v.val := by
    constructor
    · intro hr
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hr)
      apply Quotient.sound'
      exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g.val, congrArg Subtype.val hg⟩)
    · intro he
      have hOrb : MulAction.orbitRel G X u.val v.val := Quotient.exact' he
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hOrb)
      have hFix : g • x = x := by
        by_contra hn
        have hh := hsep g hn
        have ht := dist_triangle (g • x) (g • v.val) x
        rw [(hiso g).dist_eq, hg, dist_comm x v.val] at ht
        have hu : dist u.val x < r := u.property
        have hv : dist v.val x < r := v.property
        linarith
      exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨g, hFix⟩, Subtype.ext hg⟩)
  let f : MulAction.orbitRel.Quotient H U → q '' Metric.ball x r :=
    Quotient.lift q₀ fun u v h => Subtype.ext ((hrel u v).mp h)
  have hfComp : f ∘ qU = q₀ := rfl
  have hfInj : Injective f := by
    intro u v h
    induction u using Quotient.inductionOn' with
    | h u =>
      induction v using Quotient.inductionOn' with
      | h v => exact Quotient.sound' ((hrel u v).mpr (congrArg Subtype.val h))
  have hfSurj : Surjective f := by
    intro z
    obtain ⟨y, hy, he⟩ := z.property
    exact ⟨qU ⟨y, hy⟩, Subtype.ext he⟩
  have hfCont : Continuous f := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous q₀
    exact (hQcont.comp (continuous_subtype_val : Continuous (Subtype.val : U → X))).subtype_mk _
  have hQ₀open : IsOpenMap q₀ := by
    have hi : IsOpenMap (Subtype.val : U → X) := Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap
    exact (hQopen.comp hi).codRestrict _
  have hfOpen : IsOpenMap f := by
    intro s hs
    have hs' : IsOpen (qU ⁻¹' s) := hs.preimage continuous_quotient_mk'
    have hSurj : Surjective qU := @Quotient.mk'_surjective U (MulAction.orbitRel H U)
    have he : q₀ '' (qU ⁻¹' s) = f '' s := by
      rw [← hfComp, image_comp, hSurj.image_preimage]
    rw [← he]
    exact hQ₀open _ hs'
  exact ⟨r, hr, hrε, hQopen _ Metric.isOpen_ball,
    ⟨(Equiv.ofBijective f ⟨hfInj, hfSurj⟩).toHomeomorphOfContinuousOpen hfCont hfOpen⟩⟩

end MinMax
