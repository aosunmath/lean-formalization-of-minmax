import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.TietzeExtension

/-!
# Continuous real cocycles along the fibers of a projection

Tietze extension and a partition of unity give bounded approximate potentials.
A convergent series of corrections gives a continuous exact potential.
-/

namespace MinMax

open Set Function Topology Filter
open scoped BigOperators

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pairs of points with the same image under a projection. -/
abbrev FiberPair (p : C(Y, X)) := {uv : Y × Y // p uv.1 = p uv.2}

namespace FiberPair

variable (p : C(Y, X))

/-- A pair written with its two coordinates and the equality of their images. -/
def ofEq (u v : Y) (h : p u = p v) : FiberPair p := ⟨(u, v), h⟩

theorem isClosed [T2Space X] : IsClosed {uv : Y × Y | p uv.1 = p uv.2} :=
  isClosed_eq (p.continuous.comp continuous_fst) (p.continuous.comp continuous_snd)

instance [T2Space X] [CompactSpace Y] : CompactSpace (FiberPair p) :=
  (isClosed p).isClosedEmbedding_subtypeVal.compactSpace

/-- A real-valued function on pairs is a cocycle if it adds along triples
in a common fiber. -/
def IsCocycle (c : FiberPair p → ℝ) : Prop :=
  ∀ u v w (huv : p u = p v) (hvw : p v = p w),
    c (ofEq p u v huv) + c (ofEq p v w hvw) = c (ofEq p u w (huv.trans hvw))

/-- The difference of the two values of a potential. -/
def difference (h : C(Y, ℝ)) : C(FiberPair p, ℝ) where
  toFun uv := h uv.val.1 - h uv.val.2
  continuous_toFun :=
    (h.continuous.comp (continuous_fst.comp continuous_subtype_val)).sub
      (h.continuous.comp (continuous_snd.comp continuous_subtype_val))

@[simp] theorem difference_apply (h : C(Y, ℝ)) (uv : FiberPair p) :
    difference p h uv = h uv.val.1 - h uv.val.2 := rfl

theorem isCocycle_difference (h : C(Y, ℝ)) : IsCocycle p (difference p h) := by
  intro u v w huv hvw
  change (h u - h v) + (h v - h w) = h u - h w
  ring

theorem IsCocycle.sub {c c' : C(FiberPair p, ℝ)}
    (hc : IsCocycle p c) (hc' : IsCocycle p c') : IsCocycle p (c - c' : C(FiberPair p, ℝ)) := by
  intro u v w huv hvw
  simp only [ContinuousMap.sub_apply]
  linarith only [hc u v w huv hvw, hc' u v w huv hvw]

theorem IsCocycle.refl {c : FiberPair p → ℝ} (hc : IsCocycle p c) (u : Y) :
    c (ofEq p u u rfl) = 0 := by
  linarith only [hc u u u rfl rfl]

theorem IsCocycle.swap {c : FiberPair p → ℝ} (hc : IsCocycle p c) (u v : Y)
    (huv : p u = p v) : c (ofEq p v u huv.symm) = -c (ofEq p u v huv) := by
  linarith only [hc u v u huv huv.symm, IsCocycle.refl p hc u]

/-- A cocycle invariant under a fiber-preserving shift vanishes on the step
from a periodic point to its image. -/
theorem IsCocycle.eq_zero_at_periodic_shift {c : FiberPair p → ℝ} (hc : IsCocycle p c)
    (T : Y → Y) (hT : ∀ u, p (T u) = p u)
    (hinv : ∀ u v (huv : p u = p v),
      c (ofEq p (T u) (T v) ((hT u).trans (huv.trans (hT v).symm))) = c (ofEq p u v huv))
    (u : Y) (n : ℕ) (hn : n ≠ 0) (hperiod : T^[n] u = u) :
    c (ofEq p u (T u) (hT u).symm) = 0 := by
  have hbase (j : ℕ) (v : Y) : p v = p (T^[j] v) := by
    induction j generalizing v with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply]
      exact (hT v).symm.trans (ih (T v))
  have hsum (j : ℕ) (v : Y) : c (ofEq p v (T^[j] v) (hbase j v)) =
      (j : ℝ) * c (ofEq p v (T v) (hT v).symm) := by
    induction j generalizing v with
    | zero =>
      simpa only [iterate_zero_apply, Nat.cast_zero, zero_mul] using IsCocycle.refl p hc v
    | succ j ih =>
      simp only [iterate_succ_apply, Nat.cast_succ]
      have h := hc v (T v) (T^[j] (T v)) (hT v).symm (hbase j (T v))
      rw [ih (T v), hinv v (T v) (hT v).symm] at h
      linarith only [h]
  have h := hsum n u
  have hz : c (ofEq p u (T^[n] u) (hbase n u)) = 0 := by
    simpa only [hperiod] using IsCocycle.refl p hc u
  rw [hz] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr hn)

section Compact

variable [T2Space X] [CompactSpace Y] [T2Space Y]

private theorem exists_local_approximation (c : C(FiberPair p, ℝ)) (hc : IsCocycle p c)
    (x : X) (anchor : Y) (ha : p anchor = x) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ g : C(Y, ℝ), ‖g‖ ≤ ‖c‖ ∧
      ∀ uv : FiberPair p, p uv.val.1 ∈ U → ‖c uv - difference p g uv‖ ≤ ε := by
  let K : Set Y := p ⁻¹' {x}
  let k : C(K, ℝ) :=
    ⟨fun u => c (ofEq p u.val anchor (u.property.trans ha.symm)),
      c.continuous.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)⟩
  obtain ⟨g, hg, hrestrict⟩ := k.exists_restrict_eq_forall_mem_of_closed
    (t := Icc (-‖c‖) ‖c‖)
    (fun u => ⟨c.neg_norm_le_apply _, c.apply_le_norm _⟩)
    ⟨0, neg_nonpos.mpr (norm_nonneg _), norm_nonneg _⟩
    (isClosed_singleton.preimage p.continuous)
  have hg_norm : ‖g‖ ≤ ‖c‖ := (g.norm_le (norm_nonneg _)).mpr fun y =>
    abs_le.mpr (hg y)
  let residual : C(FiberPair p, ℝ) := c - difference p g
  let base (uv : FiberPair p) : X := p uv.val.1
  have hbase : Continuous base := p.continuous.comp (continuous_fst.comp continuous_subtype_val)
  let bad : Set (FiberPair p) := {uv | ε ≤ ‖residual uv‖}
  have hbad : IsClosed bad := isClosed_le continuous_const residual.continuous.norm
  have hbadImage : IsClosed (base '' bad) := hbase.isClosedMap _ hbad
  refine ⟨(base '' bad)ᶜ, hbadImage.isOpen_compl, ?_, g, hg_norm, ?_⟩
  · rintro ⟨⟨⟨u, v⟩, huv⟩, hlarge, hu⟩
    have hv : p v = x := huv.symm.trans hu
    have hgu : g u = c (ofEq p u anchor (hu.trans ha.symm)) :=
      congrArg (fun f : C(K, ℝ) => f ⟨u, hu⟩) hrestrict
    have hgv : g v = c (ofEq p v anchor (hv.trans ha.symm)) :=
      congrArg (fun f : C(K, ℝ) => f ⟨v, hv⟩) hrestrict
    have hres : residual (ofEq p u v huv) = 0 := by
      change c (ofEq p u v huv) - (g u - g v) = 0
      rw [hgu, hgv]
      linarith only [hc u v anchor huv (hv.trans ha.symm)]
    change ε ≤ ‖residual (ofEq p u v huv)‖ at hlarge
    rw [hres, norm_zero] at hlarge
    exact (not_le_of_gt hε) hlarge
  · intro uv huv
    exact le_of_lt (lt_of_not_ge (fun h => huv ⟨uv, h, rfl⟩))

variable [CompactSpace X]

private theorem exists_approximation (hsurj : Surjective p) (c : C(FiberPair p, ℝ))
    (hc : IsCocycle p c) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(Y, ℝ), ‖g‖ ≤ ‖c‖ ∧ ‖(c - difference p g : C(FiberPair p, ℝ))‖ ≤ ε := by
  classical
  have hlocal (x : X) := exists_local_approximation p c hc x
    (hsurj x).choose (hsurj x).choose_spec hε
  choose U hU hxU g hgn hge using hlocal
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  let V (i : s) : Set X := U i.val
  have hV : (univ : Set X) ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hi', hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hi'⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ V (fun i => hU i.val) (locallyFinite_of_finite V) hV
  have hsum (x : X) : ∑ i : s, ρ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  let H : C(Y, ℝ) :=
    ⟨fun y => ∑ i : s, ρ i (p y) * g i.val y,
      continuous_finsetSum _ fun i _ => ((ρ i).continuous.comp p.continuous).mul (g i.val).continuous⟩
  refine ⟨H, (H.norm_le (norm_nonneg _)).mpr ?_, ((c - difference p H).norm_le hε.le).mpr ?_⟩
  · intro y
    calc
      ‖H y‖ ≤ ∑ i : s, ‖ρ i (p y) * g i.val y‖ := norm_sum_le _ _
      _ ≤ ∑ i : s, ρ i (p y) * ‖c‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg i (p y))]
        exact mul_le_mul_of_nonneg_left ((g i.val).norm_coe_le_norm y |>.trans (hgn i.val)) (ρ.nonneg i _)
      _ = ‖c‖ := by rw [← Finset.sum_mul, hsum, one_mul]
  · intro uv
    let u := uv.val.1
    let v := uv.val.2
    have huv : p u = p v := uv.property
    have heq : (c - difference p H : C(FiberPair p, ℝ)) uv =
        ∑ i : s, ρ i (p u) * (c uv - difference p (g i.val) uv) := by
      symm
      change (∑ i : s, ρ i (p u) * (c uv - (g i.val u - g i.val v))) =
        c uv - ((∑ i : s, ρ i (p u) * g i.val u) - ∑ i : s, ρ i (p v) * g i.val v)
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, ← huv]
    rw [heq]
    calc
      _ ≤ ∑ i : s, ‖ρ i (p u) * (c uv - difference p (g i.val) uv)‖ := norm_sum_le _ _
      _ ≤ ∑ i : s, ρ i (p u) * ε := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : ρ i (p u) = 0
        · simp [hi]
        rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg i (p u))]
        exact mul_le_mul_of_nonneg_left (hge i.val uv (hρ i (subset_closure hi))) (ρ.nonneg i _)
      _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Continuous real-valued cocycles on the fibers of a continuous surjection
between compact Hausdorff spaces are differences of continuous potentials. -/
theorem IsCocycle.exists_potential (hsurj : Surjective p) (c : C(FiberPair p, ℝ))
    (hc : IsCocycle p c) : ∃ h : C(Y, ℝ), difference p h = c := by
  classical
  let δ : C(Y, ℝ) →L[ℝ] C(FiberPair p, ℝ) :=
    LinearMap.mkContinuous
      { toFun := difference p
        map_add' := fun h k => by ext uv; simp; ring
        map_smul' := fun r h => by ext uv; simp [mul_sub] } 2 (fun h =>
      ((difference p h).norm_le (by positivity)).mpr fun uv => by
        rw [difference_apply]
        exact (norm_sub_le _ _).trans (by
          have h₁ := h.norm_coe_le_norm uv.val.1
          have h₂ := h.norm_coe_le_norm uv.val.2
          linarith))
  have hδ (h : C(Y, ℝ)) : δ h = difference p h := rfl
  let Cocycles := {c : C(FiberPair p, ℝ) // IsCocycle p c}
  have hstep (d : Cocycles) : ∃ g : C(Y, ℝ), ‖g‖ ≤ ‖d.val‖ ∧
      ‖d.val - δ g‖ ≤ (1 / 2 : ℝ) * ‖d.val‖ := by
    by_cases hz : d.val = 0
    · exact ⟨0, by simp [hz], by simp [hz]⟩
    simpa only [hδ] using
      exists_approximation p hsurj d.val d.property (by positivity : 0 < (1 / 2 : ℝ) * ‖d.val‖)
  choose g hg using hstep
  let step (d : Cocycles) : Cocycles :=
    ⟨d.val - δ (g d), by
      rw [hδ]
      exact IsCocycle.sub p d.property (isCocycle_difference p _)⟩
  let r (n : ℕ) := step^[n] (⟨c, hc⟩ : Cocycles)
  let u (n : ℕ) := g (r n)
  have hr_succ (n : ℕ) : (r (n + 1)).val = (r n).val - δ (u n) := by
    simp only [r, iterate_succ_apply', step, u]
  have hr (n : ℕ) : ‖(r n).val‖ ≤ (1 / 2 : ℝ) ^ n * ‖c‖ := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [hr_succ]
      exact (hg (r n)).2.trans (by rw [pow_succ', mul_assoc]; gcongr)
  have hu : Summable u := Summable.of_norm_bounded
    (summable_geometric_two.mul_right ‖c‖) (fun n => (hg (r n)).1.trans (hr n))
  have hsum (n : ℕ) : δ (∑ i ∈ Finset.range n, u i) = c - (r n).val := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, hr_succ]
      abel
  have hrlim : Tendsto (fun n => (r n).val) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hr (by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
          (by norm_num : (1 / 2 : ℝ) < 1)).mul tendsto_const_nhds)
  let h := ∑' n, u n
  have hlim := (δ.continuous.tendsto h).comp hu.hasSum.tendsto_sum_nat
  simp only [Function.comp_def, hsum] at hlim
  have hc_lim : Tendsto (fun n => c - (r n).val) atTop (𝓝 c) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hrlim (f := fun _ : ℕ => c)
  exact ⟨h, (hδ h).symm.trans (tendsto_nhds_unique hlim hc_lim)⟩

end Compact
end FiberPair
end MinMax
