import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The lattice-point gain from adding a unit segment

Each nonempty horizontal slice of a compact convex planar set is an
interval. Adding the horizontal unit segment creates exactly one new
integer point on every nonempty slice at integer height.
-/

namespace MinMax.FlatTorus

open Set
open scoped Pointwise

/-- Integer grid points of a real planar set in product coordinates. -/
def integerGridPoints (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) := {p | ((p.1 : ℝ), (p.2 : ℝ)) ∈ K}

/-- The heights of the nonempty horizontal slices, restricted to integer heights. -/
def integerSliceHeights (K : Set (ℝ × ℝ)) : Set ℤ := {k | ∃ x : ℝ, (x, (k : ℝ)) ∈ K}

/-- The horizontal segment of unit length. -/
def horizontalUnitSegment : Set (ℝ × ℝ) := Icc 0 1 ×ˢ {0}

/-- The horizontal coordinates at a fixed real height. -/
def horizontalSlice (K : Set (ℝ × ℝ)) (y : ℝ) : Set ℝ := {x | (x, y) ∈ K}

private theorem isCompact_horizontalSlice {K : Set (ℝ × ℝ)} (hK : IsCompact K) (y : ℝ) :
    IsCompact (horizontalSlice K y) := by
  have he : horizontalSlice K y = Prod.fst '' (K ∩ Prod.snd ⁻¹' {y}) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, y), ⟨hx, by simp⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, hB⟩, rfl⟩
      change b = y at hB
      simpa [horizontalSlice, hB] using hab
  rw [he]
  exact (hK.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst

theorem ordConnected_horizontalSlice {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (y : ℝ) :
    (horizontalSlice K y).OrdConnected := by
  rw [← convex_iff_ordConnected]
  intro u hu v hv a b ha hb hab
  have h := hK (show (u, y) ∈ K from hu) (show (v, y) ∈ K from hv) ha hb hab
  change (a * u + b * v, a * y + b * y) ∈ K at h
  rw [← add_mul, hab, one_mul] at h
  exact h

theorem horizontalSlice_eq_interval {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hConv : Convex ℝ K)
    (y : ℝ) (hy : (horizontalSlice K y).Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ horizontalSlice K y = Icc a b := by
  let S := horizontalSlice K y
  have hC := isCompact_horizontalSlice hK y
  have hmin : sInf S ∈ S := hC.sInf_mem hy
  have hmax : sSup S ∈ S := hC.sSup_mem hy
  have hBelow : BddBelow S := hC.bddBelow
  have hAbove : BddAbove S := hC.bddAbove
  refine ⟨sInf S, sSup S, le_csSup hAbove hmin, Subset.antisymm ?_ ?_⟩
  · exact fun x hx => ⟨csInf_le hBelow hx, le_csSup hAbove hx⟩
  · exact (ordConnected_horizontalSlice hConv y).out hmin hmax

theorem horizontalSlice_add_unit (K : Set (ℝ × ℝ)) (y : ℝ) :
    horizontalSlice (K + horizontalUnitSegment) y = horizontalSlice K y + Icc 0 1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨a, b⟩, h₁, ⟨s, t⟩, ⟨hs, ht⟩, he⟩ := mem_add.mp hx
    change t = 0 at ht
    subst t
    have hb : b = y := by simpa using congrArg Prod.snd he
    have ht : a + s = x := congrArg Prod.fst he
    exact mem_add.mpr ⟨a, show (a, y) ∈ K by rwa [← hb], s, hs, ht⟩
  · intro hx
    obtain ⟨a, ha, s, hs, he⟩ := mem_add.mp hx
    exact mem_add.mpr ⟨(a, y), ha, (s, 0), ⟨hs, rfl⟩, Prod.ext he (add_zero _)⟩

theorem interval_add_unit {a b : ℝ} (h : a ≤ b) : Icc a b + Icc (0 : ℝ) 1 = Icc a (b + 1) := by
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩
  · intro hx
    by_cases hxb : x ≤ b
    · exact mem_add.mpr ⟨x, ⟨hx.1, hxb⟩, 0, ⟨le_rfl, zero_le_one⟩, add_zero _⟩
    · exact mem_add.mpr ⟨b, ⟨h, le_rfl⟩, x - b, ⟨by linarith, by linarith [hx.2]⟩, by ring⟩

private theorem integerGridPoints_mono_add_unit (K : Set (ℝ × ℝ)) :
    integerGridPoints K ⊆ integerGridPoints (K + horizontalUnitSegment) := by
  intro p hp
  exact mem_add.mpr ⟨_, hp, 0, ⟨⟨le_rfl, zero_le_one⟩, rfl⟩, add_zero _⟩

private theorem mem_new_gridPoint_iff {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hConv : Convex ℝ K)
    (k : ℤ) (hk : k ∈ integerSliceHeights K) :
    ∃ m : ℤ, ∀ n : ℤ,
      (n, k) ∈ integerGridPoints (K + horizontalUnitSegment) \ integerGridPoints K ↔ n = m := by
  obtain ⟨a, b, hab, hEq⟩ := horizontalSlice_eq_interval hK hConv (k : ℝ) hk
  have hNew := (horizontalSlice_add_unit K (k : ℝ)).trans (by rw [hEq, interval_add_unit hab])
  refine ⟨⌊b⌋ + 1, fun n => ?_⟩
  change ((n : ℝ) ∈ horizontalSlice (K + horizontalUnitSegment) (k : ℝ) ∧
    (n : ℝ) ∉ horizontalSlice K (k : ℝ)) ↔ _
  rw [hEq, hNew]
  constructor
  · rintro ⟨⟨ha, hb⟩, hn⟩
    have hb' : b < (n : ℝ) := lt_of_not_ge fun he => hn ⟨ha, he⟩
    have hLo : ⌊b⌋ < n := Int.floor_lt.mpr hb'
    have hHi : n ≤ ⌊b⌋ + 1 := by
      rw [← Int.floor_add_intCast]
      exact Int.le_floor.mpr (by simpa using hb)
    omega
  · rintro rfl
    have hFloor := Int.floor_le b
    have hFloor' := Int.lt_floor_add_one b
    push_cast
    exact ⟨⟨by linarith, by linarith⟩, fun h => hFloor'.not_ge h.2⟩

/-- The new lattice points are in bijection with the integer heights of
the nonempty slices before translation. -/
theorem bijOn_new_gridPoints_horizontalUnitSegment {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hConv : Convex ℝ K) :
    Set.BijOn Prod.snd (integerGridPoints (K + horizontalUnitSegment) \ integerGridPoints K)
      (integerSliceHeights K) := by
  have hMap : MapsTo Prod.snd (integerGridPoints (K + horizontalUnitSegment) \ integerGridPoints K)
      (integerSliceHeights K) := by
    rintro ⟨n, k⟩ ⟨hn, _⟩
    change (n : ℝ) ∈ horizontalSlice (K + horizontalUnitSegment) (k : ℝ) at hn
    rw [horizontalSlice_add_unit] at hn
    obtain ⟨a, ha, _, _, _⟩ := mem_add.mp hn
    exact ⟨a, ha⟩
  refine ⟨hMap, ?_, ?_⟩
  · rintro ⟨n, k⟩ h₁ ⟨m, l⟩ h₂ (h : k = l)
    subst l
    obtain ⟨a, ha⟩ := mem_new_gridPoint_iff hK hConv k (hMap h₁)
    exact Prod.ext ((ha n).mp h₁ |>.trans ((ha m).mp h₂).symm) rfl
  · intro k hk
    obtain ⟨m, hm⟩ := mem_new_gridPoint_iff hK hConv k hk
    exact ⟨(m, k), (hm m).mpr rfl, rfl⟩

/-- Adding a primitive horizontal unit segment gains one lattice point per
integer height in the original projection. -/
theorem encard_integerGridPoints_add_horizontalUnitSegment {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hConv : Convex ℝ K) :
    (integerGridPoints (K + horizontalUnitSegment)).encard =
      (integerGridPoints K).encard + (integerSliceHeights K).encard := by
  let S := integerGridPoints K
  let T := integerGridPoints (K + horizontalUnitSegment)
  have he : S ∪ (T \ S) = T := union_sdiff_cancel (integerGridPoints_mono_add_unit K)
  calc
    T.encard = (S ∪ (T \ S)).encard := congrArg Set.encard he.symm
    _ = S.encard + (T \ S).encard := encard_union_eq disjoint_sdiff_right
    _ = _ := by rw [encard_congr (bijOn_new_gridPoints_horizontalUnitSegment hK hConv).equiv]

end MinMax.FlatTorus
