import MinMax.FlatTorus.TorusArcCarrierEstimates
import MinMax.FlatTorus.TorusRectifiableArcRestriction
import MinMax.FlatTorus.TorusRectifiableCountableCover
import Mathlib.Data.Rat.Denumerable

/-!
# Localizing embedded torus-arc covers to open sets

The preimage of an open torus set under an embedded Lipschitz arc is open in
the parameter interval.  Closed nondegenerate subintervals with rational
endpoints cover its interior.  Restricting to those intervals gives a
countable family of embedded Lipschitz subarcs whose ranges remain in the
open set.  The two endpoint images, which are Hausdorff-length null, account
for the only parameters not covered by this rational family.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

local instance : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
  Measure.nullSingletonClass_hausdorff _ (by norm_num)

/-- Rational endpoints of a nondegenerate closed parameter interval whose
arc image is contained in a prescribed open set. -/
structure RationalOpenSubarcIndex (γ : EmbeddedTorusArc basis)
    (U : Set (Torus basis)) where
  left : ℚ
  right : ℚ
  left_pos : (0 : ℝ) < left
  left_lt_right : (left : ℝ) < right
  right_lt_one : (right : ℝ) < 1
  mapsTo : MapsTo γ.path
    (Icc (⟨left, left_pos.le, (left_lt_right.trans right_lt_one).le⟩ : I)
      (⟨right, (left_pos.trans left_lt_right).le, right_lt_one.le⟩ : I)) U

namespace RationalOpenSubarcIndex

variable {γ : EmbeddedTorusArc basis} {U : Set (Torus basis)}

instance : Countable (RationalOpenSubarcIndex γ U) :=
  (show Injective (fun j : RationalOpenSubarcIndex γ U => (j.left, j.right)) by
    intro i j hij
    cases i
    cases j
    simp_all).countable

/-- The left endpoint as a point of the unit interval. -/
def leftI (j : RationalOpenSubarcIndex γ U) : I :=
  ⟨j.left, j.left_pos.le, (j.left_lt_right.trans j.right_lt_one).le⟩

/-- The right endpoint as a point of the unit interval. -/
def rightI (j : RationalOpenSubarcIndex γ U) : I :=
  ⟨j.right, (j.left_pos.trans j.left_lt_right).le, j.right_lt_one.le⟩

theorem leftI_lt_rightI (j : RationalOpenSubarcIndex γ U) : j.leftI < j.rightI :=
  j.left_lt_right

/-- The embedded torus subarc selected by a rational interval. -/
noncomputable def arc (j : RationalOpenSubarcIndex γ U) : EmbeddedTorusArc basis := by
  let F := liftTorusPath basis γ.initialLift γ.path γ.projects
  let H := congrFun (liftTorusPath_lifts basis γ.initialLift γ.path γ.projects)
  exact
    { source := γ.path j.leftI
      target := γ.path j.rightI
      path := torusPathSubarc γ.path j.leftI j.rightI
      initialLift := F j.leftI
      projects := H j.leftI
      lipConstant := γ.lipConstant
      lipschitz := lipschitzWith_torusPathSubarc γ.lipschitz j.leftI j.rightI
      injective := γ.injective.comp (injective_arcIntervalParameter j.leftI_lt_rightI) }

theorem range_arc (j : RationalOpenSubarcIndex γ U) :
    range j.arc.path = γ.path '' Icc j.leftI j.rightI := by
  change range (torusPathSubarc γ.path j.leftI j.rightI) = _
  exact range_torusPathSubarc γ.path j.leftI_lt_rightI.le

theorem range_arc_subset (j : RationalOpenSubarcIndex γ U) :
    range j.arc.path ⊆ U := by
  rw [j.range_arc]
  exact image_subset_iff.mpr j.mapsTo

end RationalOpenSubarcIndex

/-- Rational closed subintervals localize one embedded torus arc to an open
set.  Only the two endpoint images can be missed. -/
theorem hausdorffMeasure_inter_open_sdiff_rationalSubarcs_eq_zero
    (γ : EmbeddedTorusArc basis) (U : Set (Torus basis)) (hU : IsOpen U) :
    (μH[1] : Measure (Torus basis))
      ((range γ.path ∩ U) \
        ⋃ j : RationalOpenSubarcIndex γ U, range j.arc.path) = 0 := by
  apply measure_mono_null _
    (show (μH[1] : Measure (Torus basis)) {γ.path 0, γ.path 1} = 0 by
      simpa only [insert_eq] using
        measure_union_null (measure_singleton (γ.path 0)) (measure_singleton (γ.path 1)))
  intro y hy
  obtain ⟨⟨hyRange, huU⟩, hy⟩ := hy
  obtain ⟨u, rfl⟩ := hyRange
  by_cases hu0 : u = 0
  · exact by simp [hu0]
  by_cases hu1 : u = 1
  · exact by simp [hu1]
  exfalso
  have hu0' : (0 : ℝ) < u := lt_of_le_of_ne u.property.1 (Ne.symm (Subtype.coe_ne_coe.mpr hu0))
  have hu1' : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 (Subtype.coe_ne_coe.mpr hu1)
  obtain ⟨l, r, hulr, hlr⟩ :=
    (mem_nhds_iff_exists_Ioo_subset'
      (a := u) (s := γ.path ⁻¹' U)
      ⟨(0 : I), hu0'⟩ ⟨(1 : I), hu1'⟩).mp
      ((hU.preimage γ.path.continuous).mem_nhds huU)
  have hlu : max (l : ℝ) 0 < (u : ℝ) := max_lt hulr.1 hu0'
  have hur : (u : ℝ) < min (r : ℝ) 1 := lt_min hulr.2 hu1'
  obtain ⟨a, ha, hau⟩ := exists_rat_btwn hlu
  obtain ⟨b, hub, hb⟩ := exists_rat_btwn hur
  have ha0 : (0 : ℝ) < a := (lt_of_le_of_lt (le_max_right l 0) ha)
  have hab : (a : ℝ) < b := hau.trans hub
  have hb1 : (b : ℝ) < 1 := hb.trans_le (min_le_right r 1)
  let s : I := ⟨a, ha0.le, (hab.trans hb1).le⟩
  let t : I := ⟨b, (ha0.trans hab).le, hb1.le⟩
  have hst : s < t := hab
  have hMaps : MapsTo γ.path (Icc s t) U := by
    intro v hv
    have hlv : l < v :=
      (lt_of_le_of_lt (le_max_left (l : ℝ) 0) ha).trans_le hv.1
    have hvr : v < r :=
      hv.2.trans_lt (hb.trans_le (min_le_left (r : ℝ) 1))
    exact hlr ⟨hlv, hvr⟩
  let j : RationalOpenSubarcIndex γ U :=
    { left := a
      right := b
      left_pos := ha0
      left_lt_right := hab
      right_lt_one := hb1
      mapsTo := hMaps }
  apply hy
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  rw [j.range_arc]
  exact ⟨u, ⟨hau.le, hub.le⟩, rfl⟩

/-- An arc-rectifiable carrier can be localized to any open torus set by a
countable family of embedded subarcs whose complete ranges stay in that set. -/
theorem exists_countable_embeddedTorusArc_cover_inter_open
    {S : Set (Torus basis)} (hS : TorusArcRectifiableCarrier S)
    (U : Set (Torus basis)) (hU : IsOpen U) :
    ∃ (ι : Type) (_ : Countable ι) (β : ι → EmbeddedTorusArc basis),
      (∀ i, range (β i).path ⊆ U) ∧
      (μH[1] : Measure (Torus basis))
        ((S ∩ U) \ ⋃ i, range (β i).path) = 0 := by
  obtain ⟨α, hα⟩ := hS
  let ι := Σ n : ℕ, RationalOpenSubarcIndex (α n) U
  let β : ι → EmbeddedTorusArc basis := fun i => i.2.arc
  have hLocal (n : ℕ) :
      (μH[1] : Measure (Torus basis))
        ((range (α n).path ∩ U) \
          ⋃ j : RationalOpenSubarcIndex (α n) U, range j.arc.path) = 0 :=
    hausdorffMeasure_inter_open_sdiff_rationalSubarcs_eq_zero (α n) U hU
  refine ⟨ι, inferInstance, β, fun i => i.2.range_arc_subset, ?_⟩
  apply measure_mono_null _ (measure_union_null hα (measure_iUnion_null hLocal))
  rintro y ⟨hySU, hyβ⟩
  by_cases hyα : y ∈ ⋃ n, range (α n).path
  · right
    obtain ⟨n, hyn⟩ := mem_iUnion.mp hyα
    apply mem_iUnion.mpr
    refine ⟨n, ⟨⟨hyn, hySU.2⟩, ?_⟩⟩
    intro hyj
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyj
    apply hyβ
    exact mem_iUnion.mpr ⟨⟨n, j⟩, hyj⟩
  · exact Or.inl ⟨hySU.1, hyα⟩

end MinMax.FlatTorus
