import MinMax.FlatTorus.PlanarLinearStrips
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Finset.Max

/-!
# A polyhedral sector for a finite planar isometry group

Select the points at which a generic linear functional is strictly maximal
on the orbit. Its ties lie on finitely many null lines.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

variable {G : Type*} [Group G] [Finite G]

/-- A faithful finite group of planar linear isometries has a sector cut
out by finitely many open halfspaces. Intersecting it with an invariant
measurable region gives disjoint translates which cover that region almost everywhere. -/
theorem exists_planarLinearOrbitSector (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) (hL : Function.Injective L) :
    ∃ ξ : G → Plane →L[ℝ] ℝ, (∀ g, g ≠ 1 → ξ g ≠ 0) ∧
      ∀ (B : Set Plane), MeasurableSet B → (∀ g x, L g x ∈ B ↔ x ∈ B) →
        let D := B ∩ ⋂ g : {g : G // g ≠ 1}, {x | 0 < ξ g.val x}
        MeasurableSet D ∧ Pairwise (fun g h : G => Disjoint (L g '' D) (L h '' D)) ∧
          (⋃ g : G, L g '' D) =ᵐ[volume] B := by
  classical
  let _ := Fintype.ofFinite G
  let J := {p : G × G // p.1 ≠ p.2}
  have hWitness (j : J) : ∃ x : Plane, L j.val.1 x ≠ L j.val.2 x := by
    by_contra! h
    exact j.property (hL (LinearIsometryEquiv.ext h))
  choose w hw using hWitness
  let d (j : J) := L j.val.1 (w j) - L j.val.2 (w j)
  have hd (j : J) : d j ≠ 0 := sub_ne_zero.mpr (hw j)
  have hInner (j : J) : innerSL ℝ (d j) ≠ 0 := by
    intro h
    have hz := congrArg (fun T : Plane →L[ℝ] ℝ => T (d j)) h
    change innerSL ℝ (d j) (d j) = 0 at hz
    rw [innerSL_apply_apply] at hz
    exact hd j (inner_self_eq_zero.mp hz)
  have hA : ∀ᵐ a ∂(volume : Measure Plane), ∀ j, innerSL ℝ (d j) a ≠ 0 := by
    apply ae_all_iff.mpr
    intro j
    exact ae_iff.mpr (by
      simpa only [ne_eq, not_not] using volume_planar_linearLevel_eq_zero _ (hInner j) 0)
  obtain ⟨a, ha⟩ := hA.exists
  let φ (g : G) : Plane →L[ℝ] ℝ := (innerSL ℝ a).comp (L g).toContinuousLinearEquiv.toContinuousLinearMap
  have hφ (g h : G) (hne : g ≠ h) : φ g - φ h ≠ 0 := by
    let j : J := ⟨(g, h), hne⟩
    intro he
    have hEval := congrArg (fun T : Plane →L[ℝ] ℝ => T (w j)) he
    have hd' : (innerSL ℝ a) (d j) = 0 := by
      rw [show d j = L g (w j) - L h (w j) from rfl, map_sub]
      exact hEval
    rw [innerSL_apply_apply, real_inner_comm] at hd'
    exact ha j hd'
  have hScores : ∀ᵐ x ∂(volume : Measure Plane), ∀ g h, g ≠ h → φ g x ≠ φ h x := by
    apply ae_all_iff.mpr
    intro g
    apply ae_all_iff.mpr
    intro h
    by_cases hne : g = h
    · exact Filter.Eventually.of_forall (fun _ hh => (hh hne).elim)
    · have h : ∀ᵐ x ∂(volume : Measure Plane), (φ g - φ h) x ≠ 0 :=
        ae_iff.mpr (by simpa only [ne_eq, not_not] using volume_planar_linearLevel_eq_zero _ (hφ g h hne) 0)
      exact h.mono fun x hx _ => sub_ne_zero.mp hx
  have hOne (x : Plane) : L 1 x = x := by rw [map_one]; rfl
  have hMul (g h : G) (x : Plane) : L (g * h) x = L g (L h x) := by rw [map_mul]; rfl
  let ξ (g : G) := φ 1 - φ g
  refine ⟨ξ, fun g hg => hφ 1 g hg.symm, fun B hBMeas hB => ?_⟩
  let D := B ∩ ⋂ g : {g : G // g ≠ 1}, {x | 0 < ξ g.val x}
  change MeasurableSet D ∧ Pairwise (fun g h : G => Disjoint (L g '' D) (L h '' D)) ∧
    (⋃ g : G, L g '' D) =ᵐ[volume] B
  have hMeas : MeasurableSet D := hBMeas.inter
    (MeasurableSet.iInter fun g => measurableSet_lt measurable_const (ξ g.val).continuous.measurable)
  have hD (x : Plane) : x ∈ D ↔ x ∈ B ∧ ∀ g : G, g ≠ 1 → φ g x < φ 1 x := by
    simp only [D, mem_inter_iff, mem_iInter, mem_ofPred_eq, ξ, sub_apply,
      sub_pos, Subtype.forall]
  refine ⟨hMeas, ?_, ?_⟩
  · intro g h hne
    apply disjoint_left.mpr
    intro z hz₁ hz₂
    obtain ⟨u, hu, rfl⟩ := hz₁
    obtain ⟨v, hv, hvu⟩ := hz₂
    have hv' : L (h⁻¹ * g) u = v := by rw [hMul, ← hvu, ← hMul, inv_mul_cancel, hOne]
    have hu' : L (g⁻¹ * h) v = u := by rw [hMul, hvu, ← hMul, inv_mul_cancel, hOne]
    have hne₁ : h⁻¹ * g ≠ 1 := fun he => hne (inv_mul_eq_one.mp he).symm
    have hne₂ : g⁻¹ * h ≠ 1 := fun he => hne (inv_mul_eq_one.mp he)
    have huv := (hD u).mp hu |>.2 _ hne₁
    have hvu' := (hD v).mp hv |>.2 _ hne₂
    change innerSL ℝ a (L (h⁻¹ * g) u) < innerSL ℝ a (L 1 u) at huv
    change innerSL ℝ a (L (g⁻¹ * h) v) < innerSL ℝ a (L 1 v) at hvu'
    rw [hv', hOne] at huv
    rw [hu', hOne] at hvu'
    exact lt_asymm huv hvu'
  · filter_upwards [hScores] with x hx
    apply propext
    constructor
    · rintro hxU
      obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.mp hxU
      exact (hB g y).mpr ((hD y).mp hy).1
    · intro hxB
      obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun g => φ g x) Finset.univ_nonempty
      refine mem_iUnion.mpr ⟨k⁻¹, L k x, (hD _).mpr ⟨(hB k x).mpr hxB, ?_⟩, ?_⟩
      · intro g hg
        have hgk : g * k ≠ k := fun he => hg (mul_right_cancel (he.trans (one_mul k).symm))
        have hLe := hk (g * k) (Finset.mem_univ _)
        have hLt := lt_of_le_of_ne hLe (hx (g * k) k hgk)
        change innerSL ℝ a (L g (L k x)) < innerSL ℝ a (L 1 (L k x))
        rw [← hMul, hOne]
        exact hLt
      · rw [← hMul, inv_mul_cancel, hOne]

end MinMax.FlatTorus
