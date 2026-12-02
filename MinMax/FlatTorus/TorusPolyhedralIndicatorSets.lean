import MinMax.FlatTorus.AffinePolyhedralDensities
import MinMax.FlatTorus.TorusPolyhedralSaturation

/-! # Boolean operations on torus sets with polyhedral indicators -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped Pointwise

variable {basis : LatticeBasis}

/-- A torus set has a polyhedral indicator when its indicator agrees almost
everywhere with a projected polyhedral density. -/
def HasPolyhedralIndicator (S : Set (Torus basis)) : Prop :=
  ∃ u : torusPolyhedralDensities basis,
    (⇑u.val : Torus basis → ℝ) =ᵐ[latticeArea basis] S.indicator 1

namespace HasPolyhedralIndicator

theorem empty : HasPolyhedralIndicator (∅ : Set (Torus basis)) := by
  refine ⟨0, ?_⟩
  filter_upwards [Lp.coeFn_zero ℝ 1 (latticeArea basis)] with x hx
  change (0 : Lp ℝ 1 (latticeArea basis)) x = (∅ : Set (Torus basis)).indicator 1 x
  rw [hx]
  simp

theorem congr_ae {S T : Set (Torus basis)} (hS : HasPolyhedralIndicator S)
    (h : S =ᵐ[latticeArea basis] T) : HasPolyhedralIndicator T := by
  obtain ⟨u, hu⟩ := hS
  refine ⟨u, ?_⟩
  filter_upwards [hu, h] with x hx hST
  by_cases hIn : x ∈ S
  · have hIn' : x ∈ T := hST ▸ hIn
    rw [hx, indicator_of_mem hIn, indicator_of_mem hIn']
  · have hIn' : x ∉ T := hST ▸ hIn
    rw [hx, indicator_of_notMem hIn, indicator_of_notMem hIn']

open scoped Classical in
private theorem integer_binary {S T R : Set (Torus basis)}
    (hS : HasPolyhedralIndicator S) (hT : HasPolyhedralIndicator T)
    (a : ℤ) (φ : ℤ → ℤ)
    (hφ : ∀ x : Torus basis, (φ ((if x ∈ S then 1 else 0) + a * (if x ∈ T then 1 else 0)) : ℝ) =
      R.indicator (1 : Torus basis → ℝ) x) : HasPolyhedralIndicator R := by
  classical
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ := hT
  obtain ⟨w, hw⟩ := exists_torusPolyhedralDensity_int_map (u + a • v) φ
  have hw' : (u + a • v).val = u.val + (a : ℝ) • v.val := by
    change u.val + a • v.val = _
    rw [Int.cast_smul_eq_zsmul]
  rw [hw'] at hw
  refine ⟨w, ?_⟩
  filter_upwards [hu, hv, hw, Lp.coeFn_add u.val ((a : ℝ) • v.val), Lp.coeFn_smul (a : ℝ) v.val]
    with x hxU hxV hxW hxAdd hxSmul
  have hInt : (u.val + (a : ℝ) • v.val) x =
      (((if x ∈ S then 1 else 0) + a * (if x ∈ T then 1 else 0) : ℤ) : ℝ) := by
    rw [hxAdd, Pi.add_apply, hxSmul, Pi.smul_apply, smul_eq_mul, hxU, hxV, Int.cast_add, Int.cast_mul]
    by_cases hInS : x ∈ S <;> by_cases hInT : x ∈ T <;> simp [indicator, hInS, hInT]
  rw [hxW, hInt, Int.floor_intCast]
  exact hφ x

theorem union {S T : Set (Torus basis)} (hS : HasPolyhedralIndicator S) (hT : HasPolyhedralIndicator T) :
    HasPolyhedralIndicator (S ∪ T) := by
  classical
  refine hS.integer_binary hT 1 (fun k => if k > 0 then 1 else 0) ?_
  intro q
  by_cases hInS : q ∈ S <;> by_cases hInT : q ∈ T <;> norm_num [indicator, hInS, hInT]

theorem inter {S T : Set (Torus basis)} (hS : HasPolyhedralIndicator S) (hT : HasPolyhedralIndicator T) :
    HasPolyhedralIndicator (S ∩ T) := by
  classical
  refine hS.integer_binary hT 1 (fun k => if k = 2 then 1 else 0) ?_
  intro q
  by_cases hInS : q ∈ S <;> by_cases hInT : q ∈ T <;> norm_num [indicator, hInS, hInT]

theorem sdiff {S T : Set (Torus basis)} (hS : HasPolyhedralIndicator S) (hT : HasPolyhedralIndicator T) :
    HasPolyhedralIndicator (S \ T) := by
  classical
  refine hS.integer_binary hT (-1) (fun k => if k = 1 then 1 else 0) ?_
  intro q
  by_cases hInS : q ∈ S <;> by_cases hInT : q ∈ T <;> norm_num [indicator, hInS, hInT]

theorem biUnion_finset {ι : Type*} (s : Finset ι) (S : ι → Set (Torus basis))
    (h : ∀ i ∈ s, HasPolyhedralIndicator (S i)) : HasPolyhedralIndicator (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (empty (basis := basis))
  | insert i s hi ih =>
      rw [Finset.set_biUnion_insert]
      exact (h i (Finset.mem_insert_self _ _)).union
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end HasPolyhedralIndicator

/-- Affine images preserve polyhedral indicators. -/
theorem AffineTorusAction.hasPolyhedralIndicator_smul {G : Type*} [Group G]
    (A : AffineTorusAction G basis) (g : G) {S : Set (Torus basis)}
    (hS : HasPolyhedralIndicator S) : letI := A.torusMulAction
    HasPolyhedralIndicator (g • S) := by
  let _ := A.torusMulAction
  obtain ⟨u, hu⟩ := hS
  let v : torusPolyhedralDensities basis :=
    ⟨A.transportDensity g 1 u.val, A.transportDensity_one_mem_polyhedral g u.property⟩
  refine ⟨v, ?_⟩
  have hU := (A.measurePreserving_flatArea_torusMulAction g⁻¹).quasiMeasurePreserving.ae hu
  filter_upwards [A.ae_transportDensity g 1 u.val, hU] with x hx h
  change u.val (A.smulHomeomorph g⁻¹ x) = S.indicator 1 (A.smulHomeomorph g⁻¹ x) at h
  change (A.transportDensity g 1 u.val) x = (g • S).indicator 1 x
  rw [hx, one_mul, h]
  change S.indicator (1 : Torus basis → ℝ) (g⁻¹ • x) = (g • S).indicator 1 x
  by_cases hMem : g⁻¹ • x ∈ S
  · simp [indicator, hMem, mem_smul_set_iff_inv_smul_mem]
  · simp [indicator, hMem, mem_smul_set_iff_inv_smul_mem]

end MinMax.FlatTorus
