import MinMax.FlatTorus.SquareRotationLattice

/-!
# The lattice of a third-turn invariant torus

A shortest lattice vector and its image under the third turn enclose
an angle of 120 degrees. Their rounding parallelogram is strictly
inside the disk of radius the lattice systole.
-/

namespace MinMax.FlatTorus

open Function Set
open scoped ENNReal InnerProductSpace

/-- A nontrivial planar rotation of order three satisfies its cyclotomic relation. -/
theorem thirdTurn_cyclotomic (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hDet : 0 < LinearMap.det L.toLinearMap) (hOrder : orderOf L = 3) (p : Plane) :
    p + L p + L (L p) = 0 := by
  have hn : L ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hOrder
    norm_num at hOrder
  have h3 : L (L (L p)) = p := by
    have he : L ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hOrder])
    have he' : L * (L * L) = 1 := by simpa only [pow_succ', pow_zero, mul_one] using he
    exact congrArg (fun A : Plane ≃ₗᵢ[ℝ] Plane => A p) he'
  let D : Plane →ₗ[ℝ] Plane := LinearMap.id - L.toLinearMap
  apply injective_id_sub_of_isometry_det_pos L hn hDet
  change D (p + L p + L (L p)) = D 0
  rw [map_zero]
  change (p + L p + L (L p)) - L (p + L p + L (L p)) = 0
  rw [map_add, map_add, h3]
  abel

/-- The triangular norm in the basis formed by a vector and its third turn. -/
theorem thirdTurn_pair_norm_sq (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hDet : 0 < LinearMap.det L.toLinearMap) (hOrder : orderOf L = 3)
    (w : Plane) (s t : ℝ) :
    ‖s • w + t • L w‖ ^ 2 = ‖w‖ ^ 2 * (s ^ 2 - s * t + t ^ 2) := by
  have h := thirdTurn_cyclotomic L hDet hOrder w
  have hSum : w + L w = -L (L w) := eq_neg_of_add_eq_zero_left h
  have hN : ‖w + L w‖ = ‖w‖ := by rw [hSum, norm_neg, L.norm_map, L.norm_map]
  have hi : 2 * ⟪w, L w⟫_ℝ = -‖w‖ ^ 2 := by
    have h := norm_add_sq_real w (L w)
    rw [hN, L.norm_map] at h
    linarith only [h]
  rw [norm_add_sq_real, norm_smul, norm_smul, L.norm_map, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  calc
    _ = s ^ 2 * ‖w‖ ^ 2 + s * t * (2 * ⟪w, L w⟫_ℝ) + t ^ 2 * ‖w‖ ^ 2 := by ring
    _ = _ := by rw [hi]; ring

set_option maxHeartbeats 1200000 in
/-- An order-three rotation preserving the lattice admits a shortest-vector
basis in which it maps the first vector to the second and the second to
the negative sum of both. -/
theorem exists_triangularRotationLatticeBasis (basis : LatticeBasis) (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hLat : ∀ z : lattice basis, L (z : Plane) ∈ lattice basis)
    (hDet : 0 < LinearMap.det L.toLinearMap) (hOrder : orderOf L = 3) :
    ∃ b : LatticeBasis, lattice b = lattice basis ∧
      L (b 0) = b 1 ∧ L (b 1) = -(b 0 + b 1) ∧
      0 < ‖b 0‖ ∧ ‖b 1‖ = ‖b 0‖ ∧ ‖b 0 + b 1‖ = ‖b 0‖ := by
  classical
  obtain ⟨w, hw, hSystole⟩ := exists_latticeSystole_eq basis
  let u : Plane := (w : Plane)
  let v : Plane := L u
  let a := ‖u‖
  have hu : u ≠ 0 := fun h => hw (Subtype.ext h)
  have ha : 0 < a := norm_pos_iff.mpr hu
  have hN (s t : ℝ) : ‖s • u + t • v‖ ^ 2 = a ^ 2 * (s ^ 2 - s * t + t ^ 2) :=
    thirdTurn_pair_norm_sq L hDet hOrder u s t
  have hCoeff (s t : ℝ) (hst : s • u + t • v = 0) : s = 0 ∧ t = 0 := by
    have h := hN s t
    rw [hst, norm_zero, zero_pow (by decide : 2 ≠ 0), eq_comm, mul_eq_zero] at h
    have hq := h.resolve_left (pow_ne_zero _ ha.ne')
    have hs : s = 0 := by nlinarith only [hq, sq_nonneg (s - t), sq_nonneg t]
    have ht : t = 0 := by nlinarith only [hq, sq_nonneg (s - t), sq_nonneg s]
    exact ⟨hs, ht⟩
  let f : Fin 2 → Plane := ![u, v]
  have hInd : LinearIndependent ℝ f := by
    apply linearIndependent_fin2.mpr
    change v ≠ 0 ∧ ∀ t : ℝ, t • v ≠ u
    refine ⟨fun h => hu (L.injective (h.trans L.map_zero.symm)), ?_⟩
    intro t h
    have he : (1 : ℝ) • u + (-t) • v = 0 := by rw [one_smul, neg_smul, h, add_neg_cancel]
    exact one_ne_zero (hCoeff _ _ he).1
  let b : LatticeBasis := basisOfLinearIndependentOfCardEqFinrank hInd
    (by simp [finrank_euclideanSpace])
  have hb : (b : Fin 2 → Plane) = f := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hb₀ : b 0 = u := congrFun hb 0
  have hb₁ : b 1 = v := congrFun hb 1
  have huMem : u ∈ lattice basis := w.property
  have hvMem : v ∈ lattice basis := hLat w
  have hLatLe : lattice b ≤ lattice basis := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change b 0 ∈ lattice basis
      rw [hb₀]
      exact huMem
    · change b 1 ∈ lattice basis
      rw [hb₁]
      exact hvMem
  refine ⟨b, le_antisymm hLatLe ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    let x := b.repr p 0
    let y := b.repr p 1
    let m := round x
    let n := round y
    have hP : x • u + y • v = p := by
      have he := b.sum_repr p
      rw [Fin.sum_univ_two, hb₀, hb₁] at he
      exact he
    let q : Plane := m • u + n • v
    have hq : q ∈ lattice b := by
      have hu' : u ∈ lattice b := hb₀ ▸ Submodule.subset_span (Set.mem_range_self 0)
      have hv' : v ∈ lattice b := hb₁ ▸ Submodule.subset_span (Set.mem_range_self 1)
      exact (lattice b).add_mem ((lattice b).smul_mem m hu') ((lattice b).smul_mem n hv')
    let z := p - q
    have hz : z ∈ lattice basis := (lattice basis).sub_mem hp (hLatLe hq)
    let s := x - (m : ℝ)
    let t := y - (n : ℝ)
    have hZ : z = s • u + t • v := by
      change p - (m • u + n • v) = (x - (m : ℝ)) • u + (y - (n : ℝ)) • v
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, ← hP, sub_smul, sub_smul]
      abel
    have hs : |s| ≤ 1 / 2 := abs_sub_round x
    have ht : |t| ≤ 1 / 2 := abs_sub_round y
    have hss := pow_le_pow_left₀ (abs_nonneg s) hs 2
    have htt := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at hss htt
    have hst : |s * t| ≤ 1 / 2 * (1 / 2) := by
      rw [abs_mul]
      exact mul_le_mul hs ht (abs_nonneg _) (by norm_num)
    have hBound : s ^ 2 - s * t + t ^ 2 ≤ 3 / 4 := by
      nlinarith only [hss, htt, (abs_le.mp hst).1]
    have hZero : z = 0 := by
      by_contra hne
      let z' : lattice basis := ⟨z, hz⟩
      have hne' : z' ≠ 0 := fun h => hne (congrArg Subtype.val h)
      have hMin := latticeSystole_le_norm hne'
      rw [hSystole, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hMin
      have hMinSq : a ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ ha.le hMin 2
      rw [hZ, hN] at hMinSq
      have hLe := mul_le_mul_of_nonneg_left hBound (sq_nonneg a)
      nlinarith only [hMinSq, hLe, sq_pos_of_pos ha]
    exact sub_eq_zero.mp hZero ▸ hq
  · rw [hb₀, hb₁]
  · rw [hb₀, hb₁]
    exact eq_neg_of_add_eq_zero_right (thirdTurn_cyclotomic L hDet hOrder u)
  · rwa [hb₀]
  · rw [hb₀, hb₁]
    exact L.norm_map u
  · rw [hb₀, hb₁, eq_neg_of_add_eq_zero_left (thirdTurn_cyclotomic L hDet hOrder u),
      norm_neg, L.norm_map, L.norm_map]

end MinMax.FlatTorus
