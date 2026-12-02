import MinMax.FlatTorus.PolygonWidthDynamicProgramming
import MinMax.FlatTorus.RigidityZonotopeComparison
import Mathlib.Data.Nat.Sqrt

/-! # Finite bounds for computing all polygon widths up to an index -/

namespace MinMax.FlatTorus.DirectionFamily

open PrimitiveDirection Set
open scoped ENNReal

private noncomputable abbrev directionLength (A x : ℝ) (e : PrimitiveDirection) : ℝ :=
  reducedLatticeVectorLength A x e.horizontal e.vertical

private theorem directionLength_le_cost_of_mem (A x : ℝ) {e : PrimitiveDirection}
    {r : List PrimitiveDirection} (he : e ∈ r) : directionLength A x e ≤ cost A x r := by
  induction r with
  | nil => simp at he
  | cons f r ih =>
    rw [cost_cons]
    rcases List.mem_cons.mp he with rfl | he
    · exact le_add_of_nonneg_right (cost_nonneg A x r)
    · exact (ih he).trans (le_add_of_nonneg_left (shearLength_nonneg _ _))

private theorem abs_horizontal_le_length_mul {A x : ℝ} (hA : 0 < A) (e : PrimitiveDirection) :
    |(e.horizontal : ℝ)| ≤ (1 + |x| / A) * directionLength A x e := by
  let u : ℝ := e.horizontal
  let v : ℝ := e.vertical
  let L := directionLength A x e
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have h₁ : |u + v * x| ≤ L := by
    have hLen : L = shearLength (v * A) (u + v * x) := by
      change shearLength (((e.vertical : ℤ) : ℝ) * A) ((e.horizontal : ℝ) + ((e.vertical : ℤ) : ℝ) * x) = _
      rw [Int.cast_natCast]
    rw [hLen]
    apply (sq_le_sq₀ (abs_nonneg _) (shearLength_nonneg _ _)).mp
    rw [shearLength, Real.sq_sqrt (by positivity), sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h₂ : v ≤ L / A := by
    apply (le_div_iff₀ hA).mpr
    have h := abs_vertical_le_reducedLatticeVectorLength hA.le x e.horizontal (e.vertical : ℤ)
    rw [Int.cast_natCast] at h
    change |v| * A ≤ L at h
    rwa [abs_of_nonneg hv] at h
  calc
    |u| = |(u + v * x) - v * x| := by rw [add_sub_cancel_right]
    _ ≤ |u + v * x| + |v * x| := abs_sub _ _
    _ ≤ L + (L / A) * |x| := by
      rw [abs_mul, abs_of_nonneg hv]
      exact add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (abs_nonneg x))
    _ = (1 + |x| / A) * L := by ring

private theorem abs_horizontalSum_le_cost_mul {A x : ℝ} (hA : 0 < A) (r : List PrimitiveDirection) :
    |(horizontalSum r : ℝ)| ≤ (1 + |x| / A) * cost A x r := by
  induction r with
  | nil => simp [horizontalSum, cost]
  | cons e r ih =>
    have hSum : (horizontalSum (e :: r) : ℝ) = (e.horizontal : ℝ) + (horizontalSum r : ℝ) := by
      change ((e.horizontal + horizontalSum r : ℤ) : ℝ) = _
      rw [Int.cast_add]
    rw [hSum, cost_cons, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_horizontal_le_length_mul hA e) ih)

private noncomputable def coordinateFactor (A x : ℝ) : ℝ := max (1 + |x| / A) A⁻¹

private theorem coordinates_le_cost_mul {A x : ℝ} (hA : 0 < A) (r : List PrimitiveDirection) :
    |(horizontalSum r : ℝ)| ≤ coordinateFactor A x * cost A x r ∧
      (height r : ℝ) ≤ coordinateFactor A x * cost A x r := by
  refine ⟨(abs_horizontalSum_le_cost_mul (x := x) hA r).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (cost_nonneg A x r)
  · have h := (le_div_iff₀ hA).mpr (height_mul_le_cost hA.le x r)
    rw [div_eq_mul_inv, mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (cost_nonneg A x r))

/-- The finite coordinate window used by the width table. -/
def widthDPWindow (R limit : ℕ) (s : WidthDPState) : Prop :=
  (-(R : ℤ) ≤ s.horizontal ∧ s.horizontal ≤ (R : ℤ)) ∧ s.vertical ≤ R ∧ s.index ≤ limit

private theorem widthDPWindow_of_cost_le {A x M : ℝ} (hA : 0 < A) {R limit : ℕ}
    (hR : coordinateFactor A x * M ≤ (R : ℝ)) (r : List PrimitiveDirection) (hr : cost A x r ≤ M) :
    widthDPWindow R limit (widthDPState limit r) := by
  have hC : 0 ≤ coordinateFactor A x := (inv_nonneg.mpr hA.le).trans (le_max_right _ _)
  have h := (mul_le_mul_of_nonneg_left hr hC).trans hR
  have hHv := coordinates_le_cost_mul (x := x) hA r
  obtain ⟨hLo, hHi⟩ := abs_le.mp (hHv.1.trans h)
  have hV := hHv.2.trans h
  refine ⟨⟨?_, ?_⟩, ?_, min_le_left _ _⟩
  · exact_mod_cast hLo
  · exact_mod_cast hHi
  · exact_mod_cast hV

private theorem width_le_square_cost (A x : ℝ) (m p : ℕ) (hp : p ≤ m ^ 2) :
    width A x p ≤ (2 * (1 + directionLength A x (heightOne 0))) * (m : ℝ) := by
  let e := heightOne 0
  let s := List.replicate (2 * m) e
  let r := List.replicate (2 * m) unitHorizontal ++ s
  have hH : horizontalSum r = (2 : ℤ) * m := by
    rw [show r = _ from rfl, horizontalSum_replicate_append]
    simp [horizontalSum, s, e, heightOne]
  have hV : height r = 2 * m := by
    rw [show r = _ from rfl, height_append, height_replicate_horizontal, zero_add]
    simp [height, s, e, heightOne]
  have hAd : Admissible r := by
    rw [Admissible, hH, hV]
    exact ⟨⟨m, by ring⟩, ⟨m, by ring⟩⟩
  have hIndex : p ≤ pointIndex r := by
    rw [show r = _ from rfl, pointIndex_replicate_append]
    have hv : height s = 2 * m := by simp [height, s, e, heightOne]
    rw [hv]
    nlinarith
  have hCost : cost A x r = 2 * (1 + directionLength A x e) * (m : ℝ) := by
    rw [show r = _ from rfl, cost_replicate_append]
    unfold cost
    simp only [s, List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [← hCost]
  exact width_le_cost hAd hIndex

private theorem exists_optimal_family_in_reduced_basis {basis : LatticeBasis} {A x : ℝ}
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A]) (p : ℕ) :
    ∃ r : List PrimitiveDirection, Admissible r ∧ p ≤ pointIndex r ∧ cost A x r = width A x p := by
  obtain ⟨P, hP, hMin⟩ := exists_polygonWidth_minimizer basis p
  obtain ⟨r, hr, hCount, hCost⟩ := exists_admissible_of_polygon hu hv P
  have hIdx : p ≤ pointIndex r := by omega
  refine ⟨r, hr, hIdx, ?_⟩
  rw [width_eq_polygonWidth_toReal hu hv, hMin, hCost, ENNReal.toReal_ofReal (cost_nonneg A x r)]

private def primitiveDirectionAt (u : ℤ) (v : ℕ) : Option PrimitiveDirection :=
  if h : u.natAbs.Coprime v ∧ (v = 0 → u = 1) then
    some ⟨u, v, h.1, h.2⟩
  else none

/-- All primitive directions in the displacement box, in angular order. -/
def widthDPDirections (R : ℕ) : List PrimitiveDirection :=
  sortWidthDirections ((List.range (2 * R + 1)).flatMap fun (i : ℕ) =>
    (List.range (R + 1)).filterMap (primitiveDirectionAt ((i : ℤ) - (R : ℤ))))

theorem mem_widthDPDirections_of_coordinates {R : ℕ} (e : PrimitiveDirection)
    (hLo : -(R : ℤ) ≤ e.horizontal) (hHi : e.horizontal ≤ (R : ℤ)) (hV : e.vertical ≤ R) :
    e ∈ widthDPDirections R := by
  let i := (e.horizontal + (R : ℤ)).toNat
  have hi : i < 2 * R + 1 := by dsimp [i]; omega
  have hIdx : (i : ℤ) - (R : ℤ) = e.horizontal := by dsimp [i]; omega
  apply (sortWidthDirections_perm _).mem_iff.mpr
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr hi, List.mem_filterMap.mpr ⟨e.vertical, List.mem_range.mpr (by omega), ?_⟩⟩
  rw [hIdx]
  have hE : e.horizontal.natAbs.Coprime e.vertical ∧ (e.vertical = 0 → e.horizontal = 1) :=
    ⟨e.coprime, e.horizontal_unit⟩
  simp only [primitiveDirectionAt, dite_eq_left hE]

theorem length_widthDPDirections_le (R : ℕ) : (widthDPDirections R).length ≤ (2 * R + 1) * (R + 1) := by
  rw [widthDPDirections, (sortWidthDirections_perm _).length_eq]
  let F (i : ℕ) := (List.range (R + 1)).filterMap (primitiveDirectionAt ((i : ℤ) - (R : ℤ)))
  have hF (i : ℕ) : (F i).length ≤ R + 1 := by
    simpa only [F, List.length_range] using
      List.length_filterMap_le (primitiveDirectionAt ((i : ℤ) - (R : ℤ))) (List.range (R + 1))
  have h (l : List ℕ) : (l.flatMap F).length ≤ l.length * (R + 1) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
      exact (add_le_add (hF i) ih).trans_eq (Nat.add_comm _ _)
  simpa only [List.length_range] using h (List.range (2 * R + 1))

/-- Enumerate the finite state window in `(vertical, horizontal, index)` order. -/
def widthDPStates (R limit : ℕ) : List WidthDPState :=
  (List.range (R + 1)).flatMap fun j =>
    (List.range (2 * R + 1)).flatMap fun (i : ℕ) =>
      (List.range (limit + 1)).map fun n => ⟨(i : ℤ) - (R : ℤ), j, n⟩

theorem mem_widthDPStates_iff (R limit : ℕ) (s : WidthDPState) :
    s ∈ widthDPStates R limit ↔ widthDPWindow R limit s := by
  constructor
  · intro h
    obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hi hj hn
    change (- (R : ℤ) ≤ (i : ℤ) - R ∧ (i : ℤ) - R ≤ R) ∧ j ≤ R ∧ n ≤ limit
    omega
  · rintro ⟨⟨hLo, hHi⟩, hV, hI⟩
    let i := (s.horizontal + (R : ℤ)).toNat
    have hi : i < 2 * R + 1 := by dsimp [i]; omega
    have hIdx : (i : ℤ) - (R : ℤ) = s.horizontal := by dsimp [i]; omega
    exact List.mem_flatMap.mpr ⟨s.vertical, List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_map.mpr ⟨s.index, List.mem_range.mpr (by omega), WidthDPState.ext hIdx rfl rfl⟩⟩⟩

theorem length_widthDPStates (R limit : ℕ) :
    (widthDPStates R limit).length = (2 * R + 1) * (R + 1) * (limit + 1) := by
  simp [widthDPStates, List.length_flatMap, Nat.mul_comm, Nat.mul_left_comm]

/-- The least cost of an admissible entry at one clipped index. -/
noncomputable def widthDPIndexValue (A x : ℝ) (R limit j : ℕ) : ℝ≥0∞ :=
  ⨅ s : {s : WidthDPState // s ∈ widthDPStates R limit ∧ Even s.horizontal ∧ Even s.vertical ∧ s.index = j},
    widthDPValue A x limit (widthDPWindow R limit) (widthDPDirections R) s.val

/-- After the table is filled, each width is a suffix minimum of the
least costs at the admissible clipped indices. -/
theorem widthDPResult_eq_suffix_minimum (A x : ℝ) (R limit p : ℕ) :
    widthDPResult A x limit (widthDPWindow R limit) (widthDPDirections R) p =
      ⨅ j : {j : ℕ // p ≤ j ∧ j ≤ limit}, widthDPIndexValue A x R limit j.val := by
  apply le_antisymm
  · apply le_iInf
    intro j
    apply le_iInf
    intro s
    have hS : p ≤ s.val.index := s.property.2.2.2.symm ▸ j.property.1
    let t : {t : WidthDPState // Even t.horizontal ∧ Even t.vertical ∧ p ≤ t.index} :=
      ⟨s.val, s.property.2.1, s.property.2.2.1, hS⟩
    exact iInf_le _ t
  · apply le_iInf
    intro s
    by_cases hs : widthDPWindow R limit s.val
    · let j : {j : ℕ // p ≤ j ∧ j ≤ limit} := ⟨s.val.index, s.property.2.2, hs.2.2⟩
      let t : {t : WidthDPState // t ∈ widthDPStates R limit ∧ Even t.horizontal ∧ Even t.vertical ∧ t.index = j.val} :=
        ⟨s.val, (mem_widthDPStates_iff R limit s.val).mpr hs, s.property.1, s.property.2.1, rfl⟩
      exact (iInf_le _ j).trans (iInf_le _ t)
    · rw [widthDPValue_eq_top_of_not_mem_window _ _ _ _ _ _ hs]
      exact le_top

/-- One candidate list and one state window of radius at most a fixed
multiple of `sqrt limit + 1` compute every width up to the limit. -/
theorem exists_widthDPWindow_exact {basis : LatticeBasis} {A x : ℝ} (hA : 0 < A)
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A]) :
    ∃ K : ℕ, ∀ (limit p : ℕ), p ≤ limit →
      let R := K * (limit.sqrt + 1)
      widthDPResult A x limit (widthDPWindow R limit) (widthDPDirections R) p = polygonWidth basis p := by
  let C := 2 * (1 + directionLength A x (heightOne 0))
  obtain ⟨K, hK⟩ := exists_nat_ge (coordinateFactor A x * C)
  refine ⟨K, fun limit p hp => ?_⟩
  dsimp only
  let m := limit.sqrt + 1
  let R := K * m
  let M := C * (m : ℝ)
  have hR : coordinateFactor A x * M ≤ (R : ℝ) := by
    rw [show M = C * (m : ℝ) from rfl, ← mul_assoc, show R = K * m from rfl, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
  have hWindow (r : List PrimitiveDirection) (hr : cost A x r ≤ M) :
      widthDPWindow R limit (widthDPState limit r) := widthDPWindow_of_cost_le hA hR r hr
  have hDir (r : List PrimitiveDirection) (hr : cost A x r ≤ M) : r ⊆ widthDPDirections R := by
    intro e he
    have hLen := (directionLength_le_cost_of_mem A x he).trans hr
    have hSingle : cost A x [e] ≤ M := by simpa only [cost_cons, show cost A x [] = 0 from rfl, add_zero] using hLen
    obtain ⟨⟨hLo, hHi⟩, hV, _⟩ := hWindow [e] hSingle
    apply mem_widthDPDirections_of_coordinates e
    · simpa [widthDPState, horizontalSum] using hLo
    · simpa [widthDPState, horizontalSum] using hHi
    · simpa [widthDPState] using hV
  obtain ⟨r, hr, hI, hCost⟩ := exists_optimal_family_in_reduced_basis hu hv p
  have hM : cost A x r ≤ M := by
    rw [hCost]
    exact width_le_square_cost A x m p (hp.trans (Nat.lt_succ_sqrt' limit).le)
  change widthDPResult A x limit (widthDPWindow R limit) (widthDPDirections R) p = _
  rw [widthDPResult_eq_of_optimalFamily A x M limit p hp _ _ hWindow hDir ⟨r, hr, hI, hCost, hM⟩,
    width_eq_polygonWidth_toReal hu hv, ENNReal.ofReal_toReal (polygonWidth_ne_top basis p)]

/-- The skip and take transitions in all direction stages have an explicit
cubic bound in the requested maximum index. -/
theorem widthDPTransitionCount_le (K limit : ℕ) :
    let R := K * (limit.sqrt + 1)
    2 * (widthDPDirections R).length * (widthDPStates R limit).length ≤
      32 * (K + 1) ^ 4 * (limit + 1) ^ 3 := by
  dsimp only
  let m := limit.sqrt + 1
  let R := K * m
  have hM : m ^ 2 ≤ 2 * (limit + 1) := by
    have hx := Nat.sqrt_le' limit
    have hs : (limit.sqrt : ℤ) ^ 2 + 1 ≥ 2 * (limit.sqrt : ℤ) := by nlinarith [sq_nonneg ((limit.sqrt : ℤ) - 1)]
    have hsN : limit.sqrt ^ 2 + 1 ≥ 2 * limit.sqrt := by exact_mod_cast hs
    dsimp only [m]
    nlinarith
  have hR1 : R + 1 ≤ (K + 1) * m := by
    dsimp [R, m]
    rw [Nat.add_mul, one_mul]
    omega
  have hR2 : (R + 1) ^ 2 ≤ ((K + 1) ^ 2 * 2) * (limit + 1) := by
    calc
      _ ≤ ((K + 1) * m) ^ 2 := Nat.pow_le_pow_left hR1 2
      _ = (K + 1) ^ 2 * m ^ 2 := by ring
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hM
  have hBox : (2 * R + 1) * (R + 1) ≤ 4 * (K + 1) ^ 2 * (limit + 1) := by
    calc
      _ ≤ (2 * (R + 1)) * (R + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (R + 1) ^ 2 := by ring
      _ ≤ _ := by
        convert Nat.mul_le_mul_left 2 hR2 using 1
        ring
  change 2 * (widthDPDirections R).length * (widthDPStates R limit).length ≤ _
  rw [length_widthDPStates]
  calc
    _ ≤ 2 * (4 * (K + 1) ^ 2 * (limit + 1)) * (4 * (K + 1) ^ 2 * (limit + 1) * (limit + 1)) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ((length_widthDPDirections_le R).trans hBox))
        (Nat.mul_le_mul_right _ hBox)
    _ = _ := by ring

end MinMax.FlatTorus.DirectionFamily
