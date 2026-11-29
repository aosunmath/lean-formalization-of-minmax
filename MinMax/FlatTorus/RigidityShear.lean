import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Shear estimates for flat-torus rigidity

In reduced coordinates the length of a height-one lattice vector is
`√(s² + A²)`, where `s` is its horizontal displacement. Its derivative
is odd and strictly increasing. This determines the balanced pairs in
the rigidity appendix and the monotonicity of the individual shear costs.
-/

namespace MinMax.FlatTorus

open Set

/-- The Euclidean length of a vector with horizontal displacement `s` and height `A`. -/
noncomputable def shearLength (A s : ℝ) : ℝ := Real.sqrt (s ^ 2 + A ^ 2)

/-- The derivative of the length with respect to horizontal displacement. -/
noncomputable def shearSlope (A s : ℝ) : ℝ := s / shearLength A s

@[simp] theorem shearLength_neg (A s : ℝ) : shearLength A (-s) = shearLength A s := by
  simp [shearLength]

@[simp] theorem shearSlope_neg (A s : ℝ) : shearSlope A (-s) = -shearSlope A s := by
  simp [shearSlope, neg_div]

private theorem shearLength_pos {A : ℝ} (hA : 0 < A) (s : ℝ) : 0 < shearLength A s :=
  Real.sqrt_pos_of_pos (by positivity)

private theorem shearLength_sq (A s : ℝ) : shearLength A s ^ 2 = s ^ 2 + A ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem shearLength_nonneg (A s : ℝ) : 0 ≤ shearLength A s := Real.sqrt_nonneg _

theorem norm_shearVector (A s : ℝ) : ‖(WithLp.toLp 2 ![s, A] : EuclideanSpace ℝ (Fin 2))‖ = shearLength A s := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖s‖ ^ 2 + ‖A‖ ^ 2) = shearLength A s
  simp [shearLength, Real.norm_eq_abs]

theorem hasDerivAt_shearLength {A : ℝ} (hA : 0 < A) (s : ℝ) :
    HasDerivAt (shearLength A) (shearSlope A s) s := by
  have h : HasDerivAt (fun t : ℝ => t ^ 2 + A ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_id' s).pow 2).add_const (A ^ 2)
  have hpos : 0 < s ^ 2 + A ^ 2 := by positivity
  have h' := h.sqrt hpos.ne'
  change HasDerivAt (shearLength A) (2 * s / (2 * shearLength A s)) s at h'
  convert h' using 1
  unfold shearSlope
  field_simp [(shearLength_pos hA s).ne']

theorem strictMono_shearSlope {A : ℝ} (hA : 0 < A) : StrictMono (shearSlope A) := by
  apply strictMono_of_hasDerivAt_pos (f' := fun s => A ^ 2 / shearLength A s ^ 3)
  · intro s
    have hs := shearLength_pos hA s
    have h := (hasDerivAt_id' s).div (hasDerivAt_shearLength hA s) hs.ne'
    change HasDerivAt (shearSlope A) ((1 * shearLength A s - s * shearSlope A s) / shearLength A s ^ 2) s at h
    convert h using 1
    unfold shearSlope
    field_simp [hs.ne']
    nlinarith only [shearLength_sq A s]
  · intro s
    exact div_pos (sq_pos_of_pos hA) (pow_pos (shearLength_pos hA s) _)

private theorem hasDerivAt_shearPair {A : ℝ} (hA : 0 < A) (x k l : ℝ) :
    HasDerivAt (fun t => shearLength A (t + k) + shearLength A (t + l))
      (shearSlope A (x + k) + shearSlope A (x + l)) x := by
  exact ((hasDerivAt_shearLength hA (x + k)).comp_add_const x k).add
    ((hasDerivAt_shearLength hA (x + l)).comp_add_const x l)

private theorem shearPair_derivative_pos {A : ℝ} (hA : 0 < A) {x k l : ℝ}
    (h : 0 < 2 * x + k + l) : 0 < shearSlope A (x + k) + shearSlope A (x + l) := by
  have hc : -(x + l) < x + k := by linarith
  have hs := strictMono_shearSlope hA hc
  rw [shearSlope_neg] at hs
  linarith

private theorem shearPair_derivative_nonpos {A : ℝ} (hA : 0 < A) {x k l : ℝ}
    (h : 2 * x + k + l ≤ 0) : shearSlope A (x + k) + shearSlope A (x + l) ≤ 0 := by
  have hc : x + k ≤ -(x + l) := by linarith
  have hs := (strictMono_shearSlope hA).monotone hc
  rw [shearSlope_neg] at hs
  linarith

/-- A pair with nonnegative sum of horizontal indices has strictly increasing length on the shear interval. -/
theorem strictMonoOn_shearPair_of_nonneg_sum {A k l : ℝ} (hA : 0 < A) (hkl : 0 ≤ k + l) :
    StrictMonoOn (fun x => shearLength A (x + k) + shearLength A (x + l)) (Icc 0 (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuousOn_of_forall_continuousAt fun x _ => (hasDerivAt_shearPair hA x k l).continuousAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_shearPair hA x k l).deriv]
  exact shearPair_derivative_pos hA (by linarith [hx.1])

/-- A pair whose indices sum to at most minus one has nonincreasing length on the shear interval. -/
theorem antitoneOn_shearPair_of_sum_le_neg_one {A k l : ℝ} (hA : 0 < A) (hkl : k + l ≤ -1) :
    AntitoneOn (fun x => shearLength A (x + k) + shearLength A (x + l)) (Icc 0 (1 / 2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (continuousOn_of_forall_continuousAt fun x _ => (hasDerivAt_shearPair hA x k l).continuousAt)
    (fun x _ => (hasDerivAt_shearPair hA x k l).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_shearPair hA x k l).deriv]
  exact shearPair_derivative_nonpos hA (by linarith [hx.2])

private theorem shearPair_center_mono {A : ℝ} (hA : 0 < A) (b : ℝ) :
    MonotoneOn (fun c => shearLength A (c + b) + shearLength A (c - b)) (Ici 0) := by
  let F (c : ℝ) := shearLength A (c + b) + shearLength A (c + -b)
  change MonotoneOn (fun c => shearLength A (c + b) + shearLength A (c - b)) (Ici 0)
  simp only [sub_eq_add_neg]
  change MonotoneOn F (Ici 0)
  apply (strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_).monotoneOn
  · exact continuousOn_of_forall_continuousAt fun x _ => (hasDerivAt_shearPair hA x b (-b)).continuousAt
  · intro x hx
    rw [interior_Ici] at hx
    change 0 < x at hx
    change 0 < deriv (fun c => shearLength A (c + b) + shearLength A (c + -b)) x
    rw [(hasDerivAt_shearPair hA x b (-b)).deriv]
    exact shearPair_derivative_pos hA (by linarith)

private theorem shearPair_le_of_abs_center_le {A : ℝ} (hA : 0 < A) (b : ℝ) {c d : ℝ}
    (h : |c| ≤ |d|) :
    shearLength A (c + b) + shearLength A (c - b) ≤ shearLength A (d + b) + shearLength A (d - b) := by
  let F (x : ℝ) := shearLength A (x + b) + shearLength A (x - b)
  have hEven (x : ℝ) : F (-x) = F x := by
    dsimp [F]
    rw [show -x + b = -(x - b) by ring, show -x - b = -(x + b) by ring, shearLength_neg, shearLength_neg, add_comm]
  have hAbs (x : ℝ) : F |x| = F x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, hEven]
  have hm := shearPair_center_mono hA b
  have hF : F |c| ≤ F |d| := hm (abs_nonneg c) (abs_nonneg d) h
  rwa [hAbs, hAbs] at hF

private theorem abs_le_abs_add_intCast {x : ℝ} (hx : |x| ≤ 1 / 2) (k : ℤ) : |x| ≤ |x + k| := by
  have hBounds := abs_le.mp hx
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    calc
      |x| ≤ 1 / 2 := hx
      _ ≤ -(x + (k : ℝ)) := by linarith [hBounds.2]
      _ ≤ |x + (k : ℝ)| := neg_le_abs _
  · simp
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    calc
      |x| ≤ 1 / 2 := hx
      _ ≤ x + (k : ℝ) := by linarith [hBounds.1]
      _ ≤ |x + (k : ℝ)| := le_abs_self _

/-- At even integer separation `2m`, the balanced indices are `m` and `-m`. -/
theorem shearPair_balanced_even {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    {k l m : ℤ} (h : k - l = 2 * m) :
    shearLength A (x + m) + shearLength A (x - m) ≤ shearLength A (x + k) + shearLength A (x + l) := by
  have hC : |x| ≤ 1 / 2 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hm := shearPair_le_of_abs_center_le hA (m : ℝ) (abs_le_abs_add_intCast hC (l + m))
  have hk : (k : ℝ) = (l : ℝ) + 2 * (m : ℝ) := by exact_mod_cast (show k = l + 2 * m by omega)
  push_cast at hm
  rw [show x + ((l : ℝ) + m) + m = x + k by linarith, show x + ((l : ℝ) + m) - m = x + l by ring] at hm
  exact hm

/-- At odd integer separation `2m+1`, the balanced indices are `m` and `-m-1`. -/
theorem shearPair_balanced_odd {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    {k l m : ℤ} (h : k - l = 2 * m + 1) :
    shearLength A (x + m) + shearLength A (x - m - 1) ≤ shearLength A (x + k) + shearLength A (x + l) := by
  have hC : |x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm := shearPair_le_of_abs_center_le hA ((m : ℝ) + 1 / 2) (abs_le_abs_add_intCast hC (l + m + 1))
  have hk : (k : ℝ) = (l : ℝ) + 2 * (m : ℝ) + 1 := by
    exact_mod_cast (show k = l + 2 * m + 1 by omega)
  push_cast at hm
  rw [show x - 1 / 2 + ((m : ℝ) + 1 / 2) = x + m by ring,
    show x - 1 / 2 - ((m : ℝ) + 1 / 2) = x - m - 1 by ring,
    show x - 1 / 2 + ((l : ℝ) + m + 1) + ((m : ℝ) + 1 / 2) = x + k by linarith,
    show x - 1 / 2 + ((l : ℝ) + m + 1) - ((m : ℝ) + 1 / 2) = x + l by ring] at hm
  exact hm

/-- At fixed shear, the length of the even balanced pair is nondecreasing in its separation. -/
theorem monotoneOn_evenBalanced_shearPair {A : ℝ} (hA : 0 < A) (x : ℝ) :
    MonotoneOn (fun m => shearLength A (x + m) + shearLength A (x - m)) (Ici 0) := by
  have h (m : ℝ) : HasDerivAt (fun t => shearLength A (x + t) + shearLength A (x - t))
      (shearSlope A (x + m) - shearSlope A (x - m)) m := by
    have h₁ := (hasDerivAt_shearLength hA (x + m)).comp m ((hasDerivAt_id' m).const_add x)
    have h₂ := (hasDerivAt_shearLength hA (x - m)).comp m ((hasDerivAt_id' m).const_sub x)
    have h := h₁.add h₂
    change HasDerivAt (fun t => shearLength A (x + t) + shearLength A (x - t))
      (shearSlope A (x + m) * 1 + shearSlope A (x - m) * -1) m at h
    simpa only [mul_one, mul_neg, sub_eq_add_neg] using h
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) (continuousOn_of_forall_continuousAt fun m _ => (h m).continuousAt)
    (fun m _ => (h m).differentiableAt.differentiableWithinAt)
  intro m hm
  rw [interior_Ici] at hm
  rw [(h m).deriv]
  exact sub_nonneg.mpr ((strictMono_shearSlope hA).monotone (by linarith [show 0 < m from hm]))

/-- The sum of the two diagonal lengths for a reduced lattice basis of height `A`. -/
noncomputable def shearDiagonalSum (A x : ℝ) : ℝ :=
  shearLength A (x + 1) + shearLength A (x - 1)

theorem strictMonoOn_shearDiagonalSum {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (shearDiagonalSum A) (Icc 0 (1 / 2)) := by
  change StrictMonoOn (fun x => shearLength A (x + 1) + shearLength A (x - 1)) (Icc 0 (1 / 2))
  simpa only [sub_eq_add_neg] using
    (strictMonoOn_shearPair_of_nonneg_sum (k := 1) (l := -1) hA (by norm_num))

private theorem shearLength_height_le {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (s : ℝ) :
    shearLength B s ≤ shearLength A s + (B - A) := by
  have hS : A ≤ shearLength A s := by
    apply (sq_le_sq₀ hA (shearLength_nonneg A s)).mp
    rw [shearLength_sq]
    nlinarith only [sq_nonneg s]
  apply (sq_le_sq₀ (shearLength_nonneg B s) (add_nonneg (shearLength_nonneg A s) (sub_nonneg.mpr hAB))).mp
  rw [shearLength_sq]
  nlinarith only [shearLength_sq A s, mul_nonneg (sub_nonneg.mpr hAB) (sub_nonneg.mpr hS)]

/-- The reduced-lattice diagonal bound used in the five-point calculation. -/
theorem shearDiagonalSum_le_one_add_two_mul {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    (hShortest : 1 ≤ x ^ 2 + A ^ 2) : shearDiagonalSum A x ≤ 1 + 2 * A := by
  let B := Real.sqrt (1 - x ^ 2)
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hxSq : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := (sq_le_sq₀ hx.1 (by norm_num)).mpr hx.2
  have hBsq : B ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hBA : B ≤ A := (sq_le_sq₀ hB0 hA.le).mp (by linarith)
  let u := shearLength B (x + 1)
  let v := shearLength B (x - 1)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have huSq : u ^ 2 = 2 + 2 * x := by
    dsimp [u]
    rw [shearLength_sq, hBsq]
    ring
  have hvSq : v ^ 2 = 2 - 2 * x := by
    dsimp [v]
    rw [shearLength_sq, hBsq]
    ring
  have hProdSq : (u * v) ^ 2 = (2 * B) ^ 2 := by
    rw [mul_pow, huSq, hvSq, mul_pow, hBsq]
    ring
  have hProd : u * v = 2 * B := by
    have hEquiv := sq_le_sq₀ (mul_nonneg hu hv) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB0)
    exact (hEquiv.mp hProdSq.le).antisymm ((sq_le_sq₀ (by positivity) (mul_nonneg hu hv)).mp hProdSq.ge)
  have hBase : u + v ≤ 1 + 2 * B := by
    apply (sq_le_sq₀ (add_nonneg hu hv) (by positivity)).mp
    nlinarith only [huSq, hvSq, hBsq, hxSq, hProd]
  change shearLength A (x + 1) + shearLength A (x - 1) ≤ 1 + 2 * A
  have hPlus := shearLength_height_le hB0 hBA (x + 1)
  have hMinus := shearLength_height_le hB0 hBA (x - 1)
  change shearLength A (x + 1) ≤ u + (A - B) at hPlus
  change shearLength A (x - 1) ≤ v + (A - B) at hMinus
  linarith

theorem shearDiagonalSum_le_four_mul {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    (hShortest : 1 ≤ x ^ 2 + A ^ 2) : shearDiagonalSum A x ≤ 4 * A := by
  have hxSq := (sq_le_sq₀ hx.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hx.2
  have hHalf : (1 / 2 : ℝ) ≤ A := (sq_le_sq₀ (by norm_num) hA.le).mp (by linarith)
  exact (shearDiagonalSum_le_one_add_two_mul hA hx hShortest).trans (by linarith)

theorem shearDiagonalSum_le_one_add_doubleVector {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    (hShortest : 1 ≤ x ^ 2 + A ^ 2) : shearDiagonalSum A x ≤ 1 + shearLength (2 * A) (2 * x - 1) := by
  have hLen : 2 * A ≤ shearLength (2 * A) (2 * x - 1) := by
    apply (sq_le_sq₀ (by positivity) (shearLength_nonneg (2 * A) (2 * x - 1))).mp
    rw [shearLength_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (shearDiagonalSum_le_one_add_two_mul hA hx hShortest).trans (add_le_add_right hLen _)

/-- A diagonal sum of at least four forces the elongated regime of the rigidity argument. -/
theorem five_div_three_lt_height_of_four_le_shearDiagonalSum {A x : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (h : 4 ≤ shearDiagonalSum A x) : 5 / 3 < A := by
  by_contra! hBound
  have hX := (strictMonoOn_shearDiagonalSum hA).monotoneOn hx
    (right_mem_Icc.mpr (by norm_num)) hx.2
  have hHeight (s : ℝ) : shearLength A s ≤ shearLength (5 / 3) s := by
    apply Real.sqrt_le_sqrt
    have hs := (sq_le_sq₀ hA.le (by norm_num)).mpr hBound
    linarith
  have hAY : shearDiagonalSum A (1 / 2) ≤ shearDiagonalSum (5 / 3) (1 / 2) :=
    add_le_add (hHeight _) (hHeight _)
  have hFirst : shearLength (5 / 3) ((1 / 2 : ℝ) + 1) < 9 / 4 := by
    apply (sq_lt_sq₀ (shearLength_nonneg (5 / 3) ((1 / 2) + 1)) (by norm_num)).mp
    rw [shearLength_sq]
    norm_num
  have hSecond : shearLength (5 / 3) ((1 / 2 : ℝ) - 1) < 7 / 4 := by
    apply (sq_lt_sq₀ (shearLength_nonneg (5 / 3) ((1 / 2) - 1)) (by norm_num)).mp
    rw [shearLength_sq]
    norm_num
  have hFinal : shearDiagonalSum (5 / 3) (1 / 2) < 4 := by
    unfold shearDiagonalSum
    linarith
  exact (h.trans (hX.trans hAY)).not_gt hFinal

end MinMax.FlatTorus
