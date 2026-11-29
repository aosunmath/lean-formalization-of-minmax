import MinMax.FlatTorus.PeriodTriangle
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Folding an equilateral triangle by its third turns

Radial normalization maps the equilateral triangle to a disk
and respects its rotations and reflections. A radial cube gives
the quotient disk, with fibers exactly the third-turn orbits.
-/

namespace MinMax.FlatTorus

open Filter Function Metric Set Topology
open scoped ComplexConjugate

noncomputable section

private theorem sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
private theorem sqrt_three_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private def thirdRoot : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem thirdRoot_sq : thirdRoot ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  rw [pow_two]
  apply Complex.ext
  · change (-1 / 2 : ℝ) * (-1 / 2) - (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = -1 / 2
    rw [← pow_two (Real.sqrt 3 / 2), div_pow, sqrt_three_sq]
    norm_num
  · change (-1 / 2 : ℝ) * (Real.sqrt 3 / 2) + (Real.sqrt 3 / 2) * (-1 / 2) = -(Real.sqrt 3 / 2)
    ring

private theorem thirdRoot_cubed : thirdRoot ^ 3 = 1 := by
  rw [pow_succ, thirdRoot_sq]
  apply Complex.ext
  · change (-1 / 2 : ℝ) * (-1 / 2) - (-(Real.sqrt 3 / 2)) * (Real.sqrt 3 / 2) = 1
    nlinarith only [sqrt_three_sq]
  · change (-1 / 2 : ℝ) * (Real.sqrt 3 / 2) + (-(Real.sqrt 3 / 2)) * (-1 / 2) = 0
    ring

private theorem isPrimitiveRoot_thirdRoot : IsPrimitiveRoot thirdRoot 3 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) thirdRoot_cubed
  intro n hn hlt he
  have h : n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl
  · have hh := congrArg Complex.re he
    rw [pow_one] at hh
    change (-1 / 2 : ℝ) = 1 at hh
    norm_num at hh
  · have hh := congrArg Complex.re he
    rw [thirdRoot_sq] at hh
    change (-1 / 2 : ℝ) = 1 at hh
    norm_num at hh

@[simp] private theorem norm_thirdRoot : ‖thirdRoot‖ = 1 :=
  isPrimitiveRoot_thirdRoot.norm'_eq_one (by decide)

private def triangleCenter (p : PeriodTriangle) : ℂ :=
  ⟨(3 * p.val 1 - 1) / 2, Real.sqrt 3 * (p.val 2 - p.val 0) / 2⟩

private theorem continuous_triangleCenter : Continuous triangleCenter := by
  have C (i : Fin 3) : Continuous (fun p : PeriodTriangle => p.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  let f (p : PeriodTriangle) : ℝ := (3 * p.val 1 - 1) / 2
  let g (p : PeriodTriangle) : ℝ := Real.sqrt 3 * (p.val 2 - p.val 0) / 2
  have hf : Continuous f := (((C 1).const_mul 3).sub continuous_const).div_const 2
  have hg : Continuous g := (((C 2).sub (C 0)).const_mul (Real.sqrt 3)).div_const 2
  have h : triangleCenter = fun p => (f p : ℂ) + (g p : ℂ) * Complex.I := by
    funext p
    exact Complex.ext (by simp [triangleCenter, f, Complex.add_re]) (by simp [triangleCenter, g, Complex.add_im])
  rw [h]
  exact (Complex.continuous_ofReal.comp hf).add ((Complex.continuous_ofReal.comp hg).mul_const _)

private theorem triangleCenter_rotate (p : PeriodTriangle) :
    triangleCenter p.rotate = thirdRoot * triangleCenter p := by
  apply Complex.ext
  · change (3 * p.val 0 - 1) / 2 =
      (-1 / 2) * ((3 * p.val 1 - 1) / 2) -
      Real.sqrt 3 / 2 * (Real.sqrt 3 * (p.val 2 - p.val 0) / 2)
    calc
      _ = (3 * p.val 0 - 1) / 2 := rfl
      _ = (-1 / 2) * ((3 * p.val 1 - 1) / 2) - 3 * (p.val 2 - p.val 0) / 4 := by
        linarith only [p.sum_eq_one]
      _ = _ := by linear_combination (p.val 2 - p.val 0) / 4 * sqrt_three_sq
  · change Real.sqrt 3 * (p.val 1 - p.val 2) / 2 =
      (-1 / 2) * (Real.sqrt 3 * (p.val 2 - p.val 0) / 2) +
      Real.sqrt 3 / 2 * ((3 * p.val 1 - 1) / 2)
    linear_combination -(Real.sqrt 3 / 4) * p.sum_eq_one

private theorem triangleCenter_reflect (p : PeriodTriangle) :
    triangleCenter p.reflect = conj (triangleCenter p) := by
  apply Complex.ext
  · rfl
  · change Real.sqrt 3 * (p.val 0 - p.val 2) / 2 = -(Real.sqrt 3 * (p.val 2 - p.val 0) / 2)
    ring

private def triangleGauge (z : ℂ) : ℝ :=
  max (-2 * z.re) (max (z.re + Real.sqrt 3 * z.im) (z.re - Real.sqrt 3 * z.im))

private theorem continuous_triangleGauge : Continuous triangleGauge :=
  (Complex.continuous_re.const_mul _).max
    ((Complex.continuous_re.add (Complex.continuous_im.const_mul _)).max
      (Complex.continuous_re.sub (Complex.continuous_im.const_mul _)))

@[simp] private theorem triangleGauge_zero : triangleGauge 0 = 0 := by simp [triangleGauge]

private theorem triangleGauge_pos {z : ℂ} (hz : z ≠ 0) : 0 < triangleGauge z := by
  by_contra! h
  have hR := (le_max_left (-2 * z.re) _).trans h
  have hA := ((le_max_left (z.re + Real.sqrt 3 * z.im) _).trans (le_max_right (-2 * z.re) _)).trans h
  have hB := ((le_max_right (z.re + Real.sqrt 3 * z.im) _).trans (le_max_right (-2 * z.re) _)).trans h
  have hr : z.re = 0 := by linarith only [hR, hA, hB]
  have hi : Real.sqrt 3 * z.im = 0 := by linarith only [hA, hB, hr]
  exact hz (Complex.ext hr ((mul_eq_zero.mp hi).resolve_left sqrt_three_pos.ne'))

private theorem triangleGauge_nonneg (z : ℂ) : 0 ≤ triangleGauge z := by
  by_cases h : z = 0
  · simp [h]
  · exact (triangleGauge_pos h).le

private theorem triangleGauge_smul (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    triangleGauge (r • z) = r * triangleGauge z := by
  have H (x y : ℝ) : max (r * x) (r * y) = r * max x y := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hr)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hr)]
  unfold triangleGauge
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have h₁ : -2 * (r * z.re) = r * (-2 * z.re) := by ring
  have h₂ : r * z.re + Real.sqrt 3 * (r * z.im) = r * (z.re + Real.sqrt 3 * z.im) := by ring
  have h₃ : r * z.re - Real.sqrt 3 * (r * z.im) = r * (z.re - Real.sqrt 3 * z.im) := by ring
  rw [h₁, h₂, h₃, H, H]

private theorem triangleGauge_center (p : PeriodTriangle) :
    triangleGauge (triangleCenter p) =
      max (1 - 3 * p.val 1) (max (1 - 3 * p.val 0) (1 - 3 * p.val 2)) := by
  change max (-2 * ((3 * p.val 1 - 1) / 2))
    (max ((3 * p.val 1 - 1) / 2 + Real.sqrt 3 * (Real.sqrt 3 * (p.val 2 - p.val 0) / 2))
         ((3 * p.val 1 - 1) / 2 - Real.sqrt 3 * (Real.sqrt 3 * (p.val 2 - p.val 0) / 2))) = _
  have h₁ : -2 * ((3 * p.val 1 - 1) / 2) = 1 - 3 * p.val 1 := by ring
  have hg : Real.sqrt 3 * (Real.sqrt 3 * (p.val 2 - p.val 0) / 2) =
      3 * (p.val 2 - p.val 0) / 2 := by linear_combination (p.val 2 - p.val 0) / 2 * sqrt_three_sq
  rw [h₁, hg, show (3 * p.val 1 - 1) / 2 + 3 * (p.val 2 - p.val 0) / 2 = 1 - 3 * p.val 0 by
    linarith only [p.sum_eq_one],
    show (3 * p.val 1 - 1) / 2 - 3 * (p.val 2 - p.val 0) / 2 = 1 - 3 * p.val 2 by
    linarith only [p.sum_eq_one]]

private theorem triangleGauge_center_le_one (p : PeriodTriangle) : triangleGauge (triangleCenter p) ≤ 1 := by
  rw [triangleGauge_center, max_le_iff, max_le_iff]
  exact ⟨by linarith [p.nonneg 1], by linarith [p.nonneg 0], by linarith [p.nonneg 2]⟩

private theorem triangleGauge_center_eq_one_iff (p : PeriodTriangle) :
    triangleGauge (triangleCenter p) = 1 ↔ p.OnBoundary := by
  rw [triangleGauge_center, PeriodTriangle.onBoundary_iff]
  constructor
  · intro h
    rcases max_choice (1 - 3 * p.val 1) (max (1 - 3 * p.val 0) (1 - 3 * p.val 2)) with hc | hc
    · exact Or.inr (Or.inl (by linarith only [h, hc]))
    · rcases max_choice (1 - 3 * p.val 0) (1 - 3 * p.val 2) with hd | hd
      · exact Or.inl (by linarith only [h, hc, hd])
      · exact Or.inr (Or.inr (by linarith only [h, hc, hd]))
  · have h := triangleGauge_center_le_one p
    rw [triangleGauge_center] at h
    intro hz
    apply le_antisymm h
    rcases hz with hz | hz | hz
    · rw [hz, mul_zero, sub_zero]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [hz, mul_zero, sub_zero]
      exact le_max_left _ _
    · rw [hz, mul_zero, sub_zero]
      exact (le_max_right _ _).trans (le_max_right _ _)

private theorem triangleCenter_injective : Injective triangleCenter := by
  intro p q h
  have hre : (3 * p.val 1 - 1) / 2 = (3 * q.val 1 - 1) / 2 := congrArg Complex.re h
  have him : Real.sqrt 3 * (p.val 2 - p.val 0) / 2 = Real.sqrt 3 * (q.val 2 - q.val 0) / 2 :=
    congrArg Complex.im h
  have hd : Real.sqrt 3 * (p.val 2 - p.val 0 - (q.val 2 - q.val 0)) = 0 := by linarith only [him]
  have hd' := (mul_eq_zero.mp hd).resolve_left sqrt_three_pos.ne'
  apply Subtype.ext
  funext i
  fin_cases i
  · change p.val 0 = q.val 0
    linarith only [hre, hd', p.sum_eq_one, q.sum_eq_one]
  · change p.val 1 = q.val 1
    linarith only [hre]
  · change p.val 2 = q.val 2
    linarith only [hre, hd', p.sum_eq_one, q.sum_eq_one]

private theorem exists_triangleCenter_eq (z : ℂ) (hz : triangleGauge z ≤ 1) :
    ∃ p : PeriodTriangle, triangleCenter p = z := by
  have h₁ := (le_max_left (-2 * z.re) _).trans hz
  have h₀ := ((le_max_left (z.re + Real.sqrt 3 * z.im) _).trans (le_max_right (-2 * z.re) _)).trans hz
  have h₂ := ((le_max_right (z.re + Real.sqrt 3 * z.im) _).trans (le_max_right (-2 * z.re) _)).trans hz
  let a := (1 - z.re - Real.sqrt 3 * z.im) / 3
  let b := (1 + 2 * z.re) / 3
  let c := (1 - z.re + Real.sqrt 3 * z.im) / 3
  refine ⟨PeriodTriangle.ofCoords a b c (by dsimp [a]; linarith only [h₀])
    (by dsimp [b]; linarith only [h₁]) (by dsimp [c]; linarith only [h₂]) (by dsimp [a, b, c]; ring), ?_⟩
  apply Complex.ext
  · change (3 * b - 1) / 2 = z.re
    dsimp [b]
    ring
  · change Real.sqrt 3 * (c - a) / 2 = z.im
    dsimp [c, a]
    linear_combination z.im / 3 * sqrt_three_sq

/-- Radial normalization of the equilateral triangle to the unit disk. -/
private def triangleRadialNormalize (z : ℂ) : ℂ :=
  (triangleGauge z / ‖z‖) • z

private theorem norm_triangleRadialNormalize (z : ℂ) : ‖triangleRadialNormalize z‖ = triangleGauge z := by
  by_cases hz : z = 0
  · simp [hz, triangleRadialNormalize]
  · rw [triangleRadialNormalize, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (triangleGauge_nonneg z) (norm_nonneg z)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

private theorem continuous_triangleRadialNormalize : Continuous triangleRadialNormalize := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    have h : triangleRadialNormalize 0 = 0 := by simp [triangleRadialNormalize]
    change Tendsto triangleRadialNormalize (𝓝 0) (𝓝 (triangleRadialNormalize 0))
    rw [h, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_triangleRadialNormalize, triangleGauge_zero] using
      (continuous_triangleGauge.continuousAt (x := (0 : ℂ))).tendsto
  · exact ((continuous_triangleGauge.continuousAt (x := z)).div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hz)).smul continuous_id.continuousAt

private theorem triangleRadialNormalize_injective : Injective triangleRadialNormalize := by
  have hInv (z : ℂ) :
      (‖triangleRadialNormalize z‖ / triangleGauge (triangleRadialNormalize z)) • triangleRadialNormalize z = z := by
    by_cases hz : z = 0
    · simp [hz, triangleRadialNormalize]
    · let r := triangleGauge z / ‖z‖
      have hr : 0 < r := div_pos (triangleGauge_pos hz) (norm_pos_iff.mpr hz)
      change (‖r • z‖ / triangleGauge (r • z)) • (r • z) = z
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, triangleGauge_smul r hr.le,
        mul_div_mul_left _ _ hr.ne', smul_smul, div_mul_div_comm,
        mul_comm ‖z‖ (triangleGauge z), div_self (mul_ne_zero (triangleGauge_pos hz).ne'
          (norm_ne_zero_iff.mpr hz)), one_smul]
  exact (show LeftInverse (fun z => (‖z‖ / triangleGauge z) • z) triangleRadialNormalize from hInv).injective

private theorem exists_triangleRadialNormalize_eq (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ∃ p : PeriodTriangle, triangleRadialNormalize (triangleCenter p) = w := by
  let r := ‖w‖ / triangleGauge w
  have hr : 0 ≤ r := div_nonneg (norm_nonneg _) (triangleGauge_nonneg _)
  have hG : triangleGauge (r • w) = ‖w‖ := by
    rw [triangleGauge_smul r hr]
    by_cases h : w = 0
    · simp [r, h]
    · exact div_mul_cancel₀ _ (triangleGauge_pos h).ne'
  obtain ⟨p, hp⟩ := exists_triangleCenter_eq (r • w) (hG.trans_le hw)
  refine ⟨p, ?_⟩
  rw [hp]
  by_cases hn : w = 0
  · simp [hn, triangleRadialNormalize]
  · have hr₀ : 0 < r := div_pos (norm_pos_iff.mpr hn) (triangleGauge_pos hn)
    rw [triangleRadialNormalize, hG, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, smul_smul,
      div_mul_eq_mul_div, mul_comm ‖w‖ r, div_self (mul_ne_zero hr₀.ne' (norm_ne_zero_iff.mpr hn)), one_smul]

/-- Barycentric coordinates followed by radial normalization identify
the closed triangle with the disk. -/
def periodTriangleHomeomorphDisk : PeriodTriangle ≃ₜ closedBall (0 : ℂ) 1 := by
  let f (p : PeriodTriangle) : closedBall (0 : ℂ) 1 :=
    ⟨triangleRadialNormalize (triangleCenter p), mem_closedBall_zero_iff.mpr (by
      rw [norm_triangleRadialNormalize]
      exact triangleGauge_center_le_one p)⟩
  have hInj : Injective f := fun p q h => triangleCenter_injective
    (triangleRadialNormalize_injective (congrArg Subtype.val h))
  have hSurj : Surjective f := by
    intro z
    obtain ⟨p, hp⟩ := exists_triangleRadialNormalize_eq z.val (mem_closedBall_zero_iff.mp z.property)
    exact ⟨p, Subtype.ext hp⟩
  have hCont : Continuous f :=
    (continuous_triangleRadialNormalize.comp continuous_triangleCenter).subtype_mk _
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hInj, hSurj⟩) hCont

/-- Radial normalization carries the triangle edges exactly to the circle. -/
theorem norm_periodTriangleHomeomorphDisk_eq_one_iff (p : PeriodTriangle) :
    ‖(periodTriangleHomeomorphDisk p).val‖ = 1 ↔ p.OnBoundary := by
  change ‖triangleRadialNormalize (triangleCenter p)‖ = 1 ↔ _
  rw [norm_triangleRadialNormalize, triangleGauge_center_eq_one_iff]

private theorem triangleRadialNormalize_rotate (p : PeriodTriangle) :
    triangleRadialNormalize (triangleCenter p.rotate) =
      thirdRoot * triangleRadialNormalize (triangleCenter p) := by
  have hG : triangleGauge (triangleCenter p.rotate) = triangleGauge (triangleCenter p) := by
    simp only [triangleGauge_center, PeriodTriangle.rotate_zero, PeriodTriangle.rotate_one, PeriodTriangle.rotate_two]
    ac_rfl
  have hn : ‖triangleCenter p.rotate‖ = ‖triangleCenter p‖ := by
    rw [triangleCenter_rotate, norm_mul, norm_thirdRoot, one_mul]
  rw [triangleRadialNormalize, triangleRadialNormalize, hG, hn, triangleCenter_rotate,
    Complex.real_smul, Complex.real_smul]
  ring

private theorem triangleRadialNormalize_reflect (p : PeriodTriangle) :
    triangleRadialNormalize (triangleCenter p.reflect) =
      conj (triangleRadialNormalize (triangleCenter p)) := by
  have hG : triangleGauge (triangleCenter p.reflect) = triangleGauge (triangleCenter p) := by
    simp only [triangleGauge_center, PeriodTriangle.reflect_zero, PeriodTriangle.reflect_one, PeriodTriangle.reflect_two]
    rw [max_comm (1 - 3 * p.val 2) (1 - 3 * p.val 0)]
  have hn : ‖triangleCenter p.reflect‖ = ‖triangleCenter p‖ := by
    rw [triangleCenter_reflect, Complex.norm_conj]
  rw [triangleRadialNormalize, triangleRadialNormalize, hG, hn, triangleCenter_reflect,
    Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

private def complexRadialCube (z : ℂ) : ℂ := z ^ 3 / (‖z‖ : ℂ) ^ 2

@[simp] private theorem complexRadialCube_zero : complexRadialCube 0 = 0 := by simp [complexRadialCube]

@[simp] private theorem norm_complexRadialCube (z : ℂ) : ‖complexRadialCube z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [complexRadialCube, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg z), pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]

private theorem continuous_complexRadialCube : Continuous complexRadialCube := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    change Tendsto complexRadialCube (𝓝 0) (𝓝 (complexRadialCube 0))
    rw [complexRadialCube_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_complexRadialCube, norm_zero] using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto
  · have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    exact ((continuous_id.pow 3).continuousAt (x := z)).div
      (((Complex.continuous_ofReal.comp continuous_norm).pow 2).continuousAt) (pow_ne_zero _ hz')

private theorem complexRadialCube_surjective : Surjective complexRadialCube := by
  intro z
  by_cases hz : z = 0
  · exact ⟨0, complexRadialCube_zero.trans hz.symm⟩
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z * (‖z‖ : ℂ) ^ 2) (n := 3) (by decide)
  have hn : ‖w‖ = ‖z‖ := by
    have he : ‖w‖ ^ 3 = ‖z‖ ^ 3 := by
      have he := congrArg norm hw
      rw [norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg z), ← pow_succ'] at he
      exact he
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 3 ≠ 0)).mp he
  have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  exact ⟨w, by rw [complexRadialCube, hw, hn, mul_div_cancel_right₀ _ (pow_ne_zero _ hz')]⟩

private theorem complexRadialCube_mul_root (z : ℂ) :
    complexRadialCube (thirdRoot * z) = complexRadialCube z := by
  rw [complexRadialCube, complexRadialCube, norm_mul, norm_thirdRoot, one_mul, mul_pow, thirdRoot_cubed, one_mul]

private theorem complexRadialCube_conj (z : ℂ) :
    complexRadialCube (conj z) = conj (complexRadialCube z) := by
  rw [complexRadialCube, complexRadialCube, Complex.norm_conj, map_div₀, map_pow, map_pow, Complex.conj_ofReal]

private theorem complexRadialCube_eq_iff (z w : ℂ) : complexRadialCube z = complexRadialCube w ↔
    z = w ∨ z = thirdRoot * w ∨ z = thirdRoot * (thirdRoot * w) := by
  constructor
  · intro h
    have hn : ‖z‖ = ‖w‖ := (norm_complexRadialCube z).symm.trans
      ((congrArg norm h).trans (norm_complexRadialCube w))
    by_cases hw : w = 0
    · refine Or.inl (hw.symm ▸ norm_eq_zero.mp ?_)
      rw [hn, hw, norm_zero]
    have hn' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
    have he : z ^ 3 = w ^ 3 := by
      have he := congrArg (fun r : ℂ => r * (‖w‖ : ℂ) ^ 2) h
      simpa only [complexRadialCube, hn, div_mul_cancel₀ _ (pow_ne_zero _ hn')] using he
    have hRoot : (z / w) ^ 3 = 1 := by rw [div_pow, he, div_self (pow_ne_zero _ hw)]
    obtain ⟨n, hn, hr⟩ := isPrimitiveRoot_thirdRoot.eq_pow_of_pow_eq_one hRoot
    have hz : z = thirdRoot ^ n * w := ((div_eq_iff_mul_eq hw).mp hr.symm).symm
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn' with rfl | rfl | rfl
    · exact Or.inl (by simpa only [pow_zero, one_mul] using hz)
    · exact Or.inr (Or.inl (by simpa only [pow_one] using hz))
    · exact Or.inr (Or.inr (by simpa only [pow_two, mul_assoc] using hz))
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact complexRadialCube_mul_root w
    · rw [complexRadialCube_mul_root, complexRadialCube_mul_root]

/-- A continuous map from a triangle onto the unit disk whose fibers
are the cyclic permutations of the barycentric coordinates. -/
def triangleDiskFold (p : PeriodTriangle) : ℂ :=
  complexRadialCube (triangleRadialNormalize (triangleCenter p))

theorem continuous_triangleDiskFold : Continuous triangleDiskFold :=
  continuous_complexRadialCube.comp (continuous_triangleRadialNormalize.comp continuous_triangleCenter)

theorem norm_triangleDiskFold_le_one (p : PeriodTriangle) : ‖triangleDiskFold p‖ ≤ 1 := by
  rw [triangleDiskFold, norm_complexRadialCube, norm_triangleRadialNormalize]
  exact triangleGauge_center_le_one p

theorem norm_triangleDiskFold_eq_one_iff (p : PeriodTriangle) : ‖triangleDiskFold p‖ = 1 ↔ p.OnBoundary := by
  rw [triangleDiskFold, norm_complexRadialCube, norm_triangleRadialNormalize, triangleGauge_center_eq_one_iff]

theorem exists_triangleDiskFold_eq (z : ℂ) (hz : ‖z‖ ≤ 1) : ∃ p : PeriodTriangle, triangleDiskFold p = z := by
  obtain ⟨w, hw⟩ := complexRadialCube_surjective z
  have hn := congrArg norm hw
  rw [norm_complexRadialCube] at hn
  obtain ⟨p, hp⟩ := exists_triangleRadialNormalize_eq w (hn.trans_le hz)
  exact ⟨p, by rw [triangleDiskFold, hp, hw]⟩

theorem triangleDiskFold_eq_iff (p q : PeriodTriangle) :
    triangleDiskFold p = triangleDiskFold q ↔ p = q ∨ p = q.rotate ∨ p = q.rotate.rotate := by
  have hInj := triangleRadialNormalize_injective.comp triangleCenter_injective
  rw [triangleDiskFold, triangleDiskFold, complexRadialCube_eq_iff,
    ← triangleRadialNormalize_rotate q, ← triangleRadialNormalize_rotate q.rotate]
  change (triangleRadialNormalize ∘ triangleCenter) p = (triangleRadialNormalize ∘ triangleCenter) q ∨
    (triangleRadialNormalize ∘ triangleCenter) p = (triangleRadialNormalize ∘ triangleCenter) q.rotate ∨
    (triangleRadialNormalize ∘ triangleCenter) p = (triangleRadialNormalize ∘ triangleCenter) q.rotate.rotate ↔ _
  simp only [hInj.eq_iff]

theorem triangleDiskFold_reflect (p : PeriodTriangle) :
    triangleDiskFold p.reflect = conj (triangleDiskFold p) := by
  rw [triangleDiskFold, triangleDiskFold, triangleRadialNormalize_reflect, complexRadialCube_conj]

end

end MinMax.FlatTorus
