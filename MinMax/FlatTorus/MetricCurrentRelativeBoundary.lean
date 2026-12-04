import MinMax.FlatTorus.MetricCurrentFiniteSums

/-! # Boundary tests for a metric current supported on a relative set -/

namespace MinMax.MetricCurrent

open Filter Metric Set Topology
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A metric current whose coefficient tests vanish away from its support
has boundary zero on scalar tests that vanish on the same relative set. -/
theorem MetricOneCurrent.boundary_eq_zero_on_relative_test
    (T : MetricOneCurrent X) (S : Set X)
    (hT : ∀ f : LipschitzTest X, (∀ x ∈ S, f x = 0) → ∀ π, T.action f π = 0)
    (π : LipschitzTest X) (hπ : ∀ x ∈ S, π x = 0) :
    T.action (LipschitzTest.const 1) π = 0 := by
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hShift (c : ℝ) : LipschitzWith π.lipschitzConstant (fun x => π x + c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using π.lipschitzWith.dist_le_mul x y
  let π₀ (n : ℕ) : LipschitzTest X :=
    ⟨fun x => max (π x - ε n) 0 + min (π x + ε n) 0,
      π.lipschitzConstant + π.lipschitzConstant,
      (by simpa only [sub_eq_add_neg] using
        ((hShift (-ε n)).max_const 0).add ((hShift (ε n)).min_const 0))⟩
  have hPiNear (n : ℕ) (x : X) : dist (π₀ n x) (π x) ≤ ε n := by
    change |max (π x - ε n) 0 + min (π x + ε n) 0 - π x| ≤ ε n
    rcases le_or_gt (ε n) (π x) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right (by linarith [hε n])]
      rw [show π x - ε n + 0 - π x = -ε n by ring, abs_neg, abs_of_pos (hε n)]
    · rcases le_or_gt (π x) (-ε n) with h' | h'
      · rw [max_eq_right (by linarith [hε n]), min_eq_left (by linarith)]
        rw [show 0 + (π x + ε n) - π x = ε n by ring, abs_of_pos (hε n)]
      · rw [max_eq_right (sub_nonpos.mpr h.le), min_eq_right (by linarith)]
        have hh : |π x| ≤ ε n := abs_le.mpr ⟨h'.le, h.le⟩
        simpa only [add_zero, zero_sub, abs_neg] using hh
  have hPoint (x : X) : Tendsto (fun n => π₀ n x) atTop (𝓝 (π x)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => hPiNear n x) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hLim := T.coordinate_continuous (LipschitzTest.const 1) π₀ π
    (π.lipschitzConstant + π.lipschitzConstant) (fun _ => le_rfl) hPoint
  have hZero (n : ℕ) : T.action (LipschitzTest.const 1) (π₀ n) = 0 := by
    let U : Set X := {x | |π x| < ε n}
    have hU : IsOpen U := isOpen_lt π.lipschitzWith.continuous.abs continuous_const
    let r := ε n / 2
    have hr : 0 < r := half_pos (hε n)
    let absTest : LipschitzTest X := ⟨fun x => |π x|, π.lipschitzConstant, by
      have he : ((norm : ℝ → ℝ) ∘ π.toFun) = fun x => |π x| := by
        funext x
        exact Real.norm_eq_abs _
      rw [← he]
      simpa only [one_mul] using (lipschitzWith_one_norm (E := ℝ)).comp π.lipschitzWith⟩
    let scaled := absTest.smul r⁻¹
    let far : LipschitzTest X :=
      ⟨fun x => min (|π x| / r) 1, Real.nnabs r⁻¹ * π.lipschitzConstant, by
        change LipschitzWith scaled.lipschitzConstant (fun x => min (|π x| / r) 1)
        have he : (fun x => min (|π x| / r) 1) = fun x => min (scaled x) 1 := by
          funext x
          change min (|π x| / r) 1 = min (r⁻¹ * |π x|) 1
          rw [div_eq_mul_inv, mul_comm _ (r⁻¹)]
        rw [he]
        exact scaled.lipschitzWith.min_const 1⟩
    let near := (LipschitzTest.const (X := X) 1).add (far.smul (-1))
    have hNear : T.action near (π₀ n) = 0 := by
      apply T.locality near (π₀ n) 0 U hU
      · intro x hx
        have hx' : |π x| < ε n := hx
        have hπx := abs_lt.mp hx'
        change max (π x - ε n) 0 + min (π x + ε n) 0 = 0
        rw [max_eq_right (by linarith), min_eq_right (by linarith), add_zero]
      · intro x hx
        by_contra hNot
        have hεx : ε n ≤ |π x| := not_lt.mp hNot
        have hFar : 1 ≤ |π x| / r :=
          (le_div_iff₀ hr).mpr (by dsimp [r]; linarith [hε n])
        apply hx
        change 1 + -1 * min (|π x| / r) 1 = 0
        rw [min_eq_right hFar]
        norm_num
    have hFar : T.action far (π₀ n) = 0 := hT far (fun x hx => by
      change min (|π x| / r) 1 = 0
      simp [hπ x hx]) _
    dsimp [near] at hNear
    rw [T.add_left, T.smul_left, hFar, mul_zero, add_zero] at hNear
    exact hNear
  exact (by simpa only [hZero, tendsto_const_nhds_iff] using hLim :
    0 = T.action (LipschitzTest.const 1) π).symm

end MinMax.MetricCurrent
