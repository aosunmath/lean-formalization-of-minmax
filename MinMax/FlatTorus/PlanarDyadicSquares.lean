import MinMax.FlatTorus.PlanarLinearStrips

/-!
# Dyadic subdivision of a planar square

Half-open squares give an exactly disjoint partition. Their open
counterparts determine the same area densities.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set

/-- An axis-aligned half-open square with the given lower corner and side. -/
def planarDyadicSquare (o : Plane) (r : ℝ) : Set Plane :=
  {p | ∀ i : Fin 2, p i ∈ Ico (o i) (o i + r)}

/-- The lower corner of the child selected by one bit on each axis. -/
noncomputable def planarDyadicChildOrigin (o : Plane) (r : ℝ) (j : Fin 2 → Bool) : Plane :=
  WithLp.toLp 2 (fun i => o i + if j i then r / 2 else 0)

theorem planarDyadicChildOrigin_apply (o : Plane) (r : ℝ) (j : Fin 2 → Bool) (i : Fin 2) :
    planarDyadicChildOrigin o r j i = o i + if j i then r / 2 else 0 := rfl

theorem measurableSet_planarDyadicSquare (o : Plane) (r : ℝ) :
    MeasurableSet (planarDyadicSquare o r) := by
  have hSet : planarDyadicSquare o r = ⋂ i : Fin 2,
      (fun p : Plane => p i) ⁻¹' Ico (o i) (o i + r) := by
    ext p
    simp only [planarDyadicSquare, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [hSet]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ).continuous.measurable

theorem card_planarDyadicChildren : Fintype.card (Fin 2 → Bool) = 4 := by
  norm_num [Fintype.card_fun]

/-- The four dyadic child squares have union exactly equal to the parent. -/
theorem iUnion_planarDyadicChildren (o : Plane) {r : ℝ} (hr : 0 ≤ r) :
    (⋃ j : Fin 2 → Bool, planarDyadicSquare (planarDyadicChildOrigin o r j) (r / 2)) =
      planarDyadicSquare o r := by
  classical
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩ i
    have h := hj i
    change o i ≤ p i ∧ p i < o i + r
    cases hj' : j i <;>
      simp only [mem_Ico, planarDyadicChildOrigin_apply, hj', Bool.false_eq_true,
        ite_false, ite_true, add_zero] at h <;>
      exact ⟨by linarith only [h.1, hr], by linarith only [h.2, hr]⟩
  · intro hp
    let j (i : Fin 2) : Bool := decide (o i + r / 2 ≤ p i)
    refine ⟨j, fun i => ?_⟩
    have h := hp i
    change o i ≤ p i ∧ p i < o i + r at h
    by_cases hi : o i + r / 2 ≤ p i
    · have hj : j i = true := decide_eq_true hi
      simp only [mem_Ico, planarDyadicChildOrigin_apply, hj, ite_true]
      exact ⟨hi, by linarith only [h.2]⟩
    · have hj : j i = false := decide_eq_false_iff_not.mpr hi
      simp only [mem_Ico, planarDyadicChildOrigin_apply, hj, Bool.false_eq_true, ite_false, add_zero]
      exact ⟨h.1, lt_of_not_ge hi⟩

/-- Distinct children have disjoint half-open squares. -/
theorem disjoint_planarDyadicChildren (o : Plane) (r : ℝ) {j k : Fin 2 → Bool} (hjk : j ≠ k) :
    Disjoint (planarDyadicSquare (planarDyadicChildOrigin o r j) (r / 2))
      (planarDyadicSquare (planarDyadicChildOrigin o r k) (r / 2)) := by
  apply disjoint_left.mpr
  intro p hp hq
  apply hjk
  funext i
  by_contra h
  have h₁ := hp i
  have h₂ := hq i
  cases hj : j i <;> cases hk : k i <;> simp [hj, hk, planarDyadicChildOrigin_apply, mem_Ico] at h h₁ h₂
  all_goals linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Removing the lower edges from a half-open square changes no area. -/
theorem ae_mem_planarDyadicSquare_iff_open (o : Plane) (r : ℝ) :
    ∀ᵐ p ∂(volume : Measure Plane), p ∈ planarDyadicSquare o r ↔
      ∀ i : Fin 2, p i ∈ Ioo (o i) (o i + r) := by
  have hFace (i : Fin 2) : ∀ᵐ p ∂(volume : Measure Plane), p i ≠ o i := by
    let ξ : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    have hξ : ξ ≠ 0 := by
      intro hz
      have h := DFunLike.congr_fun hz (coordinateVector i)
      simp [ξ, PiLp.proj_apply, coordinateVector] at h
    apply ae_iff.mpr
    simp only [ne_eq, not_not]
    exact volume_planar_linearLevel_eq_zero ξ hξ (o i)
  have hFaces : ∀ᵐ p ∂(volume : Measure Plane), ∀ i : Fin 2, p i ≠ o i :=
    ae_all_iff.mpr hFace
  filter_upwards [hFaces] with p hP
  constructor
  · intro hp i
    exact ⟨lt_of_le_of_ne (hp i).1 (Ne.symm (hP i)), (hp i).2⟩
  · intro hp i
    exact ⟨(hp i).1.le, (hp i).2⟩

/-- The parent corner is within twice the side length of every point. -/
theorem planarDyadicSquare_subset_closedBall (o : Plane) (r : ℝ) :
    planarDyadicSquare o r ⊆ closedBall o (2 * r) := by
  intro p hp
  have hDiff (i : Fin 2) : |p i - o i| ≤ r := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hp i).1)]
    linarith only [(hp i).2]
  have hEq : p - o = (p 0 - o 0) • coordinateVector 0 + (p 1 - o 1) • coordinateVector 1 := by
    ext i
    fin_cases i <;> simp [coordinateVector, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply]
  have hUnit (i : Fin 2) : ‖coordinateVector i‖ = 1 := by simp [coordinateVector, PiLp.norm_single]
  rw [mem_closedBall, dist_eq_norm, hEq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hUnit, hUnit, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (add_le_add (hDiff 0) (hDiff 1)).trans_eq (two_mul r).symm

end MinMax.FlatTorus
