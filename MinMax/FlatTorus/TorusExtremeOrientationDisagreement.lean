import MinMax.FlatTorus.RepresentativeRelaxation
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-!
# Mass bounds on the orientation-disagreement set

For finitely many signed copies of one unit vector density, disagreement of
two signs improves the trivial multiplicity bound by two.  A coefficient
supported on that disagreement set can therefore perturb the sum in either
direction without exceeding the original multiplicity bound.  The last
theorem packages the direct extreme-point consequence of the two relaxation
conclusions.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

/-- The set on which a finite family of scalar orientations is not constant. -/
def orientationDisagreementSet {X : Type*} {m : ℕ}
    (s : Fin m → X → ℝ) : Set X :=
  {x | ∃ i j, s i x ≠ s j x}

/-- The orientation-disagreement set of finitely many measurable signs is measurable. -/
theorem measurableSet_orientationDisagreementSet {X : Type*} [MeasurableSpace X] {m : ℕ}
    {s : Fin m → X → ℝ} (hs : ∀ i, Measurable (s i)) :
    MeasurableSet (orientationDisagreementSet s) := by
  classical
  rw [show orientationDisagreementSet s = ⋃ i, ⋃ j, {x | s i x ≠ s j x} by
    ext x
    simp [orientationDisagreementSet]]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (measurableSet_eq_fun (hs i) (hs j)).compl

/-- The absolute value of a sum of `m` signs is at most `m`. -/
theorem abs_sum_sign_le {X : Type*} {m : ℕ} (s : Fin m → X → ℝ)
    (hs : ∀ i x, s i x = 1 ∨ s i x = -1) (x : X) :
    |∑ i : Fin m, s i x| ≤ (m : ℝ) := by
  calc
    |∑ i : Fin m, s i x| ≤ ∑ i : Fin m, |s i x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : Fin m, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hs i x with h | h <;> simp [h]
    _ = (m : ℝ) := by simp

/-- On the disagreement set, a sum of `m` signs has the sharp bound `m - 2`.
The statement remains valid for `m = 1`, because then the disagreement set is empty. -/
theorem abs_sum_sign_le_card_sub_two_of_mem_disagreement {X : Type*} {m : ℕ}
    (s : Fin m → X → ℝ) (hs : ∀ i x, s i x = 1 ∨ s i x = -1)
    {x : X} (hx : x ∈ orientationDisagreementSet s) :
    |∑ i : Fin m, s i x| ≤ (m : ℝ) - 2 := by
  classical
  obtain ⟨i, j, hijSign⟩ := hx
  have hij : i ≠ j := by
    intro h
    exact hijSign (congrArg (fun k => s k x) h)
  have hcancel : s i x + s j x = 0 := by
    rcases hs i x with hi | hi <;> rcases hs j x with hj | hj <;>
      simp_all
  let t := (Finset.univ.erase i).erase j
  have hjmem : j ∈ Finset.univ.erase i := by simp [hij.symm]
  have hsum : (∑ k : Fin m, s k x) = ∑ k ∈ t, s k x := by
    have hiEq := Finset.sum_erase_add Finset.univ (fun k : Fin m => s k x)
      (Finset.mem_univ i)
    have hjEq := Finset.sum_erase_add (Finset.univ.erase i) (fun k : Fin m => s k x) hjmem
    dsimp [t]
    linarith
  rw [hsum]
  calc
    |∑ k ∈ t, s k x| ≤ ∑ k ∈ t, |s k x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _k ∈ t, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      rcases hs k x with h | h <;> simp [h]
    _ = (t.card : ℝ) := by simp
    _ = (m : ℝ) - 2 := by
      have hiCard : (Finset.univ.erase i).card = m - 1 := by
        simp
      have hjCard : t.card = (Finset.univ.erase i).card - 1 := by
        simpa [t] using Finset.card_erase_of_mem hjmem
      have hm2 : 2 ≤ m := Fin.nontrivial_iff_two_le.mp ⟨⟨i, j, hij⟩⟩
      have htCard : t.card = m - 2 := by
        rw [hjCard, hiCard]
        omega
      rw [htCard, Nat.cast_sub hm2]
      norm_num

private theorem ae_abs_sum_sign_add_le {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {m : ℕ} (s : Fin m → X → ℝ)
    (hs : ∀ i x, s i x = 1 ∨ s i x = -1) (c : X → ℝ)
    (hcD : ∀ᵐ x ∂ν, x ∉ orientationDisagreementSet s → c x = 0)
    (hc : ∀ᵐ x ∂ν, |c x| ≤ 1) :
    ∀ᵐ x ∂ν, |(∑ i : Fin m, s i x) + c x| ≤ (m : ℝ) := by
  filter_upwards [hcD, hc] with x hcxD hcx
  by_cases hx : x ∈ orientationDisagreementSet s
  · calc
      |(∑ i : Fin m, s i x) + c x| ≤ |∑ i : Fin m, s i x| + |c x| := abs_add_le _ _
      _ ≤ ((m : ℝ) - 2) + 1 :=
        add_le_add (abs_sum_sign_le_card_sub_two_of_mem_disagreement s hs hx) hcx
      _ ≤ (m : ℝ) := by linarith
  · rw [hcxD hx, add_zero]
    exact abs_sum_sign_le s hs x

private theorem sum_density_eq_density_sum {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {m : ℕ} (U : Fin m → VectorMeasure X Plane)
    (s : Fin m → X → ℝ) (g : X → Plane)
    (hInt : ∀ i, Integrable (fun x => s i x • g x) ν)
    (hU : ∀ i, ν.withDensityᵥ (fun x => s i x • g x) = U i) :
    (∑ i, U i) = ν.withDensityᵥ (fun x => (∑ i, s i x) • g x) := by
  classical
  have hSum (t : Finset (Fin m)) :
      ν.withDensityᵥ (fun x => ∑ i ∈ t, s i x • g x) = ∑ i ∈ t, U i := by
    induction t using Finset.induction_on with
    | empty =>
        change ν.withDensityᵥ (0 : X → Plane) = 0
        exact withDensityᵥ_zero
    | @insert a t ha ih =>
        have hRest : Integrable (fun x => ∑ i ∈ t, s i x • g x) ν :=
          integrable_finsetSum t fun i _ => hInt i
        calc
          ν.withDensityᵥ (fun x => ∑ i ∈ insert a t, s i x • g x) =
              ν.withDensityᵥ (fun x => s a x • g x + ∑ i ∈ t, s i x • g x) := by
                congr 1
                funext x
                rw [Finset.sum_insert ha]
          _ = ν.withDensityᵥ (fun x => s a x • g x) +
              ν.withDensityᵥ (fun x => ∑ i ∈ t, s i x • g x) :=
                withDensityᵥ_add' (hInt a) hRest
          _ = U a + ∑ i ∈ t, U i := by rw [hU a, ih]
          _ = ∑ i ∈ insert a t, U i := by rw [Finset.sum_insert ha]
  calc
    (∑ i, U i) = ν.withDensityᵥ (fun x => ∑ i, s i x • g x) :=
      (hSum Finset.univ).symm
    _ = ν.withDensityᵥ (fun x => (∑ i, s i x) • g x) := by
      congr 1
      funext x
      rw [Finset.sum_smul]

/-- Adding a unit-bounded density supported on the orientation-disagreement
set preserves the multiplicity variation bound. -/
theorem variation_sum_density_add_perturbation_le
    {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {m : ℕ} (U : Fin m → VectorMeasure X Plane) (s : Fin m → X → ℝ)
    (hsM : ∀ i, Measurable (s i))
    (hs : ∀ i x, s i x = 1 ∨ s i x = -1)
    (g : X → Plane) (hg : AEStronglyMeasurable g ν) (hgN : ∀ x, ‖g x‖ = 1)
    (hU : ∀ i, ν.withDensityᵥ (fun x => s i x • g x) = U i)
    (c : X → ℝ) (hcM : Measurable c)
    (hcD : ∀ᵐ x ∂ν, x ∉ orientationDisagreementSet s → c x = 0)
    (hc : ∀ᵐ x ∂ν, |c x| ≤ 1) :
    ((∑ i, U i) + ν.withDensityᵥ (fun x => c x • g x)).variation ≤
      (m : ENNReal) • ν := by
  classical
  have hSignInt (i : Fin m) : Integrable (fun x => s i x • g x) ν := by
    apply Integrable.of_bound ((hsM i).aestronglyMeasurable.smul hg) 1
    filter_upwards with x
    change ‖s i x • g x‖ ≤ 1
    rcases hs i x with hi | hi <;> simp [hi, hgN x]
  have hPertInt : Integrable (fun x => c x • g x) ν := by
    apply Integrable.of_bound (hcM.aestronglyMeasurable.smul hg) 1
    filter_upwards [hc] with x hcx
    change ‖c x • g x‖ ≤ 1
    simpa only [norm_smul, Real.norm_eq_abs, hgN x, mul_one] using hcx
  have hSumInt : Integrable (fun x => (∑ i : Fin m, s i x) • g x) ν := by
    have h := integrable_finsetSum Finset.univ fun i _ => hSignInt i
    simpa only [Finset.sum_smul] using h
  have hSumM : Measurable (fun x => ∑ i : Fin m, s i x) := by
    simpa using Finset.measurable_sum Finset.univ fun i _ => hsM i
  have hCoeffM : Measurable (fun x => (∑ i : Fin m, s i x) + c x) := hSumM.add hcM
  have hBound := ae_abs_sum_sign_add_le s hs c hcD hc
  have hCoeffInt : Integrable (fun x => ((∑ i : Fin m, s i x) + c x) • g x) ν := by
    apply Integrable.of_bound (hCoeffM.aestronglyMeasurable.smul hg) m
    filter_upwards [hBound] with x hx
    change ‖((∑ i : Fin m, s i x) + c x) • g x‖ ≤ (m : ℝ)
    simpa only [norm_smul, Real.norm_eq_abs, hgN x, mul_one] using hx
  have hDensity :
      (∑ i, U i) + ν.withDensityᵥ (fun x => c x • g x) =
        ν.withDensityᵥ (fun x => ((∑ i : Fin m, s i x) + c x) • g x) := by
    rw [sum_density_eq_density_sum U s g hSignInt hU]
    symm
    calc
      ν.withDensityᵥ (fun x => ((∑ i : Fin m, s i x) + c x) • g x) =
          ν.withDensityᵥ (fun x => (∑ i : Fin m, s i x) • g x + c x • g x) := by
            congr 1
            funext x
            rw [add_smul]
      _ = ν.withDensityᵥ (fun x => (∑ i : Fin m, s i x) • g x) +
          ν.withDensityᵥ (fun x => c x • g x) := withDensityᵥ_add' hSumInt hPertInt
  rw [hDensity, Measure.variation_withDensityᵥ hCoeffInt]
  calc
    ν.withDensity (fun x => ‖((∑ i : Fin m, s i x) + c x) • g x‖ₑ) ≤
        ν.withDensity (fun _ => (m : ENNReal)) := by
      apply withDensity_mono
      filter_upwards [hBound] with x hx
      rw [← ofReal_norm]
      rw [← ENNReal.ofReal_natCast m]
      apply ENNReal.ofReal_mono
      simpa only [norm_smul, Real.norm_eq_abs, hgN x, mul_one] using hx
    _ = (m : ENNReal) • ν := withDensity_const _

/-- Subtracting a unit-bounded density supported on the orientation-disagreement
set preserves the multiplicity variation bound. -/
theorem variation_sum_density_sub_perturbation_le
    {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {m : ℕ} (U : Fin m → VectorMeasure X Plane) (s : Fin m → X → ℝ)
    (hsM : ∀ i, Measurable (s i))
    (hs : ∀ i x, s i x = 1 ∨ s i x = -1)
    (g : X → Plane) (hg : AEStronglyMeasurable g ν) (hgN : ∀ x, ‖g x‖ = 1)
    (hU : ∀ i, ν.withDensityᵥ (fun x => s i x • g x) = U i)
    (c : X → ℝ) (hcM : Measurable c)
    (hcD : ∀ᵐ x ∂ν, x ∉ orientationDisagreementSet s → c x = 0)
    (hc : ∀ᵐ x ∂ν, |c x| ≤ 1) :
    ((∑ i, U i) - ν.withDensityᵥ (fun x => c x • g x)).variation ≤
      (m : ENNReal) • ν := by
  have hcNegD : ∀ᵐ x ∂ν, x ∉ orientationDisagreementSet s → -c x = 0 :=
    hcD.mono fun x hx hxd => by rw [hx hxd, neg_zero]
  have hcNeg : ∀ᵐ x ∂ν, |-c x| ≤ 1 := hc.mono fun _ hx => by simpa using hx
  simpa only [Pi.neg_apply, neg_smul, withDensityᵥ_neg', sub_eq_add_neg] using
    variation_sum_density_add_perturbation_le U s hsM hs g hg hgN hU
      (-c) hcM.neg hcNegD hcNeg

/-- If all summands have the same extreme half-label, two relaxation conclusions
for opposite perturbations force the perturbing total vector to vanish. -/
theorem homology_eq_zero_of_same_extreme_halfLabel_perturbations
    {C : Type*} [AddCommGroup C] (H : C →+ Plane) (P : Set Plane) {z : Plane}
    (hz : z ∈ P.extremePoints ℝ) {m : ℕ} (hm : 0 < m)
    (U : Fin m → C) (T : C) (hU : ∀ i, H (U i) = (2 : ℝ) • z)
    (hPos : (2 * (m : ℝ))⁻¹ • H ((∑ i, U i) + T) ∈ P)
    (hNeg : (2 * (m : ℝ))⁻¹ • H ((∑ i, U i) - T) ∈ P) :
    H T = 0 := by
  have hSum : H (∑ i, U i) = (2 * (m : ℝ)) • z := by
    rw [map_sum]
    calc
      (∑ i, H (U i)) = ∑ _i : Fin m, (2 : ℝ) • z := by
        apply Finset.sum_congr rfl
        intro i _
        exact hU i
      _ = (2 * (m : ℝ)) • z := by
        rw [Finset.sum_const]
        simp only [Finset.card_univ, Fintype.card_fin]
        module
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hScale : (2 * (m : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) hmR
  have hPosEq :
      (2 * (m : ℝ))⁻¹ • H ((∑ i, U i) + T) =
        z + (2 * (m : ℝ))⁻¹ • H T := by
    rw [map_add, hSum, smul_add, inv_smul_smul₀ hScale]
  have hNegEq :
      (2 * (m : ℝ))⁻¹ • H ((∑ i, U i) - T) =
        z - (2 * (m : ℝ))⁻¹ • H T := by
    rw [map_sub, hSum, smul_sub, inv_smul_smul₀ hScale]
  exact homology_eq_zero_of_extreme_perturbations P hz hm
    (hPosEq ▸ hPos) (hNegEq ▸ hNeg)

end MinMax.FlatTorus
