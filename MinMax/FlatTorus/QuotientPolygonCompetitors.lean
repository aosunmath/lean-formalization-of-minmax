import MinMax.FlatTorus.QuotientFourier
import Mathlib.GroupTheory.OrderOfElement

/-! # Admissible invariant lattice polygons at every index -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Metric Set
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem coe_lattice_nsmul (n : ℕ) (z : lattice basis) :
    ((n • z : lattice basis) : Plane) = n • (z : Plane) :=
  map_nsmul (lattice basis).subtype n z

private theorem torusPhase_nsmul_frequency (n : ℕ) (z : lattice basis) (x : Torus basis) :
    torusPhase basis (n • z) x = n • torusPhase basis z x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    rw [torusPhase_coe, torusPhase_coe, ← AddCircle.coe_nsmul]
    simp only [coe_lattice_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, detInBasis_smul_left, smul_eq_mul]

omit [Finite G] in
/-- The lattice frequency action preserves Euclidean length. -/
theorem norm_frequency_smul (g : G) (z : lattice basis) :
    letI := A.frequencyMulAction
    ‖(↑(g • z) : Plane)‖ = ‖(z : Plane)‖ := by
  change ‖LinearMap.det (A.linear g).toLinearEquiv.toLinearMap • A.linear g (z : Plane)‖ = _
  rw [norm_smul, (A.linear g).norm_map]
  rcases det_isometry_eq_one_or_neg_one (A.linear g) with h | h <;> simp [h]

/-- Multiplying a lattice frequency by the group order kills its
stabilizer phase. -/
theorem compatible_card_nsmul (z : lattice basis) :
    letI := A.frequencyMulAction
    A.frequencyPhase.Compatible (Nat.card G • z) := by
  let _ := A.frequencyMulAction
  intro g hg
  let B : Plane →ₗ[ℝ] Plane :=
    LinearMap.det (A.linear g).toLinearEquiv.toLinearMap • (A.linear g).toLinearEquiv.toLinearMap
  have hFix : g • z = z := by
    apply Subtype.ext
    change B (z : Plane) = (z : Plane)
    have h := congrArg (fun w : lattice basis => (w : Plane)) hg
    change B ((Nat.card G • z : lattice basis) : Plane) = ((Nat.card G • z : lattice basis) : Plane) at h
    simp only [coe_lattice_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, map_smul] at h
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne') h
  have hPow (n : ℕ) : A.frequencyPhase.phase (g^n) z = n • A.frequencyPhase.phase g z := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, A.frequencyPhase.phase_mul, hFix, ih, succ_nsmul]
  have hZero : Nat.card G • A.frequencyPhase.phase g z = 0 := by
    rw [← hPow, pow_card_eq_one', FrequencyPhase.phase_one]
  change torusPhase basis (Nat.card G • z) (A.translation g⁻¹) = 0
  rwa [torusPhase_nsmul_frequency]

/-- At every index there is an invariant polygon with sufficiently many
compatible frequency orbits. Its generators may be taken from a
centered lattice ball. -/
theorem exists_quotientPolygonWidth_competitor (p : ℕ) :
    letI := A.frequencyMulAction
    ∃ P : InvariantPolygon G basis, p + 1 ≤ P.orbitCount A.frequencyPhase := by
  classical
  let _ := A.frequencyMulAction
  let β : Module.Basis (Fin 2) ℤ (lattice basis) := basis.restrictScalars ℤ
  let z := β 0
  let m := Nat.card G
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hz : 0 < ‖(z : Plane)‖ := norm_pos_iff.mpr (fun h => (β.ne_zero 0) (Subtype.ext h))
  let r (n : ℕ) : lattice basis := m • (n • z)
  have hr (n : ℕ) : ‖(r n : Plane)‖ = (m : ℝ) * ((n : ℝ) * ‖(z : Plane)‖) := by
    simp only [r, coe_lattice_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  let S := {w : lattice basis | (w : Plane) ∈ closedBall (0 : Plane) ‖(r p : Plane)‖}
  have hs : S.Finite := finite_lattice_inter basis isBounded_closedBall
  let P : LatticePolygon basis :=
    ⟨hs.toFinset, ⟨0, by simp [S, Metric.mem_closedBall]⟩, fun {w} hw => by
      simpa only [Set.Finite.mem_toFinset, S, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
        Submodule.coe_neg, norm_neg] using hw⟩
  have hP (g : G) {w : lattice basis} (hw : w ∈ P.generators) : g • w ∈ P.generators := by
    change g • w ∈ hs.toFinset
    rw [hs.mem_toFinset]
    simp only [S, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, A.norm_frequency_smul]
    have hw' : w ∈ hs.toFinset := hw
    rw [hs.mem_toFinset] at hw'
    simpa only [S, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] using hw'
  let Q : InvariantPolygon G basis :=
    ⟨P, fun g {w} hw => by
      let φ : Plane →ᵃ[ℝ] Plane :=
        ⟨fun x => LinearMap.det (A.linear g).toLinearEquiv.toLinearMap • A.linear g x,
          LinearMap.det (A.linear g).toLinearEquiv.toLinearMap • (A.linear g).toLinearEquiv.toLinearMap,
          by intro x y; simp [smul_add]⟩
      have hφ (x : lattice basis) : φ (x : Plane) = (↑(g • x) : Plane) := rfl
      change (↑(g • w) : Plane) ∈ convexHull ℝ (Subtype.val '' (P.generators : Set (lattice basis)))
      have hImage : φ '' (Subtype.val '' (P.generators : Set (lattice basis))) ⊆
          Subtype.val '' (P.generators : Set (lattice basis)) := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨g • x, hP g hx, (hφ x).symm⟩
      rw [← hφ w]
      apply convexHull_mono hImage
      rw [← φ.image_convexHull]
      exact ⟨(w : Plane), hw, rfl⟩⟩
  let C := A.frequencyPhase.compatibleFrequencies Q.frequencies
  let _ : Finite C := Finite.of_injective (fun w : C => (⟨w.val, w.property.1⟩ : Q.frequencies))
    (fun _ _ h => Subtype.ext (congrArg (fun w : Q.frequencies => (w.val : lattice basis)) h))
  have hMem (i : Fin (p + 1)) : r i.val ∈ P.generators := by
    rw [show P.generators = hs.toFinset from rfl, hs.mem_toFinset]
    simp only [S, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, hr]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hz.le) hm.le
  let φ (i : Fin (p + 1)) : MulAction.orbitRel.Quotient G C :=
    Quotient.mk'' ⟨r i.val, P.mem_carrier_of_mem_generators (hMem i), A.compatible_card_nsmul _⟩
  have hInj : Injective φ := by
    intro i j h
    obtain ⟨g, hg⟩ := Quotient.exact' h
    have hNorm := congrArg (fun w : C => ‖(w.val : Plane)‖) hg
    change ‖(↑(g • r j.val) : Plane)‖ = ‖(r i.val : Plane)‖ at hNorm
    rw [A.norm_frequency_smul, hr, hr] at hNorm
    apply Fin.ext
    have hEq := mul_left_cancel₀ hm.ne' hNorm
    have hEq' := mul_right_cancel₀ hz.ne' hEq
    exact_mod_cast hEq'.symm
  refine ⟨Q, ?_⟩
  change p + 1 ≤ Nat.card (MulAction.orbitRel.Quotient G C)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective φ hInj

/-- The normalized quotient polygon minimum is attained at each index. -/
theorem exists_quotientPolygonWidth_compatible_minimizer_at_index [Fintype G] (p : ℕ) :
    letI := A.frequencyMulAction
    ∃ P : InvariantPolygon G basis, p + 1 ≤ P.orbitCount A.frequencyPhase ∧
      (∀ z ∈ P.polygon.generators, A.frequencyPhase.Compatible z) ∧
      quotientPolygonWidth A.frequencyPhase p = P.quotientCost :=
  A.exists_quotientPolygonWidth_compatible_minimizer p (A.exists_quotientPolygonWidth_competitor p)

end MinMax.FlatTorus.AffineTorusAction
