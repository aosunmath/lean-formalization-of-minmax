import MinMax.FlatTorus.AffineDensityRepresentatives
import MinMax.FlatTorus.AffineInessentialCarriers
import MinMax.VolumeSpectrum.FiberCocycle
import MinMax.FlatTorus.TorusDensityStrata
import Mathlib.Tactic.Module

/-!
# Affine shifts of fixed-label representatives

A sign corrects the affine pushforward so that it keeps the winding
label. The canonical real cocycle then gains the frequency eigenvalue.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis} {G : Type*} [Group G] (A : AffineTorusAction G basis)

noncomputable def signedPushVectorMeasure (g : G) (s : ℝ) :
    VectorMeasure (Torus basis) Plane →ₗ[ℝ] VectorMeasure (Torus basis) Plane :=
  (s * LinearMap.det (A.linear g).toLinearMap) • A.pushVectorMeasure g

theorem signedPushVectorMeasure_eq (g : G) (s : ℝ) (U : VectorMeasure (Torus basis) Plane) :
    A.signedPushVectorMeasure g s U =
      (s * LinearMap.det (A.linear g).toLinearMap) • A.pushVectorMeasure g U := rfl

private theorem sign_mul_affine_det (g : G) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    s * LinearMap.det (A.linear g).toLinearMap = 1 ∨
      s * LinearMap.det (A.linear g).toLinearMap = -1 := by
  rcases hs with h | h <;> rcases det_isometry_eq_one_or_neg_one (A.linear g) with hd | hd <;> simp [h, hd]

private theorem real_neg_one_smul_vectorMeasure (U : VectorMeasure (Torus basis) Plane) :
    (-1 : ℝ) • U = -U := by
  apply VectorMeasure.ext
  intro a _
  simp only [smul_apply, neg_apply, neg_one_smul ℝ]

/-- A signed affine pushforward preserves the reference parity and the
mass-attaining condition. -/
theorem isTorusDensityRepresentative_signedPushVectorMeasure (g : G) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ᵐ x ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ x) = f.val x)
    {U : VectorMeasure (Torus basis) Plane} {m : ℝ}
    (hU : IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) f) m) :
    IsTorusDensityRepresentative (A.signedPushVectorMeasure g s U)
      (IndicatorFilling.project (latticeArea basis) f) m := by
  have hPush := A.isTorusDensityRepresentative_pushVectorMeasure g f hf hU
  rw [A.signedPushVectorMeasure_eq]
  rcases A.sign_mul_affine_det g hs with h | h
  · simpa only [h, one_smul] using hPush
  · simpa only [h, real_neg_one_smul_vectorMeasure] using hPush.neg

/-- The sign in the affine shift keeps the original winding label. -/
theorem signedPushVectorMeasure_univ_of_frequency_eigenvalue
    (g : G) (s : ℝ) (hs : s = 1 ∨ s = -1) (z : lattice basis)
    (hEig : A.linear g (frequencyDirection basis (z : Plane)) = s • frequencyDirection basis (z : Plane))
    (U : VectorMeasure (Torus basis) Plane) (hU : U univ = (2 : ℝ) • (z : Plane)) :
    A.signedPushVectorMeasure g s U univ = (2 : ℝ) • (z : Plane) := by
  let ε := s * LinearMap.det (A.linear g).toLinearMap
  have hε : ε * ε = 1 := by
    rcases A.sign_mul_affine_det g hs with h | h <;> simp [ε, h]
  rw [A.signedPushVectorMeasure_eq, smul_apply, A.pushVectorMeasure_univ, hU,
    map_smul, A.linear_primal_direction_of_frequency_eigenvalue g (z : Plane) s hEig]
  change ε • ((2 : ℝ) • (ε • (z : Plane))) = _
  calc
    _ = (2 : ℝ) • (ε • (ε • (z : Plane))) := smul_comm ε (2 : ℝ) _
    _ = _ := by rw [smul_smul ε ε, hε, one_smul]

theorem iterate_signedPushVectorMeasure (g : G) (s : ℝ) (n : ℕ) (U : VectorMeasure (Torus basis) Plane) :
    (A.signedPushVectorMeasure g s)^[n] U =
      (s * LinearMap.det (A.linear g).toLinearMap)^n • A.pushVectorMeasure (g^n) U := by
  let ε := s * LinearMap.det (A.linear g).toLinearMap
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, A.signedPushVectorMeasure_eq,
        ← A.pushVectorMeasure_mul, ← pow_succ', smul_smul]
      rw [pow_succ (s * LinearMap.det (A.linear g).toLinearMap) n]

/-- Doubling a period of the affine element gives a period of its signed
shift on representatives. -/
theorem iterate_signedPushVectorMeasure_period
    (g : G) (s : ℝ) (hs : s = 1 ∨ s = -1) (n : ℕ) (hn : g^n = 1)
    (U : VectorMeasure (Torus basis) Plane) :
    (A.signedPushVectorMeasure g s)^[2 * n] U = U := by
  have hg : g^(2 * n) = 1 := by rw [Nat.mul_comm, pow_mul, hn, one_pow]
  have hε : (s * LinearMap.det (A.linear g).toLinearMap)^2 = 1 := by
    rcases A.sign_mul_affine_det g hs with h | h <;> simp [h]
  rw [A.iterate_signedPushVectorMeasure, hg, A.pushVectorMeasure_one, pow_mul, hε, one_pow, one_smul]

/-- A real canonical area cocycle changes by the frequency eigenvalue
under a fiberwise signed affine shift. -/
theorem cocycle_signedPushVectorMeasure
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : C(Y, X))
    (c : C(FiberPair p, ℝ)) (hc : FiberPair.IsCocycle p c)
    (U : Y → VectorMeasure (Torus basis) Plane)
    (g : G) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (T : Y → Y) (hT : ∀ y, p (T y) = p y)
    (hTU : ∀ y, U (T y) = A.signedPushVectorMeasure g s (U y))
    (hPair : ∀ y : FiberPair p, ∃ H : Set (Torus basis), MeasurableSet H ∧
      (μH[1] : Measure (Torus basis)) H < ∞ ∧ MeasuredArcInessential H ∧
      ∃ D : SupportedLoopFamily H, D.Represents ((1 / 2 : ℝ) • (U y.val.1 - U y.val.2)))
    (hArea : ∀ y : FiberPair p, ∀ {H : Set (Torus basis)} (_ : MeasurableSet H)
      (hL : (μH[1] : Measure (Torus basis)) H < ∞) (hI : MeasuredArcInessential H)
      (hD : ∃ D : SupportedLoopFamily H, D.Represents ((1 / 2 : ℝ) • (U y.val.1 - U y.val.2))),
      c y = canonicalLoopFamilyArea hL hI.arcInessential hD) :
    ∀ u v (huv : p u = p v),
      c (FiberPair.ofEq p (T u) (T v) ((hT u).trans (huv.trans (hT v).symm))) =
        s * c (FiberPair.ofEq p u v huv) := by
  let δ := LinearMap.det (A.linear g).toLinearMap
  let ε := s * δ
  let Q (y : FiberPair p) := (1 / 2 : ℝ) • (U y.val.1 - U y.val.2)
  have hTransport (y y' : FiberPair p) (hQ : Q y' = A.pushVectorMeasure g (Q y)) :
      c y' = δ * c y := by
    obtain ⟨H, hHM, hL, hI, hD⟩ := hPair y
    obtain ⟨hL', hI', hD', hC'⟩ := A.exists_canonicalLoopFamilyArea_pushVectorMeasure g hL hI hD
    let H' := (A.smulHomeomorph g) '' H
    have hM' : MeasurableSet H' := (A.smulHomeomorph g).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hHM
    have hAt {R : VectorMeasure (Torus basis) Plane} (hR : R = A.pushVectorMeasure g (Q y))
        (hRep : ∃ D : SupportedLoopFamily H', D.Represents R) :
        canonicalLoopFamilyArea hL' hI'.arcInessential hRep = δ * c y := by
      subst R
      rw [hArea y hHM hL hI hD]
      exact hC'
    let hRep : ∃ D : SupportedLoopFamily H', D.Represents (Q y') := hQ.symm ▸ hD'
    rw [hArea y' hM' hL' hI' hRep]
    exact hAt hQ hRep
  intro u v huv
  let y := FiberPair.ofEq p u v huv
  let z := FiberPair.ofEq p v u huv.symm
  let y' := FiberPair.ofEq p (T u) (T v) ((hT u).trans (huv.trans (hT v).symm))
  have hTrans : Q y' = ε • A.pushVectorMeasure g (Q y) := by
    change (1 / 2 : ℝ) • (U (T u) - U (T v)) =
      ε • A.pushVectorMeasure g ((1 / 2 : ℝ) • (U u - U v))
    rw [hTU, hTU, A.signedPushVectorMeasure_eq, A.signedPushVectorMeasure_eq, map_smul, map_sub]
    apply VectorMeasure.ext
    intro a _
    simp only [smul_apply, sub_apply, ε]
    module
  rcases A.sign_mul_affine_det g hs with h | h
  · have hε : ε = 1 := h
    rw [hε, one_smul] at hTrans
    have hS : δ = s := by
      change s * δ = 1 at h
      rcases hs with hs | hs <;> rw [hs] at h ⊢ <;> linarith
    exact hS ▸ hTransport y y' hTrans
  · have hε : ε = -1 := h
    rw [hε, real_neg_one_smul_vectorMeasure] at hTrans
    have hz : Q z = -Q y := by
      change (1 / 2 : ℝ) • (U v - U u) = -((1 / 2 : ℝ) • (U u - U v))
      apply VectorMeasure.ext
      intro a _
      simp only [smul_apply, sub_apply, neg_apply, ← smul_neg, neg_sub]
    have hQ : Q y' = A.pushVectorMeasure g (Q z) := by rw [hz, map_neg, hTrans]
    have hS : -δ = s := by
      change s * δ = -1 at h
      rcases hs with hs | hs <;> rw [hs] at h ⊢ <;> linarith
    change c y' = s * c y
    rw [hTransport z y' hQ, FiberPair.IsCocycle.swap p hc u v huv]
    change δ * -c y = s * c y
    rw [mul_neg, ← neg_mul, hS]

end MinMax.FlatTorus.AffineTorusAction
