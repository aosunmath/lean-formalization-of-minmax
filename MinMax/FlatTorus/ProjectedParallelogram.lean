import MinMax.FlatTorus.FourierCurrent
import MinMax.FlatTorus.AffineFourier
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The projected parallelogram between parallel reference loops

Integrate over the two-parameter map `(r,u) ↦ r • t + u • z` in the
covering plane. Its lateral sides cancel after projection because `z`
is a lattice vector. Its remaining boundary is the difference of the
translated and original reference loops.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped Interval InnerProductSpace

variable {basis : LatticeBasis}

private noncomputable abbrev unitIntervalVolume : Measure ℝ := volume.restrict (Ioc 0 1)

/-- A continuous scalar function is integrable over the unit square. -/
theorem integrable_unitSquare_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f (unitIntervalVolume.prod unitIntervalVolume) := by
  rw [unitIntervalVolume, Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Stokes' formula on the unit square, for a form with components `P, Q`
and continuous cross derivatives `dP, dQ`. -/
theorem rectangle_stokes {P Q dP dQ : ℝ × ℝ → ℝ}
    (hcP : Continuous dP) (hcQ : Continuous dQ)
    (hP : ∀ r u : ℝ, HasDerivAt (fun s : ℝ => P (r, s)) (dP (r, u)) u)
    (hQ : ∀ r u : ℝ, HasDerivAt (fun s : ℝ => Q (s, u)) (dQ (r, u)) r) :
    (∫ r in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, dQ (r, u) - dP (r, u)) =
      (∫ u in (0 : ℝ)..1, Q (1, u) - Q (0, u)) -
        ∫ r in (0 : ℝ)..1, P (r, 1) - P (r, 0) := by
  let μ := unitIntervalVolume
  have hQ' (u : ℝ) :
      (∫ r in (0 : ℝ)..1, dQ (r, u)) = Q (1, u) - Q (0, u) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hQ r u)
      ((hcQ.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have hP' (r : ℝ) :
      (∫ u in (0 : ℝ)..1, dP (r, u)) = P (r, 1) - P (r, 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hP r u)
      ((hcP.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have hQa : Integrable dQ (μ.prod μ) := integrable_unitSquare_of_continuous hcQ
  have hPa : Integrable dP (μ.prod μ) := integrable_unitSquare_of_continuous hcP
  simp_rw [← hQ', ← hP', intervalIntegral.integral_of_le zero_le_one]
  change (∫ r, ∫ u, (dQ - dP) (r, u) ∂μ ∂μ) =
    (∫ u, ∫ r, dQ (r, u) ∂μ ∂μ) - ∫ r, ∫ u, dP (r, u) ∂μ ∂μ
  rw [← integral_prod _ (hQa.sub hPa)]
  change (∫ p, dQ p - dP p ∂μ.prod μ) = _
  rw [integral_sub hQa hPa, integral_prod_symm _ hQa, integral_prod _ hPa]

/-- The determinant giving the signed area of the ordered spanning vectors. -/
noncomputable def parallelogramDet (t z : Plane) : ℝ := t 0 * z 1 - t 1 * z 0

/-- The alternating part of a plane-valued bilinear argument scales by its determinant. -/
theorem alternating_apply_eq_det (D : Plane →L[ℝ] Plane →L[ℝ] ℝ) (t z : Plane) :
    D t z - D z t = parallelogramDet t z *
      (D (coordinateVector 0) (coordinateVector 1) - D (coordinateVector 1) (coordinateVector 0)) := by
  have hcoords (v : Plane) : v 0 • coordinateVector 0 + v 1 • coordinateVector 1 = v := by
    ext i
    fin_cases i <;> simp [coordinateVector]
  let a := coordinateVector 0
  let b := coordinateVector 1
  have h (v w : Plane) : D v w =
      v 0 * (w 0 * D a a + w 1 * D a b) + v 1 * (w 0 * D b a + w 1 * D b b) := by
    calc
      D v w = D (v 0 • a + v 1 • b) (w 0 • a + w 1 • b) := by rw [hcoords v, hcoords w]
      _ = _ := by simp [map_add, map_smul, smul_eq_mul]; ring
  rw [h t z, h z t, parallelogramDet]
  change _ = _ * (D a b - D b a)
  ring

/-- Evaluation of the projected parallelogram on a scalar coefficient
of a two-form. -/
noncomputable def projectedParallelogramEval (t z : Plane) (ψ : C(Torus basis, ℝ)) : ℝ :=
  ∫ r in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
    parallelogramDet t z * ψ (((r • t + u • z : Plane) : Torus basis))

/-- Evaluation of the translated reference loop on a continuous one-form. -/
noncomputable def translatedReferenceLoopEval (t z : Plane) (ω : ContinuousOneForm basis) : ℝ :=
  ∫ u in (0 : ℝ)..1, ω (((t + u • z : Plane) : Torus basis)) z

theorem projectedParallelogramEval_one (t z : Plane) :
    projectedParallelogramEval (basis := basis) t z 1 = parallelogramDet t z := by
  simp [projectedParallelogramEval]

/-- The signed area has the opposite sign of the manuscript's
counterclockwise frequency pairing, expressed in lattice coordinates. -/
theorem projectedParallelogramEval_one_eq_neg_lattice_phase (t z : Plane) :
    projectedParallelogramEval (basis := basis) t z 1 =
      -signedLatticeArea basis * detInBasis basis z t := by
  rw [projectedParallelogramEval_one, parallelogramDet]
  have h := euclideanDet_eq_basisDet_mul basis z t
  change z 0 * t 1 - z 1 * t 0 = signedLatticeArea basis * detInBasis basis z t at h
  rw [neg_mul, ← h]
  ring

/-- Stokes' formula for a projected parallelogram spanned by a translation
and a lattice vector. Its sides parallel to the translation cancel. -/
theorem projectedParallelogramEval_exteriorDerivative (t : Plane) (z : lattice basis)
    (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun x : Plane => ω (x : Torus basis))) :
    projectedParallelogramEval t (z : Plane)
      ⟨exteriorDerivativeCoefficient ω, LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩ =
        translatedReferenceLoopEval t (z : Plane) ω - translatedReferenceLoopEval 0 (z : Plane) ω := by
  let q (p : ℝ × ℝ) : Torus basis := ((p.1 • t + p.2 • (z : Plane) : Plane) : Torus basis)
  have hq : Continuous q := QuotientAddGroup.continuous_mk.comp
    ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
  let P (p : ℝ × ℝ) := ω (q p) t
  let Q (p : ℝ × ℝ) := ω (q p) (z : Plane)
  let dP (p : ℝ × ℝ) := testDerivative ω (q p) (z : Plane) t
  let dQ (p : ℝ × ℝ) := testDerivative ω (q p) t (z : Plane)
  have hdP : Continuous dP := (((continuous_testDerivative hω).comp hq).clm_apply
    continuous_const).clm_apply continuous_const
  have hdQ : Continuous dQ := (((continuous_testDerivative hω).comp hq).clm_apply
    continuous_const).clm_apply continuous_const
  have hP (r u : ℝ) : HasDerivAt (fun s : ℝ => P (r, s)) (dP (r, u)) u := by
    have hline : HasDerivAt (fun s : ℝ => r • t + s • (z : Plane)) (z : Plane) u := by
      simpa only [one_smul, id_eq] using (((hasDerivAt_id u).smul_const (z : Plane)).const_add (r • t))
    exact (((ContinuousLinearMap.apply ℝ ℝ t).hasFDerivAt.comp _
      (hasFDerivAt_testDerivative hω _)).comp_hasDerivAt u hline)
  have hQ (r u : ℝ) : HasDerivAt (fun s : ℝ => Q (s, u)) (dQ (r, u)) r := by
    have hline : HasDerivAt (fun s : ℝ => s • t + u • (z : Plane)) t r := by
      simpa only [one_smul, id_eq] using (((hasDerivAt_id r).smul_const t).add_const (u • (z : Plane)))
    exact (((ContinuousLinearMap.apply ℝ ℝ (z : Plane)).hasFDerivAt.comp _
      (hasFDerivAt_testDerivative hω _)).comp_hasDerivAt r hline)
  have hDet (r u : ℝ) : parallelogramDet t (z : Plane) * exteriorDerivativeCoefficient ω (q (r, u)) =
      dQ (r, u) - dP (r, u) :=
    (alternating_apply_eq_det (testDerivative ω (q (r, u))) t (z : Plane)).symm
  have hz : ((z : Plane) : Torus basis) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr z.property
  have hperiodic (r : ℝ) : P (r, 1) - P (r, 0) = 0 := by
    have h : q (r, 1) = q (r, 0) := by
      change (((r • t + (1 : ℝ) • (z : Plane) : Plane)) : Torus basis) =
        (((r • t + (0 : ℝ) • (z : Plane) : Plane)) : Torus basis)
      simp only [one_smul, zero_smul, add_zero, QuotientAddGroup.mk_add, hz]
    change ω (q (r, 1)) t - ω (q (r, 0)) t = 0
    rw [h, sub_self]
  change (∫ r in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
    parallelogramDet t (z : Plane) * exteriorDerivativeCoefficient ω (q (r, u))) = _
  simp_rw [hDet]
  rw [rectangle_stokes hdP hdQ hP hQ]
  simp only [hperiodic, intervalIntegral.integral_zero, sub_zero, translatedReferenceLoopEval]
  have hTop (r : ℝ) : Continuous (fun u : ℝ => Q (r, u)) := by
    exact (ω.continuous.comp (hq.comp (continuous_const.prodMk continuous_id))).clm_apply continuous_const
  rw [intervalIntegral.integral_sub ((hTop 1).intervalIntegrable _ _) ((hTop 0).intervalIntegrable _ _)]
  simp only [Q, q, one_smul, zero_smul]

/-- Negating a lattice direction traverses the same translated reference
loop with the opposite orientation. -/
theorem translatedReferenceLoopEval_neg (t : Plane) (z : lattice basis) (ω : ContinuousOneForm basis) :
    translatedReferenceLoopEval t (-(z : Plane)) ω = -translatedReferenceLoopEval t (z : Plane) ω := by
  have hz : ((z : Plane) : Torus basis) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr z.property
  have hpt (u : ℝ) :
      ((t + u • -(z : Plane) : Plane) : Torus basis) =
        ((t + (1 - u) • (z : Plane) : Plane) : Torus basis) := by
    rw [smul_neg, ← sub_eq_add_neg, sub_smul, one_smul, ← add_sub_assoc,
      QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, hz, add_zero]
  simp only [translatedReferenceLoopEval, hpt, map_neg, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left (f := fun u : ℝ =>
    ω (((t + u • (z : Plane) : Plane) : Torus basis)) (z : Plane)) 1, sub_self, sub_zero]

namespace AffineTorusAction

variable {G : Type*} [Group G] (A : AffineTorusAction G basis)

/-- The affine pushforward of the straight reference loop, evaluated on a
continuous one-form in the global torus trivialization. -/
noncomputable def affineReferenceLoopEval (g : G) (z : Plane) (ω : ContinuousOneForm basis) : ℝ := by
  let _ := A.torusMulAction
  exact ∫ u in (0 : ℝ)..1, ω (g • (((u • z : Plane) : Torus basis))) (A.linear g z)

private theorem affineReferenceLoopEval_eq_translated (g : G) {t : Plane}
    (ht : (t : Torus basis) = A.translation g) (z : Plane) (ω : ContinuousOneForm basis) :
    A.affineReferenceLoopEval g z ω = translatedReferenceLoopEval t (A.linear g z) ω := by
  let _ := A.torusMulAction
  have h (u : ℝ) : g • (((u • z : Plane) : Torus basis)) =
      (((t + u • A.linear g z : Plane) : Torus basis)) := by
    change A.linearTorus g (u • z : Plane) + A.translation g = _
    rw [linearTorus, mapTorus_coe, ← ht, map_smul, QuotientAddGroup.mk_add, add_comm]
    rfl
  simp only [affineReferenceLoopEval, translatedReferenceLoopEval, h]

/-- When the linear part sends the reference lattice vector to itself or
its negative, the projected parallelogram bounds the signed affine image
minus the original reference loop. -/
theorem projectedParallelogramEval_exteriorDerivative_of_affine (g : G) {t : Plane}
    (ht : (t : Torus basis) = A.translation g) (z : lattice basis) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hL : A.linear g (z : Plane) = ε • (z : Plane))
    (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun x : Plane => ω (x : Torus basis))) :
    projectedParallelogramEval t (z : Plane)
      ⟨exteriorDerivativeCoefficient ω, LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩ =
        ε * A.affineReferenceLoopEval g (z : Plane) ω - translatedReferenceLoopEval 0 (z : Plane) ω := by
  rw [projectedParallelogramEval_exteriorDerivative t z ω hω, A.affineReferenceLoopEval_eq_translated g ht, hL]
  rcases hε with rfl | rfl
  · rw [one_smul, one_mul]
  · rw [neg_smul, one_smul, translatedReferenceLoopEval_neg, neg_one_mul, neg_neg]

end AffineTorusAction

end MinMax.FlatTorus
