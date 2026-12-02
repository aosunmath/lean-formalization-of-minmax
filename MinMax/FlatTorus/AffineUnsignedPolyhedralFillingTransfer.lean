import MinMax.FlatTorus.AffinePolyhedralFillingTransfer

/-! # Unsigned orbit sums for polyhedral fillings modulo two -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Transport the coefficients of a filling without orienting the target. -/
noncomputable def pushUnsignedPolyhedralFilling (g : G) :
    torusPolyhedralDensities basis →+ torusPolyhedralDensities basis where
  toFun v := ⟨A.transportDensity g 1 v.val, A.transportDensity_one_mem_polyhedral g v.property⟩
  map_zero' := by
    apply Subtype.ext
    simp [transportDensity]
  map_add' v w := by
    apply Subtype.ext
    change A.transportDensity g 1 (v.val + w.val) =
      A.transportDensity g 1 v.val + A.transportDensity g 1 w.val
    simp only [transportDensity, map_add, smul_add]

theorem pushUnsignedPolyhedralFilling_mul (g h : G) (v : torusPolyhedralDensities basis) :
    A.pushUnsignedPolyhedralFilling (g * h) v =
      A.pushUnsignedPolyhedralFilling g (A.pushUnsignedPolyhedralFilling h v) := by
  let _ := A.torusMulAction
  apply Subtype.ext
  change A.transportDensity (g * h) 1 v.val = A.transportDensity g 1 (A.transportDensity h 1 v.val)
  apply Lp.ext
  have hComp := (A.measurePreserving_flatArea_torusMulAction g⁻¹).quasiMeasurePreserving.ae
    (A.ae_transportDensity h 1 v.val)
  filter_upwards [A.ae_transportDensity (g * h) 1 v.val,
    A.ae_transportDensity g 1 (A.transportDensity h 1 v.val), hComp] with q hL hR hC
  change (A.transportDensity h 1 v.val) (A.smulHomeomorph g⁻¹ q) =
    1 * v.val (A.smulHomeomorph h⁻¹ (A.smulHomeomorph g⁻¹ q)) at hC
  rw [hL, hR, hC, one_mul, one_mul, one_mul, mul_inv_rev]
  congr 1
  change (h⁻¹ * g⁻¹) • q = h⁻¹ • (g⁻¹ • q)
  exact mul_smul _ _ _

variable [Fintype G]

/-- The unsigned orbit sum of a polyhedral filling is itself polyhedral. -/
noncomputable def orbitUnsignedPolyhedralFilling (v : torusPolyhedralDensities basis) :
    torusPolyhedralDensities basis :=
  ∑ g : G, A.pushUnsignedPolyhedralFilling g v

theorem pushUnsignedPolyhedralFilling_orbitUnsignedPolyhedralFilling (g : G)
    (v : torusPolyhedralDensities basis) :
    A.pushUnsignedPolyhedralFilling g (A.orbitUnsignedPolyhedralFilling v) =
      A.orbitUnsignedPolyhedralFilling v := by
  simp only [orbitUnsignedPolyhedralFilling, map_sum, ← A.pushUnsignedPolyhedralFilling_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h : G => A.pushUnsignedPolyhedralFilling h v)

/-- Signed and unsigned orbit sums have the same boundary modulo two. -/
theorem modTwoBoundary_orbitUnsignedPolyhedralFilling (v : torusPolyhedralDensities basis) :
    torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis (A.orbitUnsignedPolyhedralFilling v)) =
      torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis (A.orbitPolyhedralFillingLift v)) := by
  let F := (torusPolyhedralOneChainModTwo basis).comp (torusPolyhedralBoundary basis)
  change F (A.orbitUnsignedPolyhedralFilling v) = F (A.orbitPolyhedralFillingLift v)
  simp only [orbitUnsignedPolyhedralFilling, orbitPolyhedralFillingLift, map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rcases det_isometry_eq_one_or_neg_one (A.linear g) with hg | hg
  · congr 1
    apply Subtype.ext
    change A.transportDensity g 1 v.val = A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) v.val
    rw [hg]
  · have hNeg : A.pushPolyhedralFilling g v = -A.pushUnsignedPolyhedralFilling g v := by
      apply Subtype.ext
      change A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) v.val = -A.transportDensity g 1 v.val
      rw [hg]
      simp [transportDensity]
    rw [hNeg, map_neg]
    let x := F (A.pushUnsignedPolyhedralFilling g v)
    change x = -x
    calc
      x = -x + (x + x) := by abel
      _ = -x := by rw [add_self_torusPolyhedralOneChainsModTwo, add_zero]

private theorem norm_eq_integral_of_ae_nonneg (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, 0 ≤ u q) : ‖u‖ = ∫ q, u q ∂latticeArea basis := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae (hu.mono fun _ h => Real.norm_of_nonneg h)

/-- Unsigned orbit transfer multiplies the area of a nonnegative filling
by the group order. -/
theorem norm_orbitUnsignedPolyhedralFilling_eq_card_mul (v : torusPolyhedralDensities basis)
    (hv : ∀ᵐ q ∂latticeArea basis, 0 ≤ v.val q) :
    ‖(A.orbitUnsignedPolyhedralFilling v).val‖ = (Fintype.card G : ℝ) * ‖v.val‖ := by
  let U (g : G) := (A.pushUnsignedPolyhedralFilling g v).val
  have hU (g : G) : ∀ᵐ q ∂latticeArea basis, 0 ≤ U g q := by
    let m := (A.measurePreserving_flatArea_torusMulAction g⁻¹).quasiMeasurePreserving
    filter_upwards [A.ae_transportDensity g 1 v.val, m.ae hv] with q h hV
    change 0 ≤ (A.transportDensity g 1 v.val) q
    rwa [h, one_mul]
  have hSum : (A.orbitUnsignedPolyhedralFilling v).val = ∑ g : G, U g :=
    map_sum (torusPolyhedralDensities basis).subtype _ _
  have hAe := Lp.coeFn_finsetSum Finset.univ U
  have hNonneg : ∀ᵐ q ∂latticeArea basis, 0 ≤ (∑ g : G, U g) q := by
    filter_upwards [hAe, ae_all_iff.mpr hU] with x hx h
    rw [hx, Finset.sum_apply]
    exact Finset.sum_nonneg (fun g _ => h g)
  rw [hSum, norm_eq_integral_of_ae_nonneg _ hNonneg, integral_congr_ae hAe]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum]
  · have hNorm (g : G) : ‖U g‖ = ‖v.val‖ := by
      change ‖A.transportDensity g 1 v.val‖ = ‖v.val‖
      rw [transportDensity, one_smul]
      exact (Lp.compMeasurePreservingₗᵢ ℝ (A.smulHomeomorph g⁻¹)
        (A.measurePreserving_flatArea_torusMulAction g⁻¹)).norm_map v.val
    have hEvery (g : G) : (∫ q, U g q ∂latticeArea basis) = ‖v.val‖ :=
      (norm_eq_integral_of_ae_nonneg _ (hU g)).symm.trans (hNorm g)
    simp only [hEvery, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro g _
    exact L1.integrable_coeFn _

end MinMax.FlatTorus.AffineTorusAction
