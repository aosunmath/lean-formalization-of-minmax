import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import MinMax.FlatTorus.QuotientMetricAreaSingleSheet

/-! # Countable assembly of quotient filling actions -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal

variable {basis : LatticeBasis}

private noncomputable def torusDensityCurrentActionHom (f π ρ : LipschitzTest (Torus basis)) :
    Lp ℝ 1 (latticeArea basis) →+ ℝ where
  toFun u := torusDensityCurrentAction u f π ρ
  map_zero' := torusDensityCurrentAction_zero f π ρ
  map_add' u v := torusDensityCurrentAction_add u v f π ρ

private theorem continuous_torusDensityCurrentAction
    (f π ρ : LipschitzTest (Torus basis)) :
    Continuous (torusDensityCurrentActionHom f π ρ) := by
  let F : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  let K := (π.lipschitzConstant : ℝ) * ρ.lipschitzConstant
  apply AddMonoidHomClass.continuous_of_bound _ (K * ‖F‖)
  intro u
  have hInt : (∫ q, |u q * f q| ∂latticeArea basis) ≤ ‖F‖ * ‖u‖ := by
    have hNorm : ‖u‖ = ∫ q, ‖u q‖ ∂latticeArea basis :=
      lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable u)
    rw [hNorm, ← integral_const_mul]
    have hu := L1.integrable_coeFn u
    have hAbs : Integrable (fun q => |u q * f q|) (latticeArea basis) :=
      (hu.mul_bdd F.continuous.aestronglyMeasurable
        (Eventually.of_forall F.norm_coe_le_norm)).abs
    apply integral_mono_ae hAbs (hu.norm.const_mul ‖F‖)
    filter_upwards [] with q
    calc
      |u q * f q| = |f q| * ‖u q‖ := by rw [abs_mul, Real.norm_eq_abs, mul_comm]
      _ ≤ ‖F‖ * ‖u q‖ := mul_le_mul_of_nonneg_right
        (by
          change |F q| ≤ ‖F‖
          simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm q) (norm_nonneg _)
  change |torusDensityCurrentAction u f π ρ| ≤ _
  exact (abs_torusDensityCurrentAction_le u f π ρ).trans
    ((mul_le_mul_of_nonneg_left hInt (by positivity : 0 ≤ K)).trans_eq
      (mul_assoc K ‖F‖ ‖u‖).symm)

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

/-- Summable integer densities supported on pairwise disjoint torus pieces
assemble to one integer filling, with the sum of the component masses and
the sum of their projected actions on each quotient test triple. -/
theorem exists_quotientMetricAreaAction_of_disjoint_densities {ι : Type*} [Countable ι]
    (D : ι → Set (Torus basis)) (hDis : Pairwise (Disjoint on D))
    (u : ι → Lp ℝ 1 (latticeArea basis))
    (hSupport : ∀ n, ∀ᵐ q ∂latticeArea basis, q ∉ D n → u n q = 0)
    (hInteger : ∀ n, ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u n q = k)
    (hFinite : (∑' n, ‖u n‖ₑ) < ∞) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ v : torusIntegerAreaDensities basis, ‖v.val‖ₑ = ∑' n, ‖u n‖ₑ ∧
      ∀ (f π ρ : LipschitzTest (TorusOrbit G basis)),
        HasSum (fun n => A.quotientMetricAreaAction (u n) f π ρ)
          (A.quotientMetricAreaAction v.val f π ρ) := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let μ := latticeArea basis
  let v := ∑' n, u n
  have hv : (v : Torus basis → ℝ) =ᵐ[μ] fun q => ∑' n, u n q :=
    Lp.coeFn_tsum hFinite.ne
  have hRead : ∀ᵐ q ∂μ, (∀ n, q ∈ D n → v q = u n q) ∧
      (q ∉ ⋃ n, D n → (v q : ℝ) = 0) := by
    filter_upwards [hv, ae_all_iff.mpr hSupport] with q hq hOff
    refine ⟨fun n hn => ?_, fun h => ?_⟩
    · rw [hq, tsum_eq_single n]
      exact fun m hmn => hOff m (fun hm => disjoint_left.mp (hDis hmn) hm hn)
    · rw [hq]
      have hZero (n : ι) : u n q = 0 := hOff n (fun hn => h (mem_iUnion.mpr ⟨n, hn⟩))
      simp only [hZero, tsum_zero]
  have hInt : ∀ᵐ q ∂μ, ∃ k : ℤ, v q = k := by
    filter_upwards [hRead, ae_all_iff.mpr hInteger] with q hq hI
    by_cases hMem : q ∈ ⋃ n, D n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hMem
      exact (hq.1 n hn).symm ▸ hI n
    · exact ⟨0, by simp [hq.2 hMem]⟩
  have hNorm : ∀ᵐ q ∂μ, ‖v q‖ₑ = ∑' n, ‖u n q‖ₑ := by
    filter_upwards [hRead, ae_all_iff.mpr hSupport] with q hq hOff
    by_cases hMem : q ∈ ⋃ n, D n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hMem
      rw [hq.1 n hn, tsum_eq_single n]
      intro m hmn
      rw [hOff m (fun hm => disjoint_left.mp (hDis hmn) hm hn), enorm_zero]
    · have hZero (n : ι) : u n q = 0 := hOff n (fun hn => hMem (mem_iUnion.mpr ⟨n, hn⟩))
      simp only [hq.2 hMem, hZero, enorm_zero, tsum_zero]
  refine ⟨⟨v, hInt⟩, ?_, ?_⟩
  · change ‖v‖ₑ = _
    simp_rw [Lp.enorm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
    rw [lintegral_congr_ae hNorm, lintegral_tsum (fun n => (Lp.aestronglyMeasurable (u n)).enorm)]
  · intro f π ρ
    let q := torusOrbitProjection G basis
    let hq := A.lipschitzWith_orbitProjection
    let F := f.comp q hq
    let P := π.comp q hq
    let R := ρ.comp q hq
    exact ((Summable.of_enorm hFinite.ne).hasSum.map (torusDensityCurrentActionHom F P R)
      (continuous_torusDensityCurrentAction F P R))

end AffineTorusAction

end MinMax.FlatTorus
