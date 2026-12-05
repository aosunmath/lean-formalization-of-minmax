import MinMax.FlatTorus.QuotientGeodesicSegments

/-!
# Hausdorff-null sets under finite torus orbit projections

The inverse image of a Hausdorff-length-null set under a finite isometric
orbit projection is again Hausdorff-length-null.  The proof works directly
with Hausdorff covers and therefore includes every stabilizer stratum.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

private theorem exists_hausdorffOne_cover_of_measure_zero
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : Set X) (hS : (μH[1] : Measure X) S = 0)
    {r ε : ℝ≥0∞} (hr : 0 < r) (hε : 0 < ε) :
    ∃ t : ℕ → Set X,
      S ⊆ ⋃ n, t n ∧
      (∀ n, ediam (t n) ≤ r) ∧
      (∑' n, ediam (t n)) < ε := by
  rw [Measure.hausdorffMeasure_apply] at hS
  have hInf :
      (⨅ (t : ℕ → Set X) (_ : S ⊆ ⋃ n, t n)
        (_ : ∀ n, ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (1 : ℝ)) = 0 := by
    exact (iSup₂_eq_bot.mp hS) r hr
  have hLt :
      (⨅ (t : ℕ → Set X) (_ : S ⊆ ⋃ n, t n)
        (_ : ∀ n, ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (1 : ℝ)) < ε := by
    rw [hInf]
    exact hε
  simp only [iInf_lt_iff] at hLt
  obtain ⟨t, hCover, hDiam, hSum⟩ := hLt
  have hTerm (n : ℕ) :
      (⨆ _ : (t n).Nonempty, ediam (t n) ^ (1 : ℝ)) = ediam (t n) := by
    by_cases h : (t n).Nonempty
    · simp [h]
    · have ht : t n = ∅ := not_nonempty_iff_eq_empty.mp h
      rw [ht]
      simp
  refine ⟨t, hCover, hDiam, ?_⟩
  simpa only [hTerm] using hSum

private def orbitLiftCoverPiece (c : Torus basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Set (TorusOrbit G basis) → G → Set (Torus basis) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact fun U g => {x | torusOrbitProjection G basis x ∈ U ∧
      dist (torusOrbitProjection G basis c) (torusOrbitProjection G basis x) =
        dist c (g • x)}

private theorem preimage_subset_iUnion_orbitLiftCoverPiece
    (c : Torus basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ U : Set (TorusOrbit G basis),
      torusOrbitProjection G basis ⁻¹' U ⊆
        ⋃ g : G, A.orbitLiftCoverPiece c U g := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro U x hx
  obtain ⟨g, hg⟩ := exists_orbitRepresentativeDist_eq G (Torus basis) c x
  refine mem_iUnion.mpr ⟨g, hx, ?_⟩
  change orbitRepresentativeDist G (Torus basis) c x = dist c (g • x)
  exact hg

private theorem ediam_orbitLiftCoverPiece_le
    (c : Torus basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (U : Set (TorusOrbit G basis)) (g : G),
      torusOrbitProjection G basis c ∈ U →
      ediam (A.orbitLiftCoverPiece c U g) ≤ 2 * ediam U := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro U g hc
  have hUtop : ediam U ≠ ∞ := by
    exact Metric.isBounded_iff_ediam_ne_top.mp Metric.isBounded_of_compactSpace
  apply Metric.ediam_le
  intro x hx y hy
  have hqxE : edist (torusOrbitProjection G basis c)
      (torusOrbitProjection G basis x) ≤ ediam U :=
    Metric.edist_le_ediam_of_mem hc hx.1
  have hqyE : edist (torusOrbitProjection G basis c)
      (torusOrbitProjection G basis y) ≤ ediam U :=
    Metric.edist_le_ediam_of_mem hc hy.1
  have hqx : dist (torusOrbitProjection G basis c)
      (torusOrbitProjection G basis x) ≤ (ediam U).toReal := by
    rw [edist_dist] at hqxE
    simpa only [ENNReal.toReal_ofReal (dist_nonneg)] using
      (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hUtop).2 hqxE
  have hqy : dist (torusOrbitProjection G basis c)
      (torusOrbitProjection G basis y) ≤ (ediam U).toReal := by
    rw [edist_dist] at hqyE
    simpa only [ENNReal.toReal_ofReal (dist_nonneg)] using
      (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hUtop).2 hqyE
  have hxy : dist x y ≤ 2 * (ediam U).toReal := by
    calc
      dist x y = dist (g • x) (g • y) := (A.isometry_smul g).dist_eq x y |>.symm
      _ ≤ dist (g • x) c + dist c (g • y) := dist_triangle _ _ _
      _ = dist (torusOrbitProjection G basis c) (torusOrbitProjection G basis x) +
          dist (torusOrbitProjection G basis c) (torusOrbitProjection G basis y) := by
        rw [dist_comm (g • x) c, ← hx.2, ← hy.2]
      _ ≤ (ediam U).toReal + (ediam U).toReal := add_le_add hqx hqy
      _ = 2 * (ediam U).toReal := by ring
  rw [edist_dist]
  calc
    ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal (2 * (ediam U).toReal) :=
      ENNReal.ofReal_le_ofReal hxy
    _ = 2 * ediam U := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hUtop]
      norm_num

private noncomputable def orbitCoverCenter :
    letI := A.torusMulAction
    Set (TorusOrbit G basis) → Torus basis := by
  let _ := A.torusMulAction
  classical
  exact fun U => if h : ∃ q : TorusOrbit G basis, q ∈ U then
      Classical.choose (Quotient.mk''_surjective (Classical.choose h))
    else 0

omit [Finite G] in
private theorem orbitProjection_orbitCoverCenter_mem :
    letI := A.torusMulAction
    ∀ (U : Set (TorusOrbit G basis)),
      (∃ q : TorusOrbit G basis, q ∈ U) →
      torusOrbitProjection G basis (A.orbitCoverCenter U) ∈ U := by
  let _ := A.torusMulAction
  intro U hU
  simp only [orbitCoverCenter, dite_eq_left hU]
  have hProjection :
      torusOrbitProjection G basis
        (Classical.choose (Quotient.mk''_surjective (Classical.choose hU))) =
        Classical.choose hU := by
    change Quotient.mk'' _ = _
    exact Classical.choose_spec (Quotient.mk''_surjective (Classical.choose hU))
  rw [hProjection]
  exact Classical.choose_spec hU

/-- A subset of the finite affine torus quotient with zero one-dimensional
Hausdorff measure has a Hausdorff-length-null full inverse image.  No
regularity or freeness hypothesis is imposed, so the statement includes
mirror and cone strata. -/
theorem hausdorffMeasure_preimage_orbitProjection_eq_zero
    :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (N : Set (TorusOrbit G basis)),
      (μH[1] : Measure (TorusOrbit G basis)) N = 0 →
      (μH[1] : Measure (Torus basis))
        (torusOrbitProjection G basis ⁻¹' N) = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  let _ := Fintype.ofFinite G
  intro N hN
  have hInvPos (n : ℕ) : 0 < (n : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)
  have hCoverExists (n : ℕ) :
      ∃ u : ℕ → Set (TorusOrbit G basis),
        N ⊆ ⋃ k, u k ∧
        (∀ k, ediam (u k) ≤ (n : ℝ≥0∞)⁻¹) ∧
        (∑' k, ediam (u k)) < (n : ℝ≥0∞)⁻¹ :=
    exists_hausdorffOne_cover_of_measure_zero N hN (hInvPos n) (hInvPos n)
  choose u hCover hDiam hSum using hCoverExists
  let c (n k : ℕ) : Torus basis := A.orbitCoverCenter (u n k)
  let t (n : ℕ) (i : G × ℕ) : Set (Torus basis) :=
    A.orbitLiftCoverPiece (c n i.2) (u n i.2) i.1
  have htDiam (n : ℕ) (i : G × ℕ) :
      ediam (t n i) ≤ 2 * (n : ℝ≥0∞)⁻¹ := by
    by_cases hU : (u n i.2).Nonempty
    · calc
        ediam (t n i) ≤ 2 * ediam (u n i.2) :=
          A.ediam_orbitLiftCoverPiece_le (c n i.2) (u n i.2) i.1
            (A.orbitProjection_orbitCoverCenter_mem (u n i.2) hU)
        _ ≤ 2 * (n : ℝ≥0∞)⁻¹ :=
          mul_le_mul_of_nonneg_left (hDiam n i.2) bot_le
    · have hEmpty : t n i = ∅ := by
        ext x
        simp only [t, orbitLiftCoverPiece, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hx => hU ⟨torusOrbitProjection G basis x, hx.1⟩
      rw [hEmpty, ediam_empty]
      exact bot_le
  have htCover (n : ℕ) :
      torusOrbitProjection G basis ⁻¹' N ⊆ ⋃ i : G × ℕ, t n i := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hCover n hx)
    obtain ⟨g, hg⟩ := mem_iUnion.mp
      (A.preimage_subset_iUnion_orbitLiftCoverPiece (c n k) (u n k) hk)
    exact mem_iUnion.mpr ⟨(g, k), hg⟩
  have hUpper (n : ℕ) :
      (∑' i : G × ℕ, ediam (t n i) ^ (1 : ℝ)) ≤
        ((Fintype.card G : ℝ≥0∞) * 2) * (n : ℝ≥0∞)⁻¹ := by
    calc
      (∑' i : G × ℕ, ediam (t n i) ^ (1 : ℝ)) =
          ∑' i : G × ℕ, ediam (t n i) := by simp only [ENNReal.rpow_one]
      _ ≤ ∑' i : G × ℕ, 2 * ediam (u n i.2) :=
        ENNReal.tsum_le_tsum fun i => by
          by_cases hU : (u n i.2).Nonempty
          · exact A.ediam_orbitLiftCoverPiece_le (c n i.2) (u n i.2) i.1
              (A.orbitProjection_orbitCoverCenter_mem (u n i.2) hU)
          · have hEmpty : t n i = ∅ := by
              ext x
              simp only [t, orbitLiftCoverPiece, mem_ofPred_eq, mem_empty_iff_false, iff_false]
              exact fun hx => hU ⟨torusOrbitProjection G basis x, hx.1⟩
            rw [hEmpty, ediam_empty]
            exact bot_le
      _ = ∑' g : G, ∑' k : ℕ, 2 * ediam (u n k) := by
        rw [ENNReal.tsum_prod']
      _ = ∑' _g : G, 2 * (∑' k : ℕ, ediam (u n k)) := by
        congr 1
        funext g
        exact ENNReal.tsum_mul_left
      _ = (Fintype.card G : ℝ≥0∞) * (2 * (∑' k : ℕ, ediam (u n k))) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ]
        simp only [nsmul_eq_mul]
      _ ≤ (Fintype.card G : ℝ≥0∞) * (2 * (n : ℝ≥0∞)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_of_lt (hSum n)) bot_le) bot_le
      _ = ((Fintype.card G : ℝ≥0∞) * 2) * (n : ℝ≥0∞)⁻¹ := by ring
  have hUpperTendsto : Tendsto
      (fun n : ℕ => ((Fintype.card G : ℝ≥0∞) * 2) * (n : ℝ≥0∞)⁻¹)
      atTop (nhds 0) := by
    have hConst : ((Fintype.card G : ℝ≥0∞) * 2) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by norm_num)
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hConst)
  have hSumTendsto : Tendsto
      (fun n : ℕ => ∑' i : G × ℕ, ediam (t n i) ^ (1 : ℝ)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpperTendsto
      (fun _ => bot_le) hUpper
  have hBound := Measure.hausdorffMeasure_le_liminf_tsum
    (d := 1) (torusOrbitProjection G basis ⁻¹' N)
    (r := fun n : ℕ => 2 * (n : ℝ≥0∞)⁻¹)
    (by
      have hTwo : (2 : ℝ≥0∞) ≠ ∞ := by simp
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hTwo))
    t (Filter.Eventually.of_forall htDiam) (Filter.Eventually.of_forall htCover)
  rw [hSumTendsto.liminf_eq] at hBound
  exact le_antisymm hBound bot_le

end MinMax.FlatTorus.AffineTorusAction
