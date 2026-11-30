import MinMax.FlatTorus.TorusMassFamilyConcentration
import MinMax.FlatTorus.TorusMassPartition
import MinMax.FlatTorus.TorusLocalMassOrientation
import MinMax.FlatTorus.TorusSquareFamilyContraction
import MinMax.VolumeSpectrum.BallConeExtension
import MinMax.VolumeSpectrum.IntervalPathGluing

/-!
# Contracting compact families of small mass modifications

One finite partition works for the whole family. Concatenating the square
contractions introduces a perimeter allowance for only the active square.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal unitInterval

variable {basis : LatticeBasis}

private abbrev π (basis : LatticeBasis) (p : Plane) : Torus basis := p

/-- Run one summand's contraction at a time. The perimeter budget
pays for completed summands and at most one active contraction error. -/
theorem exists_torusMass_glue_sum_contractions
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] {N : ℕ} (hN : 0 < N) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∀ (g : Fin N → C(X, FinitePerimeterIndicatorClass basis))
      (H : Fin N → C(X × I, FinitePerimeterIndicatorClass basis))
      (w : Fin N → ℝ) (J : ℝ),
      (∀ i, 0 ≤ w i) →
      (∀ i x, H i (x, 0) = 0) →
      (∀ i x, H i (x, 1) = g i x) →
      (∀ i x, torusFinitePerimeterClassPerimeter (g i x) ≤ w i) →
      (∀ i x t, torusFinitePerimeterClassPerimeter (H i (x, t)) ≤ w i + J) →
      ∃ p : C(X × I, FinitePerimeterIndicatorClass basis),
        (∀ x, p (x, 0) = 0 ∧ p (x, 1) = ∑ i : Fin N, g i x) ∧
        (∀ x t, ∃ (i : Fin N) (s : I), p (x, t) = (∑ j ∈ Finset.Iio i, g j x) + H i (x, s)) ∧
        ∀ x t, torusFinitePerimeterClassPerimeter (p (x, t)) ≤ (∑ i : Fin N, w i) + J := by
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := continuousAdd_torusIndicatorMassMetric (basis := basis)
  intro g H w J hw hH₀ hH₁ hPartMass hHM
  let I₀ (k : ℕ) : Finset (Fin N) := Finset.univ.filter (fun i => i.val < k)
  let G (k : ℕ) : C(X, FinitePerimeterIndicatorClass basis) := ∑ i ∈ I₀ k, g i
  let P (i : Fin N) : C(X × I, FinitePerimeterIndicatorClass basis) :=
    ⟨fun xt => G i.val xt.1 + H i xt, ((G i.val).continuous.comp continuous_fst).add (H i).continuous⟩
  have hInsert (i : Fin N) : I₀ (i.val + 1) = insert i (I₀ i.val) := by
    ext j
    simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h) <;> omega
  have hNot (i : Fin N) : i ∉ I₀ i.val := by simp [I₀]
  have hStep (i : Fin N) : G (i.val + 1) = g i + G i.val := by
    unfold G
    rw [hInsert, Finset.sum_insert (hNot i)]
  have hStart (i : Fin N) (x : X) : P i (x, 0) = G i.val x := by
    change G i.val x + H i (x, 0) = _
    rw [hH₀ i x, add_zero]
  have hEnd (i : Fin N) (x : X) : P i (x, 1) = G (i.val + 1) x := by
    change G i.val x + H i (x, 1) = _
    rw [hH₁ i x, hStep, ContinuousMap.add_apply, add_comm]
  obtain ⟨p, hEnds, hUses⟩ := exists_continuous_glue_interval_path_families hN G P hStart hEnd
  have hAll : I₀ N = Finset.univ := Finset.filter_true_of_mem fun i _ => i.isLt
  have hBefore (i : Fin N) : I₀ i.val = Finset.Iio i := by
    ext j
    simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
  have hUses' (x : X) (t : I) :
      ∃ (i : Fin N) (s : I), p (x, t) = (∑ j ∈ Finset.Iio i, g j x) + H i (x, s) := by
    obtain ⟨i, s, he⟩ := hUses x t
    refine ⟨i, s, ?_⟩
    simpa only [P, ContinuousMap.coe_mk, G, ContinuousMap.sum_apply, hBefore] using he
  refine ⟨p, fun x => ⟨?_, ?_⟩, hUses', fun x t => ?_⟩
  · rw [(hEnds x).1]
    simp [G, I₀]
  · rw [(hEnds x).2]
    simp [G, hAll, ContinuousMap.sum_apply]
  · obtain ⟨i, s, he⟩ := hUses' x t
    rw [he]
    have hSum : torusFinitePerimeterClassPerimeter (∑ j ∈ Finset.Iio i, g j x) ≤
        ∑ j ∈ Finset.Iio i, w j :=
      (torusFinitePerimeterClassPerimeter_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hPartMass j x)
    have hNotBefore : i ∉ Finset.Iio i := by simp
    have hCost : (∑ j ∈ Finset.Iio i, w j) + w i ≤ ∑ j : Fin N, w j := by
      rw [add_comm, ← Finset.sum_insert hNotBefore]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hw j)
    have h := (torusFinitePerimeterClassPerimeter_symmetricDifference_le
      (∑ j ∈ Finset.Iio i, g j x) (H i (x, s))).trans (add_le_add hSum (hHM i x s))
    change torusFinitePerimeterClassPerimeter ((∑ j ∈ Finset.Iio i, g j x) + H i (x, s)) ≤ _ at h
    linarith only [h, hCost]

/-- Given fixed-square trace bounds, sufficiently small continuously
oriented modifications in a compact family admit a joint contraction
with arbitrarily small perimeter. -/
theorem exists_torusMass_small_contraction_of_restriction_bounds
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    (hSquare : ∃ R > 0, ∀ (o : Plane) (r : ℝ), 0 < r → 2 * r < R →
      HasTorusIndicatorRestrictionBound (π basis '' planarDyadicSquare o r)
        (measurableSet_image_torusProjection (measurableSet_planarDyadicSquare _ _)))
    {ε : ℝ} (hε : 0 < ε) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ δ > 0, ∀ (f : C(X, IndicatorFilling (latticeArea basis))) (b : C(X, FinitePerimeterIndicatorClass basis)),
      (∀ x, IndicatorFilling.project (latticeArea basis) (f x) = (b x).val) →
      (∀ x, torusFinitePerimeterClassPerimeter (b x) ≤ δ ∧ ‖(f x).val‖ ≤ δ) →
      ∃ p : C(X × I, FinitePerimeterIndicatorClass basis),
        (∀ x, p (x, 0) = 0 ∧ p (x, 1) = b x) ∧
        ∀ x t, torusFinitePerimeterClassPerimeter (p (x, t)) ≤ ε := by
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := continuousAdd_torusIndicatorMassMetric (basis := basis)
  obtain ⟨R₂, hR₂, hContract⟩ := exists_torusMass_square_contraction_of_supported_family
    (X := X) hSquare
  obtain ⟨R₁, hR₁, hTrace⟩ := hSquare
  let R := min R₁ R₂
  let C := (2 * planarBoxRestrictionConstant) * 3
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg two_pos.le planarBoxRestrictionConstant_nonneg) (by norm_num)
  let r := min (R / 4) (ε / (2 * (1 + C)))
  have hr : 0 < r := lt_min (div_pos (lt_min hR₁ hR₂) (by norm_num)) (div_pos hε (by positivity))
  have hRr : 2 * r < R := by
    have h : r ≤ R / 4 := min_le_left _ _
    have hR : 0 < R := lt_min hR₁ hR₂
    linarith
  let J := (2 * planarBoxRestrictionConstant) * (3 * r)
  have hJ : J ≤ ε / 2 := by
    have h : r ≤ ε / (2 * (1 + C)) := min_le_right _ _
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * (1 + C))).mp h
    have he : J = C * r := by dsimp [J, C]; ring
    rw [he]
    nlinarith only [h', hr.le]
  obtain ⟨N, hN, o, A, hA, hBound, hSep, hCover⟩ := exists_torusSmallSquare_partition_of_bounds hr
    (fun o => hTrace o r hr (hRr.trans_le (min_le_left _ _)))
  have hBounds (i : Fin N) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ u : FinitePerimeterFilling basis,
      torusAreaDensityPerimeter (torusRestrictedFilling u.val (A i) (hA i)).val ≤
        ENNReal.ofReal (a * (torusAreaDensityPerimeter u.val.val).toReal + b * ‖u.val.val‖) := (hBound i).2
  choose α β hα hβ hCut using hBounds
  let w (i : Fin N) := α i + β i
  let W := ∑ i : Fin N, w i
  have hw (i : Fin N) : 0 ≤ w i := add_nonneg (hα i) (hβ i)
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  let δ := ε / (2 * (1 + W))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδW : δ * W ≤ ε / 2 := by
    have hEq : δ * (2 * (1 + W)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hEq, hδ.le]
  refine ⟨δ, hδ, fun f b hb hSmall => ?_⟩
  let F (i : Fin N) : C(X, IndicatorFilling (latticeArea basis)) :=
    ⟨fun x => torusRestrictedFilling (f x) (A i) (hA i),
      (lipschitzWith_torusRestrictedFilling (A i) (hA i)).continuous.comp f.continuous⟩
  have hParts (i : Fin N) : ∃ g : C(X, FinitePerimeterIndicatorClass basis),
      ∀ x, (g x).val = IndicatorFilling.project (latticeArea basis) (F i x) :=
    exists_massContinuous_torusRestriction_of_bound (A i) (hA i) (hα i) (hβ i) (hCut i) f b hb
  choose g hg using hParts
  let u (x : X) : FinitePerimeterFilling basis := ⟨f x, by
    have h := (b x).property
    rwa [← hb x, torusIndicatorClassPerimeter_project] at h⟩
  have hPartMass (i : Fin N) (x : X) : torusFinitePerimeterClassPerimeter (g i x) ≤ δ * w i := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hCut i (u x))
    rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (hα i) ENNReal.toReal_nonneg)
      (mul_nonneg (hβ i) (norm_nonneg _)))] at h
    have hP : (torusAreaDensityPerimeter (f x).val).toReal ≤ δ := by
      have h' := (hSmall x).1
      unfold torusFinitePerimeterClassPerimeter at h'
      rwa [← hb x, torusIndicatorClassPerimeter_project] at h'
    unfold torusFinitePerimeterClassPerimeter
    rw [hg i x, torusIndicatorClassPerimeter_project]
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hP (hα i))
      (mul_le_mul_of_nonneg_left (hSmall x).2 (hβ i))).trans_eq ?_)
    dsimp [w]
    ring
  have hPaths (i : Fin N) : ∃ H : C(X × I, FinitePerimeterIndicatorClass basis),
      (∀ x, H (x, 0) = 0) ∧ (∀ x, H (x, 1) = g i x) ∧
      ∀ x t, torusFinitePerimeterClassPerimeter (H (x, t)) ≤ δ * w i + J := by
    have hSupp (x : X) : ∀ᵐ q ∂latticeArea basis, q ∉ π basis '' planarDyadicSquare (o i) r → (F i x).val q = 0 := by
      filter_upwards [ae_densitySplice_zero_eq_indicator (A i) (hA i) (f x).val] with q hq hOut
      change densitySplice (A i) (hA i) 0 (f x).val q = 0
      rw [hq, indicator_of_notMem (fun hm => hOut ((hBound i).1 hm))]
    obtain ⟨H, h₀, h₁, hM⟩ := hContract (o i) r hr (hRr.trans_le (min_le_right _ _))
      (F i) (g i) (fun x => (hg i x).symm) hSupp
    exact ⟨H, h₀, h₁, fun x t => (hM x t).trans (add_le_add (hPartMass i x) le_rfl)⟩
  choose H hH₀ hH₁ hHM using hPaths
  obtain ⟨p, hEnds, _, hp⟩ := exists_torusMass_glue_sum_contractions hN g H (fun i => δ * w i) J
    (fun i => mul_nonneg hδ.le (hw i)) hH₀ hH₁ hPartMass hHM
  refine ⟨p, fun x => ⟨(hEnds x).1, ?_⟩, fun x t => ?_⟩
  · rw [(hEnds x).2]
    apply FinitePerimeterIndicatorClass.ext
    have hUnion : (⋃ i ∈ (Finset.univ : Finset (Fin N)), A i) = univ := by simpa using hCover
    rw [sum_torusRestrictedClasses_value_of_disjoint Finset.univ A hA
      (fun _ _ _ _ hne => hSep hne) (f x) (fun i => g i x) (fun i _ => hg i x), ← hb x]
    apply congrArg (IndicatorFilling.project (latticeArea basis))
    apply Subtype.ext
    change densitySplice (⋃ i ∈ (Finset.univ : Finset (Fin N)), A i)
      (MeasurableSet.biUnion Finset.univ.countable_toSet (fun i _ => hA i)) 0 (f x).val = (f x).val
    rw [densitySplice_congr_set hUnion _ MeasurableSet.univ, densitySplice_univ]
  · have h := hp x t
    rw [← Finset.mul_sum] at h
    change torusFinitePerimeterClassPerimeter (p (x, t)) ≤ δ * W + J at h
    linarith only [h, hδW, hJ]

private theorem norm_torusFilling_le_of_lt_half_area (f : FinitePerimeterFilling basis)
    (hNear : ‖f.val.val‖ < (latticeArea basis).real univ / 2) :
    ‖f.val.val‖ ≤ max 1 (torusFillingPoincareConstant basis) *
      torusFinitePerimeterClassPerimeter (finitePerimeterIndicatorClass f) := by
  let empty := (emptyFinitePerimeterFilling basis).val
  let g := IndicatorFilling.complement (latticeArea basis) f.val
  have h := dist_triangle f.val empty g
  rw [show dist f.val g = (latticeArea basis).real univ from
    IndicatorFilling.dist_complement (latticeArea basis) f.val] at h
  have h₁ : dist f.val empty = ‖f.val.val‖ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    change ‖f.val.val - 0‖ = _
    rw [sub_zero]
  have h₂ : dist empty g = ‖g.val‖ := by
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
    change ‖g.val - 0‖ = _
    rw [sub_zero]
  rw [h₁, h₂] at h
  have hLe : ‖f.val.val‖ ≤ ‖g.val‖ := by linarith
  obtain ⟨U, hUfin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff f.val.val).mp f.property
  let _ := hUfin
  have hP := min_indicatorFilling_norm_le_boundaryMass f.val U hU
  change min ‖f.val.val‖ ‖g.val‖ ≤ _ at hP
  rw [min_eq_left hLe] at hP
  refine hP.trans ?_
  change torusFillingPoincareConstant basis * U.variation.real univ ≤
    max 1 (torusFillingPoincareConstant basis) * (torusAreaDensityPerimeter f.val.val).toReal
  rw [torusAreaDensityPerimeter_eq_variation_univ f.val.val U hU]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg

/-- A mass-close family gives continuously oriented changes from the
anchor with small perimeter and small filling norm. The lift is chosen
in the open half-area ball about the empty filling. -/
theorem exists_torusMass_oriented_differences_near_anchor
    {X : Type*} [TopologicalSpace X] (hμ : latticeArea basis univ ≠ 0) {η : ℝ} (hη : 0 < η) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ δ > 0, ∀ (a : FinitePerimeterIndicatorClass basis) (b : C(X, FinitePerimeterIndicatorClass basis)),
      (∀ x, dist a (b x) ≤ δ) →
      ∃ f : C(X, IndicatorFilling (latticeArea basis)),
        (∀ x, IndicatorFilling.project (latticeArea basis) (f x) = (b x + a).val) ∧
        ∀ x, torusFinitePerimeterClassPerimeter (b x + a) ≤ η ∧ ‖(f x).val‖ ≤ η ∧
          ‖(f x).val‖ < (latticeArea basis).real univ / 2 := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := continuousAdd_torusIndicatorMassMetric (basis := basis)
  let K := max 1 (torusFillingPoincareConstant basis)
  let ρ := (latticeArea basis).real univ / 2 / K
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hρ : 0 < ρ := div_pos (half_pos (ENNReal.toReal_pos hμ (measure_ne_top _ _))) hKpos
  let δ := min (η / K) (ρ / (2 * K))
  have hδ : 0 < δ := lt_min (div_pos hη hKpos) (div_pos hρ (by positivity))
  refine ⟨δ, hδ, fun a b hNear => ?_⟩
  let c := b + ContinuousMap.const X a
  let empty := (emptyFinitePerimeterFilling basis).val
  have hMass (x : X) : torusFinitePerimeterClassPerimeter (c x) = dist a (b x) := by
    rw [torusFinitePerimeterClassPerimeter_eq_dist_zero]
    change dist 0 (b x + a) = _
    rw [← torusMass_add_self a]
    exact (isometry_torusMassSymmetricDifference_right a).dist_eq a (b x)
  have hSmall (x : X) : torusFinitePerimeterClassPerimeter (c x) ≤ δ := (hMass x).le.trans (hNear x)
  have hδρ : K * δ < ρ := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp (min_le_right (η / K) _ : δ ≤ ρ / (2 * K))
    nlinarith only [h, hρ]
  obtain ⟨f, hf, hfNear⟩ := exists_continuous_torusOrientations_near hμ empty c (fun x => by
    change torusIndicatorFlatDist (0 : FinitePerimeterIndicatorClass basis).val (c x).val < ρ
    have h := torusIndicatorFlatDist_le_massDist 0 (c x)
    rw [← show torusFinitePerimeterClassPerimeter (c x) = torusIndicatorMassDist 0 (c x) from
      torusFinitePerimeterClassPerimeter_eq_dist_zero (c x)] at h
    refine h.trans_lt ?_
    exact (mul_le_mul (le_max_right _ _) (hSmall x) (by
      rw [torusFinitePerimeterClassPerimeter_eq_dist_zero]; exact dist_nonneg) hKpos.le).trans_lt hδρ)
  have hδη : K * δ ≤ η := by
    have h := (le_div_iff₀ hKpos).mp (min_le_left (η / K) (ρ / (2 * K)))
    exact (mul_comm K δ).le.trans h
  have hδη' : δ ≤ η := by
    have h := mul_le_mul_of_nonneg_right hK hδ.le
    rw [one_mul] at h
    exact h.trans hδη
  have hInput (x : X) : torusFinitePerimeterClassPerimeter (c x) ≤ η ∧ ‖(f x).val‖ ≤ η ∧
      ‖(f x).val‖ < (latticeArea basis).real univ / 2 := by
    refine ⟨(hSmall x).trans hδη', ?_⟩
    let u : FinitePerimeterFilling basis := ⟨f x, by
      have h := (c x).property
      rwa [← hf x, torusIndicatorClassPerimeter_project] at h⟩
    have hNear' := hfNear x
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm] at hNear'
    change ‖(f x).val - 0‖ < _ at hNear'
    rw [sub_zero] at hNear'
    have hu : finitePerimeterIndicatorClass u = c x := FinitePerimeterIndicatorClass.ext (hf x)
    have hn := norm_torusFilling_le_of_lt_half_area u hNear'
    rw [hu] at hn
    exact ⟨hn.trans ((mul_le_mul_of_nonneg_left (hSmall x) hKpos.le).trans hδη), hNear'⟩
  exact ⟨f, hf, hInput⟩

/-- Given fixed-square restriction bounds, a compact family in a
sufficiently small mass neighborhood of an anchor contracts within any
prescribed larger mass neighborhood. -/
theorem exists_torusMass_contraction_near_anchor_of_restriction_bounds
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    (hSquare : ∃ R > 0, ∀ (o : Plane) (r : ℝ), 0 < r → 2 * r < R →
      HasTorusIndicatorRestrictionBound (π basis '' planarDyadicSquare o r)
        (measurableSet_image_torusProjection (measurableSet_planarDyadicSquare _ _)))
    (hμ : latticeArea basis univ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ δ > 0, ∀ (a : FinitePerimeterIndicatorClass basis) (b : C(X, FinitePerimeterIndicatorClass basis)),
      (∀ x, dist a (b x) ≤ δ) →
      ∃ p : C(X × I, FinitePerimeterIndicatorClass basis),
        (∀ x, p (x, 0) = a ∧ p (x, 1) = b x) ∧ ∀ x t, dist a (p (x, t)) ≤ ε := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := continuousAdd_torusIndicatorMassMetric (basis := basis)
  obtain ⟨η, hη, hContract⟩ := exists_torusMass_small_contraction_of_restriction_bounds (X := X) hSquare hε
  obtain ⟨δ, hδ, hOrient⟩ := exists_torusMass_oriented_differences_near_anchor (X := X) hμ hη
  refine ⟨δ, hδ, fun a b hNear => ?_⟩
  obtain ⟨f, hf, hInput⟩ := hOrient a b hNear
  let c := b + ContinuousMap.const X a
  obtain ⟨P, hP, hM⟩ := hContract f c hf (fun x => ⟨(hInput x).1, (hInput x).2.1⟩)
  let p : C(X × I, FinitePerimeterIndicatorClass basis) := P + ContinuousMap.const (X × I) a
  refine ⟨p, fun x => ⟨?_, ?_⟩, fun x t => ?_⟩
  · change P (x, 0) + a = a
    rw [(hP x).1, zero_add]
  · change P (x, 1) + a = b x
    rw [(hP x).2]
    change b x + a + a = b x
    rw [add_assoc, torusMass_add_self, add_zero]
  · change dist a (P (x, t) + a) ≤ ε
    have h := (isometry_torusMassSymmetricDifference_right a).dist_eq 0 (P (x, t))
    change dist (0 + a) (P (x, t) + a) = dist 0 (P (x, t)) at h
    rw [zero_add, ← torusFinitePerimeterClassPerimeter_eq_dist_zero] at h
    exact h.le.trans (hM x t)

/-- A boundary family close to an anchor in mass extends over the ball,
with a prescribed bound on mass distance and perimeter. -/
theorem exists_torusMass_ball_extension_near_anchor_of_restriction_bounds
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [Nonempty (sphere (0 : V) 1)]
    (hSquare : ∃ R > 0, ∀ (o : Plane) (r : ℝ), 0 < r → 2 * r < R →
      HasTorusIndicatorRestrictionBound (π basis '' planarDyadicSquare o r)
        (measurableSet_image_torusProjection (measurableSet_planarDyadicSquare _ _)))
    (hμ : latticeArea basis univ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ δ > 0, ∀ (a : FinitePerimeterIndicatorClass basis) (b : C(sphere (0 : V) 1, FinitePerimeterIndicatorClass basis)),
      (∀ x, dist a (b x) ≤ δ) →
      ∃ p : C(closedBall (0 : V) 1, FinitePerimeterIndicatorClass basis),
        p ⟨0, mem_closedBall_self zero_le_one⟩ = a ∧
        (∀ x : sphere (0 : V) 1, p ⟨x.val, sphere_subset_closedBall x.property⟩ = b x) ∧
        ∀ x, dist a (p x) ≤ ε ∧ torusFinitePerimeterClassPerimeter (p x) ≤
          torusFinitePerimeterClassPerimeter a + ε := by
  let _ := torusIndicatorMassMetric (basis := basis)
  have : CompactSpace (sphere (0 : V) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨δ, hδ, hCut⟩ := exists_torusMass_contraction_near_anchor_of_restriction_bounds
    (X := sphere (0 : V) 1) hSquare hμ hε
  refine ⟨δ, hδ, fun a b hb => ?_⟩
  obtain ⟨H, hH, hDist⟩ := hCut a b hb
  obtain ⟨p, hp₀, hp₁, hpRange⟩ := exists_continuous_ball_extension_of_sphere_contraction a H
    (fun x => (hH x).1)
  refine ⟨p, hp₀, fun x => (hp₁ x).trans (hH x).2, fun x => ?_⟩
  obtain ⟨⟨y, t⟩, hy⟩ := hpRange (mem_range_self x)
  have h := hy ▸ hDist y t
  refine ⟨h, ?_⟩
  have hPer := (abs_le.mp (abs_classPerimeter_sub_le_massDist (p x) a)).2
  change torusFinitePerimeterClassPerimeter (p x) - torusFinitePerimeterClassPerimeter a ≤ dist (p x) a at hPer
  rw [dist_comm] at hPer
  linarith

end MinMax.FlatTorus
