import MinMax.FlatTorus.IndicatorMassMetric
import MinMax.FlatTorus.SpliceParity

/-!
# Translation by symmetric difference in the torus mass metric
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

variable {basis : LatticeBasis}

private theorem torusSymmetricDifference_ae (f g : IndicatorFilling (latticeArea basis)) :
    ∀ᵐ x ∂latticeArea basis, (torusFillingSymmetricDifference f g).val x = |f.val x - g.val x| :=
  ae_densityParity_sub_eq_abs_sub g.val f.val g.property f.property

private theorem torusFillingSymmetricDifference_cancel_right
    (f g h : IndicatorFilling (latticeArea basis)) :
    torusFillingSymmetricDifference (torusFillingSymmetricDifference f h)
      (torusFillingSymmetricDifference g h) = torusFillingSymmetricDifference f g := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [torusSymmetricDifference_ae (torusFillingSymmetricDifference f h)
      (torusFillingSymmetricDifference g h), torusSymmetricDifference_ae f h,
    torusSymmetricDifference_ae g h, torusSymmetricDifference_ae f g,
    f.property, g.property, h.property] with x hDiff hF hG hFG hf hg hh
  rw [hDiff, hF, hG, hFG]
  rcases hf with hf | hf <;> rcases hg with hg | hg <;> rcases hh with hh | hh <;>
    norm_num [hf, hg, hh]

/-- Applying the same oriented modification twice recovers the original filling. -/
theorem torusFillingSymmetricDifference_involutive_right
    (f g : IndicatorFilling (latticeArea basis)) :
    torusFillingSymmetricDifference (torusFillingSymmetricDifference f g) g = f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [torusSymmetricDifference_ae (torusFillingSymmetricDifference f g) g,
    torusSymmetricDifference_ae f g, f.property, g.property] with x hDiff hFG hf hg
  rw [hDiff, hFG]
  rcases hf with hf | hf <;> rcases hg with hg | hg <;> norm_num [hf, hg]

/-- Symmetric difference on torus complement classes preserves finite
perimeter and is independent of the chosen fillings. -/
noncomputable def torusMassSymmetricDifference (a b : FinitePerimeterIndicatorClass basis) :
    FinitePerimeterIndicatorClass basis := by
  let μ := latticeArea basis
  let p := IndicatorFilling.project μ
  let F (f g : IndicatorFilling μ) := p (torusFillingSymmetricDifference f g)
  have hLeft {f f' : IndicatorFilling μ} (h : p f = p f') (g : IndicatorFilling μ) :
      F f g = F f' g := by
    rcases (IndicatorFilling.project_eq_iff μ).mp h with rfl | rfl
    · rfl
    · change p (torusFillingSymmetricDifference (IndicatorFilling.complement μ f') g) =
        p (torusFillingSymmetricDifference f' g)
      rw [torusFillingSymmetricDifference_complement_left]
      exact (IndicatorFilling.project_eq_iff μ).mpr (Or.inr rfl)
  have hRight (f : IndicatorFilling μ) {g g' : IndicatorFilling μ} (h : p g = p g') :
      F f g = F f g' := by
    change p (torusFillingSymmetricDifference f g) = p (torusFillingSymmetricDifference f g')
    rw [torusFillingSymmetricDifference_comm f g, torusFillingSymmetricDifference_comm f g']
    exact hLeft h f
  let q := Quotient.liftOn₂' a.val b.val F fun f g f' g' hf hg =>
    (hLeft (Quotient.sound' hf) g).trans (hRight f' (Quotient.sound' hg))
  refine ⟨q, ?_⟩
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective a
  obtain ⟨g, rfl⟩ := Quotient.mk''_surjective b
  exact torusFillingMassCost_ne_top f g ha hb

@[simp] theorem torusMassSymmetricDifference_project (f g : FinitePerimeterFilling basis) :
    (torusMassSymmetricDifference (finitePerimeterIndicatorClass f)
      (finitePerimeterIndicatorClass g)).val =
      IndicatorFilling.project (latticeArea basis) (torusFillingSymmetricDifference f.val g.val) :=
  rfl

@[simp] theorem torusMassSymmetricDifference_empty_left (a : FinitePerimeterIndicatorClass basis) :
    torusMassSymmetricDifference (finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)) a = a := by
  rcases a with ⟨a, ha⟩
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective a
  apply FinitePerimeterIndicatorClass.ext
  apply congrArg (IndicatorFilling.project (latticeArea basis))
  apply Subtype.ext
  change densityParity (0 - f.val) = f.val
  rw [zero_sub, densityParity_neg f.val (by
    filter_upwards [f.property] with x hx
    rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · exact ⟨1, by simpa using hx⟩)]
  apply Lp.ext
  filter_upwards [coeFn_densityParity f.val, f.property] with x hx hb
  have hOne : densityParityValue 1 = 1 := by simpa using densityParityValue_intCast 1
  rcases hb with hb | hb
  · simp [hx, hb]
  · rw [hx, hb, hOne]

theorem torusMassSymmetricDifference_comm (a b : FinitePerimeterIndicatorClass basis) :
    torusMassSymmetricDifference a b = torusMassSymmetricDifference b a := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective a
  obtain ⟨g, rfl⟩ := Quotient.mk''_surjective b
  apply FinitePerimeterIndicatorClass.ext
  exact congrArg (IndicatorFilling.project _) (torusFillingSymmetricDifference_comm f g)

/-- Symmetric difference by a fixed class preserves every mass distance. -/
theorem torusIndicatorMassDist_symmetricDifference_right
    (a b c : FinitePerimeterIndicatorClass basis) :
    torusIndicatorMassDist (torusMassSymmetricDifference a c) (torusMassSymmetricDifference b c) =
      torusIndicatorMassDist a b := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  rcases c with ⟨c, hc⟩
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective a
  obtain ⟨g, rfl⟩ := Quotient.mk''_surjective b
  obtain ⟨h, rfl⟩ := Quotient.mk''_surjective c
  change (torusAreaDensityPerimeter
    (torusFillingSymmetricDifference (torusFillingSymmetricDifference f h)
      (torusFillingSymmetricDifference g h)).val).toReal =
    (torusAreaDensityPerimeter (torusFillingSymmetricDifference f g).val).toReal
  rw [torusFillingSymmetricDifference_cancel_right]

/-- Symmetric difference by a fixed class is an isometry of the mass metric. -/
theorem isometry_torusMassSymmetricDifference_right (c : FinitePerimeterIndicatorClass basis) :
    letI := torusIndicatorMassMetric (basis := basis)
    Isometry (fun a => torusMassSymmetricDifference a c) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  apply Isometry.of_dist_eq
  intro a b
  exact torusIndicatorMassDist_symmetricDifference_right a b c

/-- The cost of applying a symmetric-difference modification is exactly
the perimeter of that modification. -/
theorem torusIndicatorMassDist_symmetricDifference_apply
    (a b : FinitePerimeterIndicatorClass basis) :
    torusIndicatorMassDist a (torusMassSymmetricDifference a b) =
      torusFinitePerimeterClassPerimeter b := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective a
  obtain ⟨g, rfl⟩ := Quotient.mk''_surjective b
  change (torusAreaDensityPerimeter (torusFillingSymmetricDifference f
    (torusFillingSymmetricDifference f g)).val).toReal = (torusAreaDensityPerimeter g.val).toReal
  rw [torusFillingSymmetricDifference_comm f (torusFillingSymmetricDifference f g),
    torusFillingSymmetricDifference_comm f g, torusFillingSymmetricDifference_involutive_right]

/-- Applying a modification increases perimeter by at most its own perimeter. -/
theorem torusFinitePerimeterClassPerimeter_symmetricDifference_le
    (a b : FinitePerimeterIndicatorClass basis) :
    torusFinitePerimeterClassPerimeter (torusMassSymmetricDifference a b) ≤
      torusFinitePerimeterClassPerimeter a + torusFinitePerimeterClassPerimeter b := by
  have h := (abs_le.mp (abs_classPerimeter_sub_le_massDist a (torusMassSymmetricDifference a b))).1
  rw [torusIndicatorMassDist_symmetricDifference_apply] at h
  linarith only [h]

/-- Varying both inputs changes the symmetric difference by at most
the sum of the two mass distances. -/
theorem torusIndicatorMassDist_symmetricDifference_le
    (a b c d : FinitePerimeterIndicatorClass basis) :
    torusIndicatorMassDist (torusMassSymmetricDifference a b) (torusMassSymmetricDifference c d) ≤
      torusIndicatorMassDist a c + torusIndicatorMassDist b d := by
  let _ := torusIndicatorMassMetric (basis := basis)
  calc
    _ ≤ torusIndicatorMassDist (torusMassSymmetricDifference a b) (torusMassSymmetricDifference c b) +
        torusIndicatorMassDist (torusMassSymmetricDifference c b) (torusMassSymmetricDifference c d) := by
      change dist (torusMassSymmetricDifference a b) (torusMassSymmetricDifference c d) ≤
        dist (torusMassSymmetricDifference a b) (torusMassSymmetricDifference c b) +
          dist (torusMassSymmetricDifference c b) (torusMassSymmetricDifference c d)
      exact dist_triangle _ _ _
    _ = _ := by
      rw [torusIndicatorMassDist_symmetricDifference_right,
        torusMassSymmetricDifference_comm c b, torusMassSymmetricDifference_comm c d,
        torusIndicatorMassDist_symmetricDifference_right]

end MinMax.FlatTorus
