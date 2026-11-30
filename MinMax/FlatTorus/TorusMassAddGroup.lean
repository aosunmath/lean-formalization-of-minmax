import MinMax.FlatTorus.TorusMassTranslation

/-!
# The additive group of finite-perimeter torus classes

Symmetric difference is addition. Finite sums combine localized
modifications and retain a bound by the sum of their perimeters.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory

variable {basis : LatticeBasis}

private theorem torusFillingSymmetricDifference_assoc
    (f g h : IndicatorFilling (latticeArea basis)) :
    torusFillingSymmetricDifference (torusFillingSymmetricDifference f g) h =
      torusFillingSymmetricDifference f (torusFillingSymmetricDifference g h) := by
  let a := torusFillingSymmetricDifference f g
  let b := torusFillingSymmetricDifference g h
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ae_densityParity_sub_eq_abs_sub h.val a.val h.property a.property,
    ae_densityParity_sub_eq_abs_sub b.val f.val b.property f.property,
    ae_densityParity_sub_eq_abs_sub g.val f.val g.property f.property,
    ae_densityParity_sub_eq_abs_sub h.val g.val h.property g.property, f.property, g.property, h.property]
    with x hL hR hA hB hf hg hh
  change densityParity (a.val - h.val) x = densityParity (f.val - b.val) x
  change a.val x = |f.val x - g.val x| at hA
  change b.val x = |g.val x - h.val x| at hB
  rw [hL, hR, hA, hB]
  rcases hf with hf | hf <;> rcases hg with hg | hg <;> rcases hh with hh | hh <;> norm_num [hf, hg, hh]

theorem torusMassSymmetricDifference_assoc (a b c : FinitePerimeterIndicatorClass basis) :
    torusMassSymmetricDifference (torusMassSymmetricDifference a b) c =
      torusMassSymmetricDifference a (torusMassSymmetricDifference b c) := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  rcases c with ⟨c, hc⟩
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective a
  obtain ⟨g, rfl⟩ := Quotient.mk''_surjective b
  obtain ⟨h, rfl⟩ := Quotient.mk''_surjective c
  apply FinitePerimeterIndicatorClass.ext
  exact congrArg (IndicatorFilling.project (latticeArea basis)) (torusFillingSymmetricDifference_assoc f g h)

theorem torusMassSymmetricDifference_self (a : FinitePerimeterIndicatorClass basis) :
    torusMassSymmetricDifference a a = finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis) := by
  rcases a with ⟨a, ha⟩
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective a
  apply FinitePerimeterIndicatorClass.ext
  apply congrArg (IndicatorFilling.project (latticeArea basis))
  apply Subtype.ext
  change densityParity (f.val - f.val) = 0
  rw [sub_self, densityParity_zero]

noncomputable instance : AddCommGroup (FinitePerimeterIndicatorClass basis) where
  add := torusMassSymmetricDifference
  add_assoc := torusMassSymmetricDifference_assoc
  zero := finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)
  zero_add := torusMassSymmetricDifference_empty_left
  add_zero a := (torusMassSymmetricDifference_comm _ _).trans (torusMassSymmetricDifference_empty_left a)
  nsmul := @nsmulRec _ ⟨finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)⟩
    ⟨torusMassSymmetricDifference⟩
  neg := id
  zsmul := @zsmulRec _ ⟨finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)⟩
    ⟨torusMassSymmetricDifference⟩ ⟨id⟩
    (@nsmulRec _ ⟨finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)⟩
      ⟨torusMassSymmetricDifference⟩)
  neg_add_cancel := torusMassSymmetricDifference_self
  add_comm := torusMassSymmetricDifference_comm

@[simp] theorem torusMass_add_self (a : FinitePerimeterIndicatorClass basis) : a + a = 0 :=
  torusMassSymmetricDifference_self a

/-- The distance to the empty class is the perimeter. -/
theorem torusFinitePerimeterClassPerimeter_eq_dist_zero (a : FinitePerimeterIndicatorClass basis) :
    letI := torusIndicatorMassMetric (basis := basis)
    torusFinitePerimeterClassPerimeter a = dist 0 a := by
  let _ := torusIndicatorMassMetric (basis := basis)
  have h := torusIndicatorMassDist_symmetricDifference_apply (0 : FinitePerimeterIndicatorClass basis) a
  change dist 0 (0 + a) = torusFinitePerimeterClassPerimeter a at h
  rw [zero_add] at h
  exact h.symm

/-- Addition of two mass-continuous modifications is jointly continuous. -/
theorem continuousAdd_torusIndicatorMassMetric :
    letI := torusIndicatorMassMetric (basis := basis)
    ContinuousAdd (FinitePerimeterIndicatorClass basis) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  constructor
  apply (LipschitzWith.of_dist_le_mul (K := 2) ?_).continuous
  intro p q
  change torusIndicatorMassDist (torusMassSymmetricDifference p.1 p.2)
    (torusMassSymmetricDifference q.1 q.2) ≤ (2 : ℝ) * dist p q
  refine (torusIndicatorMassDist_symmetricDifference_le p.1 p.2 q.1 q.2).trans ?_
  change dist p.1 q.1 + dist p.2 q.2 ≤ 2 * dist p q
  rw [Prod.dist_eq, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-- A finite sum of modifications has perimeter at most the sum of the
individual perimeters. -/
theorem torusFinitePerimeterClassPerimeter_sum_le {J : Type*} (s : Finset J)
    (u : J → FinitePerimeterIndicatorClass basis) :
    torusFinitePerimeterClassPerimeter (∑ j ∈ s, u j) ≤
      ∑ j ∈ s, torusFinitePerimeterClassPerimeter (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      change (torusAreaDensityPerimeter (0 : Lp ℝ 1 (latticeArea basis))).toReal ≤ 0
      unfold torusAreaDensityPerimeter
      simp
  | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact (torusFinitePerimeterClassPerimeter_symmetricDifference_le _ _).trans (add_le_add le_rfl ih)

end MinMax.FlatTorus
