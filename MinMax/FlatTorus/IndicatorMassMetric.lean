import MinMax.FlatTorus.TorusDensityMassTopology
import MinMax.FlatTorus.TorusFinitePerimeterPaths
import MinMax.FlatTorus.TorusIndicatorPerimeter

/-!
# The symmetric-difference mass metric

Finite-perimeter torus indicators modulo complementation carry the metric
given by the boundary mass of their symmetric difference.  This is a new
metric topology; it is not identified with the weaker flat quotient topology.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Complement classes represented by finite-perimeter torus indicators.

This is a structure, rather than a subtype abbreviation, so its topology is
the mass topology supplied by `torusIndicatorMassMetric`. -/
@[ext]
structure FinitePerimeterIndicatorClass (basis : LatticeBasis) where
  val : IndicatorFilling.ComplementQuotient (latticeArea basis)
  property : torusIndicatorClassPerimeter val ≠ ∞

/-- Project a chosen finite-perimeter filling to its complement class. -/
noncomputable def finitePerimeterIndicatorClass (f : FinitePerimeterFilling basis) :
    FinitePerimeterIndicatorClass basis :=
  ⟨IndicatorFilling.project (latticeArea basis) f.val, by
    simpa only [torusIndicatorClassPerimeter_project] using f.property⟩

private theorem indicator_ae_integer (f : IndicatorFilling (latticeArea basis)) :
    ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, f.val x = k := by
  filter_upwards [f.property] with x hx
  rcases hx with hx | hx
  · exact ⟨0, by simpa using hx⟩
  · exact ⟨1, by simpa using hx⟩

private theorem densityParityValue_one : densityParityValue 1 = 1 := by
  simpa using densityParityValue_intCast 1

private theorem densityParityValue_neg_one : densityParityValue (-1) = 1 := by
  simpa using densityParityValue_intCast (-1)

private theorem densityParity_sub_indicator_comm
    (f g : IndicatorFilling (latticeArea basis)) :
    densityParity (f.val - g.val) = densityParity (g.val - f.val) := by
  rw [show g.val - f.val = -(f.val - g.val) by abel]
  exact (densityParity_neg (f.val - g.val)
    (ae_integerDensity_sub (indicator_ae_integer f) (indicator_ae_integer g))).symm

private theorem densityParity_complement_left
    (f g : IndicatorFilling (latticeArea basis)) :
    densityParity ((IndicatorFilling.complement (latticeArea basis) f).val - g.val) =
      (IndicatorFilling.complement (latticeArea basis)
        (densityParityFilling (f.val - g.val)
          (ae_integerDensity_sub (indicator_ae_integer f) (indicator_ae_integer g)))).val := by
  let c := Lp.const 1 (latticeArea basis) (1 : ℝ)
  change densityParity ((c - f.val) - g.val) = c - densityParity (f.val - g.val)
  apply Lp.ext
  filter_upwards [coeFn_densityParity ((c - f.val) - g.val),
    coeFn_densityParity (f.val - g.val), Lp.coeFn_sub (c - f.val) g.val,
    Lp.coeFn_sub c f.val, Lp.coeFn_sub c (densityParity (f.val - g.val)),
    Lp.coeFn_sub f.val g.val, Lp.coeFn_const (p := 1) (μ := latticeArea basis) (1 : ℝ),
    f.property, g.property] with q hLeft hParity hSub hComp hRight hFG hc hf hg
  change c q = 1 at hc
  rw [hLeft, hSub, Pi.sub_apply, hComp, hRight]
  change densityParityValue (c q - f.val q - g.val q) =
    c q - densityParity (f.val - g.val) q
  rw [hParity, hFG, Pi.sub_apply, hc]
  rcases hf with hf | hf <;> rcases hg with hg | hg <;>
    norm_num [hf, hg, densityParityValue_one, densityParityValue_neg_one]

/-- Symmetric difference of two chosen torus indicator fillings. -/
noncomputable def torusFillingSymmetricDifference
    (f g : IndicatorFilling (latticeArea basis)) : IndicatorFilling (latticeArea basis) :=
  densityParityFilling (f.val - g.val) (ae_integerDensity_sub (indicator_ae_integer f) (indicator_ae_integer g))

theorem torusFillingSymmetricDifference_comm (f g : IndicatorFilling (latticeArea basis)) :
    torusFillingSymmetricDifference f g = torusFillingSymmetricDifference g f :=
  Subtype.ext (densityParity_sub_indicator_comm f g)

theorem torusFillingSymmetricDifference_complement_left
    (f g : IndicatorFilling (latticeArea basis)) :
    torusFillingSymmetricDifference (IndicatorFilling.complement (latticeArea basis) f) g =
      IndicatorFilling.complement (latticeArea basis) (torusFillingSymmetricDifference f g) :=
  Subtype.ext (densityParity_complement_left f g)

/-- Boundary mass of the symmetric difference of two chosen indicators. -/
noncomputable def torusFillingMassCost
    (f g : IndicatorFilling (latticeArea basis)) : ℝ≥0∞ :=
  torusAreaDensityPerimeter (densityParity (f.val - g.val))

@[simp] theorem torusFillingMassCost_self (f : IndicatorFilling (latticeArea basis)) :
    torusFillingMassCost f f = 0 := by
  simp only [torusFillingMassCost, sub_self, densityParity_zero]
  unfold torusAreaDensityPerimeter
  simp

theorem torusFillingMassCost_comm (f g : IndicatorFilling (latticeArea basis)) :
    torusFillingMassCost f g = torusFillingMassCost g f := by
  unfold torusFillingMassCost
  rw [densityParity_sub_indicator_comm]

theorem torusFillingMassCost_complement_left
    (f g : IndicatorFilling (latticeArea basis)) :
    torusFillingMassCost (IndicatorFilling.complement (latticeArea basis) f) g =
      torusFillingMassCost f g := by
  unfold torusFillingMassCost
  rw [densityParity_complement_left, torusAreaDensityPerimeter_complement]
  rfl

theorem torusFillingMassCost_complement_right
    (f g : IndicatorFilling (latticeArea basis)) :
    torusFillingMassCost f (IndicatorFilling.complement (latticeArea basis) g) =
      torusFillingMassCost f g := by
  rw [torusFillingMassCost_comm, torusFillingMassCost_complement_left,
    torusFillingMassCost_comm]

theorem torusFillingMassCost_congr
    (f g f' g' : IndicatorFilling (latticeArea basis))
    (hf : IndicatorFilling.project (latticeArea basis) f =
      IndicatorFilling.project (latticeArea basis) f')
    (hg : IndicatorFilling.project (latticeArea basis) g =
      IndicatorFilling.project (latticeArea basis) g') :
    torusFillingMassCost f g = torusFillingMassCost f' g' := by
  calc
    torusFillingMassCost f g = torusFillingMassCost f' g := by
      rcases (IndicatorFilling.project_eq_iff (latticeArea basis)).mp hf with h | h
      · rw [h]
      · rw [h, torusFillingMassCost_complement_left]
    _ = torusFillingMassCost f' g' := by
      rcases (IndicatorFilling.project_eq_iff (latticeArea basis)).mp hg with h | h
      · rw [h]
      · rw [h, torusFillingMassCost_complement_right]

theorem torusFillingMassCost_ne_top
    (f g : IndicatorFilling (latticeArea basis))
    (hf : torusAreaDensityPerimeter f.val ≠ ∞)
    (hg : torusAreaDensityPerimeter g.val ≠ ∞) :
    torusFillingMassCost f g ≠ ∞ := by
  obtain ⟨U, hUfin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff f.val).mp hf
  obtain ⟨V, hVfin, hV⟩ := (torusAreaDensityPerimeter_ne_top_iff g.val).mp hg
  let _ := hUfin
  let _ := hVfin
  obtain ⟨D, hDfin, hD, _⟩ :=
    exists_torusAreaIndicator_symmetricDifferenceBoundary f g U V hU hV
  let _ := hDfin
  rw [torusFillingMassCost, torusAreaDensityPerimeter_eq_variation_univ _ D hD]
  exact measure_ne_top D.variation univ

private theorem torusFillingMassCost_triangle
    (f g h : IndicatorFilling (latticeArea basis))
    (hf : torusAreaDensityPerimeter f.val ≠ ∞)
    (hg : torusAreaDensityPerimeter g.val ≠ ∞)
    (hh : torusAreaDensityPerimeter h.val ≠ ∞) :
    torusFillingMassCost f h ≤ torusFillingMassCost f g + torusFillingMassCost g h := by
  have hFGfin := torusFillingMassCost_ne_top f g hf hg
  have hGHfin := torusFillingMassCost_ne_top g h hg hh
  obtain ⟨D, hDfin, hD⟩ :=
    (torusAreaDensityPerimeter_ne_top_iff (densityParity (f.val - g.val))).mp hFGfin
  obtain ⟨E, hEfin, hE⟩ :=
    (torusAreaDensityPerimeter_ne_top_iff (densityParity (g.val - h.val))).mp hGHfin
  let _ := hDfin
  let _ := hEfin
  let S := D + E
  let _ : IsFiniteMeasure S.variation :=
    isFiniteMeasure_of_le (D.variation + E.variation) VectorMeasure.variation_add_le
  have hS (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property
          (densityParity (f.val - g.val) + densityParity (g.val - h.val)) =
        vectorMeasureOneFormEval S ω.val := by
    rw [map_add, hD ω, hE ω]
    exact (vectorMeasureOneFormEval_add D E ω.val.continuous.measurable
      ω.val.norm_coe_le_norm).symm
  obtain ⟨W, hWfin, hW, hWle⟩ :=
    exists_torusAreaDensityParityBoundary_variation_le
      (densityParity (f.val - g.val) + densityParity (g.val - h.val)) S hS
  let _ := hWfin
  have hIntFG := ae_integerDensity_sub (indicator_ae_integer f) (indicator_ae_integer g)
  have hIntGH := ae_integerDensity_sub (indicator_ae_integer g) (indicator_ae_integer h)
  have hParity : densityParity
        (densityParity (f.val - g.val) + densityParity (g.val - h.val)) =
      densityParity (f.val - h.val) := by
    rw [densityParity_add_parities (f.val - g.val) (g.val - h.val) hIntFG hIntGH]
    congr 1
    abel
  have hTarget (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property (densityParity (f.val - h.val)) =
        vectorMeasureOneFormEval W ω.val := by
    rw [← hParity]
    exact hW ω
  rw [torusFillingMassCost, torusFillingMassCost, torusFillingMassCost,
    torusAreaDensityPerimeter_eq_variation_univ _ W hTarget,
    torusAreaDensityPerimeter_eq_variation_univ _ D hD,
    torusAreaDensityPerimeter_eq_variation_univ _ E hE]
  exact Measure.le_iff'.mp (hWle.trans VectorMeasure.variation_add_le) univ

private theorem torusFillingMassCost_toReal_triangle
    (f g h : IndicatorFilling (latticeArea basis))
    (hf : torusAreaDensityPerimeter f.val ≠ ∞)
    (hg : torusAreaDensityPerimeter g.val ≠ ∞)
    (hh : torusAreaDensityPerimeter h.val ≠ ∞) :
    (torusFillingMassCost f h).toReal ≤
      (torusFillingMassCost f g).toReal + (torusFillingMassCost g h).toReal := by
  have hFGfin := torusFillingMassCost_ne_top f g hf hg
  have hGHfin := torusFillingMassCost_ne_top g h hg hh
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFGfin, hGHfin⟩)
    (torusFillingMassCost_triangle f g h hf hg hh)
  rwa [ENNReal.toReal_add hFGfin hGHfin] at h

/-- The real boundary mass of the symmetric difference, on complement classes. -/
noncomputable def torusIndicatorMassDist
    (a b : FinitePerimeterIndicatorClass basis) : ℝ :=
  Quotient.liftOn₂' a.val b.val (fun f g => (torusFillingMassCost f g).toReal)
    fun f g f' g' hf hg => congrArg ENNReal.toReal <|
      torusFillingMassCost_congr f g f' g' (Quotient.sound' hf) (Quotient.sound' hg)

@[simp] theorem torusIndicatorMassDist_project
    (f g : FinitePerimeterFilling basis) :
    torusIndicatorMassDist (finitePerimeterIndicatorClass f)
      (finitePerimeterIndicatorClass g) = (torusFillingMassCost f.val g.val).toReal :=
  rfl

private theorem indicatorProject_surjective :
    Function.Surjective
      (IndicatorFilling.project (latticeArea basis) :
        IndicatorFilling (latticeArea basis) →
          IndicatorFilling.ComplementQuotient (latticeArea basis)) :=
  isQuotientMap_quotient_mk'.surjective

/-- The symmetric-difference boundary mass defines the mass topology on
finite-perimeter complement classes. -/
@[instance_reducible]
noncomputable def torusIndicatorMassMetric :
    MetricSpace (FinitePerimeterIndicatorClass basis) where
  dist := torusIndicatorMassDist
  dist_self := by
    rintro ⟨a, ha⟩
    obtain ⟨f, rfl⟩ := indicatorProject_surjective a
    change (torusFillingMassCost f f).toReal = 0
    rw [torusFillingMassCost_self, ENNReal.toReal_zero]
  dist_comm := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨f, rfl⟩ := indicatorProject_surjective a
    obtain ⟨g, rfl⟩ := indicatorProject_surjective b
    exact congrArg ENNReal.toReal (torusFillingMassCost_comm f g)
  dist_triangle := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    obtain ⟨f, rfl⟩ := indicatorProject_surjective a
    obtain ⟨g, rfl⟩ := indicatorProject_surjective b
    obtain ⟨h, rfl⟩ := indicatorProject_surjective c
    change torusAreaDensityPerimeter f.val ≠ ∞ at ha
    change torusAreaDensityPerimeter g.val ≠ ∞ at hb
    change torusAreaDensityPerimeter h.val ≠ ∞ at hc
    exact torusFillingMassCost_toReal_triangle f g h ha hb hc
  eq_of_dist_eq_zero := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    obtain ⟨f, rfl⟩ := indicatorProject_surjective a
    obtain ⟨g, rfl⟩ := indicatorProject_surjective b
    change torusAreaDensityPerimeter f.val ≠ ∞ at ha
    change torusAreaDensityPerimeter g.val ≠ ∞ at hb
    obtain ⟨D, hDfin, hD⟩ :=
      (torusAreaDensityPerimeter_ne_top_iff (densityParity (f.val - g.val))).mp
        (torusFillingMassCost_ne_top f g ha hb)
    let _ := hDfin
    have hMass : D.variation.real univ = 0 := by
      change (D.variation univ).toReal = 0
      rw [← torusAreaDensityPerimeter_eq_variation_univ _ D hD]
      exact hab
    have hLe := torusFillingDistance_le_mass_symmetricDifferenceBoundary f g D hD
    rw [hMass, mul_zero] at hLe
    apply FinitePerimeterIndicatorClass.ext
    change IndicatorFilling.project (latticeArea basis) f =
      IndicatorFilling.project (latticeArea basis) g
    rcases min_le_iff.mp hLe with h | h
    · exact congrArg (IndicatorFilling.project (latticeArea basis))
        (Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp h)))
    · exact (IndicatorFilling.project_eq_iff (latticeArea basis)).mpr
        (Or.inr (Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp h))))

/-- The real perimeter of a finite-perimeter complement class. -/
noncomputable def torusFinitePerimeterClassPerimeter
    (a : FinitePerimeterIndicatorClass basis) : ℝ :=
  (torusIndicatorClassPerimeter a.val).toReal

/-- The flat distance is bounded by the Poincaré constant times the
symmetric-difference mass distance. -/
theorem torusIndicatorFlatDist_le_massDist
    (a b : FinitePerimeterIndicatorClass basis) :
    torusIndicatorFlatDist a.val b.val ≤
      torusFillingPoincareConstant basis * torusIndicatorMassDist a b := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  obtain ⟨f, rfl⟩ := indicatorProject_surjective a
  obtain ⟨g, rfl⟩ := indicatorProject_surjective b
  change torusAreaDensityPerimeter f.val ≠ ∞ at ha
  change torusAreaDensityPerimeter g.val ≠ ∞ at hb
  obtain ⟨D, hDfin, hD⟩ :=
    (torusAreaDensityPerimeter_ne_top_iff (densityParity (f.val - g.val))).mp
      (torusFillingMassCost_ne_top f g ha hb)
  let _ := hDfin
  calc
    torusIndicatorFlatDist (IndicatorFilling.project (latticeArea basis) f)
        (IndicatorFilling.project (latticeArea basis) g) =
        torusFillingFlatCost f g := rfl
    _ ≤ torusFillingDistance f g := (torusFillingFlatCost_comparison f g).1
    _ ≤ torusFillingPoincareConstant basis * D.variation.real univ :=
      torusFillingDistance_le_mass_symmetricDifferenceBoundary f g D hD
    _ = torusFillingPoincareConstant basis *
        torusIndicatorMassDist
          ⟨IndicatorFilling.project (latticeArea basis) f, ha⟩
          ⟨IndicatorFilling.project (latticeArea basis) g, hb⟩ := by
      change torusFillingPoincareConstant basis * D.variation.real univ =
        torusFillingPoincareConstant basis * (torusFillingMassCost f g).toReal
      rw [torusFillingMassCost, torusAreaDensityPerimeter_eq_variation_univ _ D hD,
        Measure.real_def]

/-- The symmetric-difference mass controls the absolute change of the two
endpoint perimeters. -/
theorem abs_classPerimeter_sub_le_massDist
    (a b : FinitePerimeterIndicatorClass basis) :
    |torusFinitePerimeterClassPerimeter a - torusFinitePerimeterClassPerimeter b| ≤
      torusIndicatorMassDist a b := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  obtain ⟨f, rfl⟩ := indicatorProject_surjective a
  obtain ⟨g, rfl⟩ := indicatorProject_surjective b
  change torusAreaDensityPerimeter f.val ≠ ∞ at ha
  change torusAreaDensityPerimeter g.val ≠ ∞ at hb
  obtain ⟨U, hUfin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff f.val).mp ha
  obtain ⟨V, hVfin, hV⟩ := (torusAreaDensityPerimeter_ne_top_iff g.val).mp hb
  let _ := hUfin
  let _ := hVfin
  obtain ⟨D, hDfin, hD, _⟩ :=
    exists_torusAreaIndicator_symmetricDifferenceBoundary f g U V hU hV
  let _ := hDfin
  change |(torusAreaDensityPerimeter f.val).toReal -
      (torusAreaDensityPerimeter g.val).toReal| ≤ (torusFillingMassCost f g).toReal
  rw [torusAreaDensityPerimeter_eq_variation_univ f.val U hU,
    torusAreaDensityPerimeter_eq_variation_univ g.val V hV, torusFillingMassCost,
    torusAreaDensityPerimeter_eq_variation_univ _ D hD]
  exact abs_mass_sub_le_mass_symmetricDifferenceBoundary f g U V D hU hV hD

end MinMax.FlatTorus
