import MinMax.FlatTorus.TorusDyadicPrefixPath
import MinMax.FlatTorus.TorusMassTranslation

/-!
# Concatenating localized torus mass paths

After discarding each successive square's contribution, the remaining
indicator vanishes outside the unprocessed squares. Symmetric difference
translates the next path isometrically back to the original class.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

variable {basis : LatticeBasis}

private abbrev π (basis : LatticeBasis) (p : Plane) : Torus basis := p

/-- A localized mass path can start at any base class. Its distance from
the base is the perimeter of the modification at that parameter. -/
theorem exists_torusMass_path_translate (a b : FinitePerimeterIndicatorClass basis) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∀ γ : Path (finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)) b,
      ∃ γ' : Path a (torusMassSymmetricDifference b a),
        ∀ t, dist a (γ' t) = torusFinitePerimeterClassPerimeter (γ t) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  intro γ
  let γ₁ := γ.map (isometry_torusMassSymmetricDifference_right a).continuous
  refine ⟨γ₁.cast (torusMassSymmetricDifference_empty_left a).symm rfl, fun t => ?_⟩
  change torusIndicatorMassDist a (torusMassSymmetricDifference (γ t) a) = _
  rw [torusMassSymmetricDifference_comm (γ t) a, torusIndicatorMassDist_symmetricDifference_apply]

/-- A localized path for the difference of two indicators joins their
classes with the same bound on distance from the first endpoint. -/
theorem exists_torusMass_path_of_square_difference
    (p q : FinitePerimeterFilling basis) (o : Plane) {r : ℝ} (hr : 0 ≤ r)
    (hSupport : ∀ᵐ x ∂latticeArea basis, x ∉ π basis '' planarDyadicSquare o r → p.val.val x = q.val.val x)
    (M : ℝ) :
    letI := torusIndicatorMassMetric (basis := basis)
    (∃ z : FinitePerimeterIndicatorClass basis,
      z.val = IndicatorFilling.project (latticeArea basis)
        (torusDyadicPrefixFilling (torusFillingSymmetricDifference q.val p.val) o r 0 1) ∧
      ∃ γ : Path (finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)) z,
        ∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤ M) →
    ∃ γ : Path (finitePerimeterIndicatorClass p) (finitePerimeterIndicatorClass q),
      ∀ t, dist (finitePerimeterIndicatorClass p) (γ t) ≤ M := by
  let _ := torusIndicatorMassMetric (basis := basis)
  rintro ⟨z, hz, γ, hγ⟩
  let d := torusFillingSymmetricDifference q.val p.val
  have hCut : torusDyadicPrefixFilling d o r 0 1 = d := by
    let S := π basis '' planarDyadicPrefix o r 0 1
    have hS : MeasurableSet S := measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _)
    have hFull : S = π basis '' planarDyadicSquare o r := congrArg (π basis '' ·)
      (by simpa using planarDyadicPrefix_full o hr 0)
    apply Subtype.ext
    change densitySplice S hS 0 d.val = d.val
    apply Lp.ext
    filter_upwards [ae_densitySplice_zero_eq_indicator S hS d.val, hSupport,
      ae_densityParity_sub_eq_abs_sub p.val.val q.val.val p.val.property q.val.property] with x hs hx hd
    change d.val x = |q.val.val x - p.val.val x| at hd
    rw [hs]
    by_cases hm : x ∈ S
    · exact indicator_of_mem hm _
    · rw [indicator_of_notMem hm, hd, hx (by rwa [← hFull]), sub_self, abs_zero]
  let f : FinitePerimeterFilling basis := ⟨d, torusFillingMassCost_ne_top q.val p.val q.property p.property⟩
  have hz' : z = finitePerimeterIndicatorClass f := by
    apply FinitePerimeterIndicatorClass.ext
    rw [hz, hCut]
    rfl
  have hEnd : torusMassSymmetricDifference z (finitePerimeterIndicatorClass p) = finitePerimeterIndicatorClass q := by
    apply FinitePerimeterIndicatorClass.ext
    rw [hz', torusMassSymmetricDifference_project]
    exact congrArg (IndicatorFilling.project (latticeArea basis))
      (torusFillingSymmetricDifference_involutive_right q.val p.val)
  obtain ⟨γ', hDist⟩ := exists_torusMass_path_translate (finitePerimeterIndicatorClass p) z γ
  exact ⟨γ'.cast rfl hEnd.symm, fun t => (hDist t).trans_le (hγ t)⟩

private theorem torusFillingSymmetricDifference_restrict_compl
    (u : IndicatorFilling (latticeArea basis)) (S : Set (Torus basis)) (hS : MeasurableSet S) :
    torusFillingSymmetricDifference u (torusRestrictedFilling u S hS) =
      torusRestrictedFilling u Sᶜ hS.compl := by
  let v := torusRestrictedFilling u S hS
  apply Subtype.ext
  change densityParity (u.val - v.val) = densitySplice Sᶜ hS.compl 0 u.val
  apply Lp.ext
  filter_upwards [ae_densityParity_sub_eq_abs_sub v.val u.val v.property u.property,
    ae_densitySplice_zero_eq_indicator S hS u.val,
    ae_densitySplice_zero_eq_indicator Sᶜ hS.compl u.val, u.property] with x hx hV hW hIndicator
  change v.val x = S.indicator u.val x at hV
  rw [hx, hV, hW]
  by_cases h : x ∈ S
  · rw [indicator_of_mem h, indicator_of_notMem (show x ∉ Sᶜ from fun hn => hn h), sub_self, abs_zero]
  · rw [indicator_of_notMem h, indicator_of_mem (show x ∈ Sᶜ from h), sub_zero]
    rcases hIndicator with hZero | hOne
    · simp [hZero]
    · simp [hOne]

/-- A finite cover by squares on which localized mass paths are available
gives a mass path to every finite-perimeter torus class. -/
theorem torusMass_pathConnected_of_square_paths
    (r : ℝ) (s : Finset Plane)
    (hCover : (⋃ o ∈ s, π basis '' planarDyadicSquare o r) = univ) :
    letI := torusIndicatorMassMetric (basis := basis)
    (∀ o ∈ s, ∀ u : FinitePerimeterFilling basis,
      ∃ z : FinitePerimeterIndicatorClass basis,
        z.val = IndicatorFilling.project (latticeArea basis) (torusDyadicPrefixFilling u.val o r 0 1) ∧
        Joined (finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)) z) →
      PathConnectedSpace (FinitePerimeterIndicatorClass basis) := by
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  let empty := finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)
  let A (o : Plane) := π basis '' planarDyadicSquare o r
  let C (t : Finset Plane) := ⋃ o ∈ t, A o
  let Local (t : Finset Plane) : Prop := ∀ o ∈ t, ∀ u : FinitePerimeterFilling basis,
    ∃ z : FinitePerimeterIndicatorClass basis,
      z.val = IndicatorFilling.project (latticeArea basis) (torusDyadicPrefixFilling u.val o r 0 1) ∧
      Joined empty z
  intro hLocal
  have hAux (t : Finset Plane) (ht : Local t) (u : FinitePerimeterFilling basis)
      (hu : ∀ᵐ q ∂latticeArea basis, q ∉ C t → u.val.val q = 0) :
      Joined empty (finitePerimeterIndicatorClass u) := by
    induction t using Finset.induction_on generalizing u with
    | empty =>
        have hZero : u.val.val = 0 := by
          apply Lp.ext
          filter_upwards [hu, Lp.coeFn_zero (E := ℝ) (p := 1) (μ := latticeArea basis)] with q hq hz
          exact (hq (by simp [C])).trans (show (0 : ℝ) = (0 : Lp ℝ 1 (latticeArea basis)) q by simpa using hz.symm)
        have hClass : finitePerimeterIndicatorClass u = empty := by
          apply FinitePerimeterIndicatorClass.ext
          apply congrArg (IndicatorFilling.project (latticeArea basis))
          exact Subtype.ext hZero
        rw [hClass]
    | @insert o t hot ih =>
        let f := torusDyadicPrefixFilling u.val o r 0 1
        have hRegion : planarDyadicPrefix o r 0 1 = planarDyadicSquare o r := by
          rw [show (1 : ℕ) = 0 + 1 from rfl, planarDyadicPrefix_succ, planarDyadicPrefix_zero,
            empty_union, planarDyadicCell_zero]
        have hA : MeasurableSet (A o) :=
          measurableSet_image_torusProjection (measurableSet_planarDyadicSquare _ _)
        have hF : f = torusRestrictedFilling u.val (A o) hA := by
          apply Subtype.ext
          exact densitySplice_congr_set (congrArg (π basis '' ·) hRegion)
            (measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _)) hA 0 u.val.val
        obtain ⟨z, hz, hzPath⟩ := ht o (Finset.mem_insert_self o t) u
        have hf : torusAreaDensityPerimeter f.val ≠ ⊤ := by
          have h := z.property
          rw [hz, torusIndicatorClassPerimeter_project] at h
          exact h
        let cut : FinitePerimeterFilling basis := ⟨f, hf⟩
        have hzCut : z = finitePerimeterIndicatorClass cut := FinitePerimeterIndicatorClass.ext hz
        let uRest : FinitePerimeterFilling basis := ⟨torusFillingSymmetricDifference u.val f,
          torusFillingMassCost_ne_top u.val f u.property hf⟩
        have hRest : ∀ᵐ q ∂latticeArea basis, q ∉ C t → uRest.val.val q = 0 := by
          have hU : uRest.val = torusRestrictedFilling u.val (A o)ᶜ hA.compl := by
            change torusFillingSymmetricDifference u.val f = _
            rw [hF, torusFillingSymmetricDifference_restrict_compl]
          filter_upwards [hu, ae_densitySplice_zero_eq_indicator (A o)ᶜ hA.compl u.val.val]
            with q hq hValue hOutside
          rw [hU]
          change densitySplice (A o)ᶜ hA.compl 0 u.val.val q = 0
          rw [hValue]
          by_cases hMem : q ∈ A o
          · exact indicator_of_notMem (show q ∉ (A o)ᶜ from fun hn => hn hMem) _
          · rw [indicator_of_mem (show q ∈ (A o)ᶜ from hMem)]
            apply hq
            simp [C, hMem, show q ∉ ⋃ p ∈ t, A p from hOutside]
        have ht' : Local t := fun p hp => ht p (Finset.mem_insert_of_mem hp)
        obtain ⟨γ⟩ := ih ht' uRest hRest
        have hRecover : torusMassSymmetricDifference (finitePerimeterIndicatorClass uRest)
            (finitePerimeterIndicatorClass cut) = finitePerimeterIndicatorClass u := by
          apply FinitePerimeterIndicatorClass.ext
          rw [torusMassSymmetricDifference_project]
          exact congrArg (IndicatorFilling.project (latticeArea basis))
            (torusFillingSymmetricDifference_involutive_right u.val f)
        obtain ⟨γ₀⟩ := hzPath
        obtain ⟨γ₁, _⟩ := exists_torusMass_path_translate (finitePerimeterIndicatorClass cut)
          (finitePerimeterIndicatorClass uRest) γ
        exact ⟨γ₀.trans (γ₁.cast hzCut hRecover.symm)⟩
  refine ⟨⟨empty⟩, fun a b => ?_⟩
  have hJoin (a : FinitePerimeterIndicatorClass basis) : Joined empty a := by
    rcases a with ⟨a, ha⟩
    obtain ⟨u, rfl⟩ := Quotient.mk''_surjective a
    let f : FinitePerimeterFilling basis := ⟨u, ha⟩
    have hC : C s = univ := hCover
    exact hAux s hLocal f (Eventually.of_forall fun q hq =>
      False.elim (hq (by rw [hC]; exact mem_univ q)))
  exact (hJoin a).symm.trans (hJoin b)

end MinMax.FlatTorus
