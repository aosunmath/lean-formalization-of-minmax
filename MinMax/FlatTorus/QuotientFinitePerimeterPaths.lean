import MinMax.FlatTorus.AffineNonconstantFourier
import MinMax.FlatTorus.QuotientFillingDescent

/-!
# Paths of quotient fillings with finite lifted perimeter

Use invariant Fourier superlevels for the path upstairs, then descend
it through the homeomorphism of quotient and invariant fillings.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set Topology
open scoped ENNReal unitInterval

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Quotient indicator fillings whose torus lift has finite perimeter. -/
abbrev QuotientFinitePerimeterFilling : Type :=
  letI := A.torusMulAction
  {f : IndicatorFilling (torusOrbitArea G basis) //
    torusAreaDensityPerimeter (liftTorusOrbitFilling f).val ≠ ∞}

omit [Finite G] in
private theorem ae_affineInvariant_emptyFinitePerimeterFilling (g : G) :
    ∀ᵐ x ∂latticeArea basis,
      (emptyFinitePerimeterFilling basis).val.val (A.smulHomeomorph g⁻¹ x) =
        (emptyFinitePerimeterFilling basis).val.val x := by
  let _ := A.torusMulAction
  have h := Lp.coeFn_zero (E := ℝ) (p := 1) (μ := latticeArea basis)
  have hG := (A.measurePreserving_flatArea_torusMulAction g⁻¹).quasiMeasurePreserving.ae h
  filter_upwards [h, hG] with x hx hGx
  change (0 : Lp ℝ 1 (latticeArea basis)) (g⁻¹ • x) = (0 : Lp ℝ 1 (latticeArea basis)) x
  exact hGx.trans hx.symm

/-- The empty filling of the quotient, obtained by descending the empty torus filling. -/
noncomputable def emptyQuotientFinitePerimeterFilling : A.QuotientFinitePerimeterFilling := by
  let _ := A.torusMulAction
  let E := A.quotientFillingHomeomorphInvariant
  let z : {F : IndicatorFilling (latticeArea basis) //
      ∀ g : G, ∀ᵐ x ∂latticeArea basis, F.val (A.smulHomeomorph g⁻¹ x) = F.val x} :=
    ⟨(emptyFinitePerimeterFilling basis).val, A.ae_affineInvariant_emptyFinitePerimeterFilling⟩
  refine ⟨E.symm z, ?_⟩
  have h := congrArg Subtype.val (E.apply_symm_apply z)
  change liftTorusOrbitFilling (E.symm z) = (emptyFinitePerimeterFilling basis).val at h
  rw [h]
  exact (emptyFinitePerimeterFilling basis).property

@[simp] theorem liftTorusOrbitFilling_emptyQuotientFinitePerimeterFilling :
    letI := A.torusMulAction
    liftTorusOrbitFilling A.emptyQuotientFinitePerimeterFilling.val =
      (emptyFinitePerimeterFilling basis).val := by
  let _ := A.torusMulAction
  let z : {F : IndicatorFilling (latticeArea basis) //
      ∀ g : G, ∀ᵐ x ∂latticeArea basis, F.val (A.smulHomeomorph g⁻¹ x) = F.val x} :=
    ⟨(emptyFinitePerimeterFilling basis).val, A.ae_affineInvariant_emptyFinitePerimeterFilling⟩
  exact congrArg Subtype.val (A.quotientFillingHomeomorphInvariant.apply_symm_apply z)

omit [Finite G] in
private theorem ae_affineInvariant_negativeIndicatorFilling (u : C(Torus basis, ℝ))
    (hu : letI := A.torusMulAction; ∀ (g : G) (x : Torus basis), u (g • x) = u x)
    (g : G) : ∀ᵐ x ∂latticeArea basis,
      (negativeIndicatorFilling (latticeArea basis) u).val (A.smulHomeomorph g⁻¹ x) =
        (negativeIndicatorFilling (latticeArea basis) u).val x := by
  let _ := A.torusMulAction
  let μ := latticeArea basis
  have h : (⇑(negativeIndicatorFilling μ u).val : Torus basis → ℝ) =ᵐ[μ]
      (negativeSet u).indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := measurableSet_negativeSet u)
      (hμs := measure_ne_top _ _) (c := (1 : ℝ))
  have hG := (A.measurePreserving_flatArea_torusMulAction g⁻¹).quasiMeasurePreserving.ae h
  filter_upwards [h, hG] with x hx hGx
  change (negativeIndicatorFilling μ u).val (g⁻¹ • x) = (negativeIndicatorFilling μ u).val x
  rw [show (negativeIndicatorFilling μ u).val (g⁻¹ • x) = _ from hGx,
    show (negativeIndicatorFilling μ u).val x = _ from hx]
  have he : g⁻¹ • x ∈ negativeSet u ↔ x ∈ negativeSet u := by
    change u (g⁻¹ • x) < 0 ↔ u x < 0
    rw [hu]
  by_cases hm : x ∈ negativeSet u
  · rw [indicator_of_mem (he.mpr hm), indicator_of_mem hm]
  · rw [indicator_of_notMem (hm ∘ he.mp), indicator_of_notMem hm]

/-- Every quotient indicator with finite lifted perimeter has an `L¹`-continuous
path to the empty filling through the same quotient space. -/
theorem quotientFinitePerimeterFilling_joined_empty (f : A.QuotientFinitePerimeterFilling) :
    Joined f A.emptyQuotientFinitePerimeterFilling := by
  let _ := A.torusMulAction
  let E := A.quotientFillingHomeomorphInvariant
  let f' : FinitePerimeterFilling basis := ⟨liftTorusOrbitFilling f.val, f.property⟩
  obtain ⟨P, p, hp, hInvP⟩ := A.exists_nonconstant_invariant_fourier
  obtain ⟨γ, hγ⟩ := finitePerimeterFilling_exists_fourier_path f' P p hp
  have hInv (s : I) (g : G) : ∀ᵐ x ∂latticeArea basis,
      (γ s).val.val (A.smulHomeomorph g⁻¹ x) = (γ s).val.val x := by
    obtain ⟨t, ht⟩ := hγ s
    rw [ht]
    let u := (P.fourierThreshold p t).val
    let B := negativeIndicatorFilling (latticeArea basis) u
    have hu (k : G) (x : Torus basis) : u (k • x) = u x := by
      change t - p.val (k • x) = t - p.val x
      rw [hInvP]
    have hB := A.ae_affineInvariant_negativeIndicatorFilling u hu g
    have hProd := IndicatorFilling.coeFn_inter f'.val B
    have hProdG := (A.measurePreserving_flatArea_torusMulAction g⁻¹).quasiMeasurePreserving.ae hProd
    have hF := A.ae_affineInvariant_liftTorusOrbitFilling g f.val
    filter_upwards [hProd, hProdG, hB, hF] with x hx hG hxB hxF
    change (f'.val.inter B).val (g⁻¹ • x) = (f'.val.inter B).val x
    rw [show (f'.val.inter B).val (g⁻¹ • x) = _ from hG,
      show (f'.val.inter B).val x = _ from hx]
    exact congrArg₂ (· * ·) hxF hxB
  let Γ s := E.symm ⟨(γ s).val, hInv s⟩
  have hLift (s : I) : liftTorusOrbitFilling (Γ s) = (γ s).val := by
    exact congrArg Subtype.val (E.apply_symm_apply ⟨(γ s).val, hInv s⟩)
  let F (s : I) : A.QuotientFinitePerimeterFilling := ⟨Γ s, by
    change torusAreaDensityPerimeter (liftTorusOrbitFilling (Γ s)).val ≠ ∞
    rw [hLift]
    exact (γ s).property⟩
  have hCont : Continuous F :=
    (E.symm.continuous.comp ((continuous_subtype_val.comp γ.continuous).subtype_mk _)).subtype_mk _
  have hStart : F 0 = f := by
    apply Subtype.ext
    apply liftTorusOrbitFilling_injective
    change liftTorusOrbitFilling (Γ 0) = _
    rw [hLift, γ.source]
  have hEnd : F 1 = A.emptyQuotientFinitePerimeterFilling := by
    apply Subtype.ext
    change E.symm ⟨(γ 1).val, hInv 1⟩ = E.symm ⟨(emptyFinitePerimeterFilling basis).val,
      A.ae_affineInvariant_emptyFinitePerimeterFilling⟩
    exact congrArg E.symm (Subtype.ext (congrArg (fun k : FinitePerimeterFilling basis => k.val) γ.target))
  exact ⟨⟨⟨F, hCont⟩, hStart, hEnd⟩⟩

instance quotientFinitePerimeterFilling_pathConnectedSpace :
    PathConnectedSpace A.QuotientFinitePerimeterFilling :=
  ⟨⟨A.emptyQuotientFinitePerimeterFilling⟩, fun f g =>
    (A.quotientFinitePerimeterFilling_joined_empty f).trans (A.quotientFinitePerimeterFilling_joined_empty g).symm⟩

/-- The complement classes with finite lifted perimeter form a path-connected set. -/
theorem isPathConnected_quotientFinitePerimeterFillingClasses :
    letI := A.torusMulAction
    IsPathConnected {q : IndicatorFilling.ComplementQuotient (torusOrbitArea G basis) |
      ∃ f : A.QuotientFinitePerimeterFilling, IndicatorFilling.project (torusOrbitArea G basis) f.val = q} := by
  let _ := A.torusMulAction
  let q : A.QuotientFinitePerimeterFilling → IndicatorFilling.ComplementQuotient (torusOrbitArea G basis) :=
    fun f => IndicatorFilling.project (torusOrbitArea G basis) f.val
  change IsPathConnected (range q)
  exact isPathConnected_range (continuous_quotient_mk'.comp continuous_subtype_val)

end MinMax.FlatTorus.AffineTorusAction
