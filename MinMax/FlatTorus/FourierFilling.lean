import MinMax.FlatTorus.NodalSets
import MinMax.VolumeSpectrum.NegativeFilling
import MinMax.VolumeSpectrum.IndicatorCover

/-!
# The Fourier family of fillings

Real Fourier polynomials form a finite-dimensional subspace of continuous
real functions. On its unit sphere their negative sublevel indicators depend
continuously on the polynomial in L¹ and negation exchanges complements.
-/

namespace MinMax.FlatTorus.LatticePolygon

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis} (P : LatticePolygon basis)

/-- Pass from the conjugation-fixed complex functions to continuous real
functions on the flat torus. -/
noncomputable def toContinuousReal : P.realFourierSpace →ₗ[ℝ] C(Torus basis, ℝ) where
  toFun f := ⟨fun x => (f.val.val x).re,
    Complex.continuous_re.comp (P.continuous_of_mem_fourierSpace f.val.property)⟩
  map_add' f g := by
    ext x
    exact Complex.add_re _ _
  map_smul' r f := by
    ext x
    exact Complex.reCLM.map_smul r (f.val.val x)

@[simp] theorem toContinuousReal_apply (f : P.realFourierSpace) (x : Torus basis) :
    P.toContinuousReal f x = (f.val.val x).re := rfl

theorem toContinuousReal_injective : Function.Injective P.toContinuousReal := by
  intro f g heq
  apply Subtype.ext
  apply Subtype.ext
  funext x
  apply Complex.ext
  · exact congrArg (fun k : C(Torus basis, ℝ) => k x) heq
  · rw [(P.mem_realFourierSpace_iff f.val).mp f.property x,
      (P.mem_realFourierSpace_iff g.val).mp g.property x]

/-- The paper's real Fourier space with the uniform norm topology. -/
noncomputable def continuousRealFourierSpace : Submodule ℝ C(Torus basis, ℝ) :=
  LinearMap.range P.toContinuousReal

theorem finrank_continuousRealFourierSpace :
    Module.finrank ℝ P.continuousRealFourierSpace = P.latticePointCount :=
  (LinearMap.finrank_range_of_inj P.toContinuousReal_injective).trans P.finrank_realFourierSpace

instance : FiniteDimensional ℝ P.continuousRealFourierSpace := by
  apply Module.finite_of_finrank_pos
  rw [P.finrank_continuousRealFourierSpace]
  have h := P.card_add_one_le_latticePointCount ∅ (by simp) (by simp)
  exact Nat.succ_le_iff.mp (by simpa only [Finset.card_empty, zero_add] using h)

/-- A nonzero continuous real Fourier polynomial has a complex representative
in the same frequency space with the same nodal set. -/
theorem exists_complexFourier_sameNodalSet (f : P.continuousRealFourierSpace) (hf : f ≠ 0) :
    ∃ g ∈ P.fourierSpace, g ≠ 0 ∧ ∀ x, f.val x = 0 ↔ g x = 0 := by
  obtain ⟨g, hg⟩ := f.property
  have hnonzero : g.val.val ≠ 0 := by
    intro hz
    apply hf
    apply Subtype.ext
    rw [← hg]
    ext x
    simp [hz]
  refine ⟨g.val.val, g.val.property, hnonzero, fun x => ?_⟩
  rw [← hg, P.toContinuousReal_apply]
  refine ⟨fun h => Complex.ext ?_ ?_, fun h => by rw [h, Complex.zero_re]⟩
  · simpa only [Complex.zero_re] using h
  · simpa only [Complex.zero_im] using (P.mem_realFourierSpace_iff g.val).mp g.property x

/-- The zero set of a nonzero real Fourier polynomial is null for flat area. -/
theorem latticeArea_realNodal_eq_zero (f : P.continuousRealFourierSpace) (hf : f ≠ 0) :
    latticeArea basis {x | f.val x = 0} = 0 := by
  obtain ⟨g, hg, hnonzero, heq⟩ := P.exists_complexFourier_sameNodalSet f hf
  rw [Set.ext heq]
  exact P.latticeArea_nodal_eq_zero hg hnonzero

theorem continuousAt_realFourierFilling (f : P.continuousRealFourierSpace) (hf : f ≠ 0) :
    ContinuousAt (fun g : P.continuousRealFourierSpace => negativeFilling (latticeArea basis) g.val) f :=
  (continuousAt_negativeFilling (latticeArea basis) f.val
    (P.latticeArea_realNodal_eq_zero f hf)).comp continuous_subtype_val.continuousAt

private theorem unitFourier_ne_zero
    (f : EquivariantSphere.UnitSphere P.continuousRealFourierSpace) : f.val ≠ 0 := by
  intro hz
  have hnorm : ‖f.val.val‖ = 1 := f.property
  have hf : f.val.val = 0 := congrArg (fun g : P.continuousRealFourierSpace => g.val) hz
  rw [hf, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- The family of negative sublevel indicators on the unit Fourier sphere. -/
noncomputable def fourierSphereFilling :
    C(EquivariantSphere.UnitSphere P.continuousRealFourierSpace, Lp ℝ 1 (latticeArea basis)) where
  toFun f := negativeFilling (latticeArea basis) f.val.val
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro f
    exact (P.continuousAt_realFourierFilling f.val (P.unitFourier_ne_zero f)).comp
      continuous_subtype_val.continuousAt

/-- The antipodal polynomial produces the complementary filling. -/
theorem fourierSphereFilling_antipode
    (f : EquivariantSphere.UnitSphere P.continuousRealFourierSpace) :
    P.fourierSphereFilling (EquivariantSphere.antipode f) =
      Lp.const 1 (latticeArea basis) (1 : ℝ) - P.fourierSphereFilling f := by
  change negativeFilling (latticeArea basis) (-f.val.val) =
    Lp.const 1 (latticeArea basis) (1 : ℝ) - negativeFilling (latticeArea basis) f.val.val
  exact negativeFilling_neg (latticeArea basis) _
    (P.latticeArea_realNodal_eq_zero f.val (P.unitFourier_ne_zero f))

/-- Every polygon meeting the point-count threshold supplies a continuous
family on the p-sphere whose antipodes give complementary fillings. -/
theorem exists_fourierFilling_on_sphere {p : ℕ} (hp : p + 1 ≤ P.latticePointCount) :
    ∃ A : EuclideanSpace ℝ (Fin (p + 1)) →ₗ[ℝ] P.continuousRealFourierSpace,
      Function.Injective A ∧
      ∃ Φ : C(EquivariantSphere.UnitSphere (EuclideanSpace ℝ (Fin (p + 1))),
          Lp ℝ 1 (latticeArea basis)),
        (∀ f, Φ f = negativeFilling (latticeArea basis) (A f.val).val) ∧
        ∀ f, Φ (EquivariantSphere.antipode f) =
          Lp.const 1 (latticeArea basis) (1 : ℝ) - Φ f := by
  let source := (EuclideanSpace.basisFun (Fin (p + 1)) ℝ).toBasis
  let target := Module.finBasis ℝ P.continuousRealFourierSpace
  let e := Fin.castLEEmb (show p + 1 ≤ Module.finrank ℝ P.continuousRealFourierSpace by
    rwa [P.finrank_continuousRealFourierSpace])
  let A := source.constr ℝ (target ∘ e)
  have hA : Function.Injective A :=
    source.injective_constr_of_linearIndependent (target.linearIndependent.comp _ e.injective)
  have hnonzero (f : EquivariantSphere.UnitSphere (EuclideanSpace ℝ (Fin (p + 1)))) :
      A f.val ≠ 0 := by
    intro h
    have hz : f.val = 0 := hA (h.trans A.map_zero.symm)
    exact zero_ne_one (by simpa only [hz, norm_zero] using f.property)
  let Φ : C(EquivariantSphere.UnitSphere (EuclideanSpace ℝ (Fin (p + 1))),
      Lp ℝ 1 (latticeArea basis)) :=
    ⟨fun f => negativeFilling (latticeArea basis) (A f.val).val,
      continuous_iff_continuousAt.mpr fun f =>
        (P.continuousAt_realFourierFilling (A f.val) (hnonzero f)).comp
          (f := fun g : EquivariantSphere.UnitSphere
            (EuclideanSpace ℝ (Fin (p + 1))) => A g.val)
          (A.continuous_of_finiteDimensional.comp continuous_subtype_val).continuousAt⟩
  refine ⟨A, hA, Φ, fun _ => rfl, fun f => ?_⟩
  change negativeFilling (latticeArea basis) (A (-f.val)).val =
    Lp.const 1 (latticeArea basis) (1 : ℝ) - negativeFilling (latticeArea basis) (A f.val).val
  rw [A.map_neg]
  exact negativeFilling_neg (latticeArea basis) _
    (P.latticeArea_realNodal_eq_zero (A f.val) (hnonzero f))

/-- The Fourier filling family pulls the complement cover back to the
antipodal cover of the parameter projective space. -/
theorem exists_fourierFilling_projective_pullback {p : ℕ} (hp : p + 1 ≤ P.latticePointCount) :
    let E := EuclideanSpace ℝ (Fin (p + 1))
    let μ := latticeArea basis
    ∃ A : E →ₗ[ℝ] P.continuousRealFourierSpace,
      Function.Injective A ∧
      ∃ b : C(EquivariantSphere.AntipodalQuotient E, IndicatorFilling.ComplementQuotient μ),
        ∃ e : EquivariantSphere.UnitSphere E ≃ₜ
            {z : EquivariantSphere.AntipodalQuotient E × IndicatorFilling μ //
              b z.1 = IndicatorFilling.project μ z.2},
          (∀ v, (e v).val.1 = EquivariantSphere.projectivize v) ∧
          ∀ v, (e v).val.2.val = negativeFilling μ (A v.val).val := by
  intro E μ
  have hμ : μ univ ≠ 0 := by
    change latticeArea basis univ ≠ 0
    rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
    exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
  obtain ⟨A, hA, Φ, hΦ, hodd⟩ := P.exists_fourierFilling_on_sphere hp
  have h01 (v : EquivariantSphere.UnitSphere E) : ∀ᵐ x ∂μ, Φ v x = 0 ∨ Φ v x = 1 := by
    rw [hΦ]
    exact (negativeIndicatorFilling μ (A v.val).val).property
  obtain ⟨b, e, hproj, he⟩ := IndicatorFilling.exists_projective_pullback μ hμ Φ h01 hodd
  exact ⟨A, hA, b, e, hproj, fun v => (he v).trans (hΦ v)⟩

end MinMax.FlatTorus.LatticePolygon
