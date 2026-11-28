import MinMax.FlatTorus.LatticePolygon
import MinMax.FlatTorus.TrigonometricZeros
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Fourier characters on the flat torus

The lattice quotient is the topological additive group `ℝ² / Λ`. The phase
attached to a lattice vector `z` is the determinant of `z, x` in lattice
coordinates, taken modulo one. In a positively oriented basis, this is the
Euclidean determinant divided by the covolume.
-/

namespace MinMax.FlatTorus

/-- The topological additive quotient of the plane by the lattice. -/
abbrev Torus (basis : LatticeBasis) :=
  Plane ⧸ (lattice basis).toAddSubgroup

/-- A compact closure of the lattice fundamental domain surjects onto the torus. -/
instance (basis : LatticeBasis) : CompactSpace (Torus basis) := by
  let domain : Set Plane := closure (ZSpan.fundamentalDomain basis)
  have hcompact : IsCompact domain := (ZSpan.fundamentalDomain_isBounded basis).isCompact_closure
  let quotient : Plane → Torus basis := QuotientAddGroup.mk
  have himage : quotient '' domain = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      refine ⟨ZSpan.fract basis x, subset_closure (ZSpan.fract_mem_fundamentalDomain basis x), ?_⟩
      change ((ZSpan.fract basis x : Plane) : Torus basis) = (x : Torus basis)
      have hzero : ((ZSpan.floor basis x : Plane) : Torus basis) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr (ZSpan.floor basis x).property
      rw [ZSpan.fract_apply, QuotientAddGroup.mk_sub, hzero, sub_zero]
  exact ⟨himage ▸ hcompact.image QuotientAddGroup.continuous_mk⟩

/-- The determinant in lattice coordinates, as a linear functional of its second argument. -/
noncomputable def detInBasis (basis : LatticeBasis) (z : Plane) : Plane →ₗ[ℝ] ℝ :=
  basis.repr z 0 • basis.coord 1 - basis.repr z 1 • basis.coord 0

theorem detInBasis_apply (basis : LatticeBasis) (z x : Plane) :
    detInBasis basis z x =
      basis.repr z 0 * basis.repr x 1 - basis.repr z 1 * basis.repr x 0 := by
  simp [detInBasis, Module.Basis.coord_apply]

/-- Change of oriented area from lattice coordinates to Euclidean coordinates. -/
theorem euclideanDet_eq_basisDet_mul (basis : LatticeBasis) (z x : Plane) :
    z 0 * x 1 - z 1 * x 0 =
      ((basis 0) 0 * (basis 1) 1 - (basis 0) 1 * (basis 1) 0) * detInBasis basis z x := by
  have hcoord (v : Plane) (i : Fin 2) :
      v i = basis.repr v 0 * (basis 0) i + basis.repr v 1 * (basis 1) i := by
    simpa only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_apply] using
      (congrArg (fun v : Plane => v i) (basis.sum_equivFun v)).symm
  rw [detInBasis_apply]
  conv_lhs => rw [hcoord z 0, hcoord z 1, hcoord x 0, hcoord x 1]
  ring

/-- The integer determinant of two lattice vectors in lattice coordinates. -/
noncomputable def latticeFrequency (basis : LatticeBasis) (z w : lattice basis) : ℤ :=
  let coords := (basis.restrictScalars ℤ).repr
  coords z 0 * coords w 1 - coords z 1 * coords w 0

theorem latticeFrequency_cast (basis : LatticeBasis) (z w : lattice basis) :
    (latticeFrequency basis z w : ℝ) = detInBasis basis z w := by
  have hcoord (v : lattice basis) (i : Fin 2) :
      ((basis.restrictScalars ℤ).repr v i : ℝ) = basis.repr (v : Plane) i :=
    basis.restrictScalars_repr_apply ℤ v i
  simp only [latticeFrequency, Int.cast_sub, Int.cast_mul, hcoord, detInBasis_apply]

/-- The character's phase descends to the torus since the determinant is integral on lattice pairs. -/
noncomputable def torusPhase (basis : LatticeBasis) (z : lattice basis) :
    Torus basis →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift (lattice basis).toAddSubgroup
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (detInBasis basis z).toAddMonoidHom) fun w hw => by
      change ((detInBasis basis z w : ℝ) : AddCircle (1 : ℝ)) = 0
      exact (AddCircle.coe_eq_zero_iff _).mpr
        ⟨latticeFrequency basis z ⟨w, hw⟩, by
          simpa only [zsmul_one] using latticeFrequency_cast basis z ⟨w, hw⟩⟩

@[simp] theorem torusPhase_coe (basis : LatticeBasis) (z : lattice basis) (x : Plane) :
    torusPhase basis z (x : Torus basis) = (detInBasis basis z x : AddCircle (1 : ℝ)) :=
  rfl

theorem continuous_torusPhase (basis : LatticeBasis) (z : lattice basis) :
    Continuous (torusPhase basis z) := by
  apply (QuotientAddGroup.isQuotientMap_mk (lattice basis).toAddSubgroup).continuous_iff.mpr
  exact (AddCircle.continuous_mk' _).comp (detInBasis basis z).continuous_of_finiteDimensional

/-- The complex Fourier character indexed by a lattice vector. -/
noncomputable def torusCharacter (basis : LatticeBasis) (z : lattice basis) :
    AddChar (Torus basis) ℂ where
  toFun x := AddCircle.toCircle (torusPhase basis z x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [map_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem torusCharacter_coe (basis : LatticeBasis) (z : lattice basis) (x : Plane) :
    torusCharacter basis z (x : Torus basis) =
      Complex.exp ((↑(2 * Real.pi * detInBasis basis z x) : ℂ) * Complex.I) := by
  change (AddCircle.toCircle (torusPhase basis z (x : Torus basis)) : ℂ) = _
  rw [torusPhase_coe, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]

/-- Travel from the origin in a lattice direction, with parameter taken modulo one. -/
noncomputable def latticeLine (basis : LatticeBasis) (w : lattice basis) :
    AddCircle (1 : ℝ) →+ Torus basis := by
  let direction : ℝ →+ Plane :=
    { toFun := fun t => t • (w : Plane)
      map_zero' := zero_smul _ _
      map_add' := fun t s => add_smul t s _ }
  let line := (QuotientAddGroup.mk' (lattice basis).toAddSubgroup).comp direction
  refine QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ)) line ?_
  rintro _ ⟨n, rfl⟩
  change line (n • (1 : ℝ)) = 0
  have hone : line 1 = 0 := by
    change (((1 : ℝ) • (w : Plane) : Plane) : Torus basis) = 0
    rw [one_smul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr w.property
  rw [map_zsmul, hone, zsmul_zero]

@[simp] theorem latticeLine_coe (basis : LatticeBasis) (w : lattice basis) (t : ℝ) :
    latticeLine basis w (t : AddCircle (1 : ℝ)) = ((t • (w : Plane) : Plane) : Torus basis) :=
  rfl

theorem continuous_latticeLine (basis : LatticeBasis) (w : lattice basis) :
    Continuous (latticeLine basis w) := by
  apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
  change Continuous (fun t : ℝ => ((t • (w : Plane) : Plane) : Torus basis))
  exact QuotientAddGroup.continuous_mk.comp (continuous_id.smul continuous_const)

/-- A primitive lattice direction gives a one-to-one circle parameterization. -/
theorem latticeLine_injective_of_isCoprime (basis : LatticeBasis) (w : lattice basis)
    (hw : IsCoprime ((basis.restrictScalars ℤ).repr w 0) ((basis.restrictScalars ℤ).repr w 1)) :
    Function.Injective (latticeLine basis w) := by
  apply (injective_iff_map_eq_zero (latticeLine basis w)).mpr
  intro t ht
  induction t using QuotientAddGroup.induction_on with
  | H s =>
    rw [latticeLine_coe] at ht
    let v : lattice basis := ⟨s • (w : Plane), (QuotientAddGroup.eq_zero_iff _).mp ht⟩
    let coords := (basis.restrictScalars ℤ).repr
    obtain ⟨a, b, hab⟩ := hw
    change a * coords w 0 + b * coords w 1 = 1 at hab
    have hcoords (i : Fin 2) : (coords v i : ℝ) = s * (coords w i : ℝ) := by
      have heq (z : lattice basis) : (coords z i : ℝ) = basis.repr (z : Plane) i :=
        basis.restrictScalars_repr_apply ℤ z i
      rw [heq, heq]
      change basis.repr (s • (w : Plane)) i = _
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hab' : ((a : ℝ) * (coords w 0 : ℝ) + (b : ℝ) * (coords w 1 : ℝ)) = 1 := by
      exact_mod_cast hab
    apply (AddCircle.coe_eq_zero_iff _).mpr
    use a * coords v 0 + b * coords v 1
    rw [zsmul_one, Int.cast_add, Int.cast_mul, Int.cast_mul, hcoords, hcoords]
    calc
      (a : ℝ) * (s * (coords w 0 : ℝ)) + (b : ℝ) * (s * (coords w 1 : ℝ)) =
          s * ((a : ℝ) * (coords w 0 : ℝ) + (b : ℝ) * (coords w 1 : ℝ)) := by ring
      _ = s := by rw [hab', mul_one]

/-- A torus character restricted to a translated lattice line is a unit-circle
character with integer frequency given by the lattice determinant. -/
theorem torusCharacter_latticeLine (basis : LatticeBasis) (z w : lattice basis)
    (x : Torus basis) (t : AddCircle (1 : ℝ)) :
    torusCharacter basis z (x + latticeLine basis w t) =
      torusCharacter basis z x * (AddCircle.toCircle t : ℂ) ^ latticeFrequency basis z w := by
  rw [AddChar.map_add_eq_mul]
  congr 1
  have hphase : torusPhase basis z (latticeLine basis w t) = latticeFrequency basis z w • t := by
    induction t using QuotientAddGroup.induction_on with
    | H s =>
      rw [latticeLine_coe, torusPhase_coe, map_smul, smul_eq_mul, ← latticeFrequency_cast,
        ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_comm s]
  change (AddCircle.toCircle (torusPhase basis z (latticeLine basis w t)) : ℂ) = _
  rw [hphase, AddCircle.toCircle_zsmul, Circle.coe_zpow]

theorem continuous_torusCharacter (basis : LatticeBasis) (z : lattice basis) :
    Continuous (torusCharacter basis z) :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_torusPhase basis z))

private theorem eq_of_forall_phase_eq {f g : Plane →ₗ[ℝ] ℝ}
    (h : ∀ x, (f x : AddCircle (1 : ℝ)) = (g x : AddCircle (1 : ℝ))) : f = g := by
  ext x
  by_contra hne
  let a : ℝ := (1 / 2) / (f x - g x)
  have ha : a * (f x - g x) = 1 / 2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  have hzero : ((f (a • x) - g (a • x) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  have hhalf : f (a • x) - g (a • x) = 1 / 2 := by
    simpa only [map_smul, smul_eq_mul, ← mul_sub] using ha
  rw [hhalf] at hzero
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hmem : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hfalse := (AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp hzero
  norm_num at hfalse

/-- Distinct lattice vectors give distinct Fourier characters. -/
theorem torusCharacter_injective (basis : LatticeBasis) :
    Function.Injective (torusCharacter basis) := by
  intro z w h
  have hd : detInBasis basis z = detInBasis basis w := by
    apply eq_of_forall_phase_eq
    intro x
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    simpa only [torusCharacter, AddChar.coe_mk, torusPhase_coe] using
      DFunLike.congr_fun h (x : Torus basis)
  apply Subtype.ext
  apply basis.repr.injective
  ext i
  fin_cases i
  · simpa [detInBasis_apply, Module.Basis.repr_self_apply] using
      LinearMap.congr_fun hd (basis 1)
  · simpa [detInBasis_apply, Module.Basis.repr_self_apply] using
      LinearMap.congr_fun hd (basis 0)

theorem linearIndependent_torusCharacter (basis : LatticeBasis) :
    LinearIndependent ℂ (fun z : lattice basis => (torusCharacter basis z : Torus basis → ℂ)) :=
  (linearIndependent_monoidHom (Multiplicative (Torus basis)) ℂ).comp
    (fun z => AddChar.toMonoidHomEquiv (torusCharacter basis z))
    (AddChar.toMonoidHomEquiv.injective.comp (torusCharacter_injective basis))

/-- Changing a frequency to its negative conjugates its character. -/
theorem torusCharacter_neg (basis : LatticeBasis) (z : lattice basis) (x : Torus basis) :
    torusCharacter basis (-z) x = star (torusCharacter basis z x) := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    have hd : detInBasis basis (-(z : Plane)) x = -detInBasis basis z x := by
      simp [detInBasis_apply]
      ring
    change (AddCircle.toCircle (torusPhase basis (-z) (x : Torus basis)) : ℂ) =
      star (AddCircle.toCircle (torusPhase basis z (x : Torus basis)) : ℂ)
    simp only [torusPhase_coe, Submodule.coe_neg, hd, AddCircle.coe_neg,
      AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
    rfl

namespace LatticePolygon

variable {basis : LatticeBasis}

/-- The complex span of the lattice characters whose frequencies lie in the polygon. -/
noncomputable def fourierSpace (P : LatticePolygon basis) : Submodule ℂ (Torus basis → ℂ) :=
  Submodule.span ℂ (Set.range fun z : P.latticePoints => (torusCharacter basis z.val : Torus basis → ℂ))

theorem finrank_fourierSpace (P : LatticePolygon basis) :
    Module.finrank ℂ P.fourierSpace = P.latticePointCount :=
  finrank_span_eq_card ((linearIndependent_torusCharacter basis).comp Subtype.val
    Subtype.val_injective)

/-- The restriction of a nonzero slice of a Fourier polynomial to a translated lattice
line has at most as many distinct zeros as the difference of its frequency bounds. -/
theorem latticeLine_zero_bound (P : LatticePolygon basis) {f : Torus basis → ℂ}
    (hf : f ∈ P.fourierSpace) (w : lattice basis) (x : Torus basis) {a b : ℤ}
    (hbounds : ∀ z : P.latticePoints, a ≤ latticeFrequency basis z.val w ∧
      latticeFrequency basis z.val w ≤ b)
    (hnonzero : ∃ t, f (x + latticeLine basis w t) ≠ 0) :
    {t | f (x + latticeLine basis w t) = 0}.Finite ∧
      {t | f (x + latticeLine basis w t) = 0}.ncard ≤ (b - a).toNat := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  let freq := fun z : P.latticePoints => latticeFrequency basis z.val w
  let coeff := fun z : P.latticePoints => c z * torusCharacter basis z.val x
  have hline (t : AddCircle (1 : ℝ)) :
      f (x + latticeLine basis w t) = trigonometricSum Finset.univ freq coeff t := by
    rw [← hc]
    simp only [trigonometricSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      torusCharacter_latticeLine, freq, coeff]
    exact Finset.sum_congr rfl (fun _ _ => by rw [mul_assoc])
  simp only [hline] at hnonzero ⊢
  exact trigonometricSum_zero_bound Finset.univ freq coeff (fun z _ => hbounds z) hnonzero

theorem continuous_of_mem_fourierSpace (P : LatticePolygon basis) {f : Torus basis → ℂ}
    (hf : f ∈ P.fourierSpace) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨z, rfl⟩ := hf
    exact continuous_torusCharacter basis z.val
  | zero => exact continuous_const
  | add _ _ _ _ hf hg => exact hf.add hg
  | smul _ _ _ hf => exact continuous_const.smul hf

theorem star_mem_fourierSpace (P : LatticePolygon basis) {f : Torus basis → ℂ}
    (hf : f ∈ P.fourierSpace) : star f ∈ P.fourierSpace := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨z, rfl⟩ := hf
    apply Submodule.subset_span
    refine ⟨⟨-z.val, P.neg_mem_carrier z.property⟩, ?_⟩
    funext x
    exact torusCharacter_neg basis z.val x
  | zero => simpa only [star_zero] using P.fourierSpace.zero_mem
  | add f g _ _ hf hg =>
    simpa only [star_add] using P.fourierSpace.add_mem hf hg
  | smul c f _ hf =>
    simpa only [star_smul] using P.fourierSpace.smul_mem (star c) hf

instance (P : LatticePolygon basis) : StarAddMonoid P.fourierSpace where
  star f := ⟨star f.val, P.star_mem_fourierSpace f.property⟩
  star_involutive f := Subtype.ext (star_star f.val)
  star_add f g := Subtype.ext (star_add f.val g.val)

instance (P : LatticePolygon basis) : StarModule ℂ P.fourierSpace where
  star_smul c f := Subtype.ext (star_smul c f.val)

/-- The real-valued trigonometric polynomials with frequencies in the polygon,
expressed as the conjugation-fixed real subspace of the complex Fourier space. -/
noncomputable def realFourierSpace (P : LatticePolygon basis) : Submodule ℝ P.fourierSpace :=
  selfAdjoint.submodule ℝ P.fourierSpace

theorem mem_realFourierSpace_iff (P : LatticePolygon basis) (f : P.fourierSpace) :
    f ∈ P.realFourierSpace ↔ ∀ x, (f.val x).im = 0 := by
  change star f = f ↔ ∀ x, (f.val x).im = 0
  rw [Subtype.ext_iff, funext_iff]
  exact forall_congr' fun _ => Complex.conj_eq_iff_im

private noncomputable def skewAdjointEquivReal (P : LatticePolygon basis) :
    skewAdjoint P.fourierSpace ≃ₗ[ℝ] selfAdjoint P.fourierSpace := by
  apply LinearEquiv.ofBijective skewAdjoint.negISMul
  constructor
  · intro f g h
    apply Subtype.ext
    simpa only [skewAdjoint.I_smul_neg_I] using
      congrArg (fun h : selfAdjoint P.fourierSpace => Complex.I • h.val) h
  · intro f
    refine ⟨⟨Complex.I • f.val, Complex.I_smul_mem_skewAdjoint_iff_isSelfAdjoint.mpr f.property⟩, ?_⟩
    apply Subtype.ext
    change (-Complex.I) • (Complex.I • f.val) = f.val
    simp [smul_smul]

/-- Every lattice point in a centrally symmetric polygon contributes one
real dimension to its trigonometric polynomial space. -/
theorem finrank_realFourierSpace (P : LatticePolygon basis) :
    Module.finrank ℝ P.realFourierSpace = P.latticePointCount := by
  let : Module.Finite ℂ P.fourierSpace := Module.Finite.span_of_finite _ (Set.finite_range _)
  let : Module.Finite ℝ (selfAdjoint P.fourierSpace) :=
    inferInstanceAs (Module.Finite ℝ (selfAdjoint.submodule ℝ P.fourierSpace))
  let : Module.Finite ℝ (skewAdjoint P.fourierSpace) :=
    inferInstanceAs (Module.Finite ℝ (skewAdjoint.submodule ℝ P.fourierSpace))
  have h := (StarModule.decomposeProdAdjoint ℝ P.fourierSpace).finrank_eq
  rw [Module.finrank_prod, (P.skewAdjointEquivReal).finrank_eq, finrank_real_of_complex,
    P.finrank_fourierSpace] at h
  change Module.finrank ℝ (selfAdjoint P.fourierSpace) = P.latticePointCount
  omega

end LatticePolygon
end MinMax.FlatTorus
