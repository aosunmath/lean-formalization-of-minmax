import MinMax.FlatTorus.DifferentiableTests
import MinMax.FlatTorus.FourierFilling
import MinMax.FlatTorus.AffineFourier

/-!
# Uniform approximation by torus Fourier polynomials

The span of all lattice characters is closed under multiplication.
Its real-valued part separates points, so it is dense in continuous
real functions. Each approximant belongs to a finite lattice polygon.
-/

namespace MinMax.FlatTorus

open Set

variable {basis : LatticeBasis}

private theorem torusCharacter_index_add (a b : lattice basis) (x : Torus basis) :
    torusCharacter basis (a + b) x = torusCharacter basis a x * torusCharacter basis b x := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h : detInBasis basis ((a : Plane) + (b : Plane)) p =
      detInBasis basis (a : Plane) p + detInBasis basis (b : Plane) p := by
    simp only [detInBasis_apply, map_add, Finsupp.add_apply]
    ring
  rw [torusCharacter_coe, torusCharacter_coe, torusCharacter_coe, ← Complex.exp_add, Submodule.coe_add, h]
  congr 1
  push_cast
  ring

/-- The zero frequency gives the constant character one. -/
theorem torusCharacter_index_zero (x : Torus basis) :
    torusCharacter basis (0 : lattice basis) x = 1 := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [torusCharacter_coe]
  simp [detInBasis_apply]

private noncomputable def complexFourierPolynomials (basis : LatticeBasis) :
    Submodule ℂ (Torus basis → ℂ) :=
  Submodule.span ℂ (range fun z : lattice basis => (torusCharacter basis z : Torus basis → ℂ))

private theorem character_mem_complexFourierPolynomials (z : lattice basis) :
    (torusCharacter basis z : Torus basis → ℂ) ∈ complexFourierPolynomials basis :=
  Submodule.subset_span (mem_range_self z)

private theorem one_mem_complexFourierPolynomials (basis : LatticeBasis) :
    (1 : Torus basis → ℂ) ∈ complexFourierPolynomials basis := by
  have h : (torusCharacter basis (0 : lattice basis) : Torus basis → ℂ) = 1 :=
    funext torusCharacter_index_zero
  rw [← h]
  exact character_mem_complexFourierPolynomials 0

private theorem mul_mem_complexFourierPolynomials {f g : Torus basis → ℂ}
    (hf : f ∈ complexFourierPolynomials basis) (hg : g ∈ complexFourierPolynomials basis) :
    f * g ∈ complexFourierPolynomials basis := by
  induction hf using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨z, rfl⟩ := ha
    induction hg using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨w, rfl⟩ := hb
      change ((torusCharacter basis z : Torus basis → ℂ) *
        (torusCharacter basis w : Torus basis → ℂ)) ∈ complexFourierPolynomials basis
      have h : (torusCharacter basis (z + w) : Torus basis → ℂ) =
          (torusCharacter basis z : Torus basis → ℂ) * (torusCharacter basis w : Torus basis → ℂ) :=
        funext (torusCharacter_index_add z w)
      rw [← h]
      exact character_mem_complexFourierPolynomials (z + w)
    | zero => rw [mul_zero]; exact (complexFourierPolynomials basis).zero_mem
    | add b c _ _ hb hc => rw [mul_add]; exact (complexFourierPolynomials basis).add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact (complexFourierPolynomials basis).smul_mem r hb
  | zero => rw [zero_mul]; exact (complexFourierPolynomials basis).zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact (complexFourierPolynomials basis).add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact (complexFourierPolynomials basis).smul_mem r ha

/-- Continuous real functions that are finite trigonometric polynomials. -/
noncomputable def realFourierPolynomialAlgebra (basis : LatticeBasis) : Subalgebra ℝ C(Torus basis, ℝ) where
  carrier := {f | (fun x => (f x : ℂ)) ∈ complexFourierPolynomials basis}
  mul_mem' {f g} hf hg := by
    change (fun x => ((f * g) x : ℂ)) ∈ complexFourierPolynomials basis
    simp only [ContinuousMap.mul_apply, Complex.ofReal_mul]
    exact mul_mem_complexFourierPolynomials hf hg
  one_mem' := by
    change (fun x => ((1 : C(Torus basis, ℝ)) x : ℂ)) ∈ complexFourierPolynomials basis
    simp only [ContinuousMap.one_apply, Complex.ofReal_one]
    exact one_mem_complexFourierPolynomials basis
  add_mem' {f g} hf hg := by
    change (fun x => ((f + g) x : ℂ)) ∈ complexFourierPolynomials basis
    simp only [ContinuousMap.add_apply, Complex.ofReal_add]
    exact (complexFourierPolynomials basis).add_mem hf hg
  zero_mem' := by
    change (fun x => ((0 : C(Torus basis, ℝ)) x : ℂ)) ∈ complexFourierPolynomials basis
    simp only [ContinuousMap.zero_apply, Complex.ofReal_zero]
    exact (complexFourierPolynomials basis).zero_mem
  algebraMap_mem' r := by
    change (fun _ : Torus basis => (r : ℂ)) ∈ complexFourierPolynomials basis
    have h := (complexFourierPolynomials basis).smul_mem (r : ℂ) (one_mem_complexFourierPolynomials basis)
    change (fun _ : Torus basis => (r : ℂ) * 1) ∈ complexFourierPolynomials basis at h
    simpa only [mul_one] using h

private theorem character_re_mem_realFourierPolynomialAlgebra (z : lattice basis) :
    (⟨fun x => (torusCharacter basis z x).re, Complex.continuous_re.comp (continuous_torusCharacter basis z)⟩ :
      C(Torus basis, ℝ)) ∈ realFourierPolynomialAlgebra basis := by
  let A := complexFourierPolynomials basis
  have h := A.smul_mem (1 / 2 : ℂ)
    (A.add_mem (character_mem_complexFourierPolynomials z) (character_mem_complexFourierPolynomials (-z)))
  change (fun x => ((torusCharacter basis z x).re : ℂ)) ∈ A
  convert h using 2
  apply Complex.ext <;>
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, torusCharacter_neg, Complex.mul_re, Complex.mul_im]
  ring

private theorem character_im_mem_realFourierPolynomialAlgebra (z : lattice basis) :
    (⟨fun x => (torusCharacter basis z x).im, Complex.continuous_im.comp (continuous_torusCharacter basis z)⟩ :
      C(Torus basis, ℝ)) ∈ realFourierPolynomialAlgebra basis := by
  let A := complexFourierPolynomials basis
  have h := A.smul_mem ((1 / 2 : ℂ) * -Complex.I)
    (A.sub_mem (character_mem_complexFourierPolynomials z) (character_mem_complexFourierPolynomials (-z)))
  change (fun x => ((torusCharacter basis z x).im : ℂ)) ∈ A
  convert h using 2
  apply Complex.ext <;>
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, torusCharacter_neg, Complex.mul_re, Complex.mul_im]
  ring

/-- Real trigonometric polynomials are uniformly dense on the torus. -/
theorem dense_realFourierPolynomialAlgebra (basis : LatticeBasis) :
    Dense (realFourierPolynomialAlgebra basis : Set C(Torus basis, ℝ)) := by
  have hsep : (realFourierPolynomialAlgebra basis).SeparatesPoints := by
    intro x y hxy
    by_contra! hall
    apply hxy
    apply eq_of_basisCharacters_eq
    intro i
    let z := latticeBasisVector basis i
    let re : C(Torus basis, ℝ) := ⟨fun x => (torusCharacter basis z x).re,
      Complex.continuous_re.comp (continuous_torusCharacter basis z)⟩
    let im : C(Torus basis, ℝ) := ⟨fun x => (torusCharacter basis z x).im,
      Complex.continuous_im.comp (continuous_torusCharacter basis z)⟩
    exact Complex.ext
      (hall re ⟨re, character_re_mem_realFourierPolynomialAlgebra z, rfl⟩)
      (hall im ⟨im, character_im_mem_realFourierPolynomialAlgebra z, rfl⟩)
  apply dense_iff_closure_eq.mpr
  exact congrArg (fun A : Subalgebra ℝ C(Torus basis, ℝ) => (A : Set C(Torus basis, ℝ)))
    (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep)

/-- Membership in the continuous real Fourier space is tested by complexifying the function. -/
theorem LatticePolygon.mem_continuousRealFourierSpace_iff (P : LatticePolygon basis) (f : C(Torus basis, ℝ)) :
    f ∈ P.continuousRealFourierSpace ↔ (fun x => (f x : ℂ)) ∈ P.fourierSpace := by
  constructor
  · rintro ⟨u, rfl⟩
    have he : (fun x => (P.toContinuousReal u x : ℂ)) = u.val.val := by
      funext x
      apply Complex.ext
      · exact Complex.ofReal_re _
      · rw [Complex.ofReal_im, (P.mem_realFourierSpace_iff u.val).mp u.property x]
    rw [he]
    exact u.val.property
  · intro hf
    let u : P.fourierSpace := ⟨fun x => (f x : ℂ), hf⟩
    have hu : u ∈ P.realFourierSpace := (P.mem_realFourierSpace_iff u).mpr fun _ => Complex.ofReal_im _
    exact ⟨⟨u, hu⟩, ContinuousMap.ext fun x => Complex.ofReal_re (f x)⟩

theorem LatticePolygon.mem_realFourierPolynomialAlgebra (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) : f.val ∈ realFourierPolynomialAlgebra basis := by
  change (fun x => (f.val x : ℂ)) ∈ complexFourierPolynomials basis
  apply Submodule.span_mono _ ((P.mem_continuousRealFourierSpace_iff f.val).mp f.property)
  rintro _ ⟨z, rfl⟩
  exact ⟨z.val, rfl⟩

/-- Each finite real trigonometric polynomial has its frequencies in
some centrally symmetric lattice polygon. -/
theorem exists_latticePolygon_of_realFourierPolynomial {f : C(Torus basis, ℝ)}
    (hf : f ∈ realFourierPolynomialAlgebra basis) : ∃ P : LatticePolygon basis, f ∈ P.continuousRealFourierSpace := by
  classical
  have hf' : (fun x => (f x : ℂ)) ∈ complexFourierPolynomials basis := hf
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf'
  let S := insert 0 (c.support ∪ c.support.image Neg.neg)
  let P : LatticePolygon basis :=
    ⟨S, ⟨0, Finset.mem_insert_self _ _⟩, by
      intro z hz
      rcases Finset.mem_insert.mp hz with he | he
      · subst z
        simpa only [neg_zero] using (Finset.mem_insert_self 0 (c.support ∪ c.support.image Neg.neg))
      · rcases Finset.mem_union.mp he with hz | hz
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image_of_mem Neg.neg hz))
        · obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hz
          rw [← he, neg_neg]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)⟩
  have hSpectrum : (fun x => (f x : ℂ)) ∈ P.fourierSpace := by
    rw [← hc, Finsupp.sum]
    apply Submodule.sum_mem
    intro z hz
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨z, P.mem_carrier_of_mem_generators
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))⟩, rfl⟩
  exact ⟨P, (P.mem_continuousRealFourierSpace_iff f).mpr hSpectrum⟩

/-- A continuous real function is uniformly approximated by Fourier
polynomials in finite symmetric lattice polygons. -/
theorem exists_fourierPolynomial_norm_sub_lt (f : C(Torus basis, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : LatticePolygon basis) (g : P.continuousRealFourierSpace), ‖g.val - f‖ < ε := by
  obtain ⟨g, hd, hg⟩ :=
    (Metric.dense_iff.mp (dense_realFourierPolynomialAlgebra basis)) f ε hε
  obtain ⟨P, hP⟩ := exists_latticePolygon_of_realFourierPolynomial hg
  exact ⟨P, ⟨g, hP⟩, by simpa only [Metric.mem_ball, dist_eq_norm] using hd⟩

/-- Pullback by an affine lattice symmetry preserves finite Fourier polynomials. -/
theorem AffineTorusAction.comp_smul_mem_realFourierPolynomialAlgebra
    {G : Type*} [Group G] (A : AffineTorusAction G basis) (g : G)
    (e : C(Torus basis, Torus basis))
    (he : letI := A.torusMulAction; ∀ x, e x = g⁻¹ • x)
    {f : C(Torus basis, ℝ)} (hf : f ∈ realFourierPolynomialAlgebra basis) :
    f.comp e ∈ realFourierPolynomialAlgebra basis := by
  let _ := A.torusMulAction
  let _ := A.frequencyMulAction
  change ((fun x => (f x : ℂ)) : Torus basis → ℂ) ∈ complexFourierPolynomials basis at hf
  change ((fun x => (f x : ℂ)) ∘ e) ∈ complexFourierPolynomials basis
  generalize (fun x => (f x : ℂ)) = v at hf ⊢
  induction hf using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨z, rfl⟩ := hv
    have h : (torusCharacter basis z : Torus basis → ℂ) ∘ e =
        unitPhaseCharacter (A.frequencyPhase.phase g z) • (torusCharacter basis (g • z) : Torus basis → ℂ) :=
      funext fun x => by simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, he x] using
        A.torusCharacter_smul_inv g z x
    rw [h]
    exact (complexFourierPolynomials basis).smul_mem _ (character_mem_complexFourierPolynomials _)
  | zero => exact (complexFourierPolynomials basis).zero_mem
  | add v w _ _ hv hw => exact (complexFourierPolynomials basis).add_mem hv hw
  | smul a v _ hv => exact (complexFourierPolynomials basis).smul_mem a hv

end MinMax.FlatTorus
