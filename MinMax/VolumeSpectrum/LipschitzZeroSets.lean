import MinMax.VolumeSpectrum.PolynomialZeroSets
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Compactness.Lindelof

/-!
# Lipschitz graph charts for regular planar zero sets

The implicit function theorem supplies Lipschitz graph parametrizations near
regular planar zeros. The formal partial derivatives of a bivariate
polynomial detect these charts.
-/

namespace MinMax

open Filter Set Topology MvPolynomial
open scoped NNReal

private theorem isInvertible_real_of_apply_one_ne_zero (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L 1) hL)
  refine ⟨e, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have h := L.map_smul x (1 : ℝ)
  change e x = L x
  simpa only [e, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0, smul_eq_mul, mul_one]
    using h.symm

/-- Near a regular zero, with nonzero derivative in the second coordinate,
the zero set lies in a Lipschitz graph. -/
theorem exists_lipschitzGraph_at_regular_zero {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (h : ContDiffAt ℝ 1 f x) (hzero : f x = 0)
    (hderiv : fderiv ℝ f x (0, 1) ≠ 0) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ x ∈ U ∧ ∃ (s : Set ℝ) (K : ℝ≥0) (φ : ℝ → ℝ),
      LipschitzOnWith K φ s ∧ {y ∈ U | f y = 0} ⊆ (fun t => (t, φ t)) '' s := by
  let L := (fderiv ℝ f x).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have hL : L.IsInvertible := isInvertible_real_of_apply_one_ne_zero _ hderiv
  let φ := h.implicitFunction one_ne_zero hL
  obtain ⟨K, s, hs, hφ⟩ :=
    (h.hasStrictFDerivAt_implicitFunction one_ne_zero hL).exists_lipschitzOnWith
  have hs' : Prod.fst ⁻¹' s ∈ 𝓝 x :=
    continuous_fst.continuousAt.preimage_mem_nhds hs
  have heq : ∀ᶠ y in 𝓝 x, f y = 0 ↔ φ y.1 = y.2 := by
    simpa only [hzero] using h.eventually_apply_eq_iff_implicitFunction one_ne_zero hL
  have hnhds : {y : ℝ × ℝ | f y = 0 ↔ φ y.1 = y.2} ∩ Prod.fst ⁻¹' s ∈ 𝓝 x :=
    inter_mem heq hs'
  obtain ⟨U, hsub, hU, hxU⟩ := mem_nhds_iff.mp hnhds
  refine ⟨U, hU, hxU, s, K, φ, hφ, ?_⟩
  rintro y ⟨hy, hy₀⟩
  have hy' := hsub hy
  exact ⟨y.1, hy'.2, Prod.ext rfl (hy'.1.mp hy₀)⟩

private theorem update_second_coordinate (x : ℝ × ℝ) (y : ℝ) :
    Function.update (![x.1, x.2] : Fin 2 → ℝ) 1 y = ![x.1, y] := by
  ext i
  fin_cases i <;> simp [Function.update]

private theorem contDiff_eval_pair (p : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ 1 (fun x : ℝ × ℝ => eval ![x.1, x.2] p) := by
  apply contDiff_eval_coordinates
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd

theorem fderiv_eval_pair_right (p : MvPolynomial (Fin 2) ℝ) (x : ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ => eval ![y.1, y.2] p) x (0, 1) =
      eval ![x.1, x.2] (pderiv 1 p) := by
  let F := fun y : ℝ × ℝ => eval ![y.1, y.2] p
  have hD : HasFDerivAt F (fderiv ℝ F x) x :=
    ((contDiff_eval_pair p).differentiable one_ne_zero x).hasFDerivAt
  have hpath : HasDerivAt (fun t : ℝ => (x.1, t)) (0, 1) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)
  have hcalc := hD.comp_hasDerivAt x.2 hpath
  have halg := hasDerivAt_eval_update p (![x.1, x.2]) 1 x.2
  simp only [update_second_coordinate] at halg
  exact hcalc.unique halg

/-- A regular zero of a polynomial in two variables has a Lipschitz graph
chart when the partial derivative in the second variable does not vanish. -/
theorem exists_lipschitzGraph_at_regular_polynomial_zero
    (p : MvPolynomial (Fin 2) ℝ) (x : ℝ × ℝ)
    (hx : eval ![x.1, x.2] p = 0) (hd : eval ![x.1, x.2] (pderiv 1 p) ≠ 0) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ x ∈ U ∧ ∃ (s : Set ℝ) (K : ℝ≥0) (φ : ℝ → ℝ),
      LipschitzOnWith K φ s ∧
        {y ∈ U | eval ![y.1, y.2] p = 0} ⊆ (fun t => (t, φ t)) '' s :=
  exists_lipschitzGraph_at_regular_zero (contDiff_eval_pair p).contDiffAt hx
    (fun h => hd ((fderiv_eval_pair_right p x).symm.trans h))

private theorem fderiv_eval_pair_left (p : MvPolynomial (Fin 2) ℝ) (x : ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ => eval ![y.1, y.2] p) x (1, 0) =
      eval ![x.1, x.2] (pderiv 0 p) := by
  let F := fun y : ℝ × ℝ => eval ![y.1, y.2] p
  have hD : HasFDerivAt F (fderiv ℝ F x) x :=
    ((contDiff_eval_pair p).differentiable one_ne_zero x).hasFDerivAt
  have hpath : HasDerivAt (fun t : ℝ => (t, x.2)) (1, 0) x.1 :=
    (hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)
  have hcalc := hD.comp_hasDerivAt x.1 hpath
  have halg := hasDerivAt_eval_update p (![x.1, x.2]) 0 x.1
  have hupdate (s : ℝ) : Function.update (![x.1, x.2] : Fin 2 → ℝ) 0 s = ![s, x.2] := by
    ext i
    fin_cases i <;> simp [Function.update]
  simp only [hupdate] at halg
  exact hcalc.unique halg

/-- A subset covered by countably many Lipschitz parametrized curves. -/
def HasCountableLipschitzCurveCover {Y : Type*} [PseudoMetricSpace Y] (s : Set Y) : Prop :=
  ∃ (J : Type) (_ : Countable J) (domain : J → Set ℝ) (K : J → ℝ≥0) (curve : J → ℝ → Y),
    (∀ j, LipschitzOnWith (K j) (curve j) (domain j)) ∧ s ⊆ ⋃ j, curve j '' domain j

private theorem exists_curve_at_regular_zero {f : ℝ × ℝ → ℝ}
    (hc : ContDiff ℝ 1 f) {x : ℝ × ℝ} (hx : f x = 0)
    (hd : fderiv ℝ f x (1, 0) ≠ 0 ∨ fderiv ℝ f x (0, 1) ≠ 0) :
    ∃ (U : Set (ℝ × ℝ)) (s : Set ℝ) (K : ℝ≥0) (φ : ℝ → ℝ × ℝ),
      IsOpen U ∧ x ∈ U ∧ LipschitzOnWith K φ s ∧ {y ∈ U | f y = 0} ⊆ φ '' s := by
  rcases hd with hd | hd
  · let S : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
    let g := f ∘ S
    have hg : ContDiff ℝ 1 g := hc.comp S.toContinuousLinearMap.contDiff
    have hgx : g x.swap = 0 := by simpa [g, S] using hx
    have hgd : fderiv ℝ g x.swap (0, 1) ≠ 0 := by
      have hD : HasFDerivAt f (fderiv ℝ f x) (S x.swap) := by
        simpa [S] using (hc.differentiable one_ne_zero x).hasFDerivAt
      rw [(hD.comp x.swap S.toContinuousLinearMap.hasFDerivAt).fderiv]
      exact hd
    obtain ⟨U, hU, hxU, s, K, ψ, hψ, hsub⟩ :=
      exists_lipschitzGraph_at_regular_zero hg.contDiffAt hgx hgd
    refine ⟨Prod.swap ⁻¹' U, s, max K 1, fun t => (ψ t, t), hU.preimage continuous_swap,
      hxU, hψ.prodMk LipschitzWith.id.lipschitzOnWith, ?_⟩
    rintro y ⟨hy, hy₀⟩
    have hy' : y.swap ∈ {z ∈ U | g z = 0} := ⟨hy, by simpa [g, S] using hy₀⟩
    obtain ⟨t, ht, he⟩ := hsub hy'
    exact ⟨t, ht, congrArg Prod.swap he⟩
  · obtain ⟨U, hU, hxU, s, K, ψ, hψ, hsub⟩ :=
      exists_lipschitzGraph_at_regular_zero hc.contDiffAt hx hd
    exact ⟨U, s, max 1 K, fun t => (t, ψ t), hU, hxU,
      LipschitzWith.id.lipschitzOnWith.prodMk hψ, hsub⟩

private theorem regular_polynomial_zeroSet_hasCountableLipschitzCurveCover
    (p : MvPolynomial (Fin 2) ℝ) (i : Fin 2) :
    HasCountableLipschitzCurveCover {x : ℝ × ℝ | eval ![x.1, x.2] p = 0 ∧
      eval ![x.1, x.2] (pderiv i p) ≠ 0} := by
  let F := fun x : ℝ × ℝ => eval ![x.1, x.2] p
  let R := {x : ℝ × ℝ | F x = 0 ∧ eval ![x.1, x.2] (pderiv i p) ≠ 0}
  have hlocal (x : R) :
      ∃ (U : Set (ℝ × ℝ)) (s : Set ℝ) (K : ℝ≥0) (φ : ℝ → ℝ × ℝ),
        IsOpen U ∧ x.val ∈ U ∧ LipschitzOnWith K φ s ∧
          {y ∈ U | F y = 0} ⊆ φ '' s := by
    apply exists_curve_at_regular_zero (contDiff_eval_pair p) x.property.1
    have hx := x.property.2
    fin_cases i
    · exact Or.inl (fun h => hx ((fderiv_eval_pair_left p x.val).symm.trans h))
    · exact Or.inr (fun h => hx ((fderiv_eval_pair_right p x.val).symm.trans h))
  choose U s K φ hOpen hmem hLip hsub using hlocal
  have hcov : R ⊆ ⋃ x, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨J, hJ, hcov'⟩ := (HereditarilyLindelofSpace.isLindelof R).elim_countable_subcover
    U hOpen hcov
  refine ⟨J, hJ.to_subtype, fun j => s j.val, fun j => K j.val, fun j => φ j.val,
    fun j => hLip j.val, ?_⟩
  intro x hx
  obtain ⟨j, hj, hxU⟩ := mem_iUnion₂.mp (hcov' hx)
  exact mem_iUnion.mpr ⟨⟨j, hj⟩, hsub j ⟨hxU, hx.1⟩⟩

/-- The zero set of a nonzero real bivariate polynomial is covered by
countably many Lipschitz parametrized curves. -/
theorem polynomial_zeroSet_hasCountableLipschitzCurveCover
    (p : MvPolynomial (Fin 2) ℝ) (hp : p ≠ 0) :
    HasCountableLipschitzCurveCover {x : ℝ × ℝ | eval ![x.1, x.2] p = 0} := by
  classical
  let I := List (Fin 2) × Fin 2
  have hcover (i : I) := regular_polynomial_zeroSet_hasCountableLipschitzCurveCover
    (iteratedPartial i.1 p) i.2
  choose J hJ s K φ hLip hsub using hcover
  let _ (i : I) : Countable (J i) := hJ i
  refine ⟨Σ i, J i, inferInstance, fun j => s j.1 j.2, fun j => K j.1 j.2, fun j => φ j.1 j.2,
    fun j => hLip j.1 j.2, ?_⟩
  intro x hx
  obtain ⟨steps, i, h1, h2⟩ := exists_regular_iteratedPartial p hp ![x.1, x.2] hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hsub (steps, i) ⟨h1, h2⟩)
  exact mem_iUnion.mpr ⟨⟨(steps, i), j⟩, hj⟩

end MinMax
