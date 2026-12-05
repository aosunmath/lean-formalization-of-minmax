import MinMax.FlatTorus.QuotientSignedEndpointApproximation
import MinMax.FlatTorus.QuotientRelativeSignedEndpointDual

/-! # Detecting a completed relative cycle by its signed scalar boundary -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set UniformSpace
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private noncomputable def signedDegree (Y : Type*) : (Y →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ)

@[simp] private theorem signedDegree_single {Y : Type*} (y : Y) (m : ℤ) :
    signedDegree Y (Finsupp.single y m) = m := by
  simp [signedDegree]

private theorem signedDegree_eq_sum {Y : Type*} (d : Y →₀ ℤ) :
    signedDegree Y d = d.sum (fun _ m => m) := by
  rw [signedDegree, Finsupp.liftAddHom_apply]
  rfl

private theorem signedDegree_mapDomain (q : Torus basis → Y) (d : Torus basis →₀ ℤ) :
    signedDegree Y (d.mapDomain q) = torusEndpointDegree basis d := by
  change ((signedDegree Y).comp (Finsupp.mapDomain.addMonoidHom q)) d = _
  congr 1
  apply Finsupp.addHom_ext
  intro x n
  simp only [AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
    signedDegree_single, torusEndpointDegree_single]

/-- Relative evaluation of a finite signed boundary allows a balanced
representative. A mirror atom adjusts the signed degree when mirrors exist. -/
theorem exists_degree_zero_atoms_of_multiple_relative_boundary
    (R : TorusIntegerRectifiableOne basis) (n : ℕ) (hn : 0 < n) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ e : TorusOrbit G basis →₀ ℤ,
    (∀ π : LipschitzTest (TorusOrbit G basis), π.lipschitzConstant = 1 →
      (∀ y ∈ A.quotientMirrorLocus, π y = 0) →
      (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π =
        MinMax.flatCurrentAtomEval π (n • e)) →
    ∃ d : TorusOrbit G basis →₀ ℤ, d.sum (fun _ m => m) = 0 ∧
      ∀ π : LipschitzTest (TorusOrbit G basis), π.lipschitzConstant = 1 →
        (∀ y ∈ A.quotientMirrorLocus, π y = 0) →
        (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π =
          MinMax.flatCurrentAtomEval π (n • d) := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro e he
  by_cases hM : A.quotientMirrorLocus.Nonempty
  · obtain ⟨y, hy⟩ := hM
    let d := e - Finsupp.single y (signedDegree (TorusOrbit G basis) e)
    refine ⟨d, ?_, fun π hπ hZero => ?_⟩
    · simp only [← signedDegree_eq_sum, d, map_sub, signedDegree_single, sub_self]
    · have hAtom : MinMax.flatCurrentAtomEval π
          (Finsupp.single y (signedDegree (TorusOrbit G basis) e)) = 0 := by
        simp [MinMax.flatCurrentAtomEval, hZero y hy]
      rw [he π hπ hZero, map_nsmul, map_nsmul]
      congr 1
      rw [show d = e - Finsupp.single y (signedDegree (TorusOrbit G basis) e) from rfl,
        map_sub, hAtom, sub_zero]
  · let π : LipschitzTest (TorusOrbit G basis) :=
      ⟨fun _ => 1, 1, (LipschitzWith.const _).weaken (by simp)⟩
    let T := A.quotientRectifiableMetricOneCurrent R
    have hZero : T.action (LipschitzTest.const 1) π = 0 :=
      T.locality _ _ 1 univ isOpen_univ (fun _ _ => rfl) (fun _ _ => mem_univ _)
    have hValue := he π rfl (fun y hy => (hM ⟨y, hy⟩).elim)
    change T.action (LipschitzTest.const 1) π = MinMax.flatCurrentAtomEval π (n • e) at hValue
    have hCast : MinMax.flatCurrentAtomEval π =
        (Int.castAddHom ℝ).comp (signedDegree (TorusOrbit G basis)) := by
      apply Finsupp.addHom_ext
      intro x n
      simp [MinMax.flatCurrentAtomEval, π, zsmul_eq_mul]
    have hDegree : signedDegree (TorusOrbit G basis) e = 0 := by
      rw [hZero, hCast, AddMonoidHom.comp_apply, map_nsmul] at hValue
      change 0 = ((n • signedDegree (TorusOrbit G basis) e : ℤ) : ℝ) at hValue
      have hInt : n • signedDegree (TorusOrbit G basis) e = 0 := by exact_mod_cast hValue.symm
      rw [nsmul_eq_mul] at hInt
      exact (mul_eq_zero.mp hInt).resolve_left (by exact_mod_cast hn.ne')
    exact ⟨e, (signedDegree_eq_sum e).symm.trans hDegree, he⟩

omit [Fintype G] in
/-- Every balanced finite signed quotient boundary is realized by an
oriented torus polyhedral chain. This also realizes atoms at interior cone
points, since the lifting only uses surjectivity of the quotient map. -/
theorem exists_polyhedral_lift_of_degree_zero_atoms :
    letI := A.torusMulAction
    ∀ d : TorusOrbit G basis →₀ ℤ, d.sum (fun _ m => m) = 0 →
    ∃ (P : torusPolyhedralOneChains basis) (e : Torus basis →₀ ℤ),
      torusPolyhedralEndpoint basis P = e ∧
      e.mapDomain (torusOrbitProjection G basis) = d := by
  classical
  let _ := A.torusMulAction
  intro d hd
  let q := torusOrbitProjection G basis
  have hSurj : Surjective q := Quotient.mk_surjective
  let e := d.mapDomain (surjInv hSurj)
  have hLift : e.mapDomain q = d := by
    rw [show e = d.mapDomain (surjInv hSurj) from rfl, ← Finsupp.mapDomain_comp,
      (rightInverse_surjInv hSurj).id, Finsupp.mapDomain_id]
  have hDegree : torusEndpointDegree basis e = 0 := by
    rw [← signedDegree_mapDomain q e, hLift, signedDegree_eq_sum, hd]
  obtain ⟨n, x, y, hAtoms⟩ := exists_pairedEndpoints_of_degree_zero e hDegree
  obtain ⟨P, hP, _⟩ := exists_torusPolyhedralOneChain_endpoint_le_paired_dist
    x y (Equiv.refl (Fin n))
  exact ⟨P, e, hP.trans hAtoms.symm, hLift⟩

/-- A relative signed endpoint that is twice a finite degree-zero atomic
chain gives a completed mod-two cycle. The torus representative can
have infinite signed boundary mass. -/
theorem relativeEndpointCompletion_eq_zero_of_even_signed_tests
    (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∃ e : TorusOrbit G basis →₀ ℤ, e.sum (fun _ m => m) = 0 ∧
      ∀ π : LipschitzTest (TorusOrbit G basis), π.lipschitzConstant = 1 →
        (∀ y ∈ A.quotientMirrorLocus, π y = 0) →
        (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π =
          MinMax.flatCurrentAtomEval π (2 • e)) →
    A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion R.modTwoClass) = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hEven
  obtain ⟨e, heDegree, he⟩ := hEven
  let q := torusOrbitProjection G basis
  let X := A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion R.modTwoClass)
  change X = 0
  apply norm_eq_zero.mp
  by_contra hNorm
  have hPos : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hNorm)
  let ε := ‖X‖ / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨d, P, hP, hNear, hTests⟩ := A.exists_finiteSignedEndpoint_approximation R hε
  let D := d.mapDomain q - 2 • e
  let U := A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis P)
  have hPDegree : signedDegree (TorusOrbit G basis) (d.mapDomain q) = 0 :=
    (signedDegree_mapDomain q d).trans hP.degree_eq_zero
  have hD : D.sum (fun _ m => m) = 0 := by
    rw [← signedDegree_eq_sum, show D = d.mapDomain q - 2 • e from rfl, map_sub, map_nsmul,
      hPDegree, signedDegree_eq_sum, heDegree, nsmul_zero, sub_zero]
  have hEndpoint (y : A.QuotientInteriorOrbit) :
      A.relativePolyhedralBoundaryOne U y = (D y.val : ZMod 2) := by
    have hP' : torusPolyhedralEndpoint basis P = d :=
      (torusPolyhedralEndpoint_eq_iff _ _).mpr hP
    let m := Int.castAddHom (ZMod 2)
    have hCast := congrArg (fun z : TorusOrbit G basis →₀ ZMod 2 => z y.val)
      (Finsupp.mapDomain_mapRange q d m m.map_zero m.map_add)
    change
      (Finsupp.mapDomain q (d.mapRange m m.map_zero)) y.val =
        (Finsupp.mapRange m m.map_zero (Finsupp.mapDomain q d)) y.val at hCast
    rw [A.relativePolyhedralBoundaryOne_project]
    change (Finsupp.mapDomain q (torusPolyhedralEndpointModTwo basis
      (torusPolyhedralOneChainModTwo basis P))) y.val = _
    rw [torusPolyhedralEndpointModTwo_mk, hP']
    change (Finsupp.mapDomain q (d.mapRange m m.map_zero)) y.val = _
    rw [hCast, Finsupp.mapRange_apply]
    change ((d.mapDomain q y.val : ℤ) : ZMod 2) = ((D y.val : ℤ) : ZMod 2)
    simp [D, two_nsmul, ← two_mul, show (2 : ZMod 2) = 0 by decide]
  have hBound (f : TorusOrbit G basis → ℝ) (hf : LipschitzWith 1 f)
      (hZero : ∀ y ∈ A.quotientMirrorLocus, f y = 0) : MinMax.flatCurrentAtomEval f D ≤ ε := by
    let π : LipschitzTest (TorusOrbit G basis) := ⟨f, 1, hf⟩
    have h := hTests π rfl
    rw [he π rfl hZero, abs_sub_comm] at h
    change |MinMax.flatCurrentAtomEval f (d.mapDomain q) -
      MinMax.flatCurrentAtomEval f (2 • e)| < ε at h
    rw [← map_sub] at h
    exact (le_abs_self _).trans h.le
  have hSmall := A.norm_relativePolyhedralEndpoint_le_of_finiteSignedAtom D hD U ε hEndpoint hBound
  have hNear' : dist X (A.relativePolyhedralEndpointNormed U : Completion A.RelativePolyhedralEndpointGroup) < ε := by
    simpa only [X, U, A.projectRelativePolyhedralOneCompletion_coe, A.relativeEndpointCompletion_coe] using hNear
  have hTri := dist_triangle X (A.relativePolyhedralEndpointNormed U :
    Completion A.RelativePolyhedralEndpointGroup) 0
  rw [dist_zero_right, dist_zero_right, Completion.norm_coe] at hTri
  dsimp [ε] at hNear' hSmall
  linarith

/-- When a projected signed current has a balanced finite relative boundary,
the completed endpoint equals the finite reduction of that boundary. The
comparison applies to rectifiable lifts of infinite signed boundary mass. -/
theorem exists_polyhedral_endpoint_eq_of_degree_zero_signed_boundary
    (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ d : TorusOrbit G basis →₀ ℤ, d.sum (fun _ m => m) = 0 →
    (∀ π : LipschitzTest (TorusOrbit G basis), π.lipschitzConstant = 1 →
      (∀ y ∈ A.quotientMirrorLocus, π y = 0) →
      (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π =
        MinMax.flatCurrentAtomEval π d) →
    ∃ (P : torusPolyhedralOneChains basis) (e : Torus basis →₀ ℤ),
      torusPolyhedralEndpoint basis P = e ∧ e.mapDomain (torusOrbitProjection G basis) = d ∧
      A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion R.modTwoClass) =
        A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion
          (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro d hd hTests
  obtain ⟨P, e, hP, hLift⟩ := A.exists_polyhedral_lift_of_degree_zero_atoms d hd
  have hP' : P.val ∈ torusEmbeddedArcMeasures basis :=
    torusPolyhedralOneChains_le_embeddedArcMeasures P.property
  obtain ⟨S, hS⟩ := torusEmbeddedArcMeasures_le_integerRectifiable hP'
  have hSBoundary : HasTorusFiniteOrientedBoundary S.toVectorMeasure e := by
    rw [hS, ← hP]
    exact torusPolyhedralEndpoint_spec P
  have hDiff : R.toVectorMeasure - S.toVectorMeasure ∈ torusIntegerRectifiableOneMeasures basis :=
    sub_mem R.toRectifiableMeasure.property S.toRectifiableMeasure.property
  obtain ⟨J, hJ⟩ := hDiff
  have hReduction : J.toRectifiableMeasure = R.toRectifiableMeasure - S.toRectifiableMeasure :=
    Subtype.ext hJ
  have hClass : J.modTwoClass = R.modTwoClass - S.modTwoClass := by
    rw [← torusIntegerRectifiableOneReduction_of_presentation, hReduction, map_sub,
      torusIntegerRectifiableOneReduction_of_presentation,
      torusIntegerRectifiableOneReduction_of_presentation]
  have hAction : J.metricOneCurrent.action = R.metricOneCurrent.action - S.metricOneCurrent.action := by
    rw [← torusRectifiableToMetricAction_of_presentation J, hReduction, map_sub,
      torusRectifiableToMetricAction_of_presentation, torusRectifiableToMetricAction_of_presentation]
  have hZero := A.relativeEndpointCompletion_eq_zero_of_even_signed_tests J
    ⟨0, by simp, fun π hπ hMirror => by
      have hEq := congrFun
        (congrFun hAction ((LipschitzTest.const 1).comp _ A.lipschitzWith_orbitProjection))
        (π.comp _ A.lipschitzWith_orbitProjection)
      change (A.quotientRectifiableMetricOneCurrent J).action (LipschitzTest.const 1) π =
        (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π -
        (A.quotientRectifiableMetricOneCurrent S).action (LipschitzTest.const 1) π at hEq
      rw [hEq, hTests π hπ hMirror, A.quotientRectifiableMetricOneCurrent_boundary S e hSBoundary π,
        hLift, sub_self, nsmul_zero, map_zero]⟩
  rw [hClass, map_sub, map_sub, sub_eq_zero] at hZero
  refine ⟨P, e, hP, hLift, hZero.trans ?_⟩
  rw [A.relativeEndpointCompletion_project, A.relativeEndpointCompletion_project,
    torusAmbientEndpoint_rectifiable_eq_of_exact_boundary S e hSBoundary P hP]

/-- A finite boundary detected on scalar tests vanishing on the mirrors
is even at every nonmirror orbit exactly when the formal relative endpoint
vanishes. This still detects endpoints at interior cone points. -/
theorem relativeEndpointCompletion_eq_zero_iff_even_intrinsic_atoms
    (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ d : TorusOrbit G basis →₀ ℤ,
    (∀ π : LipschitzTest (TorusOrbit G basis), π.lipschitzConstant = 1 →
      (∀ y ∈ A.quotientMirrorLocus, π y = 0) →
      (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π =
        MinMax.flatCurrentAtomEval π d) →
    (A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion R.modTwoClass) = 0 ↔
      ∀ y ∉ A.quotientMirrorLocus, (d y : ZMod 2) = 0) := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro d hTests
  obtain ⟨e, he, hEquiv⟩ := A.exists_degree_zero_atoms_of_multiple_relative_boundary R 1 one_pos d
    (by simpa only [one_nsmul] using hTests)
  simp only [one_nsmul] at hEquiv
  have hSame : ∀ y ∉ A.quotientMirrorLocus, d y = e y := by
    have hZero (f : TorusOrbit G basis → ℝ) (hf : LipschitzWith 1 f)
        (hM : ∀ y ∈ A.quotientMirrorLocus, f y = 0) : MinMax.flatCurrentAtomEval f (d - e) = 0 := by
      let π : LipschitzTest (TorusOrbit G basis) := ⟨f, 1, hf⟩
      rw [map_sub, ← hTests π rfl hM, ← hEquiv π rfl hM, sub_self]
    have h := (MinMax.flatCurrentAtomEval_vanishing_iff A.quotientMirrorLocus
      A.isClosed_quotientMirrorLocus (d - e)).mp hZero
    intro y hy
    exact sub_eq_zero.mp (h y hy)
  obtain ⟨P, b, hP, hb, hFormal⟩ :=
    A.exists_polyhedral_endpoint_eq_of_degree_zero_signed_boundary R e he hEquiv
  let U := A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis P)
  have hU (y : A.QuotientInteriorOrbit) :
      A.relativePolyhedralBoundaryOne U y = (e y.val : ZMod 2) := by
    let q := torusOrbitProjection G basis
    let m := Int.castAddHom (ZMod 2)
    have hCast := congrArg (fun z : TorusOrbit G basis →₀ ZMod 2 => z y.val)
      (Finsupp.mapDomain_mapRange q b m m.map_zero m.map_add)
    rw [A.relativePolyhedralBoundaryOne_project]
    change (Finsupp.mapDomain q (torusPolyhedralEndpointModTwo basis
      (torusPolyhedralOneChainModTwo basis P))) y.val = _
    rw [torusPolyhedralEndpointModTwo_mk, hP]
    change (Finsupp.mapDomain q (b.mapRange m m.map_zero)) y.val = _
    rw [hCast, hb, Finsupp.mapRange_apply]
    rfl
  rw [hFormal, A.projectRelativePolyhedralOneCompletion_coe]
  change A.relativeEndpointCompletion (U : Completion A.RelativePolyhedralOneChains) = 0 ↔ _
  rw [A.relativeEndpointCompletion_polyhedral_eq_zero_iff]
  constructor
  · intro h y hy
    have hz := hU ⟨y, hy⟩
    rw [h, Finsupp.zero_apply] at hz
    rw [hSame y hy, ← hz]
  · intro h
    ext y
    rw [hU, ← hSame y.val y.property, h _ y.property, Finsupp.zero_apply]

end MinMax.FlatTorus.AffineTorusAction
