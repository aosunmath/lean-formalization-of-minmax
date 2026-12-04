import MinMax.FlatTorus.MetricCurrentFiniteSums
import MinMax.FlatTorus.QuotientMetricTriangleBoundary
import MinMax.FlatTorus.QuotientRelativeMetricPolyhedralDescent
import MinMax.FlatTorus.TorusMetricSmoothTests

/-! # The intrinsic metric action of signed torus polyhedral currents -/

namespace MinMax.FlatTorus

open AffineMap MeasureTheory Set
open MinMax.MetricCurrent
open scoped ContDiff NNReal

variable {basis : LatticeBasis}

private noncomputable def torusCurrentLine (basis : LatticeBasis) (a b : Plane) : ℝ → Torus basis :=
  (fun x : Plane => (x : Torus basis)) ∘ lineMap a b

private theorem lipschitzWith_torusCurrentLine (basis : LatticeBasis) (a b : Plane) :
    LipschitzWith (nndist a b) (torusCurrentLine basis a b) := by
  unfold torusCurrentLine
  simpa only [one_mul] using (lipschitzWith_torusProjection basis).comp (lipschitzWith_lineMap a b)

private noncomputable def torusSegmentMetricOneCurrent (basis : LatticeBasis) (a b : Plane) :
    MetricOneCurrent (Torus basis) :=
  (intervalMetricOneCurrent (zero_le_one : (0 : ℝ) ≤ 1)).pushforward
    (torusCurrentLine basis a b) (lipschitzWith_torusCurrentLine basis a b)

private theorem torusSegmentMetricOneCurrent_action_smooth
    (a b : Plane) (f π : LipschitzTest (Torus basis))
    (hπ : ContDiff ℝ 2 (fun y : Plane => π (y : Torus basis))) :
    let fC : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
    let πC : C(Torus basis, ℝ) := ⟨π, π.lipschitzWith.continuous⟩
    (torusSegmentMetricOneCurrent basis a b).action f π =
      vectorMeasureOneFormEval (torusSegmentVectorMeasure basis a b)
        (smoothBoundaryOneForm fC πC hπ) := by
  dsimp only
  rw [vectorMeasureOneFormEval_torusSegment]
  let projection (p : Plane) := (p : Torus basis)
  let fP := f.comp projection (lipschitzWith_torusProjection basis)
  let πP := π.comp projection (lipschitzWith_torusProjection basis)
  have hd : Differentiable ℝ (πP : Plane → ℝ) := hπ.differentiable (by norm_num)
  calc
    _ = pushforwardIntervalCurrentAction 0 1 (lineMap a b : ℝ → Plane)
        (lipschitzWith_lineMap a b) fP πP := rfl
    _ = planeSegmentEval a b (planeBoundaryOneForm fP πP) :=
      pushforwardIntervalCurrentAction_lineMap_eq_planeSegmentEval a b fP πP hd
    _ = _ := by
      unfold torusSegmentEval
      congr 1
      funext p
      change f (p : Torus basis) • fderiv ℝ (fun x : Plane => π (x : Torus basis)) p =
        f (p : Torus basis) • testDerivative (fun x : Torus basis => π x) (p : Torus basis)
      rw [testDerivative_coe]

/-- Integer combinations of segments form the signed polyhedral chain group. -/
noncomputable def signedSegmentSumToTorusPolyhedral (basis : LatticeBasis) :
    AffineTorusAction.OrientedSegmentSum →+ torusPolyhedralOneChains basis :=
  Finsupp.liftAddHom fun ab =>
    AddMonoidHom.mk' (fun n : ℤ => n • torusPolyhedralSegment basis ab.1 ab.2)
      (fun n m => add_zsmul _ n m)

theorem surjective_signedSegmentSumToTorusPolyhedral :
    Function.Surjective (signedSegmentSumToTorusPolyhedral basis) := by
  let F := signedSegmentSumToTorusPolyhedral basis
  let C := torusPolyhedralOneChains basis
  have hClosure : C ≤ F.range.map C.subtype := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨torusPolyhedralSegment basis a b, ⟨Finsupp.single (a, b) 1, ?_⟩, rfl⟩
    simp [F, signedSegmentSumToTorusPolyhedral]
  intro U
  obtain ⟨V, ⟨S, hS⟩, hV⟩ := hClosure U.property
  exact ⟨S, hS.trans (Subtype.ext hV)⟩

/-- The signed torus metric action of an integer segment sum. -/
noncomputable def signedSegmentSumToTorusMetricAction (basis : LatticeBasis) :
    AffineTorusAction.OrientedSegmentSum →+
      (LipschitzTest (Torus basis) → LipschitzTest (Torus basis) → ℝ) :=
  Finsupp.liftAddHom fun ab =>
    AddMonoidHom.mk' (fun n : ℤ => n • (torusSegmentMetricOneCurrent basis ab.1 ab.2).action)
      (fun n m => add_zsmul _ n m)

/-- A signed finite torus segment family acts by a bundled metric one-current. -/
theorem exists_metricOneCurrent_signedSegmentSum (S : AffineTorusAction.OrientedSegmentSum) :
    ∃ T : MetricOneCurrent (Torus basis), T.action = signedSegmentSumToTorusMetricAction basis S := by
  induction S using Finsupp.induction_linear with
  | zero =>
      exact ⟨MetricOneCurrent.zero, (map_zero _).symm⟩
  | add U V hU hV =>
      obtain ⟨T, hT⟩ := hU
      obtain ⟨R, hR⟩ := hV
      refine ⟨T.add R, ?_⟩
      rw [map_add, ← hT, ← hR]
      rfl
  | single ab n =>
      refine ⟨(torusSegmentMetricOneCurrent basis ab.1 ab.2).smul n, ?_⟩
      ext f π
      simp [MetricOneCurrent.smul, signedSegmentSumToTorusMetricAction, zsmul_eq_mul]

private noncomputable def torusPolyhedralSmoothEvaluation (η : ContinuousOneForm basis) :
    torusPolyhedralOneChains basis →+ ℝ where
  toFun U := vectorMeasureOneFormEval U.val η
  map_zero' := vectorMeasureOneFormEval_zero η
  map_add' U V := vectorMeasureOneFormEval_add U.val V.val η.continuous.measurable η.norm_coe_le_norm

/-- On smooth coordinate tests, a signed segment sum acts by its classical
oriented torus vector measure. -/
theorem signedSegmentSumToTorusMetricAction_smooth
    (S : AffineTorusAction.OrientedSegmentSum) (f π : LipschitzTest (Torus basis))
    (hπ : ContDiff ℝ 2 (fun p : Plane => π (p : Torus basis))) :
    let fC : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
    let πC : C(Torus basis, ℝ) := ⟨π, π.lipschitzWith.continuous⟩
    signedSegmentSumToTorusMetricAction basis S f π =
      vectorMeasureOneFormEval (signedSegmentSumToTorusPolyhedral basis S).val
        (smoothBoundaryOneForm fC πC hπ) := by
  let fC : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  let πC : C(Torus basis, ℝ) := ⟨π, π.lipschitzWith.continuous⟩
  let η := smoothBoundaryOneForm fC πC hπ
  let E : (LipschitzTest (Torus basis) → LipschitzTest (Torus basis) → ℝ) →+ ℝ :=
    { toFun := fun T => T f π
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he : E.comp (signedSegmentSumToTorusMetricAction basis) =
      (torusPolyhedralSmoothEvaluation η).comp (signedSegmentSumToTorusPolyhedral basis) := by
    apply Finsupp.addHom_ext
    intro ab n
    simp only [AddMonoidHom.comp_apply, signedSegmentSumToTorusMetricAction,
      signedSegmentSumToTorusPolyhedral, Finsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply, map_zsmul]
    congr 1
    exact torusSegmentMetricOneCurrent_action_smooth ab.1 ab.2 f π hπ
  exact DFunLike.congr_fun he S

theorem ker_signedSegmentSumToTorusPolyhedral_le :
    (signedSegmentSumToTorusPolyhedral basis).ker ≤ (signedSegmentSumToTorusMetricAction basis).ker := by
  intro S hS
  obtain ⟨T, hT⟩ := exists_metricOneCurrent_signedSegmentSum (basis := basis) S
  have hZero : signedSegmentSumToTorusPolyhedral basis S = 0 := hS
  have he : T.action = (MetricOneCurrent.zero : MetricOneCurrent (Torus basis)).action := by
    apply metricOneCurrent_action_eq_of_smooth_torus_tests
    intro f π _ hπ
    rw [hT, signedSegmentSumToTorusMetricAction_smooth S f π (hπ.of_le (by simp)), hZero]
    exact vectorMeasureOneFormEval_zero _
  exact hT.symm.trans he

/-- The signed metric action descends to the existing torus polyhedral
chains. Its evaluation is independent of every segment presentation. -/
noncomputable def torusPolyhedralMetricAction (basis : LatticeBasis) :
    torusPolyhedralOneChains basis →+
      (LipschitzTest (Torus basis) → LipschitzTest (Torus basis) → ℝ) :=
  let F := signedSegmentSumToTorusPolyhedral basis
  (QuotientAddGroup.lift F.ker (signedSegmentSumToTorusMetricAction basis)
      ker_signedSegmentSumToTorusPolyhedral_le).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective F
      surjective_signedSegmentSumToTorusPolyhedral).symm.toAddMonoidHom

end MinMax.FlatTorus

namespace MinMax.FlatTorus.AffineTorusAction

open MinMax.MetricCurrent

variable {basis : LatticeBasis} {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

/-- The projected current of a signed segment sum evaluates by pulling both
Lipschitz tests back to its signed torus current. -/
theorem orientedSegmentSumToMetricAction_eq_torus_pullback :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (U : OrientedSegmentSum) (f π : LipschitzTest (TorusOrbit G basis)),
      A.orientedSegmentSumToMetricAction U f π =
        signedSegmentSumToTorusMetricAction basis U
          (f.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
          (π.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro U f π
  let q := torusOrbitProjection G basis
  let fT := f.comp q A.lipschitzWith_orbitProjection
  let πT := π.comp q A.lipschitzWith_orbitProjection
  let E : A.QuotientMetricTestPairAction →+ ℝ :=
    { toFun := fun T => T f π, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let Eₜ : (LipschitzTest (Torus basis) → LipschitzTest (Torus basis) → ℝ) →+ ℝ :=
    { toFun := fun T => T fT πT, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h : E.comp A.orientedSegmentSumToMetricAction =
      Eₜ.comp (signedSegmentSumToTorusMetricAction basis) := by
    apply Finsupp.addHom_ext
    intro ab n
    change (A.quotientSegmentSumCurrentAction f π) (Finsupp.single ab n) = _
    simp only [quotientSegmentSumCurrentAction, AddMonoidHom.comp_apply, signedSegmentSumToTorusMetricAction,
      Finsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply, map_zsmul]
    rfl
  exact DFunLike.congr_fun h U

private theorem ker_signedSegmentSumToTorusPolyhedral_le_relative :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (signedSegmentSumToTorusPolyhedral basis).ker ≤ A.orientedSegmentSumToRelativeMetricClass.ker := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro U hU
  have hTor : signedSegmentSumToTorusMetricAction basis U = 0 :=
    ker_signedSegmentSumToTorusPolyhedral_le hU
  have hQ : A.orientedSegmentSumToMetricAction U = 0 := by
    funext f π
    rw [A.orientedSegmentSumToMetricAction_eq_torus_pullback, hTor]
    rfl
  have hSigned : A.orientedSegmentSumToSignedMetricAction U = 0 := Subtype.ext hQ
  change (QuotientAddGroup.mk' A.relativeMetricActionRelations)
    (A.orientedSegmentSumToSignedMetricAction U) = 0
  rw [hSigned, map_zero]

/-- The intrinsic relative segment-current class of an oriented torus
polyhedral lift is independent of its segment decomposition. -/
noncomputable def signedPolyhedralToRelativeMetric : letI := A.torusMulAction
    letI := A.orbitMetric
    torusPolyhedralOneChains basis →+ A.RelativeSegmentMetricCurrentClasses :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  let F := signedSegmentSumToTorusPolyhedral basis
  (QuotientAddGroup.lift F.ker A.orientedSegmentSumToRelativeMetricClass
      A.ker_signedSegmentSumToTorusPolyhedral_le_relative).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective F
      surjective_signedSegmentSumToTorusPolyhedral).symm.toAddMonoidHom

theorem signedPolyhedralToRelativeMetric_segmentSum (S : OrientedSegmentSum) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.signedPolyhedralToRelativeMetric (signedSegmentSumToTorusPolyhedral basis S) =
      A.orientedSegmentSumToRelativeMetricClass S := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let F := signedSegmentSumToTorusPolyhedral basis
  let e := QuotientAddGroup.quotientKerEquivOfSurjective F surjective_signedSegmentSumToTorusPolyhedral
  have he : e (QuotientAddGroup.mk S) = F S := rfl
  change (QuotientAddGroup.lift F.ker A.orientedSegmentSumToRelativeMetricClass
    A.ker_signedSegmentSumToTorusPolyhedral_le_relative) (e.symm (F S)) = _
  rw [← he, e.symm_apply_apply]
  rfl

theorem signedPolyhedralToRelativeMetric_segment (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.signedPolyhedralToRelativeMetric (torusPolyhedralSegment basis a b) =
      A.quotientSegmentRelativeMetricClass a b := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  have h : signedSegmentSumToTorusPolyhedral basis (singleOrientedSegment a b) =
      torusPolyhedralSegment basis a b := by
    simp [singleOrientedSegment, signedSegmentSumToTorusPolyhedral]
  rw [← h, A.signedPolyhedralToRelativeMetric_segmentSum]
  rfl

private theorem signedPolyhedralToRelativeMetric_push (g : G) (U : torusPolyhedralOneChains basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.signedPolyhedralToRelativeMetric (A.pushPolyhedralOneChain g U) =
      A.signedPolyhedralToRelativeMetric U := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let E := A.signedPolyhedralToRelativeMetric
  let F := signedSegmentSumToTorusPolyhedral basis
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  have hPush (a b : Plane) :
      A.pushPolyhedralOneChain g (torusPolyhedralSegment basis a b) =
        torusPolyhedralSegment basis (A.linear g a + t) (A.linear g b + t) :=
    Subtype.ext (A.pushVectorMeasure_torusSegment g t ht a b)
  have he : E.comp ((A.pushPolyhedralOneChain g).comp F) = E.comp F := by
    apply Finsupp.addHom_ext
    intro ab n
    simp only [E, F, AddMonoidHom.comp_apply, signedSegmentSumToTorusPolyhedral,
      Finsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply, map_zsmul, hPush,
      A.signedPolyhedralToRelativeMetric_segment, A.quotientSegmentRelativeMetricClass_affine g _ _ t ht]
  obtain ⟨W, rfl⟩ := surjective_signedSegmentSumToTorusPolyhedral U
  exact DFunLike.congr_fun he W

/-- Doubled signed chains map to zero in the relative metric quotient. -/
noncomputable def torusPolyhedralModTwoToRelativeMetric :
    letI := A.torusMulAction
    letI := A.orbitMetric
    TorusPolyhedralOneChainsModTwo basis →+ A.RelativeSegmentMetricCurrentClasses := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  refine QuotientAddGroup.lift (evenTorusPolyhedralOneChains basis) A.signedPolyhedralToRelativeMetric ?_
  rintro _ ⟨U, rfl⟩
  change A.signedPolyhedralToRelativeMetric ((2 : ℕ) • U) = 0
  rw [two_nsmul, map_add, A.add_self_relativeSegmentMetricCurrentClasses]

/-- The natural comparison from relative polyhedral chains to intrinsic
mod-two segment-generated metric currents. -/
noncomputable def relativePolyhedralToMetricCurrent :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.RelativePolyhedralOneChains →+ A.RelativeSegmentMetricCurrentClasses := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  refine QuotientAddGroup.lift A.relativePolyhedralOneRelations A.torusPolyhedralModTwoToRelativeMetric
    ((AddSubgroup.closure_le _).mpr ?_)
  intro x hx
  rcases hx with ⟨g, U, rfl⟩ | ⟨g, a, b, hg, _, ha, hb, hshort, rfl⟩
  · obtain ⟨W, rfl⟩ := QuotientAddGroup.mk_surjective U
    change A.torusPolyhedralModTwoToRelativeMetric
      (A.pushPolyhedralOneChainModTwo g (torusPolyhedralOneChainModTwo basis W) -
        torusPolyhedralOneChainModTwo basis W) = 0
    rw [A.pushPolyhedralOneChainModTwo_mk, map_sub]
    change A.signedPolyhedralToRelativeMetric (A.pushPolyhedralOneChain g W) -
      A.signedPolyhedralToRelativeMetric W = 0
    rw [A.signedPolyhedralToRelativeMetric_push, sub_self]
  · change A.signedPolyhedralToRelativeMetric (torusPolyhedralSegment basis a b) = 0
    rw [A.signedPolyhedralToRelativeMetric_segment]
    by_cases hab : a = b
    · subst b
      apply A.quotientSegmentRelativeMetricClass_eq_zero_of_mirror
      intro t _
      exact ⟨(a : Torus basis), ⟨g, hg, ha⟩, by simp [quotientCurrentLine]⟩
    · let P : ShortTorusSegment basis :=
        ⟨a, b, hab, (ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg (b - a)])).trans_lt hshort⟩
      exact A.quotientSegmentRelativeMetricClass_eq_zero_of_reversing_fixed P hshort g hg ha hb

/-- The intrinsic current comparison sends each relative polyhedral
segment to the corresponding quotient metric segment. -/
theorem relativePolyhedralToMetricCurrent_segment (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativePolyhedralToMetricCurrent
        (A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis
          (torusPolyhedralSegment basis a b))) =
      A.quotientSegmentRelativeMetricClass a b :=
  A.signedPolyhedralToRelativeMetric_segment a b

/-- Every intrinsic relative segment-generated metric current is the
image of a relative polyhedral chain. -/
theorem surjective_relativePolyhedralToMetricCurrent :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Function.Surjective A.relativePolyhedralToMetricCurrent := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T
  obtain ⟨S, rfl⟩ := A.surjective_orientedSegmentSumToRelativeMetricClass T
  exact ⟨A.projectRelativePolyhedralOne
      (torusPolyhedralOneChainModTwo basis (signedSegmentSumToTorusPolyhedral basis S)),
    A.signedPolyhedralToRelativeMetric_segmentSum S⟩

end MinMax.FlatTorus.AffineTorusAction
