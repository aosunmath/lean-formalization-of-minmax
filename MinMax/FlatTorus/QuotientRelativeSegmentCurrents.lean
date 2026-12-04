import MinMax.FlatTorus.QuotientConePoints
import MinMax.FlatTorus.QuotientGeodesicSegments
import MinMax.FlatTorus.QuotientRelativeMetricCurrentContinuity
import MinMax.FlatTorus.QuotientRelativeMetricCurrentSegmentRelations
import MinMax.FlatTorus.QuotientSingularSegmentCuts
import MinMax.VolumeSpectrum.FlatCurrentAtomicTests
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # Metric-current boundary of finite relative segment chains -/

namespace MinMax.FlatTorus.AffineTorusAction

open AffineMap MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
variable (A : AffineTorusAction G basis)

/-- The affine line in the quotient used to push an interval current forward. -/
noncomputable def quotientCurrentLine (a b : Plane) : letI := A.torusMulAction
    ℝ → TorusOrbit G basis :=
  letI := A.torusMulAction
  fun t => torusOrbitProjection G basis ((lineMap a b t : Plane) : Torus basis)

theorem lipschitzWith_quotientCurrentLine (a b : Plane) : letI := A.torusMulAction
    letI := A.orbitMetric
    LipschitzWith (nndist a b) (A.quotientCurrentLine a b) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  change LipschitzWith (nndist a b) ((orbitQuotientProjection G (Torus basis)) ∘
    (fun z : Plane => (z : Torus basis)) ∘ (lineMap a b : ℝ → Plane))
  simpa only [one_mul] using
    A.lipschitzWith_orbitProjection.comp ((lipschitzWith_torusProjection basis).comp
      (lipschitzWith_lineMap (𝕜 := ℝ) a b))

/-- Push forward the oriented unit interval to the indicated quotient segment. -/
noncomputable def quotientSegmentCurrentAction (a b : Plane) : letI := A.torusMulAction
    letI := A.orbitMetric
    LipschitzTest (TorusOrbit G basis) → LipschitzTest (TorusOrbit G basis) → ℝ :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  pushforwardIntervalCurrentAction 0 1 (A.quotientCurrentLine a b)
    (A.lipschitzWith_quotientCurrentLine a b)

/-- The projected segment action bundled with the metric-current axioms. -/
noncomputable def quotientSegmentMetricOneCurrent (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    MetricOneCurrent (TorusOrbit G basis) :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  (intervalMetricOneCurrent (zero_le_one : (0 : ℝ) ≤ 1)).pushforward
    (A.quotientCurrentLine a b) (A.lipschitzWith_quotientCurrentLine a b)

@[simp] theorem quotientSegmentMetricOneCurrent_action (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (A.quotientSegmentMetricOneCurrent a b).action = A.quotientSegmentCurrentAction a b :=
  rfl

/-- Reversing a projected segment negates its signed metric current. -/
theorem quotientSegmentCurrentAction_reverse (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ f π : LipschitzTest (TorusOrbit G basis),
      A.quotientSegmentCurrentAction b a f π = -A.quotientSegmentCurrentAction a b f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f π
  unfold quotientSegmentCurrentAction
  rw [← pushforwardIntervalCurrentAction_comp_one_sub]
  apply pushforwardIntervalCurrentAction_congr
  intro t
  simp only [quotientCurrentLine, Function.comp_apply, affineReparam, neg_one_mul, neg_add_eq_sub,
    lineMap_apply_one_sub]

/-- Subdivision by a point of the plane line preserves the projected
segment current under addition. -/
theorem quotientSegmentCurrentAction_subdivide (a b : Plane) (s : ℝ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ f π : LipschitzTest (TorusOrbit G basis),
      A.quotientSegmentCurrentAction a (lineMap a b s) f π +
        A.quotientSegmentCurrentAction (lineMap a b s) b f π =
          A.quotientSegmentCurrentAction a b f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f π
  have h₁ : A.quotientSegmentCurrentAction a (lineMap a b s) f π =
      pushforwardIntervalCurrentAction 0 s (A.quotientCurrentLine a b)
        (A.lipschitzWith_quotientCurrentLine a b) f π := by
    calc
      _ = pushforwardIntervalCurrentAction 0 1 (A.quotientCurrentLine a b ∘ affineReparam s 0)
          ((A.lipschitzWith_quotientCurrentLine a b).comp (lipschitzWith_affineReparam s 0)) f π := by
        apply pushforwardIntervalCurrentAction_congr
        intro t
        simp [quotientCurrentLine, affineReparam, mul_comm]
      _ = _ := by
        simpa only [affineReparam, mul_zero, zero_add, mul_one, add_zero] using
          pushforwardIntervalCurrentAction_comp_affine s 0 0 1 (A.quotientCurrentLine a b)
            (A.lipschitzWith_quotientCurrentLine a b) f π
  have h₂ : A.quotientSegmentCurrentAction (lineMap a b s) b f π =
      pushforwardIntervalCurrentAction s 1 (A.quotientCurrentLine a b)
        (A.lipschitzWith_quotientCurrentLine a b) f π := by
    calc
      _ = pushforwardIntervalCurrentAction 0 1 (A.quotientCurrentLine a b ∘ affineReparam (1 - s) s)
          ((A.lipschitzWith_quotientCurrentLine a b).comp (lipschitzWith_affineReparam (1 - s) s)) f π := by
        apply pushforwardIntervalCurrentAction_congr
        intro t
        have ht : 1 - (1 - t) * (1 - s) = affineReparam (1 - s) s t := by
          unfold affineReparam
          ring
        simp only [quotientCurrentLine, Function.comp_apply, lineMap_lineMap_left, ht]
      _ = _ := by
        have hFirst : affineReparam (1 - s) s 0 = s := by simp [affineReparam]
        have hLast : affineReparam (1 - s) s 1 = 1 := by simp [affineReparam]
        rw [pushforwardIntervalCurrentAction_comp_affine, hFirst, hLast]
  rw [h₁, h₂]
  exact pushforwardIntervalCurrentAction_subdivision 0 s 1 (A.quotientCurrentLine a b)
    (A.lipschitzWith_quotientCurrentLine a b) f π

/-- An affine change of lift leaves the quotient segment current unchanged. -/
theorem quotientSegmentCurrentAction_affine (g : G) (a b t : Plane)
    (ht : (t : Torus basis) = A.translation g) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ f π : LipschitzTest (TorusOrbit G basis),
      A.quotientSegmentCurrentAction (A.linear g a + t) (A.linear g b + t) f π =
        A.quotientSegmentCurrentAction a b f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f π
  apply pushforwardIntervalCurrentAction_congr
  intro s
  unfold quotientCurrentLine
  have hLine : lineMap (A.linear g a + t) (A.linear g b + t) s =
      A.linear g (lineMap a b s) + t := by
    simp only [lineMap_apply_module', add_sub_add_right_eq_sub, map_add, map_smul, map_sub, add_assoc]
  rw [hLine, ← A.smul_homeomorph_lift g t ht, A.torusOrbitProjection_affine]

/-- A common lattice translation of a segment's endpoints preserves its
quotient current. -/
theorem quotientSegmentCurrentAction_latticeTranslate (a b : Plane) (t : lattice basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ f π : LipschitzTest (TorusOrbit G basis),
      A.quotientSegmentCurrentAction (a + t) (b + t) f π =
        A.quotientSegmentCurrentAction a b f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f π
  apply pushforwardIntervalCurrentAction_congr
  intro s
  unfold quotientCurrentLine
  have hLine : lineMap (a + (t : Plane)) (b + (t : Plane)) s =
      lineMap a b s + (t : Plane) := by
    simp only [lineMap_apply_module', add_sub_add_right_eq_sub, add_assoc]
  have ht : (((t : Plane) : Torus basis)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr t.property
  rw [hLine, QuotientAddGroup.mk_add, ht, add_zero]

/-- A quotient segment has the expected signed atomic boundary in metric tests. -/
theorem quotientSegmentCurrentAction_boundary (a b : Plane) : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ π : LipschitzTest (TorusOrbit G basis),
      A.quotientSegmentCurrentAction a b (LipschitzTest.const 1) π =
        π (torusOrbitProjection G basis (b : Torus basis)) -
        π (torusOrbitProjection G basis (a : Torus basis)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro π
  rw [quotientSegmentCurrentAction, pushforwardIntervalCurrentAction_one]
  simp [quotientCurrentLine]

/-- The plane speed times the pushforward of Lebesgue measure controls
the quotient segment's metric current. -/
noncomputable def quotientSegmentCurrentControl (a b : Plane) :
    letI := A.torusMulAction
    Measure (TorusOrbit G basis) :=
  letI := A.torusMulAction
  nndist a b •
    (volume.restrict (Ioc (0 : ℝ) 1)).map (A.quotientCurrentLine a b)

theorem abs_quotientSegmentCurrentAction_le_integral (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ f π : LipschitzTest (TorusOrbit G basis),
      |A.quotientSegmentCurrentAction a b f π| ≤
        (π.lipschitzConstant : ℝ) * ∫ q, |f q| ∂A.quotientSegmentCurrentControl a b := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f π
  have h := abs_pushforwardIntervalCurrentAction_le (zero_le_one : (0 : ℝ) ≤ 1)
    (A.quotientCurrentLine a b) (A.lipschitzWith_quotientCurrentLine a b) f π
  have hm := (A.lipschitzWith_quotientCurrentLine a b).continuous.measurable
  rw [quotientSegmentCurrentControl, integral_smul_nnreal_measure, integral_map hm.aemeasurable
      f.lipschitzWith.continuous.abs.aestronglyMeasurable, NNReal.smul_def, smul_eq_mul,
    ← mul_assoc]
  exact h

/-- Any measure controlling the metric segment current has total mass at
least the distance between the projected endpoints. -/
theorem dist_endpoints_le_of_quotientSegmentCurrent_control (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ μ : Measure (TorusOrbit G basis), IsFiniteMeasure μ →
      (∀ f π : LipschitzTest (TorusOrbit G basis),
        |A.quotientSegmentCurrentAction a b f π| ≤
          (π.lipschitzConstant : ℝ) * ∫ q, |f q| ∂μ) →
      dist (torusOrbitProjection G basis (b : Torus basis))
        (torusOrbitProjection G basis (a : Torus basis)) ≤ μ.real univ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro μ hμ hBound
  let p := torusOrbitProjection G basis (a : Torus basis)
  let π : LipschitzTest (TorusOrbit G basis) := ⟨fun q => dist q p, 1, LipschitzWith.dist_left p⟩
  have h := hBound (LipschitzTest.const 1) π
  rw [A.quotientSegmentCurrentAction_boundary] at h
  simpa [π, p, abs_of_nonneg dist_nonneg] using h

theorem quotientSegmentCurrentControl_total (a b : Plane) : letI := A.torusMulAction
    (A.quotientSegmentCurrentControl a b).real univ = dist a b := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  have hm := (A.lipschitzWith_quotientCurrentLine a b).continuous.measurable
  simp [quotientSegmentCurrentControl, measureReal_def, Measure.map_apply hm, Real.volume_Ioc, dist_edist]

/-- A projected segment that realizes endpoint distance has an optimal
metric-current mass control, given by its speed times the pushed interval measure. -/
theorem quotientSegmentCurrentControl_minimal_of_dist_eq (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    dist (torusOrbitProjection G basis (b : Torus basis))
      (torusOrbitProjection G basis (a : Torus basis)) = dist a b →
    ∀ μ : Measure (TorusOrbit G basis), IsFiniteMeasure μ →
      (∀ f π : LipschitzTest (TorusOrbit G basis),
        |A.quotientSegmentCurrentAction a b f π| ≤
          (π.lipschitzConstant : ℝ) * ∫ q, |f q| ∂μ) →
      (A.quotientSegmentCurrentControl a b).real univ ≤ μ.real univ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hdist μ hμ hControl
  rw [A.quotientSegmentCurrentControl_total, ← hdist]
  exact A.dist_endpoints_le_of_quotientSegmentCurrent_control a b μ hμ hControl

/-- If the quotient segment lies on the mirrors, its current vanishes against
every coefficient test that vanishes on the mirror locus. -/
theorem quotientSegmentCurrentAction_eq_zero_of_mirror (a b : Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ t ∈ Icc (0 : ℝ) 1, A.quotientCurrentLine a b t ∈ A.quotientMirrorLocus) →
    ∀ (f π : LipschitzTest (TorusOrbit G basis)),
      (∀ x ∈ A.quotientMirrorLocus, f x = 0) →
      A.quotientSegmentCurrentAction a b f π = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hMirror f π hf
  apply intervalCurrentAction_eq_zero_of_deriv_eq_zero zero_le_one
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  change f (A.quotientCurrentLine a b t) * _ = 0
  rw [hf _ (hMirror t (Ioc_subset_Icc_self ht)), zero_mul]

/-- The current of a strongly short segment fixed at both endpoints by a
reversing element vanishes relative to the mirror locus. -/
theorem quotientSegmentCurrentAction_eq_zero_of_reversing_fixed
    (P : ShortTorusSegment basis) (hP : P.StronglyShort) (g : G)
    (hg : LinearMap.det (A.linear g).toLinearMap < 0)
    (hStart : A.smulHomeomorph g (P.start : Torus basis) = P.start)
    (hFinish : A.smulHomeomorph g (P.finish : Torus basis) = P.finish) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (f π : LipschitzTest (TorusOrbit G basis)),
      (∀ x ∈ A.quotientMirrorLocus, f x = 0) →
      A.quotientSegmentCurrentAction P.start P.finish f π = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  apply A.quotientSegmentCurrentAction_eq_zero_of_mirror
  intro t ht
  have hFix := A.fixes_torusSegmentPath_of_two_parameters P hP g 0 1
    (fun h => (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val h))
    (by simpa [torusSegmentPath] using hStart)
    (by simpa [torusSegmentPath] using hFinish) ⟨t, ht⟩
  exact mem_image_of_mem _ ⟨g, hg, hFix⟩

/-- Integer combinations of oriented plane segments before taking chain relations. -/
abbrev OrientedSegmentSum := (Plane × Plane) →₀ ℤ

private def segmentMultiples {H : Type*} [AddCommGroup H] (x : H) : ℤ →+ H :=
  AddMonoidHom.mk' (fun n => n • x) (fun n m => add_zsmul x n m)

/-- Read a finite segment sum as a torus polyhedral chain modulo two. -/
noncomputable def orientedSegmentSumToPolyhedral (basis : LatticeBasis) :
    OrientedSegmentSum →+ TorusPolyhedralOneChainsModTwo basis :=
  Finsupp.liftAddHom fun ab =>
    segmentMultiples
      (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis ab.1 ab.2))

/-- The signed atomic boundary on the quotient of a finite oriented segment sum. -/
noncomputable def quotientSegmentSumBoundary : letI := A.torusMulAction
    OrientedSegmentSum →+ (TorusOrbit G basis →₀ ℤ) :=
  letI := A.torusMulAction
  Finsupp.liftAddHom fun ab =>
    segmentMultiples
      (Finsupp.single (torusOrbitProjection G basis (ab.2 : Torus basis)) 1 -
        Finsupp.single (torusOrbitProjection G basis (ab.1 : Torus basis)) 1)

/-- Evaluate the metric current given by an integer combination of quotient segments. -/
noncomputable def quotientSegmentSumCurrentAction : letI := A.torusMulAction
    letI := A.orbitMetric
    LipschitzTest (TorusOrbit G basis) → LipschitzTest (TorusOrbit G basis) →
      OrientedSegmentSum →+ ℝ :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  fun f π => Finsupp.liftAddHom fun ab =>
    segmentMultiples (A.quotientSegmentCurrentAction ab.1 ab.2 f π)

/-- The boundary of the metric current of a segment sum is its signed
atomic quotient boundary. -/
theorem quotientSegmentSumCurrentAction_boundary : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ π : LipschitzTest (TorusOrbit G basis),
      A.quotientSegmentSumCurrentAction (LipschitzTest.const 1) π =
        (MinMax.flatCurrentAtomEval π).comp A.quotientSegmentSumBoundary := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro π
  apply Finsupp.addHom_ext
  intro ab n
  simp [quotientSegmentSumCurrentAction, quotientSegmentSumBoundary,
    quotientSegmentCurrentAction_boundary,
    MinMax.flatCurrentAtomEval, segmentMultiples, map_zsmul, map_sub]

omit [Finite G] in
/-- Taking the interior mod-two part of the signed current boundary
agrees with the relative polyhedral endpoint. This includes cone points. -/
theorem relativeEndpoint_orientedSegmentSum (S : OrientedSegmentSum) :
    letI := A.torusMulAction
    ∀ q : A.QuotientInteriorOrbit,
      A.quotientRelativeEndpointOfPolyhedralLift (orientedSegmentSumToPolyhedral basis S) q =
        ((A.quotientSegmentSumBoundary S) q.val : ZMod 2) := by
  let _ := A.torusMulAction
  intro q
  let E : (TorusOrbit G basis →₀ ℤ) →+ ZMod 2 :=
    (Int.castAddHom (ZMod 2)).comp (Finsupp.applyAddHom q.val)
  have h : (Finsupp.applyAddHom q).comp
        (A.quotientRelativeEndpointOfPolyhedralLift.comp (orientedSegmentSumToPolyhedral basis)) =
      E.comp A.quotientSegmentSumBoundary := by
    apply Finsupp.addHom_ext
    intro ab n
    simp only [AddMonoidHom.comp_apply, orientedSegmentSumToPolyhedral, quotientSegmentSumBoundary,
      Finsupp.liftAddHom_apply_single, segmentMultiples, AddMonoidHom.mk'_apply,
      map_zsmul, Finsupp.applyAddHom_apply, E, Int.coe_castAddHom]
    rw [A.quotientRelativeEndpointOfPolyhedralLift_segment_apply]
    classical
    simp [Finsupp.single_apply]
  exact DFunLike.congr_fun h S

/-- The zero relative endpoint condition for finite segment sums is exactly
the boundary equation on scalar Lipschitz tests that vanish on mirrors,
modulo twice a finite integer zero-current. -/
theorem relativeEndpoint_orientedSegmentSum_eq_zero_iff_current (S : OrientedSegmentSum) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.quotientRelativeEndpointOfPolyhedralLift (orientedSegmentSumToPolyhedral basis S) = 0 ↔
      ∃ e : TorusOrbit G basis →₀ ℤ, ∀ f : TorusOrbit G basis → ℝ, ∀ hf : LipschitzWith 1 f,
        (∀ q ∈ A.quotientMirrorLocus, f q = 0) →
        A.quotientSegmentSumCurrentAction (LipschitzTest.const 1) ⟨f, 1, hf⟩ S =
          MinMax.flatCurrentAtomEval f (2 • e) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  simp only [A.quotientSegmentSumCurrentAction_boundary, AddMonoidHom.comp_apply]
  rw [MinMax.flatCurrentAtomEval_even_iff _ A.isClosed_quotientMirrorLocus]
  constructor
  · intro h q hq
    have hAt := DFunLike.congr_fun h ⟨q, hq⟩
    rwa [A.relativeEndpoint_orientedSegmentSum S, Finsupp.zero_apply] at hAt
  · intro h
    ext q
    rw [A.relativeEndpoint_orientedSegmentSum S, Finsupp.zero_apply]
    exact h q.val q.property

end MinMax.FlatTorus.AffineTorusAction
