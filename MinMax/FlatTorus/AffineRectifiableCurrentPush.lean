import MinMax.FlatTorus.AffineRectifiableCarrierEquivariance
import MinMax.FlatTorus.TorusRectifiableMetricCurrentRestriction

/-!
# Affine pushforward of rectifiable torus currents

This module transports arbitrary integer rectifiable oriented one-currents by
affine torus isometries.  The first result records the vector-density
change-of-variables identity used by the direct transported presentation.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Affine transport commutes with forming a vector measure from an integrable
density.  The density is pulled back by the inverse torus action and pushed
forward by the linear part. -/
theorem withDensityᵥ_map_smulHomeomorph (g : G) (μ : Measure (Torus basis))
    {f : Torus basis → Plane} (hf : Integrable f μ) :
    (μ.map (A.smulHomeomorph g)).withDensityᵥ
        (fun q => A.linear g (f (A.smulHomeomorph g⁻¹ q))) =
      A.pushVectorMeasure g (μ.withDensityᵥ f) := by
  let e := A.smulHomeomorph g
  let L := (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap
  have hInv (q : Torus basis) : A.smulHomeomorph g⁻¹ (e q) = q := by
    let _ := A.torusMulAction
    exact inv_smul_smul g q
  have hDensity : Integrable (fun q => L (f (A.smulHomeomorph g⁻¹ q))) (μ.map e) := by
    rw [e.measurableEmbedding.integrable_map_iff]
    convert L.integrable_comp hf using 1
    funext q
    simp only [Function.comp_apply, hInv]
  apply VectorMeasure.ext
  intro s hs
  change ((μ.map e).withDensityᵥ
      (fun q => L (f (A.smulHomeomorph g⁻¹ q)))) s =
    (A.pushVectorMeasure g (μ.withDensityᵥ f)) s
  rw [withDensityᵥ_apply hDensity hs, A.pushVectorMeasure_apply g _ hs,
    withDensityᵥ_apply hf (hs.preimage e.continuous.measurable),
    e.measurableEmbedding.setIntegral_map]
  simp only [hInv]
  exact L.integral_comp_comm hf.integrableOn

/-- The affine image of a measurable rectifiable orientation is oriented by
the linear image of the original tangent field. -/
theorem isTorusRectifiableOrientation_push (g : G) {S : Set (Torus basis)}
    {v : Torus basis → Plane} (hv : IsTorusRectifiableOrientation S v) :
    IsTorusRectifiableOrientation (A.smulHomeomorph g '' S)
      (fun q => A.linear g (v (A.smulHomeomorph g⁻¹ q))) := by
  let e := A.smulHomeomorph g
  let e' := A.smulHomeomorph g⁻¹
  let L := (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap
  let L' := (A.linear g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
  have hLeft (q : Torus basis) : e' (e q) = q := by
    let _ := A.torusMulAction
    exact inv_smul_smul g q
  have hRight (q : Torus basis) : e (e' q) = q := by
    let _ := A.torusMulAction
    exact smul_inv_smul g q
  have hLinear (z : Plane) : A.linear g (A.linear g⁻¹ z) = z := by
    rw [map_inv]
    exact (A.linear g).apply_symm_apply z
  refine ⟨L.measurable.comp (hv.measurable.comp e'.continuous.measurable), ?_, ?_⟩
  · intro q
    exact (A.linear g).norm_map (v (e' q)) |>.trans (hv.unit (e' q))
  · intro η w hwI hwD hwU
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (A.translation g⁻¹)
    let γ := A.pushEmbeddedTorusArc g⁻¹ b hb η
    let W := torusPathVectorMeasure η.initialLift η.path η.projects
    let V := torusPathVectorMeasure γ.initialLift γ.path γ.projects
    let u := fun q => A.linear g⁻¹ (w (e q))
    have hPush : A.pushVectorMeasure g⁻¹ W = V :=
      A.pushVectorMeasure_torusPathVectorMeasure_affineImage g⁻¹ b hb η.path η.projects
        γ.projects η.lipschitz
    have hVar : V.variation = W.variation.map e' := by
      rw [← hPush, A.variation_pushVectorMeasure]
    have huI : Integrable u V.variation := by
      rw [hVar, e'.measurableEmbedding.integrable_map_iff]
      apply (L'.integrable_comp hwI).congr
      filter_upwards [] with q
      change L' (w q) = A.linear g⁻¹ (w (e (e' q)))
      rw [hRight]
      rfl
    have huD : V.variation.withDensityᵥ u = V := by
      have h := A.withDensityᵥ_map_smulHomeomorph g⁻¹ W.variation hwI
      rw [hwD, hPush] at h
      rw [hVar]
      simpa only [inv_inv, u, e, e'] using h
    have huU (q : Torus basis) : ‖u q‖ = 1 :=
      (A.linear g⁻¹).norm_map (w (e q)) |>.trans (hwU (e q))
    have hAligned := hv.aligned γ u huI huD huU
    let C := S ∩ range γ.path
    have hγpath (t : unitInterval) : γ.path t = e' (η.path t) := by
      rfl
    have hRange : e '' range γ.path = range η.path := by
      ext q
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, by rw [hγpath, hRight]⟩
      · rintro ⟨t, rfl⟩
        refine ⟨γ.path t, ⟨t, rfl⟩, ?_⟩
        rw [hγpath, hRight]
    have hImage : e '' C = e '' S ∩ range η.path := by
      rw [image_inter e.injective, hRange]
    have hPres := (A.measurePreserving_hausdorff_affine g 1).restrict_image_emb
      e.measurableEmbedding C
    rw [← hImage, ← hPres.map_eq, e.measurableEmbedding.ae_map_iff]
    filter_upwards [hAligned] with q hq
    rcases hq with hq | hq
    · left
      have h := congrArg (fun z => A.linear g z) hq
      have hwv : w (e q) = A.linear g (v q) := by
        simpa only [u, hLinear] using h
      change w (e q) = A.linear g (v (e' (e q)))
      rw [hLeft]
      exact hwv
    · right
      have h := congrArg (fun z => A.linear g z) hq
      have hwv : w (e q) = -(A.linear g (v q)) := by
        simpa only [u, hLinear, map_neg] using h
      change w (e q) = -(A.linear g (v (e' (e q))))
      rw [hLeft]
      exact hwv

/-- Every affine pushforward of an integer rectifiable oriented torus
one-current has a direct integer rectifiable presentation.  Its odd carrier is
the pointwise affine image of the original odd carrier; no boundary hypothesis
is needed. -/
theorem exists_integerRectifiableOne_push_with_carrier (g : G) (R : TorusIntegerRectifiableOne basis) :
    ∃ Q : TorusIntegerRectifiableOne basis,
      Q.toVectorMeasure = A.pushVectorMeasure g R.toVectorMeasure ∧
      Q.carrier = A.smulHomeomorph g '' R.carrier ∧
      Q.oddCarrier = A.smulHomeomorph g '' R.oddCarrier := by
  let μ := (μH[1] : Measure (Torus basis))
  let e := A.smulHomeomorph g
  let e' := A.smulHomeomorph g⁻¹
  let L := (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap
  let C := e '' R.carrier
  let m := fun q => R.multiplicity (e' q)
  let v := fun q => A.linear g (R.tangent (e' q))
  have hLeft (q : Torus basis) : e' (e q) = q := by
    let _ := A.torusMulAction
    exact inv_smul_smul g q
  have hC : MeasurableSet C :=
    e.measurableEmbedding.measurableSet_image.mpr R.measurableSet_carrier
  have he : Isometry e := A.isometry_smul g
  have hLen : μ C < ∞ := by
    change (μH[1] : Measure (Torus basis)) (e '' R.carrier) < ∞
    rw [he.hausdorffMeasure_image (Or.inl zero_le_one)]
    exact R.length_lt_top
  have hRect : TorusArcRectifiableCarrier C := by
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (A.translation g)
    obtain ⟨γ, hγ⟩ := R.rectifiable
    let η := fun n => A.pushEmbeddedTorusArc g b hb (γ n)
    refine ⟨η, ?_⟩
    have hRange (n : ℕ) : range (η n).path = e '' range (γ n).path := by
      change range (e ∘ (γ n).path) = e '' range (γ n).path
      exact Set.range_comp e (γ n).path
    change (μH[1] : Measure (Torus basis)) (e '' R.carrier \ ⋃ n, range (η n).path) = 0
    simp_rw [hRange]
    rw [← image_iUnion, ← image_sdiff e.injective,
      he.hausdorffMeasure_image (Or.inl zero_le_one)]
    exact hγ
  have hm : Measurable m := R.measurable_multiplicity.comp e'.continuous.measurable
  have hv : IsTorusRectifiableOrientation C v :=
    A.isTorusRectifiableOrientation_push g R.orientation
  have hPres := (A.measurePreserving_hausdorff_affine g 1).restrict_image_emb
    e.measurableEmbedding R.carrier
  have hI : Integrable (fun q => (m q : ℝ) • v q) (μ.restrict C) := by
    rw [← hPres.map_eq, e.measurableEmbedding.integrable_map_iff]
    apply (L.integrable_comp R.integrable).congr
    filter_upwards [] with q
    change L ((R.multiplicity q : ℝ) • R.tangent q) =
      (R.multiplicity (e' (e q)) : ℝ) • A.linear g (R.tangent (e' (e q)))
    rw [hLeft, map_smul]
    rfl
  let Q : TorusIntegerRectifiableOne basis :=
    ⟨C, hC, hLen, hRect, m, hm, v, hv, hI⟩
  refine ⟨Q, ?_, rfl, ?_⟩
  · change (μ.restrict C).withDensityᵥ (fun q => (m q : ℝ) • v q) =
      A.pushVectorMeasure g R.toVectorMeasure
    rw [← hPres.map_eq]
    have h := A.withDensityᵥ_map_smulHomeomorph g (μ.restrict R.carrier) R.integrable
    simpa only [Q, C, m, v, TorusIntegerRectifiableOne.toVectorMeasure, map_smul] using h
  · ext q
    change q ∈ Q.oddCarrier ↔ q ∈ e '' R.oddCarrier
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hOdd⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      simpa only [Q, m, hLeft] using hOdd
    · rintro ⟨x, ⟨hx, hOdd⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by simpa only [Q, m, hLeft] using hOdd⟩

/-- Affine transport commutes with the odd-multiplicity carrier of any
integer rectifiable one-current. -/
theorem exists_integerRectifiableOne_push (g : G) (R : TorusIntegerRectifiableOne basis) :
    ∃ Q : TorusIntegerRectifiableOne basis,
      Q.toVectorMeasure = A.pushVectorMeasure g R.toVectorMeasure ∧
      Q.oddCarrier = A.smulHomeomorph g '' R.oddCarrier := by
  obtain ⟨Q, hMeasure, _, hOdd⟩ := A.exists_integerRectifiableOne_push_with_carrier g R
  exact ⟨Q, hMeasure, hOdd⟩

end MinMax.FlatTorus.AffineTorusAction
