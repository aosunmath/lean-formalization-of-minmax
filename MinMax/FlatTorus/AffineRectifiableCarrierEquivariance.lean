import MinMax.FlatTorus.AffineAmbientArcEquivariance
import MinMax.FlatTorus.TorusRectifiableCarrierChains

/-! # Affine transport of measurable arc restrictions and carrier classes -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set Topology unitInterval
open scoped ENNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Affine pushforward commutes with restriction to the image of a measurable set. -/
theorem pushVectorMeasure_restrict_image (g : G) (U : VectorMeasure (Torus basis) Plane)
    {S : Set (Torus basis)} (hS : MeasurableSet S) :
    A.pushVectorMeasure g (U.restrict S) = (A.pushVectorMeasure g U).restrict (A.smulHomeomorph g '' S) := by
  let e := A.smulHomeomorph g
  have hImage : MeasurableSet (e '' S) := e.toMeasurableEquiv.measurableSet_image.mpr hS
  apply VectorMeasure.ext
  intro T hT
  rw [A.pushVectorMeasure_apply g _ hT, VectorMeasure.restrict_apply _ hImage hT,
    VectorMeasure.restrict_apply _ hS (hT.preimage e.continuous.measurable),
    A.pushVectorMeasure_apply g _ (hT.inter hImage)]
  change A.linear g (U (e ⁻¹' T ∩ S)) = A.linear g (U (e ⁻¹' (T ∩ e '' S)))
  rw [preimage_inter, e.injective.preimage_image]

/-- The affine image of an embedded torus arc, with the corresponding initial lift. -/
noncomputable def pushEmbeddedTorusArc (g : G) (b : Plane) (hb : (b : Torus basis) = A.translation g)
    (γ : EmbeddedTorusArc basis) : EmbeddedTorusArc basis where
  source := A.smulHomeomorph g γ.source
  target := A.smulHomeomorph g γ.target
  path := γ.path.map (A.smulHomeomorph g).continuous
  initialLift := b + A.linear g γ.initialLift
  projects := by rw [add_comm, ← A.smul_homeomorph_lift g b hb, γ.projects]
  lipConstant := γ.lipConstant
  lipschitz := by
    let e := A.smulHomeomorph g
    have he : Isometry e := A.isometry_smul g
    change LipschitzWith γ.lipConstant (e ∘ γ.path)
    simpa only [one_mul] using he.lipschitzWith.comp γ.lipschitz
  injective := (A.smulHomeomorph g).injective.comp γ.injective

/-- The mod-two flat representative of a measurable arc portion commutes
with affine transport. -/
theorem hasTorusMeasurableArcRestriction_push (g : G) (b : Plane)
    (hb : (b : Torus basis) = A.translation g) (γ : EmbeddedTorusArc basis)
    {S : Set I} {z : TorusAmbientFlatChains basis}
    (hz : HasTorusMeasurableArcRestriction γ.initialLift γ.path γ.projects S z) :
    let η := A.pushEmbeddedTorusArc g b hb γ
    HasTorusMeasurableArcRestriction η.initialLift η.path η.projects S (A.pushAmbientFlatChain g z) := by
  intro η
  let e := A.smulHomeomorph g
  let V := torusPathVectorMeasure γ.initialLift γ.path γ.projects
  have hPush : A.pushVectorMeasure g V = torusPathVectorMeasure η.initialLift η.path η.projects :=
    A.pushVectorMeasure_torusPathVectorMeasure_affineImage g b hb γ.path γ.projects η.projects γ.lipschitz
  have hImage (T : Set I) : η.path '' T = e '' (γ.path '' T) := by rw [image_image]; rfl
  have hMeas (T : Set I) (hT : MeasurableSet T) : MeasurableSet (γ.path '' T) :=
    (γ.path.continuous.isClosedEmbedding γ.injective).measurableEmbedding.measurableSet_image.mpr hT
  have hVariation : torusArcParameterVariation η.initialLift η.path η.projects =
      torusArcParameterVariation γ.initialLift γ.path γ.projects := by
    ext T hT
    rw [torusArcParameterVariation_apply _ _ _ η.injective, torusArcParameterVariation_apply _ _ _ γ.injective,
      ← hPush, A.variation_pushVectorMeasure, hImage]
    have hTImage : MeasurableSet (e '' (γ.path '' T)) :=
      e.toMeasurableEquiv.measurableSet_image.mpr (hMeas T hT)
    change V.variation.map e (e '' (γ.path '' T)) = V.variation (γ.path '' T)
    rw [Measure.map_apply e.continuous.measurable hTImage, e.injective.preimage_image]
  obtain ⟨T, W, hT, hW, hError, hLimit⟩ := hz
  refine ⟨T, fun n => A.pushArcGeneratedOneChain g (W n), hT, ?_, ?_, ?_⟩
  · intro n
    change A.pushVectorMeasure g (W n).val = _
    rw [hW n, hImage, ← hPush, A.pushVectorMeasure_restrict_image g V (hMeas _ (hT n).1)]
  · rwa [hVariation]
  · simp_rw [A.torusArcGeneratedInAmbientCompletion_push]
    exact (A.pushAmbientFlatChain g).continuous.continuousAt.tendsto.comp hLimit

/-- Affine isometries transport the ambient flat class of an arbitrary
measurable rectifiable carrier by transporting its chart partition. -/
theorem hasTorusRectifiableCarrierClass_push (g : G) {S : Set (Torus basis)} {z : TorusAmbientFlatChains basis}
    (hz : HasTorusRectifiableCarrierClass S z) :
    HasTorusRectifiableCarrierClass (A.smulHomeomorph g '' S) (A.pushAmbientFlatChain g z) := by
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  obtain ⟨γ, P, y, hP, hDis, hSub, hNull, hArc, hSum⟩ := hz
  let e := A.smulHomeomorph g
  let η (n : ℕ) := A.pushEmbeddedTorusArc g b hb (γ n)
  let L := A.pushAmbientFlatChain g
  refine ⟨η, fun n => e '' P n, fun n => L (y n), fun n =>
    e.toMeasurableEquiv.measurableSet_image.mpr (hP n),
    fun i j hij => disjoint_image_of_injective e.injective (hDis hij), ?_, ?_, ?_, hSum.map L L.continuous⟩
  · rintro n _ ⟨p, hp, rfl⟩
    obtain ⟨hS, t, ht⟩ := hSub n hp
    exact ⟨mem_image_of_mem e hS, ⟨t, congrArg e ht⟩⟩
  · change (μH[1] : Measure (Torus basis)) (e '' S \ ⋃ n, e '' P n) = 0
    have he : Isometry e := A.isometry_smul g
    rw [← image_iUnion, ← image_sdiff e.injective, he.hausdorffMeasure_image (Or.inl zero_le_one)]
    exact hNull
  · intro n
    have hPre : (η n).path ⁻¹' (e '' P n) = (γ n).path ⁻¹' P n := by
      change (γ n).path ⁻¹' (e ⁻¹' (e '' P n)) = _
      rw [e.injective.preimage_image]
    rw [hPre]
    exact A.hasTorusMeasurableArcRestriction_push g b hb (γ n) (hArc n)

end MinMax.FlatTorus.AffineTorusAction
