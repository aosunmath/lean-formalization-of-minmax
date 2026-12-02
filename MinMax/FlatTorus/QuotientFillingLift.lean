import MinMax.FlatTorus.AffinePerimeterSymmetry

/-!
# Pullback of quotient fillings

The normalized quotient area makes pullback scale `L¹` distances by the
order of the affine group. This gives continuous maps of the filling
and complement-quotient spaces, with the two sheets preserved on each fiber.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}

section Area

variable [MulAction G (Torus basis)]

/-- Pushing forward torus area gives the group order times the quotient area. -/
theorem map_latticeArea_torusOrbitProjection :
    (latticeArea basis).map (torusOrbitProjection G basis) =
      (Nat.card G : ℝ≥0∞) • torusOrbitArea G basis := by
  have hG : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)
  rw [torusOrbitArea, smul_smul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_inv_cancel₀ hG, ENNReal.ofReal_one, one_smul]

/-- The area of the preimage of any measurable quotient set scales by the group order. -/
theorem latticeArea_preimage_torusOrbitProjection {s : Set (TorusOrbit G basis)} (hs : MeasurableSet s) :
    latticeArea basis (torusOrbitProjection G basis ⁻¹' s) =
      (Nat.card G : ℝ≥0∞) * torusOrbitArea G basis s := by
  rw [← Measure.map_apply (continuous_torusOrbitProjection G basis).measurable hs,
    map_latticeArea_torusOrbitProjection, Measure.smul_apply, smul_eq_mul]

/-- Orbit projection pushes torus area to quotient area times the degree. -/
theorem measurePreserving_torusOrbitProjection_scaled :
    MeasurePreserving (torusOrbitProjection G basis) (latticeArea basis)
      ((Nat.card G : ℝ≥0∞) • torusOrbitArea G basis) :=
  ⟨(continuous_torusOrbitProjection G basis).measurable, map_latticeArea_torusOrbitProjection⟩

private theorem memLp_torusOrbitFilling_comp (f : IndicatorFilling (torusOrbitArea G basis)) :
    MemLp (f.val ∘ torusOrbitProjection G basis) 1 (latticeArea basis) :=
  ((Lp.memLp f.val).smul_measure (ENNReal.natCast_ne_top (Nat.card G))).comp_measurePreserving
    measurePreserving_torusOrbitProjection_scaled

/-- Pull quotient indicator functions back to the torus. -/
noncomputable def liftTorusOrbitFilling (f : IndicatorFilling (torusOrbitArea G basis)) :
    IndicatorFilling (latticeArea basis) := by
  let h := memLp_torusOrbitFilling_comp f
  refine ⟨h.toLp _, ?_⟩
  filter_upwards [h.coeFn_toLp, measurePreserving_torusOrbitProjection_scaled.quasiMeasurePreserving.ae
    (Measure.ae_smul_measure f.property (Nat.card G : ℝ≥0∞))] with x hx h01
  change (h.toLp _) x = f.val (torusOrbitProjection G basis x) at hx
  simpa only [hx] using h01

theorem liftTorusOrbitFilling_ae (f : IndicatorFilling (torusOrbitArea G basis)) :
    (liftTorusOrbitFilling f).val =ᵐ[latticeArea basis] f.val ∘ torusOrbitProjection G basis :=
  (memLp_torusOrbitFilling_comp f).coeFn_toLp

/-- Distances between lifted indicators are the corresponding quotient distances
multiplied by the order of the group. -/
theorem dist_liftTorusOrbitFilling (f g : IndicatorFilling (torusOrbitArea G basis)) :
    dist (liftTorusOrbitFilling f) (liftTorusOrbitFilling g) = (Nat.card G : ℝ) * dist f g := by
  change dist (liftTorusOrbitFilling f).val (liftTorusOrbitFilling g).val =
    (Nat.card G : ℝ) * dist f.val g.val
  rw [Lp.dist_def, Lp.dist_def]
  have h : (⇑(liftTorusOrbitFilling f).val - ⇑(liftTorusOrbitFilling g).val) =ᵐ[latticeArea basis]
      (⇑f.val - ⇑g.val) ∘ torusOrbitProjection G basis := by
    filter_upwards [liftTorusOrbitFilling_ae f, liftTorusOrbitFilling_ae g] with x hx hy
    simp only [Pi.sub_apply, Function.comp_apply] at hx hy ⊢
    rw [hx, hy]
  have hm := ((Lp.aestronglyMeasurable f.val).sub (Lp.aestronglyMeasurable g.val)).smul_measure
    (Nat.card G : ℝ≥0∞)
  rw [eLpNorm_congr_ae h, eLpNorm_comp_measurePreserving hm measurePreserving_torusOrbitProjection_scaled,
    eLpNorm_one_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Pullback is Lipschitz with the group order as Lipschitz constant. -/
theorem lipschitzWith_liftTorusOrbitFilling :
    LipschitzWith (Nat.card G : ℝ≥0) (liftTorusOrbitFilling (G := G) (basis := basis)) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simpa only [NNReal.coe_natCast] using (dist_liftTorusOrbitFilling f g).le

theorem continuous_liftTorusOrbitFilling :
    Continuous (liftTorusOrbitFilling (G := G) (basis := basis)) :=
  lipschitzWith_liftTorusOrbitFilling.continuous

/-- Pullback cannot decrease the distance between oriented indicators. -/
theorem antilipschitzWith_liftTorusOrbitFilling :
    AntilipschitzWith 1 (liftTorusOrbitFilling (G := G) (basis := basis)) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro f g
  rw [NNReal.coe_one, one_mul, dist_liftTorusOrbitFilling]
  have hDegree : (1 : ℝ) ≤ Nat.card G := by exact_mod_cast Nat.card_pos (α := G)
  exact le_mul_of_one_le_left dist_nonneg hDegree

theorem isEmbedding_liftTorusOrbitFilling :
    IsEmbedding (liftTorusOrbitFilling (G := G) (basis := basis)) :=
  antilipschitzWith_liftTorusOrbitFilling.isEmbedding continuous_liftTorusOrbitFilling

theorem liftTorusOrbitFilling_injective : Injective (liftTorusOrbitFilling (G := G) (basis := basis)) :=
  isEmbedding_liftTorusOrbitFilling.injective

private theorem indicator_complement_ae {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] (f : IndicatorFilling μ) : (IndicatorFilling.complement μ f).val =ᵐ[μ] fun x => 1 - f.val x := by
  let one := Lp.const 1 μ (1 : ℝ)
  filter_upwards [Lp.coeFn_sub one f.val, Lp.coeFn_const (p := 1) (μ := μ) (1 : ℝ)] with x hx hOne
  change (one - f.val) x = 1 - f.val x
  change one x = 1 at hOne
  rw [hx, Pi.sub_apply, hOne]

/-- Pullback commutes with complementation. -/
theorem liftTorusOrbitFilling_complement (f : IndicatorFilling (torusOrbitArea G basis)) :
    liftTorusOrbitFilling (IndicatorFilling.complement (torusOrbitArea G basis) f) =
      IndicatorFilling.complement (latticeArea basis) (liftTorusOrbitFilling f) := by
  apply Subtype.ext
  apply Lp.ext
  have hp := measurePreserving_torusOrbitProjection_scaled (G := G) (basis := basis)
  filter_upwards [liftTorusOrbitFilling_ae f, liftTorusOrbitFilling_ae (IndicatorFilling.complement _ f),
    indicator_complement_ae (liftTorusOrbitFilling f), hp.quasiMeasurePreserving.ae
      (Measure.ae_smul_measure (indicator_complement_ae f) (Nat.card G : ℝ≥0∞))] with x hx hy hc hd
  exact hy.trans (hd.trans ((congrArg (1 - ·) hx.symm).trans hc.symm))

/-- The induced continuous pullback on complement classes. -/
noncomputable def liftTorusOrbitFillingClass :
    C(IndicatorFilling.ComplementQuotient (torusOrbitArea G basis),
      IndicatorFilling.ComplementQuotient (latticeArea basis)) := by
  let lift := liftTorusOrbitFilling (G := G) (basis := basis)
  let source := IndicatorFilling.project (torusOrbitArea G basis)
  let target := IndicatorFilling.project (latticeArea basis)
  have hDescend : ∀ f g, source f = source g → target (lift f) = target (lift g) := by
    intro f g h
    rcases (IndicatorFilling.project_eq_iff _).mp h with h | h
    · rw [h]
    · apply (IndicatorFilling.project_eq_iff _).mpr
      right
      rw [h]
      exact liftTorusOrbitFilling_complement g
  let descended : IndicatorFilling.ComplementQuotient (torusOrbitArea G basis) →
      IndicatorFilling.ComplementQuotient (latticeArea basis) :=
    Quotient.lift (target ∘ lift) (fun f g h => hDescend f g (Quotient.sound h))
  refine ⟨descended, isQuotientMap_quotient_mk'.continuous_iff.mpr ?_⟩
  change Continuous (target ∘ lift)
  exact continuous_quotient_mk'.comp continuous_liftTorusOrbitFilling

@[simp] theorem liftTorusOrbitFillingClass_project (f : IndicatorFilling (torusOrbitArea G basis)) :
    liftTorusOrbitFillingClass (IndicatorFilling.project (torusOrbitArea G basis) f) =
      IndicatorFilling.project (latticeArea basis) (liftTorusOrbitFilling f) :=
  rfl

/-- Every lift of a quotient class is the pullback of a unique choice of its
quotient filling. -/
theorem existsUnique_liftTorusOrbitFilling_of_project_eq
    (c : IndicatorFilling.ComplementQuotient (torusOrbitArea G basis))
    (F : IndicatorFilling (latticeArea basis))
    (hF : IndicatorFilling.project (latticeArea basis) F = liftTorusOrbitFillingClass c) :
    ∃! f : IndicatorFilling (torusOrbitArea G basis),
      IndicatorFilling.project (torusOrbitArea G basis) f = c ∧ liftTorusOrbitFilling f = F := by
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective c
  change IndicatorFilling.project (latticeArea basis) F =
    liftTorusOrbitFillingClass (IndicatorFilling.project (torusOrbitArea G basis) f) at hF
  rw [liftTorusOrbitFillingClass_project] at hF
  suffices ∃ g : IndicatorFilling (torusOrbitArea G basis),
      IndicatorFilling.project (torusOrbitArea G basis) g =
        IndicatorFilling.project (torusOrbitArea G basis) f ∧ liftTorusOrbitFilling g = F by
    obtain ⟨g, hg⟩ := this
    exact ⟨g, hg, fun j hj => liftTorusOrbitFilling_injective (hj.2.trans hg.2.symm)⟩
  rcases (IndicatorFilling.project_eq_iff _).mp hF with h | h
  · exact ⟨f, rfl, h.symm⟩
  · refine ⟨IndicatorFilling.complement _ f, (IndicatorFilling.project_eq_iff _).mpr (Or.inr rfl), ?_⟩
    exact (liftTorusOrbitFilling_complement f).trans h.symm

/-- The topology on quotient complement classes is the subspace topology
from the torus complement classes under pullback. -/
theorem isEmbedding_liftTorusOrbitFillingClass :
    IsEmbedding (liftTorusOrbitFillingClass (G := G) (basis := basis)) := by
  let μ := latticeArea basis
  let ν := torusOrbitArea G basis
  let p := IndicatorFilling.project ν
  let q := IndicatorFilling.project μ
  let F := liftTorusOrbitFillingClass (G := G) (basis := basis)
  let G' := liftTorusOrbitFilling (G := G) (basis := basis)
  have hμ : μ univ ≠ 0 := by
    rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
    exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
  have hq : IsOpenMap q :=
    (IndicatorFilling.isAddQuotientCoveringMap_project μ hμ).isOpenQuotientMap.isOpenMap
  have hp : Surjective p := Quotient.mk''_surjective
  have hpCont : Continuous p := continuous_quotient_mk'
  refine ⟨⟨TopologicalSpace.ext (funext fun S => propext ?_)⟩, ?_⟩
  · change IsOpen S ↔ @IsOpen _ (TopologicalSpace.induced F inferInstance) S
    rw [isOpen_induced_iff]
    constructor
    · intro hS
      obtain ⟨U, hU, hPre⟩ := isEmbedding_liftTorusOrbitFilling.isInducing.isOpen_iff.mp
        (hS.preimage hpCont)
      exact ⟨q '' U, hq _ hU, by
        ext c
        constructor
        · rintro ⟨v, hv, hqv⟩
          obtain ⟨f, hf, _⟩ := existsUnique_liftTorusOrbitFilling_of_project_eq c v hqv
          rw [← hf.1]
          have hMem : f ∈ G' ⁻¹' U := by
            change liftTorusOrbitFilling f ∈ U
            rw [hf.2]
            exact hv
          rwa [hPre] at hMem
        · intro hc
          obtain ⟨f, rfl⟩ := hp c
          exact ⟨G' f, show f ∈ G' ⁻¹' U by rwa [hPre], rfl⟩⟩
    · rintro ⟨U, hU, rfl⟩
      exact hU.preimage F.continuous
  · intro a b h
    obtain ⟨f, rfl⟩ := hp a
    obtain ⟨f', hf', _⟩ := existsUnique_liftTorusOrbitFilling_of_project_eq b (G' f) h
    exact (congrArg p (liftTorusOrbitFilling_injective hf'.2)).symm.trans hf'.1

/-- The quotient filling cover is the pullback of the torus filling cover
along the map on complement classes. -/
noncomputable def liftTorusOrbitFillingCoverHomeomorph :
    IndicatorFilling (torusOrbitArea G basis) ≃ₜ
      {p : IndicatorFilling.ComplementQuotient (torusOrbitArea G basis) ×
          IndicatorFilling (latticeArea basis) //
        IndicatorFilling.project (latticeArea basis) p.2 = liftTorusOrbitFillingClass p.1} := by
  let ν := torusOrbitArea G basis
  let μ := latticeArea basis
  let target := {p : IndicatorFilling.ComplementQuotient ν × IndicatorFilling μ //
    IndicatorFilling.project μ p.2 = liftTorusOrbitFillingClass p.1}
  let F (f : IndicatorFilling ν) : target :=
    ⟨(IndicatorFilling.project ν f, liftTorusOrbitFilling f), (liftTorusOrbitFillingClass_project f).symm⟩
  have hFinj : Injective F := fun _ _ h =>
    liftTorusOrbitFilling_injective (congrArg (fun p : target => p.val.2) h)
  have hFsurj : Surjective F := by
    intro p
    obtain ⟨f, hf, _⟩ := existsUnique_liftTorusOrbitFilling_of_project_eq p.val.1 p.val.2 p.property
    exact ⟨f, Subtype.ext (Prod.ext hf.1 hf.2)⟩
  let e := Equiv.ofBijective F ⟨hFinj, hFsurj⟩
  refine ⟨e, (continuous_quotient_mk'.prodMk continuous_liftTorusOrbitFilling).subtype_mk _, ?_⟩
  apply isEmbedding_liftTorusOrbitFilling.isInducing.continuous_iff.mpr
  change Continuous (liftTorusOrbitFilling ∘ (e.symm : target → IndicatorFilling ν))
  have he : liftTorusOrbitFilling ∘ e.symm = fun p : target => p.val.2 :=
    funext fun p => congrArg (fun z : target => z.val.2) (e.apply_symm_apply p)
  rw [he]
  exact continuous_snd.comp continuous_subtype_val

end Area

namespace AffineTorusAction

variable (A : AffineTorusAction G basis)

/-- Pullback of a quotient filling is invariant almost everywhere under the affine action. -/
theorem ae_affineInvariant_liftTorusOrbitFilling (g : G) :
    letI := A.torusMulAction
    ∀ f : IndicatorFilling (torusOrbitArea G basis), ∀ᵐ q ∂latticeArea basis,
      (liftTorusOrbitFilling f).val (A.smulHomeomorph g⁻¹ q) = (liftTorusOrbitFilling f).val q := by
  let := A.torusMulAction
  intro f
  have h := liftTorusOrbitFilling_ae f
  have hmp := A.measurePreserving_flatArea_torusMulAction g⁻¹
  filter_upwards [h, hmp.quasiMeasurePreserving.ae h] with q hq hq'
  have he : torusOrbitProjection G basis (A.smulHomeomorph g⁻¹ q) = torusOrbitProjection G basis q := by
    exact Quotient.sound ⟨g⁻¹, rfl⟩
  exact hq'.trans ((congrArg (fun x => f.val x) he).trans hq.symm)

end AffineTorusAction

end MinMax.FlatTorus
