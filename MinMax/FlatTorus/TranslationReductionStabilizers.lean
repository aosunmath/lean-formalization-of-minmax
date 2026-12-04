import MinMax.FlatTorus.QuotientConePoints
import MinMax.FlatTorus.TranslationQuotient

/-!
# Stabilizers under translation reduction

Removing the translation kernel from an effective affine torus action preserves
the full stabilizer of every point.  The equivalence sends a symmetry to its
linear part, regarded as an element of the point group.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Set

set_option linter.style.haveILetI false

variable {G : Type*} [Group G] {basis b : LatticeBasis}
  (A : AffineTorusAction G basis)

private theorem linearTorus_eq_of_mem_linear_ker
    (g : A.linear.ker) (x : Torus basis) :
    A.linearTorus g.val x = x := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ((A.linear g.val u : Plane) : Torus basis) = (u : Torus basis)
  rw [g.property]
  rfl

/-- The linear part maps a point stabilizer into the stabilizer for the
translation-reduced point-group action. -/
noncomputable def translationReductionStabilizerHom
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (x : Torus basis) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    MulAction.stabilizer G x →*
      MulAction.stabilizer A.linear.range (A.translationReductionMap hb x) := by
  letI := A.torusMulAction
  letI := (A.pointGroupAction hb).torusMulAction
  exact
    { toFun := fun g => ⟨A.linear.rangeRestrict g.val, by
        rw [MulAction.mem_stabilizer_iff,
          ← A.translationReductionMap_smul hb g.val x, g.property]⟩
      map_one' := Subtype.ext (map_one A.linear.rangeRestrict)
      map_mul' := fun g h => Subtype.ext (map_mul A.linear.rangeRestrict g.val h.val) }

private theorem injective_translationReductionStabilizerHom
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (x : Torus basis) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    Function.Injective (A.translationReductionStabilizerHom hb x) := by
  letI := A.torusMulAction
  letI := (A.pointGroupAction hb).torusMulAction
  intro g h he
  let k := g * h⁻¹
  have hL : A.linear k.val = 1 := by
    change A.linear (g.val * h.val⁻¹) = 1
    have he' : A.linear g.val = A.linear h.val := by
      simpa [translationReductionStabilizerHom] using
        congrArg (fun L => L.val.val) he
    rw [map_mul, map_inv, he', mul_inv_cancel]
  have hLin : A.linearTorus k.val x = x :=
    A.linearTorus_eq_of_mem_linear_ker ⟨k.val, hL⟩ x
  have hFix : A.linearTorus k.val x + A.translation k.val = x := k.property
  rw [hLin] at hFix
  have hTr : A.translation k.val = 0 :=
    add_left_cancel (hFix.trans (add_zero _).symm)
  exact mul_inv_eq_one.mp
    (show g * h⁻¹ = 1 from Subtype.ext (hEffective k.val hL hTr))

private theorem surjective_translationReductionStabilizerHom
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (x : Torus basis) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    Function.Surjective (A.translationReductionStabilizerHom hb x) := by
  letI := A.torusMulAction
  letI := (A.pointGroupAction hb).torusMulAction
  intro L
  obtain ⟨g, hg⟩ := A.linear.rangeRestrict_surjective L.val
  have hReduced :
      A.translationReductionMap hb (g • x) = A.translationReductionMap hb x := by
    rw [A.translationReductionMap_smul hb g x, hg, L.property]
  have hKernel : x - g • x ∈ (A.translationReductionMap hb).ker := by
    apply AddMonoidHom.mem_ker.mpr
    rw [map_sub, hReduced, sub_self]
  rw [A.translationReductionMap_ker hb] at hKernel
  obtain ⟨k, hk⟩ := hKernel
  let k' : A.linear.ker := k.toMul
  have hk' : A.translation k'.val = x - g • x := hk
  have hFix : (k'.val * g) • x = x := by
    rw [mul_smul]
    change A.linearTorus k'.val (g • x) + A.translation k'.val = x
    rw [A.linearTorus_eq_of_mem_linear_ker k', hk']
    abel
  let u : MulAction.stabilizer G x := ⟨k'.val * g, hFix⟩
  have hRange : A.linear.rangeRestrict (k'.val * g) = L.val := by
    have hkRange : A.linear.rangeRestrict k'.val = 1 := Subtype.ext k'.property
    rw [map_mul, hkRange, one_mul, hg]
  refine ⟨u, Subtype.ext ?_⟩
  simpa [translationReductionStabilizerHom, u] using hRange

/-- For an effective affine action, removing its finite translation subgroup
preserves the full point stabilizer as a group. -/
noncomputable def stabilizerEquivPointGroup
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (x : Torus basis) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    MulAction.stabilizer G x ≃*
      MulAction.stabilizer A.linear.range (A.translationReductionMap hb x) := by
  letI := A.torusMulAction
  letI := (A.pointGroupAction hb).torusMulAction
  exact MulEquiv.ofBijective (A.translationReductionStabilizerHom hb x)
    ⟨A.injective_translationReductionStabilizerHom hEffective hb x,
      A.surjective_translationReductionStabilizerHom hb x⟩

@[simp] theorem stabilizerEquivPointGroup_apply
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (x : Torus basis)
    (g : letI := A.torusMulAction; MulAction.stabilizer G x) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    (A.stabilizerEquivPointGroup hEffective hb x g).val =
      A.linear.rangeRestrict g.val := by
  simp [stabilizerEquivPointGroup, translationReductionStabilizerHom]

/-- The stabilizer equivalence retains the original linear isometry exactly. -/
theorem stabilizerEquivPointGroup_linear
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (x : Torus basis)
    (g : letI := A.torusMulAction; MulAction.stabilizer G x) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    (A.stabilizerEquivPointGroup hEffective hb x g).val.val = A.linear g.val := by
  rw [A.stabilizerEquivPointGroup_apply hEffective hb x g]
  rfl

/-- In particular, the stabilizer equivalence preserves determinants. -/
theorem stabilizerEquivPointGroup_det
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (x : Torus basis)
    (g : letI := A.torusMulAction; MulAction.stabilizer G x) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    LinearMap.det
        (A.stabilizerEquivPointGroup hEffective hb x g).val.val.toLinearMap =
      LinearMap.det (A.linear g.val).toLinearMap := by
  rw [A.stabilizerEquivPointGroup_linear hEffective hb x g]

theorem stabilizerEquivPointGroup_det_pos_iff
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (x : Torus basis)
    (g : letI := A.torusMulAction; MulAction.stabilizer G x) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    0 < LinearMap.det
        (A.stabilizerEquivPointGroup hEffective hb x g).val.val.toLinearMap ↔
      0 < LinearMap.det (A.linear g.val).toLinearMap := by
  rw [A.stabilizerEquivPointGroup_det hEffective hb x g]

theorem stabilizerEquivPointGroup_det_neg_iff
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (x : Torus basis)
    (g : letI := A.torusMulAction; MulAction.stabilizer G x) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    LinearMap.det
        (A.stabilizerEquivPointGroup hEffective hb x g).val.val.toLinearMap < 0 ↔
      LinearMap.det (A.linear g.val).toLinearMap < 0 := by
  rw [A.stabilizerEquivPointGroup_det hEffective hb x g]

/-- A point has trivial stabilizer exactly when its translation reduction has
trivial point-group stabilizer. -/
theorem stabilizer_eq_bot_iff_translationReduction
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (x : Torus basis) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    MulAction.stabilizer G x = ⊥ ↔
      MulAction.stabilizer A.linear.range (A.translationReductionMap hb x) = ⊥ := by
  letI := A.torusMulAction
  letI := (A.pointGroupAction hb).torusMulAction
  let e := A.stabilizerEquivPointGroup hEffective hb x
  constructor
  · intro hs
    apply le_antisymm _ bot_le
    intro L hL
    rw [Subgroup.mem_bot]
    let z : MulAction.stabilizer A.linear.range (A.translationReductionMap hb x) := ⟨L, hL⟩
    have hzMem : (e.symm z).val ∈ (⊥ : Subgroup G) := by
      rw [← hs]
      exact (e.symm z).property
    have hz : e.symm z = 1 := Subtype.ext (Subgroup.mem_bot.mp hzMem)
    have hz' : z = 1 := by
      apply e.symm.injective
      simpa using hz
    exact congrArg Subtype.val hz'
  · intro ht
    apply le_antisymm _ bot_le
    intro g hg
    rw [Subgroup.mem_bot]
    let z : MulAction.stabilizer G x := ⟨g, hg⟩
    have hzMem : (e z).val ∈ (⊥ : Subgroup A.linear.range) := by
      rw [← ht]
      exact (e z).property
    have hz : e z = 1 := Subtype.ext (Subgroup.mem_bot.mp hzMem)
    have hz' : z = 1 := by
      apply e.injective
      simpa using hz
    exact congrArg Subtype.val hz'

/-- Translation reduction preserves the regular-orbit condition pointwise. -/
theorem mem_regularOrbitLocus_translationReduction_iff [Finite G]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (x : Torus basis) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    torusOrbitProjection A.linear.range b (A.translationReductionMap hb x) ∈
        (A.pointGroupAction hb).regularOrbitLocus ↔
      torusOrbitProjection G basis x ∈ A.regularOrbitLocus := by
  letI := A.torusMulAction
  let B := A.pointGroupAction hb
  letI := B.torusMulAction
  let _ : Finite A.linear.range :=
    Finite.of_surjective A.linear.rangeRestrict A.linear.rangeRestrict_surjective
  constructor
  · intro hx
    have hStab := B.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus
      (A.translationReductionMap hb x) hx
    exact mem_image_of_mem (torusOrbitProjection G basis)
      ((A.stabilizer_eq_bot_iff_translationReduction hEffective hb x).mpr hStab)
  · intro hx
    have hStab := A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus x hx
    exact mem_image_of_mem (torusOrbitProjection A.linear.range b)
      ((A.stabilizer_eq_bot_iff_translationReduction hEffective hb x).mp hStab)

/-- Translation reduction preserves the presence of an orientation-reversing
element in the point stabilizer. -/
theorem mem_reversingFixedPoints_translationReduction_iff
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (x : Torus basis) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    A.translationReductionMap hb x ∈ (A.pointGroupAction hb).reversingFixedPoints ↔
      x ∈ A.reversingFixedPoints := by
  letI := A.torusMulAction
  let B := A.pointGroupAction hb
  letI := B.torusMulAction
  let e := A.stabilizerEquivPointGroup hEffective hb x
  change
    (∃ L : A.linear.range, LinearMap.det L.val.toLinearMap < 0 ∧
      L • A.translationReductionMap hb x = A.translationReductionMap hb x) ↔
    ∃ g : G, LinearMap.det (A.linear g).toLinearMap < 0 ∧ g • x = x
  constructor
  · rintro ⟨L, hDet, hFix⟩
    let z : MulAction.stabilizer A.linear.range (A.translationReductionMap hb x) :=
      ⟨L, hFix⟩
    let g := e.symm z
    refine ⟨g.val, ?_, g.property⟩
    apply (A.stabilizerEquivPointGroup_det_neg_iff hEffective hb x g).mp
    have hEq : e g = z := e.apply_symm_apply z
    rw [hEq]
    exact hDet
  · rintro ⟨g, hDet, hFix⟩
    let z : MulAction.stabilizer G x := ⟨g, hFix⟩
    let L := e z
    refine ⟨L.val, ?_, L.property⟩
    exact (A.stabilizerEquivPointGroup_det_neg_iff hEffective hb x z).mpr hDet

/-- The orbit homeomorphism induced by translation reduction preserves the
regular locus. -/
theorem preimage_translationReducedOrbitHomeomorph_regularOrbitLocus [Finite G]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hb : lattice b = translationPreimage basis A.translationSubgroup) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    (A.translationReducedOrbitHomeomorph hb) ⁻¹'
        (A.pointGroupAction hb).regularOrbitLocus = A.regularOrbitLocus := by
  letI := A.torusMulAction
  letI := (A.pointGroupAction hb).torusMulAction
  let _ : Finite A.linear.range :=
    Finite.of_surjective A.linear.rangeRestrict A.linear.rangeRestrict_surjective
  ext y
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective y
  exact A.mem_regularOrbitLocus_translationReduction_iff hEffective hb x

/-- The orbit homeomorphism induced by translation reduction preserves the
mirror locus. -/
theorem preimage_translationReducedOrbitHomeomorph_quotientMirrorLocus [Finite G]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hb : lattice b = translationPreimage basis A.translationSubgroup) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    (A.translationReducedOrbitHomeomorph hb) ⁻¹'
        (A.pointGroupAction hb).quotientMirrorLocus = A.quotientMirrorLocus := by
  letI := A.torusMulAction
  let B := A.pointGroupAction hb
  letI := B.torusMulAction
  let _ : Finite A.linear.range :=
    Finite.of_surjective A.linear.rangeRestrict A.linear.rangeRestrict_surjective
  ext y
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective y
  change torusOrbitProjection A.linear.range b (A.translationReductionMap hb x) ∈
      torusOrbitProjection A.linear.range b '' B.reversingFixedPoints ↔
    torusOrbitProjection G basis x ∈
      torusOrbitProjection G basis '' A.reversingFixedPoints
  change A.translationReductionMap hb x ∈
      (torusOrbitProjection A.linear.range b) ⁻¹'
        (torusOrbitProjection A.linear.range b '' B.reversingFixedPoints) ↔
    x ∈ (torusOrbitProjection G basis) ⁻¹'
      (torusOrbitProjection G basis '' A.reversingFixedPoints)
  rw [B.preimage_image_reversingFixedPoints, A.preimage_image_reversingFixedPoints]
  exact A.mem_reversingFixedPoints_translationReduction_iff hEffective hb x

/-- The orbit homeomorphism induced by translation reduction preserves the
interior cone locus. -/
theorem preimage_translationReducedOrbitHomeomorph_quotientConeLocus [Finite G]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hb : lattice b = translationPreimage basis A.translationSubgroup) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    (A.translationReducedOrbitHomeomorph hb) ⁻¹'
        (A.pointGroupAction hb).quotientConeLocus = A.quotientConeLocus := by
  letI := A.torusMulAction
  letI := (A.pointGroupAction hb).torusMulAction
  let _ : Finite A.linear.range :=
    Finite.of_surjective A.linear.rangeRestrict A.linear.rangeRestrict_surjective
  change (A.translationReducedOrbitHomeomorph hb) ⁻¹'
      ((A.pointGroupAction hb).regularOrbitLocusᶜ \
        (A.pointGroupAction hb).quotientMirrorLocus) =
    A.regularOrbitLocusᶜ \ A.quotientMirrorLocus
  rw [preimage_sdiff, preimage_compl,
    A.preimage_translationReducedOrbitHomeomorph_regularOrbitLocus hEffective hb,
    A.preimage_translationReducedOrbitHomeomorph_quotientMirrorLocus hEffective hb]

end MinMax.FlatTorus.AffineTorusAction
