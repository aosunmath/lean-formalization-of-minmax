import MinMax.FlatTorus.ReflectionQuotientTopology
import MinMax.FlatTorus.OrbifoldAngles

/-!
# The rectangular double-reflection quotient

The two commuting coordinate reflections on a product of period-one circles
fold it onto a closed rectangle.  This module identifies the quotient fibers,
its mirror edges, the four corner stabilizers, the trivial interior stabilizers,
and the order-two rotation subgroup at each corner.
-/

namespace MinMax.FlatTorus

open Complex Function Set Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

structure RectangularReflectionGroup where
  first : Bool
  second : Bool
deriving DecidableEq, Fintype

@[reducible] def rectangularReflectionGroup : CommGroup RectangularReflectionGroup where
  mul g h := ⟨g.first != h.first, g.second != h.second⟩
  mul_assoc := by
    rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ ⟨k₁, k₂⟩
    cases g₁ <;> cases g₂ <;> cases h₁ <;> cases h₂ <;> cases k₁ <;> cases k₂ <;> rfl
  mul_comm := by
    rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩
    cases g₁ <;> cases g₂ <;> cases h₁ <;> cases h₂ <;> rfl
  one := ⟨false, false⟩
  one_mul := by
    rintro ⟨g₁, g₂⟩
    cases g₁ <;> cases g₂ <;> rfl
  mul_one := by
    rintro ⟨g₁, g₂⟩
    cases g₁ <;> cases g₂ <;> rfl
  inv g := g
  inv_mul_cancel := by
    rintro ⟨g₁, g₂⟩
    cases g₁ <;> cases g₂ <;> rfl

attribute [instance] rectangularReflectionGroup

private def reflectCircle (b : Bool) (z : UnitAddCircle) : UnitAddCircle :=
  if b then -z else z

@[reducible] def rectangularReflectionMulAction :
    MulAction RectangularReflectionGroup (UnitAddCircle × UnitAddCircle) where
  smul g p := (reflectCircle g.first p.1, reflectCircle g.second p.2)
  one_smul p := by
    rfl
  mul_smul g h p := by
    change (reflectCircle (g.first != h.first) p.1, reflectCircle (g.second != h.second) p.2) =
      (reflectCircle g.first (reflectCircle h.first p.1), reflectCircle g.second (reflectCircle h.second p.2))
    rcases g with ⟨g₁, g₂⟩
    rcases h with ⟨h₁, h₂⟩
    cases g₁ <;> cases g₂ <;> cases h₁ <;> cases h₂ <;>
      simp [reflectCircle]

attribute [instance] rectangularReflectionMulAction

/-- The first coordinate reflection. -/
def firstReflection : RectangularReflectionGroup := ⟨true, false⟩

/-- The second coordinate reflection. -/
def secondReflection : RectangularReflectionGroup := ⟨false, true⟩

/-- The product of the two coordinate reflections. -/
def doubleReflectionHalfTurn : RectangularReflectionGroup := ⟨true, true⟩

/-- Either closed coordinate interval of the rectangular quotient. -/
abbrev RectangularMirrorInterval := Icc (0 : ℝ) (1 / 2)

private def rectangularReflectionGroupEquivBoolProd :
    RectangularReflectionGroup ≃ Bool × Bool where
  toFun g := (g.first, g.second)
  invFun g := ⟨g.1, g.2⟩
  left_inv := by rintro ⟨g₁, g₂⟩; rfl
  right_inv := by rintro ⟨g₁, g₂⟩; rfl

theorem natCard_rectangularReflectionGroup : Nat.card RectangularReflectionGroup = 4 := by
  rw [Nat.card_congr rectangularReflectionGroupEquivBoolProd]
  simp

@[simp] theorem firstReflection_mul_secondReflection :
    firstReflection * secondReflection = doubleReflectionHalfTurn := rfl

private theorem unitAddCircle_norm_mem_mirrorInterval (z : UnitAddCircle) :
    ‖z‖ ∈ RectangularMirrorInterval :=
  ⟨norm_nonneg _, by simpa only [abs_one] using AddCircle.norm_le_half_period 1 (x := z) one_ne_zero⟩

private theorem unitAddCircle_norm_coe_mirrorInterval (t : RectangularMirrorInterval) :
    ‖(t.val : UnitAddCircle)‖ = t.val := by
  rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by
    simpa only [abs_one, abs_of_nonneg t.property.1] using t.property.2), abs_of_nonneg t.property.1]

/-- The pair of circle norms folds the product onto a closed rectangle. -/
noncomputable def rectangularDoubleReflectionFold
    (p : UnitAddCircle × UnitAddCircle) : RectangularMirrorInterval × RectangularMirrorInterval :=
  (⟨‖p.1‖, unitAddCircle_norm_mem_mirrorInterval p.1⟩,
    ⟨‖p.2‖, unitAddCircle_norm_mem_mirrorInterval p.2⟩)

theorem continuous_rectangularDoubleReflectionFold : Continuous rectangularDoubleReflectionFold :=
  (continuous_fst.norm.subtype_mk _).prodMk (continuous_snd.norm.subtype_mk _)

theorem rectangularDoubleReflectionFold_surjective :
    Surjective rectangularDoubleReflectionFold := by
  rintro ⟨s, t⟩
  refine ⟨((s.val : UnitAddCircle), (t.val : UnitAddCircle)), ?_⟩
  exact Prod.ext (Subtype.ext (unitAddCircle_norm_coe_mirrorInterval s))
    (Subtype.ext (unitAddCircle_norm_coe_mirrorInterval t))

theorem rectangularDoubleReflectionFold_eq_iff (p q : UnitAddCircle × UnitAddCircle) :
    rectangularDoubleReflectionFold p = rectangularDoubleReflectionFold q ↔
      MulAction.orbitRel RectangularReflectionGroup (UnitAddCircle × UnitAddCircle) p q := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · intro h
    have h₁ : ‖p.1‖ = ‖q.1‖ := congrArg (fun x => x.1.val) h
    have h₂ : ‖p.2‖ = ‖q.2‖ := congrArg (fun x => x.2.val) h
    rcases (unitAddCircle_norm_eq_iff _ _).mp h₁ with h₁ | h₁ <;>
      rcases (unitAddCircle_norm_eq_iff _ _).mp h₂ with h₂ | h₂
    · refine ⟨⟨false, false⟩, ?_⟩
      change (q.1, q.2) = p
      exact Prod.ext h₁.symm h₂.symm
    · refine ⟨⟨false, true⟩, ?_⟩
      change (q.1, -q.2) = p
      exact Prod.ext h₁.symm h₂.symm
    · refine ⟨⟨true, false⟩, ?_⟩
      change (-q.1, q.2) = p
      exact Prod.ext h₁.symm h₂.symm
    · refine ⟨⟨true, true⟩, ?_⟩
      change (-q.1, -q.2) = p
      exact Prod.ext h₁.symm h₂.symm
  · rintro ⟨⟨g₁, g₂⟩, h⟩
    rw [← h]
    change rectangularDoubleReflectionFold (reflectCircle g₁ q.1, reflectCircle g₂ q.2) = _
    cases g₁ <;> cases g₂ <;> apply Prod.ext <;> apply Subtype.ext <;>
      simp [rectangularDoubleReflectionFold, reflectCircle]

/-- The quotient of the product circle by the two independent reflections is a closed rectangle. -/
noncomputable def rectangularDoubleReflectionQuotientHomeomorph :
    MulAction.orbitRel.Quotient RectangularReflectionGroup
        (UnitAddCircle × UnitAddCircle) ≃ₜ
      RectangularMirrorInterval × RectangularMirrorInterval :=
  quotientHomeomorphOfFibers
    (MulAction.orbitRel RectangularReflectionGroup (UnitAddCircle × UnitAddCircle))
    rectangularDoubleReflectionFold continuous_rectangularDoubleReflectionFold
    rectangularDoubleReflectionFold_surjective rectangularDoubleReflectionFold_eq_iff

/-- Negation fixes exactly the two points of order dividing two on the period-one circle. -/
theorem unitAddCircle_eq_neg_iff (z : UnitAddCircle) :
    z = -z ↔ z = 0 ∨ z = ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [eq_neg_iff_add_eq_zero, ← two_nsmul z, AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) (n := 2) (by norm_num)]
  constructor
  · rintro ⟨m, hm, rfl⟩
    interval_cases m <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩

/-- The norm of a period-one circle point is an endpoint exactly at a reflection fixed point. -/
theorem unitAddCircle_norm_isEndpoint_iff (z : UnitAddCircle) :
    ‖z‖ = 0 ∨ ‖z‖ = 1 / 2 ↔ z = -z := by
  constructor
  · rintro (h₀ | h₁)
    · exact (unitAddCircle_eq_neg_iff z).mpr (Or.inl (norm_eq_zero.mp h₀))
    · have hHalfNorm : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
        simpa only [abs_one] using AddCircle.norm_half_period_eq (p := (1 : ℝ))
      have hz := (unitAddCircle_norm_eq_iff z ((1 / 2 : ℝ) : UnitAddCircle)).mp
        (h₁.trans hHalfNorm.symm)
      have hHalf : ((1 / 2 : ℝ) : UnitAddCircle) = -((1 / 2 : ℝ) : UnitAddCircle) :=
        (unitAddCircle_eq_neg_iff _).mpr (Or.inr rfl)
      rcases hz with hz | hz
      · simpa only [hz] using hHalf
      · rw [hz, ← hHalf]
        exact hHalf
  · intro h
    rcases (unitAddCircle_eq_neg_iff z).mp h with rfl | rfl
    · exact Or.inl (norm_zero)
    · exact Or.inr (by simpa only [abs_one] using AddCircle.norm_half_period_eq (p := (1 : ℝ)))

/-- The first reflection fixes exactly the two vertical mirror preimages. -/
theorem firstReflection_mem_stabilizer_iff (p : UnitAddCircle × UnitAddCircle) :
    firstReflection ∈ MulAction.stabilizer RectangularReflectionGroup p ↔
      ‖p.1‖ = 0 ∨ ‖p.1‖ = 1 / 2 := by
  rw [MulAction.mem_stabilizer_iff]
  change (-p.1, p.2) = p ↔ _
  constructor
  · intro h
    exact (unitAddCircle_norm_isEndpoint_iff p.1).mpr (congrArg Prod.fst h).symm
  · intro h
    exact Prod.ext ((unitAddCircle_norm_isEndpoint_iff p.1).mp h).symm rfl

/-- The second reflection fixes exactly the two horizontal mirror preimages. -/
theorem secondReflection_mem_stabilizer_iff (p : UnitAddCircle × UnitAddCircle) :
    secondReflection ∈ MulAction.stabilizer RectangularReflectionGroup p ↔
      ‖p.2‖ = 0 ∨ ‖p.2‖ = 1 / 2 := by
  rw [MulAction.mem_stabilizer_iff]
  change (p.1, -p.2) = p ↔ _
  constructor
  · intro h
    exact (unitAddCircle_norm_isEndpoint_iff p.2).mpr (congrArg Prod.snd h).symm
  · intro h
    exact Prod.ext rfl ((unitAddCircle_norm_isEndpoint_iff p.2).mp h).symm

/-- A corner preimage is a point whose two folded coordinates are endpoints. -/
def IsRectangularCorner (p : UnitAddCircle × UnitAddCircle) : Prop :=
  (‖p.1‖ = 0 ∨ ‖p.1‖ = 1 / 2) ∧ (‖p.2‖ = 0 ∨ ‖p.2‖ = 1 / 2)

/-- The four corner preimages are precisely the points fixed by both generating reflections. -/
theorem isRectangularCorner_iff (p : UnitAddCircle × UnitAddCircle) :
    IsRectangularCorner p ↔
      firstReflection ∈ MulAction.stabilizer RectangularReflectionGroup p ∧
      secondReflection ∈ MulAction.stabilizer RectangularReflectionGroup p := by
  rw [firstReflection_mem_stabilizer_iff, secondReflection_mem_stabilizer_iff]
  rfl

/-- There are exactly four corner preimages, obtained by choosing zero or a half-period
in each circle factor. -/
theorem isRectangularCorner_iff_four_points (p : UnitAddCircle × UnitAddCircle) :
    IsRectangularCorner p ↔
      p = (0, 0) ∨
      p = (0, ((1 / 2 : ℝ) : UnitAddCircle)) ∨
      p = (((1 / 2 : ℝ) : UnitAddCircle), 0) ∨
      p = (((1 / 2 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₁' := (unitAddCircle_eq_neg_iff p.1).mp ((unitAddCircle_norm_isEndpoint_iff p.1).mp h₁)
    have h₂' := (unitAddCircle_eq_neg_iff p.2).mp ((unitAddCircle_norm_isEndpoint_iff p.2).mp h₂)
    rcases h₁' with h₁' | h₁' <;> rcases h₂' with h₂' | h₂'
    · exact Or.inl (Prod.ext h₁' h₂')
    · exact Or.inr (Or.inl (Prod.ext h₁' h₂'))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext h₁' h₂')))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext h₁' h₂')))
  · have hHalfNorm : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
      simpa only [abs_one] using AddCircle.norm_half_period_eq (p := (1 : ℝ))
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inl norm_zero, Or.inl norm_zero⟩
    · exact ⟨Or.inl norm_zero, Or.inr hHalfNorm⟩
    · exact ⟨Or.inr hHalfNorm, Or.inl norm_zero⟩
    · exact ⟨Or.inr hHalfNorm, Or.inr hHalfNorm⟩

/-- Every sign change fixes a corner preimage. -/
theorem rectangular_stabilizer_eq_top_of_corner {p : UnitAddCircle × UnitAddCircle}
    (hp : IsRectangularCorner p) :
    MulAction.stabilizer RectangularReflectionGroup p = ⊤ := by
  apply top_unique
  rintro ⟨g₁, g₂⟩ -
  rw [MulAction.mem_stabilizer_iff]
  have h₁ := (unitAddCircle_norm_isEndpoint_iff p.1).mp hp.1
  have h₂ := (unitAddCircle_norm_isEndpoint_iff p.2).mp hp.2
  change (reflectCircle g₁ p.1, reflectCircle g₂ p.2) = p
  cases g₁ <;> cases g₂
  · rfl
  · exact Prod.ext rfl h₂.symm
  · exact Prod.ext h₁.symm rfl
  · exact Prod.ext h₁.symm h₂.symm

/-- Off all four mirror edges, no nonidentity sign change stabilizes the point. -/
theorem rectangular_stabilizer_eq_bot_of_interior (p : UnitAddCircle × UnitAddCircle)
    (h₁₀ : ‖p.1‖ ≠ 0) (h₁h : ‖p.1‖ ≠ 1 / 2)
    (h₂₀ : ‖p.2‖ ≠ 0) (h₂h : ‖p.2‖ ≠ 1 / 2) :
    MulAction.stabilizer RectangularReflectionGroup p = ⊥ := by
  apply le_antisymm
  · rintro ⟨g₁, g₂⟩ hg
    cases g₁ <;> cases g₂
    · change (⟨false, false⟩ : RectangularReflectionGroup) = ⟨false, false⟩
      rfl
    · change (p.1, -p.2) = p at hg
      have he := (unitAddCircle_norm_isEndpoint_iff p.2).mpr (congrArg Prod.snd hg).symm
      exact (he.elim h₂₀ h₂h).elim
    · change (-p.1, p.2) = p at hg
      have he := (unitAddCircle_norm_isEndpoint_iff p.1).mpr (congrArg Prod.fst hg).symm
      exact (he.elim h₁₀ h₁h).elim
    · change (-p.1, -p.2) = p at hg
      have he := (unitAddCircle_norm_isEndpoint_iff p.1).mpr (congrArg Prod.fst hg).symm
      exact (he.elim h₁₀ h₁h).elim
  · exact bot_le

/-- The sign changes that reverse zero or two axes form the rotation subgroup. -/
def rectangularRotationSubgroup : Subgroup RectangularReflectionGroup where
  carrier := {g | g.first = g.second}
  one_mem' := rfl
  mul_mem' := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ha hb
    change (a₁ != b₁) = (a₂ != b₂)
    change a₁ = a₂ at ha
    change b₁ = b₂ at hb
    rw [ha, hb]
  inv_mem' := by
    rintro ⟨a₁, a₂⟩ ha
    exact ha

/-- The rotation subgroup consists of the identity and the product of the two reflections. -/
theorem rectangularRotationSubgroup_eq (g : RectangularReflectionGroup) :
    g ∈ rectangularRotationSubgroup ↔ g = 1 ∨ g = doubleReflectionHalfTurn := by
  rcases g with ⟨g₁, g₂⟩
  change g₁ = g₂ ↔
    (⟨g₁, g₂⟩ : RectangularReflectionGroup) = ⟨false, false⟩ ∨
      (⟨g₁, g₂⟩ : RectangularReflectionGroup) = ⟨true, true⟩
  cases g₁ <;> cases g₂ <;>
    simp

private def rectangularRotationSubgroupEquivBool : rectangularRotationSubgroup ≃ Bool where
  toFun g := g.val.first
  invFun b := ⟨⟨b, b⟩, rfl⟩
  left_inv g := by
    rcases g with ⟨⟨a, b⟩, hab⟩
    apply Subtype.ext
    change (⟨a, a⟩ : RectangularReflectionGroup) = ⟨a, b⟩
    cases hab
    rfl
  right_inv _ := rfl

/-- The local rotation subgroup at a rectangular corner has order two. -/
theorem natCard_rectangularRotationSubgroup : Nat.card rectangularRotationSubgroup = 2 := by
  rw [Nat.card_congr rectangularRotationSubgroupEquivBool]
  simp

/-- At a corner, the order-two rotation subgroup lies in the full point stabilizer. -/
theorem rectangularRotationSubgroup_le_stabilizer_of_corner {p : UnitAddCircle × UnitAddCircle}
    (hp : IsRectangularCorner p) :
    rectangularRotationSubgroup ≤ MulAction.stabilizer RectangularReflectionGroup p := by
  rw [rectangular_stabilizer_eq_top_of_corner hp]
  exact le_top

/-- The angular fundamental sector at a rectangular corner has width `π / 2`. -/
theorem existsUnique_rectangularCornerSector_angle {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    ∃! φ : ℝ, φ ∈ Icc 0 (Real.pi / 2) ∧
      complexFold (circleMap 0 r θ ^ 2) = complexFold (circleMap 0 r φ ^ 2) := by
  simpa using existsUnique_reflectionSector_angle (n := 2) (by norm_num) hr θ

end MinMax.FlatTorus
