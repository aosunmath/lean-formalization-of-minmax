import MinMax.FlatTorus.RectangularDoubleReflectionQuotient

/-!
# The square dihedral mirror quotient

The signed coordinate permutations of the square torus form a group of order
eight.  Sorting the two coordinates of the checked rectangular fold identifies
their orbit space with the closed triangle `0 ≤ s ≤ t ≤ 1 / 2`.
-/

namespace MinMax.FlatTorus

open Complex Function Set Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- A signed coordinate permutation.  The last bit records whether the two
coordinates are interchanged. -/
structure SquareDihedralGroup where
  first : Bool
  second : Bool
  swap : Bool
deriving DecidableEq, Fintype

private def squareDihedralMul (g h : SquareDihedralGroup) : SquareDihedralGroup :=
  ⟨g.first != if g.swap then h.second else h.first,
    g.second != if g.swap then h.first else h.second,
    g.swap != h.swap⟩

@[reducible] def squareDihedralGroup : Group SquareDihedralGroup where
  mul := squareDihedralMul
  mul_assoc := by
    rintro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ ⟨c₁, c₂, c₃⟩
    cases a₁ <;> cases a₂ <;> cases a₃ <;>
      cases b₁ <;> cases b₂ <;> cases b₃ <;>
      cases c₁ <;> cases c₂ <;> cases c₃ <;> rfl
  one := ⟨false, false, false⟩
  one_mul := by rintro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl
  mul_one := by rintro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl
  inv g := if g.swap then ⟨g.second, g.first, true⟩ else g
  inv_mul_cancel := by rintro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl

attribute [instance] squareDihedralGroup

private def squareReflectCircle (b : Bool) (z : UnitAddCircle) : UnitAddCircle :=
  if b then -z else z

private def squareDihedralAction (g : SquareDihedralGroup)
    (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  if g.swap then
    (squareReflectCircle g.first p.2, squareReflectCircle g.second p.1)
  else
    (squareReflectCircle g.first p.1, squareReflectCircle g.second p.2)

@[reducible] def squareDihedralMulAction :
    MulAction SquareDihedralGroup (UnitAddCircle × UnitAddCircle) where
  smul := squareDihedralAction
  one_smul _ := rfl
  mul_smul g h p := by
    change squareDihedralAction (squareDihedralMul g h) p =
      squareDihedralAction g (squareDihedralAction h p)
    rcases g with ⟨a₁, a₂, a₃⟩
    rcases h with ⟨b₁, b₂, b₃⟩
    cases a₁ <;> cases a₂ <;> cases a₃ <;>
      cases b₁ <;> cases b₂ <;> cases b₃ <;>
      all_goals simp [squareDihedralMul, squareDihedralAction, squareReflectCircle]

attribute [instance] squareDihedralMulAction

/-- The sign change in the first coordinate. -/
def squareFirstReflection : SquareDihedralGroup := ⟨true, false, false⟩

/-- The sign change in the second coordinate. -/
def squareSecondReflection : SquareDihedralGroup := ⟨false, true, false⟩

/-- Reflection across the diagonal, interchanging the coordinates. -/
def squareDiagonalReflection : SquareDihedralGroup := ⟨false, false, true⟩

@[simp] theorem squareDihedral_eq_one_iff (g : SquareDihedralGroup) :
    g = 1 ↔ g.first = false ∧ g.second = false ∧ g.swap = false := by
  rcases g with ⟨a, b, s⟩
  cases a <;> cases b <;> cases s <;> decide

@[simp] theorem squareDihedral_eq_firstReflection_iff (g : SquareDihedralGroup) :
    g = squareFirstReflection ↔
      g.first = true ∧ g.second = false ∧ g.swap = false := by
  rcases g with ⟨a, b, s⟩
  cases a <;> cases b <;> cases s <;> decide

@[simp] theorem squareDihedral_eq_secondReflection_iff (g : SquareDihedralGroup) :
    g = squareSecondReflection ↔
      g.first = false ∧ g.second = true ∧ g.swap = false := by
  rcases g with ⟨a, b, s⟩
  cases a <;> cases b <;> cases s <;> decide

@[simp] theorem squareDihedral_eq_diagonalReflection_iff (g : SquareDihedralGroup) :
    g = squareDiagonalReflection ↔
      g.first = false ∧ g.second = false ∧ g.swap = true := by
  rcases g with ⟨a, b, s⟩
  cases a <;> cases b <;> cases s <;> decide

private def squareDihedralGroupEquivBoolTriple :
    SquareDihedralGroup ≃ Bool × Bool × Bool where
  toFun g := (g.first, g.second, g.swap)
  invFun g := ⟨g.1, g.2.1, g.2.2⟩
  left_inv := by rintro ⟨a, b, c⟩; rfl
  right_inv := by rintro ⟨a, b, c⟩; rfl

/-- The signed coordinate-permutation group has eight elements. -/
theorem natCard_squareDihedralGroup : Nat.card SquareDihedralGroup = 8 := by
  rw [Nat.card_congr squareDihedralGroupEquivBoolTriple]
  simp

/-- The closed triangular chamber `0 ≤ s ≤ t ≤ 1 / 2`. -/
abbrev SquareMirrorTriangle :=
  {p : RectangularMirrorInterval × RectangularMirrorInterval // p.1.val ≤ p.2.val}

/-- Sort the two coordinates of the checked rectangular chamber. -/
noncomputable def sortRectangularMirrorInterval
    (p : RectangularMirrorInterval × RectangularMirrorInterval) : SquareMirrorTriangle :=
  ⟨(⟨min p.1.val p.2.val, ⟨le_min p.1.property.1 p.2.property.1,
        (min_le_left _ _).trans p.1.property.2⟩⟩,
    ⟨max p.1.val p.2.val, ⟨p.1.property.1.trans (le_max_left _ _),
        max_le p.1.property.2 p.2.property.2⟩⟩),
    min_le_max⟩

theorem continuous_sortRectangularMirrorInterval :
    Continuous sortRectangularMirrorInterval := by
  apply Continuous.subtype_mk
  exact (((continuous_subtype_val.comp continuous_fst).min
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _).prodMk
    (((continuous_subtype_val.comp continuous_fst).max
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

/-- The square fold followed by sorting into the triangular chamber. -/
noncomputable def squareDihedralFold
    (p : UnitAddCircle × UnitAddCircle) : SquareMirrorTriangle :=
  sortRectangularMirrorInterval (rectangularDoubleReflectionFold p)

theorem continuous_squareDihedralFold : Continuous squareDihedralFold :=
  continuous_sortRectangularMirrorInterval.comp continuous_rectangularDoubleReflectionFold

private theorem sort_pair_eq_iff {a b c d : ℝ} :
    (min a b, max a b) = (min c d, max c d) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    rcases le_total a b with hab | hba <;>
      rcases le_total c d with hcd | hdc
    · have h' : (a, b) = (c, d) := by
        simpa [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] using h
      exact Or.inl (Prod.mk.inj h')
    · have h' : (a, b) = (d, c) := by
        simpa [min_eq_left hab, max_eq_right hab, min_eq_right hdc, max_eq_left hdc] using h
      exact Or.inr (Prod.mk.inj h')
    · have h' : (b, a) = (c, d) := by
        simpa [min_eq_right hba, max_eq_left hba, min_eq_left hcd, max_eq_right hcd] using h
      exact Or.inr ⟨(Prod.mk.inj h').2, (Prod.mk.inj h').1⟩
    · have h' : (b, a) = (d, c) := by
        simpa [min_eq_right hba, max_eq_left hba, min_eq_right hdc, max_eq_left hdc] using h
      exact Or.inl ⟨(Prod.mk.inj h').2, (Prod.mk.inj h').1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp [min_comm, max_comm]

private theorem sortRectangularMirrorInterval_eq_iff
    (p q : RectangularMirrorInterval × RectangularMirrorInterval) :
    sortRectangularMirrorInterval p = sortRectangularMirrorInterval q ↔
      p = q ∨ p = (q.2, q.1) := by
  constructor
  · intro h
    have hv := congrArg
      (fun x : SquareMirrorTriangle => (x.val.1.val, x.val.2.val)) h
    rcases sort_pair_eq_iff.mp hv with h | h
    · exact Or.inl (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
    · exact Or.inr (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  · rintro (rfl | rfl)
    · rfl
    · apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;>
        simp [sortRectangularMirrorInterval, min_comm, max_comm]

/-- Sorting maps the checked square chamber onto the triangular chamber. -/
theorem sortRectangularMirrorInterval_surjective :
    Surjective sortRectangularMirrorInterval := by
  intro p
  refine ⟨p.val, ?_⟩
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · simp [sortRectangularMirrorInterval, min_eq_left p.property]
  · simp [sortRectangularMirrorInterval, max_eq_right p.property]

theorem squareDihedralFold_surjective : Surjective squareDihedralFold :=
  sortRectangularMirrorInterval_surjective.comp rectangularDoubleReflectionFold_surjective

private theorem rectangularFold_swap (p : UnitAddCircle × UnitAddCircle) :
    rectangularDoubleReflectionFold (p.2, p.1) =
      ((rectangularDoubleReflectionFold p).2, (rectangularDoubleReflectionFold p).1) := by
  rfl

/-- Two points have the same sorted fold exactly when they differ by a signed
coordinate permutation. -/
theorem squareDihedralFold_eq_iff (p q : UnitAddCircle × UnitAddCircle) :
    squareDihedralFold p = squareDihedralFold q ↔
      MulAction.orbitRel SquareDihedralGroup (UnitAddCircle × UnitAddCircle) p q := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  change sortRectangularMirrorInterval (rectangularDoubleReflectionFold p) =
      sortRectangularMirrorInterval (rectangularDoubleReflectionFold q) ↔ _
  rw [sortRectangularMirrorInterval_eq_iff]
  constructor
  · rintro (h | h)
    · rcases (rectangularDoubleReflectionFold_eq_iff p q).mp h with ⟨g, hg⟩
      refine ⟨⟨g.first, g.second, false⟩, ?_⟩
      exact hg
    · have hs : rectangularDoubleReflectionFold p =
          rectangularDoubleReflectionFold (q.2, q.1) := by
        rw [rectangularFold_swap]
        exact h
      rcases (rectangularDoubleReflectionFold_eq_iff p (q.2, q.1)).mp hs with ⟨g, hg⟩
      refine ⟨⟨g.first, g.second, true⟩, ?_⟩
      exact hg
  · rintro ⟨⟨a, b, s⟩, h⟩
    rw [← h]
    cases s
    · left
      change rectangularDoubleReflectionFold
          (squareDihedralAction ⟨a, b, false⟩ q) = rectangularDoubleReflectionFold q
      cases a <;> cases b <;> apply Prod.ext <;> apply Subtype.ext <;>
        simp [squareDihedralAction, rectangularDoubleReflectionFold, squareReflectCircle]
    · right
      change rectangularDoubleReflectionFold
          (squareDihedralAction ⟨a, b, true⟩ q) =
        ((rectangularDoubleReflectionFold q).2, (rectangularDoubleReflectionFold q).1)
      cases a <;> cases b <;> apply Prod.ext <;> apply Subtype.ext <;>
        simp [squareDihedralAction, rectangularDoubleReflectionFold, squareReflectCircle]

/-- The orbit space of the signed coordinate permutations is the closed
`*442` triangle. -/
noncomputable def squareDihedralQuotientHomeomorph :
    MulAction.orbitRel.Quotient SquareDihedralGroup
        (UnitAddCircle × UnitAddCircle) ≃ₜ SquareMirrorTriangle :=
  quotientHomeomorphOfFibers
    (MulAction.orbitRel SquareDihedralGroup (UnitAddCircle × UnitAddCircle))
    squareDihedralFold continuous_squareDihedralFold squareDihedralFold_surjective
    squareDihedralFold_eq_iff

private theorem unitAddCircle_norm_coe_squareInterval (t : RectangularMirrorInterval) :
    ‖(t.val : UnitAddCircle)‖ = t.val := by
  rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by
    simpa only [abs_one, abs_of_nonneg t.property.1] using t.property.2),
    abs_of_nonneg t.property.1]

/-- The canonical lift of a point of the triangular chamber. -/
noncomputable def squareTriangleRepresentative (p : SquareMirrorTriangle) :
    UnitAddCircle × UnitAddCircle :=
  ((p.val.1.val : UnitAddCircle), (p.val.2.val : UnitAddCircle))

@[simp] theorem squareDihedralFold_triangleRepresentative (p : SquareMirrorTriangle) :
    squareDihedralFold (squareTriangleRepresentative p) = p := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · simp [squareDihedralFold, sortRectangularMirrorInterval,
      rectangularDoubleReflectionFold, squareTriangleRepresentative,
      unitAddCircle_norm_coe_squareInterval, min_eq_left p.property]
  · simp [squareDihedralFold, sortRectangularMirrorInterval,
      rectangularDoubleReflectionFold, squareTriangleRepresentative,
      unitAddCircle_norm_coe_squareInterval, max_eq_right p.property]

/-- The first coordinate sign change fixes exactly its two coordinate mirrors. -/
theorem squareFirstReflection_mem_stabilizer_iff
    (p : UnitAddCircle × UnitAddCircle) :
    squareFirstReflection ∈ MulAction.stabilizer SquareDihedralGroup p ↔
      ‖p.1‖ = 0 ∨ ‖p.1‖ = 1 / 2 := by
  rw [MulAction.mem_stabilizer_iff]
  change (-p.1, p.2) = p ↔ _
  constructor
  · intro h
    exact (unitAddCircle_norm_isEndpoint_iff p.1).mpr (congrArg Prod.fst h).symm
  · intro h
    exact Prod.ext ((unitAddCircle_norm_isEndpoint_iff p.1).mp h).symm rfl

/-- The second coordinate sign change fixes exactly its two coordinate mirrors. -/
theorem squareSecondReflection_mem_stabilizer_iff
    (p : UnitAddCircle × UnitAddCircle) :
    squareSecondReflection ∈ MulAction.stabilizer SquareDihedralGroup p ↔
      ‖p.2‖ = 0 ∨ ‖p.2‖ = 1 / 2 := by
  rw [MulAction.mem_stabilizer_iff]
  change (p.1, -p.2) = p ↔ _
  constructor
  · intro h
    exact (unitAddCircle_norm_isEndpoint_iff p.2).mpr (congrArg Prod.snd h).symm
  · intro h
    exact Prod.ext rfl ((unitAddCircle_norm_isEndpoint_iff p.2).mp h).symm

/-- The coordinate swap fixes exactly the diagonal of the square torus. -/
theorem squareDiagonalReflection_mem_stabilizer_iff
    (p : UnitAddCircle × UnitAddCircle) :
    squareDiagonalReflection ∈ MulAction.stabilizer SquareDihedralGroup p ↔ p.1 = p.2 := by
  rw [MulAction.mem_stabilizer_iff]
  change (p.2, p.1) = p ↔ p.1 = p.2
  constructor
  · intro h
    exact congrArg Prod.snd h
  · intro h
    exact Prod.ext h.symm h

/-- Exact coordinate criterion for an arbitrary signed coordinate permutation
to lie in a point stabilizer. -/
theorem squareDihedral_mem_stabilizer_iff (g : SquareDihedralGroup)
    (p : UnitAddCircle × UnitAddCircle) :
    g ∈ MulAction.stabilizer SquareDihedralGroup p ↔
      if g.swap then
        squareReflectCircle g.first p.2 = p.1 ∧
          squareReflectCircle g.second p.1 = p.2
      else
        squareReflectCircle g.first p.1 = p.1 ∧
          squareReflectCircle g.second p.2 = p.2 := by
  rw [MulAction.mem_stabilizer_iff]
  change squareDihedralAction g p = p ↔ _
  by_cases hs : g.swap
  · simp [squareDihedralAction, hs, Prod.ext_iff]
  · simp [squareDihedralAction, hs, Prod.ext_iff]

/-- The edge `s = 0` is the image of the zero branch of the first coordinate mirror. -/
theorem square_lowerEdge_is_mirror (p : SquareMirrorTriangle) (hp : p.val.1.val = 0) :
    squareFirstReflection ∈
      MulAction.stabilizer SquareDihedralGroup (squareTriangleRepresentative p) := by
  rw [squareFirstReflection_mem_stabilizer_iff]
  left
  simpa [squareTriangleRepresentative, unitAddCircle_norm_coe_squareInterval] using hp

/-- The edge `t = 1 / 2` is the image of the half-period branch of the second
coordinate mirror. -/
theorem square_upperEdge_is_mirror (p : SquareMirrorTriangle)
    (hp : p.val.2.val = 1 / 2) :
    squareSecondReflection ∈
      MulAction.stabilizer SquareDihedralGroup (squareTriangleRepresentative p) := by
  rw [squareSecondReflection_mem_stabilizer_iff]
  right
  simpa [squareTriangleRepresentative, unitAddCircle_norm_coe_squareInterval] using hp

/-- The edge `s = t` is the image of the coordinate-swap mirror. -/
theorem square_diagonalEdge_is_mirror (p : SquareMirrorTriangle)
    (hp : p.val.1.val = p.val.2.val) :
    squareDiagonalReflection ∈
      MulAction.stabilizer SquareDihedralGroup (squareTriangleRepresentative p) := by
  rw [squareDiagonalReflection_mem_stabilizer_iff]
  exact AddCircle.coe_eq_coe_iff_of_mem_Ico
    (by constructor <;> linarith [p.val.1.property.1, p.val.1.property.2])
    (by constructor <;> linarith [p.val.2.property.1, p.val.2.property.2]) |>.mpr hp

/-- Exact fixed-set equation of the first reflection on canonical chamber lifts. -/
theorem squareFirstReflection_triangleRepresentative_iff (p : SquareMirrorTriangle) :
    squareFirstReflection ∈
        MulAction.stabilizer SquareDihedralGroup (squareTriangleRepresentative p) ↔
      p.val.1.val = 0 ∨ p.val.1.val = 1 / 2 := by
  rw [squareFirstReflection_mem_stabilizer_iff]
  simp only [squareTriangleRepresentative, unitAddCircle_norm_coe_squareInterval]

/-- Exact fixed-set equation of the second reflection on canonical chamber lifts. -/
theorem squareSecondReflection_triangleRepresentative_iff (p : SquareMirrorTriangle) :
    squareSecondReflection ∈
        MulAction.stabilizer SquareDihedralGroup (squareTriangleRepresentative p) ↔
      p.val.2.val = 0 ∨ p.val.2.val = 1 / 2 := by
  rw [squareSecondReflection_mem_stabilizer_iff]
  simp only [squareTriangleRepresentative, unitAddCircle_norm_coe_squareInterval]

/-- Exact fixed-set equation of coordinate swap on canonical chamber lifts. -/
theorem squareDiagonalReflection_triangleRepresentative_iff (p : SquareMirrorTriangle) :
    squareDiagonalReflection ∈
        MulAction.stabilizer SquareDihedralGroup (squareTriangleRepresentative p) ↔
      p.val.1.val = p.val.2.val := by
  constructor
  · intro h
    have heq := (squareDiagonalReflection_mem_stabilizer_iff _).mp h
    have hn := congrArg norm heq
    simpa [squareTriangleRepresentative, unitAddCircle_norm_coe_squareInterval] using hn
  · exact square_diagonalEdge_is_mirror p

/-- The three distinguished lifts of the triangular corners. -/
def squareZeroCorner : UnitAddCircle × UnitAddCircle := (0, 0)

noncomputable def squareHalfPoint : UnitAddCircle :=
  ((1 / 2 : ℝ) : UnitAddCircle)

noncomputable def squareHalfCorner : UnitAddCircle × UnitAddCircle :=
  (squareHalfPoint, squareHalfPoint)

noncomputable def squareMixedCorner : UnitAddCircle × UnitAddCircle :=
  (0, squareHalfPoint)

private theorem neg_squareHalfPoint : -squareHalfPoint = squareHalfPoint := by
  exact ((unitAddCircle_eq_neg_iff _).mpr (Or.inr rfl)).symm

/-- Every signed coordinate permutation fixes the zero corner. -/
theorem square_stabilizer_zeroCorner :
    MulAction.stabilizer SquareDihedralGroup squareZeroCorner = ⊤ := by
  apply top_unique
  rintro ⟨a, b, s⟩ -
  rw [MulAction.mem_stabilizer_iff]
  change squareDihedralAction ⟨a, b, s⟩ squareZeroCorner = squareZeroCorner
  cases a <;> cases b <;> cases s <;>
    simp [squareZeroCorner, squareDihedralAction, squareReflectCircle]

/-- Every signed coordinate permutation fixes the half-period corner. -/
theorem square_stabilizer_halfCorner :
    MulAction.stabilizer SquareDihedralGroup squareHalfCorner = ⊤ := by
  apply top_unique
  rintro ⟨a, b, s⟩ -
  rw [MulAction.mem_stabilizer_iff]
  change squareDihedralAction ⟨a, b, s⟩ squareHalfCorner = squareHalfCorner
  cases a <;> cases b <;> cases s <;>
    simp [squareHalfCorner, squareDihedralAction, squareReflectCircle, neg_squareHalfPoint]

theorem natCard_square_stabilizer_zeroCorner :
    Nat.card (MulAction.stabilizer SquareDihedralGroup squareZeroCorner) = 8 := by
  rw [square_stabilizer_zeroCorner]
  simpa using natCard_squareDihedralGroup

theorem natCard_square_stabilizer_halfCorner :
    Nat.card (MulAction.stabilizer SquareDihedralGroup squareHalfCorner) = 8 := by
  rw [square_stabilizer_halfCorner]
  simpa using natCard_squareDihedralGroup

/-- The four sign changes, i.e. the subgroup with no coordinate swap. -/
def squareSignChangeSubgroup : Subgroup SquareDihedralGroup where
  carrier := {g | g.swap = false}
  one_mem' := rfl
  mul_mem' := by
    rintro ⟨a, b, s⟩ ⟨c, d, t⟩ hs ht
    change s = false at hs
    change t = false at ht
    subst s
    subst t
    rfl
  inv_mem' := by
    rintro ⟨a, b, s⟩ hs
    change s = false at hs
    subst s
    rfl

private def squareSignChangeSubgroupEquivBoolProd :
    squareSignChangeSubgroup ≃ Bool × Bool where
  toFun g := (g.val.first, g.val.second)
  invFun g := ⟨⟨g.1, g.2, false⟩, rfl⟩
  left_inv g := by
    rcases g with ⟨⟨a, b, s⟩, hs⟩
    change s = false at hs
    cases hs
    rfl
  right_inv _ := rfl

theorem natCard_squareSignChangeSubgroup : Nat.card squareSignChangeSubgroup = 4 := by
  rw [Nat.card_congr squareSignChangeSubgroupEquivBoolProd]
  simp

private theorem squareHalfPoint_ne_zero : squareHalfPoint ≠ 0 := by
  intro h
  have hn : ‖squareHalfPoint‖ = 1 / 2 := by
    simpa [squareHalfPoint] using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  have := congrArg norm h
  rw [hn, norm_zero] at this
  norm_num at this

/-- The mixed corner is fixed exactly by the four sign changes. -/
theorem square_stabilizer_mixedCorner :
    MulAction.stabilizer SquareDihedralGroup squareMixedCorner =
      squareSignChangeSubgroup := by
  ext g
  rcases g with ⟨a, b, s⟩
  rw [squareDihedral_mem_stabilizer_iff]
  change (if s then _ else _) ↔ s = false
  cases a <;> cases b <;> cases s <;>
    simp [squareMixedCorner, squareReflectCircle, neg_squareHalfPoint,
      squareHalfPoint_ne_zero]

theorem natCard_square_stabilizer_mixedCorner :
    Nat.card (MulAction.stabilizer SquareDihedralGroup squareMixedCorner) = 4 := by
  rw [square_stabilizer_mixedCorner]
  exact natCard_squareSignChangeSubgroup

@[simp] private theorem norm_squareTriangleRepresentative_fst (p : SquareMirrorTriangle) :
    ‖(squareTriangleRepresentative p).1‖ = p.val.1.val := by
  simp [squareTriangleRepresentative, unitAddCircle_norm_coe_squareInterval]

@[simp] private theorem norm_squareTriangleRepresentative_snd (p : SquareMirrorTriangle) :
    ‖(squareTriangleRepresentative p).2‖ = p.val.2.val := by
  simp [squareTriangleRepresentative, unitAddCircle_norm_coe_squareInterval]

private theorem circle_ne_neg_of_norm_ne_endpoints (z : UnitAddCircle)
    (h0 : ‖z‖ ≠ 0) (hh : ‖z‖ ≠ 1 / 2) : z ≠ -z := by
  intro h
  exact (unitAddCircle_norm_isEndpoint_iff z).mpr h |>.elim h0 hh

private theorem circle_ne_of_norm_ne {z w : UnitAddCircle} (h : ‖z‖ ≠ ‖w‖) : z ≠ w := by
  intro hzw
  exact h (congrArg norm hzw)

private theorem circle_ne_neg_of_norm_ne {z w : UnitAddCircle} (h : ‖z‖ ≠ ‖w‖) : z ≠ -w := by
  intro hzw
  apply h
  rw [hzw, norm_neg]

/-- On the open lower edge, the stabilizer consists exactly of the identity and
the first coordinate reflection. -/
theorem square_lowerEdge_stabilizer_iff (p : SquareMirrorTriangle)
    (hs : p.val.1.val = 0) (ht0 : p.val.2.val ≠ 0)
    (hth : p.val.2.val ≠ 1 / 2) (g : SquareDihedralGroup) :
    g ∈ MulAction.stabilizer SquareDihedralGroup (squareTriangleRepresentative p) ↔
      g = 1 ∨ g = squareFirstReflection := by
  have hne : ‖(squareTriangleRepresentative p).1‖ ≠
      ‖(squareTriangleRepresentative p).2‖ := by
    simp only [norm_squareTriangleRepresentative_fst,
      norm_squareTriangleRepresentative_snd, hs]
    exact fun h => ht0 h.symm
  have hszer : (squareTriangleRepresentative p).1 = 0 :=
    norm_eq_zero.mp (by simp [hs])
  have htneg := circle_ne_neg_of_norm_ne_endpoints
    (squareTriangleRepresentative p).2 (by simpa using ht0) (by simpa using hth)
  have h12 := circle_ne_of_norm_ne hne
  have h1n2 := circle_ne_neg_of_norm_ne hne
  have htneg' : -(squareTriangleRepresentative p).2 ≠
      (squareTriangleRepresentative p).2 := fun h => htneg h.symm
  have h21 := Ne.symm h12
  have hn21 : -(squareTriangleRepresentative p).2 ≠
      (squareTriangleRepresentative p).1 := Ne.symm h1n2
  have htzero : (squareTriangleRepresentative p).2 ≠ 0 := by
    intro h
    exact h21 (h.trans hszer.symm)
  have hzerot : 0 ≠ (squareTriangleRepresentative p).2 := Ne.symm htzero
  rcases g with ⟨a, b, s⟩
  rw [squareDihedral_mem_stabilizer_iff]
  cases a <;> cases b <;> cases s <;>
    simp [squareReflectCircle, hszer, htzero, hzerot, htneg', squareFirstReflection]

/-- On the open upper edge, the stabilizer consists exactly of the identity and
the second coordinate reflection. -/
theorem square_upperEdge_stabilizer_iff (p : SquareMirrorTriangle)
    (hs0 : p.val.1.val ≠ 0) (hsh : p.val.1.val ≠ 1 / 2)
    (ht : p.val.2.val = 1 / 2) (g : SquareDihedralGroup) :
    g ∈ MulAction.stabilizer SquareDihedralGroup (squareTriangleRepresentative p) ↔
      g = 1 ∨ g = squareSecondReflection := by
  have hne : ‖(squareTriangleRepresentative p).1‖ ≠
      ‖(squareTriangleRepresentative p).2‖ := by
    simp only [norm_squareTriangleRepresentative_fst,
      norm_squareTriangleRepresentative_snd, ht]
    intro h
    exact hsh h
  have hsneg := circle_ne_neg_of_norm_ne_endpoints
    (squareTriangleRepresentative p).1 (by simpa using hs0) (by simpa using hsh)
  have h12 := circle_ne_of_norm_ne hne
  have h1n2 := circle_ne_neg_of_norm_ne hne
  have hsneg' : -(squareTriangleRepresentative p).1 ≠
      (squareTriangleRepresentative p).1 := fun h => hsneg h.symm
  have h21 := Ne.symm h12
  have hn21 : -(squareTriangleRepresentative p).2 ≠
      (squareTriangleRepresentative p).1 := Ne.symm h1n2
  have htpoint : (squareTriangleRepresentative p).2 = squareHalfPoint := by
    exact congrArg (fun x : ℝ => (x : UnitAddCircle)) ht
  have hshalf : (squareTriangleRepresentative p).1 ≠ squareHalfPoint := by
    intro h
    exact h12 (h.trans htpoint.symm)
  have hhalfs : squareHalfPoint ≠ (squareTriangleRepresentative p).1 := Ne.symm hshalf
  have hnegsHalf : -(squareTriangleRepresentative p).1 ≠ squareHalfPoint := by
    intro h
    apply hne
    rw [← norm_neg (squareTriangleRepresentative p).1, h, ← htpoint]
  rcases g with ⟨a, b, s⟩
  rw [squareDihedral_mem_stabilizer_iff]
  cases a <;> cases b <;> cases s <;>
    simp [squareReflectCircle, htpoint, neg_squareHalfPoint, hshalf, hhalfs, hnegsHalf,
      hsneg', squareSecondReflection]

/-- On the open diagonal edge, the stabilizer consists exactly of the identity
and coordinate swap. -/
theorem square_diagonalEdge_stabilizer_iff (p : SquareMirrorTriangle)
    (hst : p.val.1.val = p.val.2.val) (hs0 : p.val.1.val ≠ 0)
    (hsh : p.val.1.val ≠ 1 / 2) (g : SquareDihedralGroup) :
    g ∈ MulAction.stabilizer SquareDihedralGroup (squareTriangleRepresentative p) ↔
      g = 1 ∨ g = squareDiagonalReflection := by
  have hsneg := circle_ne_neg_of_norm_ne_endpoints
    (squareTriangleRepresentative p).1 (by simpa using hs0) (by simpa using hsh)
  have heq : (squareTriangleRepresentative p).1 = (squareTriangleRepresentative p).2 := by
    apply AddCircle.coe_eq_coe_iff_of_mem_Ico
      (by constructor <;> linarith [p.val.1.property.1, p.val.1.property.2])
      (by constructor <;> linarith [p.val.2.property.1, p.val.2.property.2]) |>.mpr
    exact hst
  have hsneg' : -(squareTriangleRepresentative p).1 ≠
      (squareTriangleRepresentative p).1 := fun h => hsneg h.symm
  have htneg : (squareTriangleRepresentative p).2 ≠
      -(squareTriangleRepresentative p).2 := by simpa [← heq] using hsneg
  have htneg' : -(squareTriangleRepresentative p).2 ≠
      (squareTriangleRepresentative p).2 := fun h => htneg h.symm
  rcases g with ⟨a, b, s⟩
  rw [squareDihedral_mem_stabilizer_iff]
  cases a <;> cases b <;> cases s <;>
    simp [squareReflectCircle, heq, htneg', squareDiagonalReflection]

/-- A strict interior point of the triangular chamber has trivial stabilizer. -/
theorem square_stabilizer_eq_bot_of_interior (p : SquareMirrorTriangle)
    (hs0 : p.val.1.val ≠ 0) (hsh : p.val.1.val ≠ 1 / 2)
    (ht0 : p.val.2.val ≠ 0) (hth : p.val.2.val ≠ 1 / 2)
    (hst : p.val.1.val ≠ p.val.2.val) :
    MulAction.stabilizer SquareDihedralGroup (squareTriangleRepresentative p) = ⊥ := by
  apply le_antisymm
  · rintro ⟨a, b, s⟩ hg
    have hsneg := circle_ne_neg_of_norm_ne_endpoints
      (squareTriangleRepresentative p).1 (by simpa using hs0) (by simpa using hsh)
    have htneg := circle_ne_neg_of_norm_ne_endpoints
      (squareTriangleRepresentative p).2 (by simpa using ht0) (by simpa using hth)
    have hne : ‖(squareTriangleRepresentative p).1‖ ≠
        ‖(squareTriangleRepresentative p).2‖ := by simpa using hst
    have h12 := circle_ne_of_norm_ne hne
    have h1n2 := circle_ne_neg_of_norm_ne hne
    have hsneg' : -(squareTriangleRepresentative p).1 ≠
        (squareTriangleRepresentative p).1 := fun h => hsneg h.symm
    have htneg' : -(squareTriangleRepresentative p).2 ≠
        (squareTriangleRepresentative p).2 := fun h => htneg h.symm
    have h21 := Ne.symm h12
    have hn21 : -(squareTriangleRepresentative p).2 ≠
        (squareTriangleRepresentative p).1 := Ne.symm h1n2
    rw [squareDihedral_mem_stabilizer_iff] at hg
    cases a <;> cases b <;> cases s <;>
      simp [squareReflectCircle, hsneg', htneg', h12, h21, hn21] at hg ⊢
  · exact bot_le

private noncomputable def subgroupEquivBoolOfEqOneOr {G : Type*} [Group G]
    [DecidableEq G] (H : Subgroup G) (r : G) (hr : r ≠ 1)
    (hH : ∀ g, g ∈ H ↔ g = 1 ∨ g = r) : H ≃ Bool where
  toFun g := if g.val = 1 then false else true
  invFun b := if b then ⟨r, (hH r).mpr (Or.inr rfl)⟩ else ⟨1, H.one_mem⟩
  left_inv g := by
    rcases (hH g.val).mp g.property with h | h
    · apply Subtype.ext
      simp [h]
    · apply Subtype.ext
      simp [h, hr]
  right_inv b := by
    cases b <;> simp [hr]

private theorem natCard_subgroup_eq_two_of_eq_one_or {G : Type*} [Group G]
    [DecidableEq G] (H : Subgroup G) (r : G) (hr : r ≠ 1)
    (hH : ∀ g, g ∈ H ↔ g = 1 ∨ g = r) : Nat.card H = 2 := by
  rw [Nat.card_congr (subgroupEquivBoolOfEqOneOr H r hr hH)]
  simp

theorem natCard_square_lowerEdge_stabilizer (p : SquareMirrorTriangle)
    (hs : p.val.1.val = 0) (ht0 : p.val.2.val ≠ 0)
    (hth : p.val.2.val ≠ 1 / 2) :
    Nat.card (MulAction.stabilizer SquareDihedralGroup (squareTriangleRepresentative p)) = 2 :=
  natCard_subgroup_eq_two_of_eq_one_or _ squareFirstReflection (by decide)
    (square_lowerEdge_stabilizer_iff p hs ht0 hth)

theorem natCard_square_upperEdge_stabilizer (p : SquareMirrorTriangle)
    (hs0 : p.val.1.val ≠ 0) (hsh : p.val.1.val ≠ 1 / 2)
    (ht : p.val.2.val = 1 / 2) :
    Nat.card (MulAction.stabilizer SquareDihedralGroup (squareTriangleRepresentative p)) = 2 :=
  natCard_subgroup_eq_two_of_eq_one_or _ squareSecondReflection (by decide)
    (square_upperEdge_stabilizer_iff p hs0 hsh ht)

theorem natCard_square_diagonalEdge_stabilizer (p : SquareMirrorTriangle)
    (hst : p.val.1.val = p.val.2.val) (hs0 : p.val.1.val ≠ 0)
    (hsh : p.val.1.val ≠ 1 / 2) :
    Nat.card (MulAction.stabilizer SquareDihedralGroup (squareTriangleRepresentative p)) = 2 :=
  natCard_subgroup_eq_two_of_eq_one_or _ squareDiagonalReflection (by decide)
    (square_diagonalEdge_stabilizer_iff p hst hs0 hsh)

private noncomputable def squareInteriorTestPoint : SquareMirrorTriangle :=
  ⟨(⟨1 / 4, by constructor <;> norm_num⟩,
    ⟨1 / 3, by constructor <;> norm_num⟩), by norm_num⟩

/-- The signed coordinate-permutation action is effective. -/
theorem squareDihedral_action_effective (g : SquareDihedralGroup)
    (hg : ∀ p : UnitAddCircle × UnitAddCircle, g • p = p) : g = 1 := by
  have hstab : MulAction.stabilizer SquareDihedralGroup
      (squareTriangleRepresentative squareInteriorTestPoint) = ⊥ := by
    apply square_stabilizer_eq_bot_of_interior
    all_goals norm_num [squareInteriorTestPoint]
  have hmem : g ∈ MulAction.stabilizer SquareDihedralGroup
      (squareTriangleRepresentative squareInteriorTestPoint) := by
    rw [MulAction.mem_stabilizer_iff]
    exact hg _
  rw [hstab] at hmem
  simpa using hmem

/-- The zero corner is a singleton orbit. -/
theorem square_orbitRel_zeroCorner_iff (p : UnitAddCircle × UnitAddCircle) :
    MulAction.orbitRel SquareDihedralGroup (UnitAddCircle × UnitAddCircle)
      p squareZeroCorner ↔ p = squareZeroCorner := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨a, b, s⟩, h⟩
    change squareDihedralAction ⟨a, b, s⟩ squareZeroCorner = p at h
    cases a <;> cases b <;> cases s <;>
      simpa [squareZeroCorner, squareDihedralAction, squareReflectCircle] using h.symm
  · rintro rfl
    exact ⟨1, one_smul SquareDihedralGroup squareZeroCorner⟩

/-- The half-period corner is a singleton orbit. -/
theorem square_orbitRel_halfCorner_iff (p : UnitAddCircle × UnitAddCircle) :
    MulAction.orbitRel SquareDihedralGroup (UnitAddCircle × UnitAddCircle)
      p squareHalfCorner ↔ p = squareHalfCorner := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨a, b, s⟩, h⟩
    change squareDihedralAction ⟨a, b, s⟩ squareHalfCorner = p at h
    cases a <;> cases b <;> cases s <;>
      simpa [squareHalfCorner, squareDihedralAction, squareReflectCircle,
        neg_squareHalfPoint] using h.symm
  · rintro rfl
    exact ⟨1, one_smul SquareDihedralGroup squareHalfCorner⟩

/-- The mixed corner orbit consists exactly of the two coordinate orderings. -/
theorem square_orbitRel_mixedCorner_iff (p : UnitAddCircle × UnitAddCircle) :
    MulAction.orbitRel SquareDihedralGroup (UnitAddCircle × UnitAddCircle)
      p squareMixedCorner ↔
        p = squareMixedCorner ∨
          p = (squareHalfPoint, 0) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨a, b, s⟩, h⟩
    change squareDihedralAction ⟨a, b, s⟩ squareMixedCorner = p at h
    cases a <;> cases b <;> cases s <;>
      simp [squareMixedCorner, squareDihedralAction, squareReflectCircle,
        neg_squareHalfPoint] at h ⊢ <;> tauto
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul SquareDihedralGroup squareMixedCorner⟩
    · refine ⟨squareDiagonalReflection, ?_⟩
      rfl

/-- The three triangular corners represent three distinct group orbits. -/
theorem square_corner_orbits_pairwise_distinct :
    ¬ MulAction.orbitRel SquareDihedralGroup (UnitAddCircle × UnitAddCircle)
        squareZeroCorner squareHalfCorner ∧
    ¬ MulAction.orbitRel SquareDihedralGroup (UnitAddCircle × UnitAddCircle)
        squareZeroCorner squareMixedCorner ∧
    ¬ MulAction.orbitRel SquareDihedralGroup (UnitAddCircle × UnitAddCircle)
        squareHalfCorner squareMixedCorner := by
  constructor
  · rw [square_orbitRel_halfCorner_iff]
    intro h
    apply squareHalfPoint_ne_zero
    simpa [squareZeroCorner, squareHalfCorner] using (congrArg Prod.fst h).symm
  constructor
  · rw [square_orbitRel_mixedCorner_iff]
    rintro (h | h)
    · apply squareHalfPoint_ne_zero
      simpa [squareZeroCorner, squareMixedCorner] using (congrArg Prod.snd h).symm
    · apply squareHalfPoint_ne_zero
      simpa [squareZeroCorner] using (congrArg Prod.fst h).symm
  · rw [square_orbitRel_mixedCorner_iff]
    rintro (h | h)
    · apply squareHalfPoint_ne_zero
      simpa [squareHalfCorner, squareMixedCorner] using congrArg Prod.fst h
    · apply squareHalfPoint_ne_zero
      simpa [squareHalfCorner] using congrArg Prod.snd h

end MinMax.FlatTorus
