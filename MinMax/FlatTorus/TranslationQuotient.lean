import MinMax.FlatTorus.CrystallographicRestriction
import MinMax.FlatTorus.NodalSets
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Homeomorph.Quotient

/-!
# Quotients by finite subgroups of translations

The preimage of a finite subgroup of the torus is a superlattice.
The quotient by that subgroup is the torus of the superlattice.
-/

namespace MinMax.FlatTorus

open Module Set Topology

variable {basis : LatticeBasis}

/-- The superlattice obtained by lifting a subgroup of translations. -/
def translationPreimage (basis : LatticeBasis) (H : AddSubgroup (Torus basis)) :
    Submodule ℤ Plane :=
  (H.comap (QuotientAddGroup.mk' (lattice basis).toAddSubgroup)).toIntSubmodule

theorem lattice_le_translationPreimage (H : AddSubgroup (Torus basis)) :
    lattice basis ≤ translationPreimage basis H := by
  intro x hx
  change (x : Torus basis) ∈ H
  rw [(QuotientAddGroup.eq_zero_iff _).mpr hx]
  exact H.zero_mem

private theorem card_smul_mem_lattice_of_mem_translationPreimage
    (H : AddSubgroup (Torus basis)) {x : Plane} (hx : x ∈ translationPreimage basis H) :
    (Nat.card H : ℝ) • x ∈ lattice basis := by
  let y : H := ⟨(x : Torus basis), hx⟩
  have hy : (Nat.card H) • y = 0 := card_nsmul_eq_zero'
  have he := congrArg H.subtype hy
  rw [map_nsmul, map_zero] at he
  have hq := (QuotientAddGroup.eq_zero_iff (N := (lattice basis).toAddSubgroup)
    ((Nat.card H) • x)).mp (by rw [QuotientAddGroup.mk_nsmul]; exact he)
  rw [Nat.cast_smul_eq_nsmul]
  exact hq

instance (H : AddSubgroup (Torus basis)) [Finite H] :
    DiscreteTopology (translationPreimage basis H) := by
  let c : ℝ := Nat.card H
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Nat.card_pos (α := H)).ne'
  let f : Plane → Plane := (c • ·)
  have hF : IsEmbedding f := (Homeomorph.smulOfNeZero c hc).isEmbedding
  let _ : DiscreteTopology (lattice basis : Set Plane) :=
    inferInstanceAs (DiscreteTopology (lattice basis).toAddSubgroup)
  let _ : DiscreteTopology (f ⁻¹' (lattice basis : Set Plane)) :=
    DiscreteTopology.preimage_of_continuous_injective _ hF.continuous hF.injective
  exact (IsEmbedding.inclusion (s := (translationPreimage basis H : Set Plane))
    (t := f ⁻¹' (lattice basis : Set Plane))
    (fun _ hx => card_smul_mem_lattice_of_mem_translationPreimage H hx)).discreteTopology

private instance (H : AddSubgroup (Torus basis)) [Finite H] :
    IsZLattice ℝ (translationPreimage basis H) where
  span_top := by
    apply top_unique
    rw [← ZSpan.span_top basis]
    exact Submodule.span_mono (lattice_le_translationPreimage H)

/-- The lifted translation subgroup is the integer span of a planar basis. -/
theorem exists_basis_translationPreimage (H : AddSubgroup (Torus basis)) [Finite H] :
    ∃ b : LatticeBasis, lattice b = translationPreimage basis H := by
  let M := translationPreimage basis H
  let _ := ZLattice.module_free ℝ M
  let _ := ZLattice.module_finite ℝ M
  let b := (Module.Free.chooseBasis ℤ M).ofZLatticeBasis ℝ M
  have hc := Module.finrank_eq_card_basis b
  have hdim : finrank ℝ Plane = 2 := by simp [finrank_euclideanSpace]
  let e := (Fintype.equivFin _).trans (finCongr (hc.symm.trans hdim))
  refine ⟨b.reindex e, ?_⟩
  change Submodule.span ℤ (range (b.reindex e)) = M
  rw [Module.Basis.coe_reindex, EquivLike.range_comp]
  exact (Module.Free.chooseBasis ℤ M).ofZLatticeBasis_span ℝ M

/-- Quotienting a flat torus by a finite translation subgroup gives the torus
of the lifted superlattice, as a topological quotient. -/
theorem exists_translationQuotient_homeomorph (H : AddSubgroup (Torus basis)) [Finite H] :
    ∃ b : LatticeBasis, lattice b = translationPreimage basis H ∧
      Nonempty ((Torus basis ⧸ H) ≃ₜ Torus b) := by
  obtain ⟨b, hb⟩ := exists_basis_translationPreimage H
  refine ⟨b, hb, ?_⟩
  let Λ := (lattice basis).toAddSubgroup
  let M := (lattice b).toAddSubgroup
  let q := QuotientAddGroup.mk' Λ
  have hle : Λ ≤ M := by
    change lattice basis ≤ lattice b
    rw [hb]
    exact lattice_le_translationPreimage H
  have hmap : M.map q = H := by
    change ((lattice b).toAddSubgroup).map q = H
    rw [hb]
    change (H.comap q).map q = H
    exact AddSubgroup.map_comap_eq_self_of_surjective QuotientAddGroup.mk_surjective H
  let e := QuotientAddGroup.quotientQuotientEquivQuotient Λ M hle
  have hcont : Continuous e := by
    apply (QuotientAddGroup.isQuotientMap_mk (M.map q)).continuous_iff.mpr
    apply (QuotientAddGroup.isQuotientMap_mk Λ).continuous_iff.mpr
    change Continuous (fun x : Plane => (x : Plane ⧸ M))
    exact QuotientAddGroup.continuous_mk
  have h : Nonempty ((Torus basis ⧸ M.map q) ≃ₜ Torus b) :=
    ⟨hcont.homeoOfEquivCompactToT2⟩
  rwa [hmap] at h

namespace AffineTorusAction

variable {G : Type*} [Group G] (A : AffineTorusAction G basis)

private theorem linearTorus_eq_of_mem_ker (g : A.linear.ker) (x : Torus basis) :
    A.linearTorus g.val x = x := by
  have hg : A.linear g.val = 1 := g.property
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [linearTorus, mapTorus_coe, hg]
    rfl

/-- Elements in the kernel of the linear action act by translations. Their
translation parts form an additive homomorphism. -/
def translationsOfKernel : Additive A.linear.ker →+ Torus basis where
  toFun g := A.translation g.toMul.val
  map_zero' := A.translation_one
  map_add' g h := by
    rw [show A.translation (g + h).toMul.val =
      A.translation (g.toMul.val * h.toMul.val) from rfl, A.translation_mul]
    change A.linearTorus g.toMul.val (A.translation h.toMul.val) + A.translation g.toMul.val =
      A.translation g.toMul.val + A.translation h.toMul.val
    rw [A.linearTorus_eq_of_mem_ker g.toMul, add_comm]

/-- The finite translation image acting on the torus. -/
noncomputable def translationSubgroup : AddSubgroup (Torus basis) := A.translationsOfKernel.range

private theorem kernel_smul_eq (g : A.linear.ker) (x : Torus basis) :
    letI := A.torusMulAction
    g • x = x + A.translation g.val := by
  let := A.torusMulAction
  change A.linearTorus g.val x + A.translation g.val = _
  rw [A.linearTorus_eq_of_mem_ker]

/-- The orbit quotient by the kernel of the linear part is the additive
quotient by its translation image. -/
noncomputable def linearKernelQuotientHomeomorph :
    letI := A.torusMulAction
    MulAction.orbitRel.Quotient A.linear.ker (Torus basis) ≃ₜ
      (Torus basis ⧸ A.translationSubgroup) := by
  let := A.torusMulAction
  apply Homeomorph.Quotient.congrRight
  intro x y
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, QuotientAddGroup.leftRel_apply]
  constructor
  · rintro ⟨g, hg⟩
    rw [A.kernel_smul_eq] at hg
    have hmem : A.translation g.val ∈ A.translationSubgroup :=
      ⟨Additive.ofMul g, rfl⟩
    have he : -x + y = -A.translation g.val := by rw [← hg]; abel
    exact he ▸ A.translationSubgroup.neg_mem hmem
  · intro h
    have hn : -(-x + y) ∈ A.translationSubgroup := A.translationSubgroup.neg_mem h
    obtain ⟨g, hg⟩ := hn
    refine ⟨g.toMul, ?_⟩
    change A.translation g.toMul.val = -(-x + y) at hg
    rw [A.kernel_smul_eq, hg]
    abel

/-- First quotienting a finite affine action by the kernel of its linear
part gives a flat torus with a containing lattice. -/
theorem exists_linearKernelQuotient_torus [Finite G] :
    letI := A.torusMulAction
    ∃ b : LatticeBasis, lattice b = translationPreimage basis A.translationSubgroup ∧
      Nonempty (MulAction.orbitRel.Quotient A.linear.ker (Torus basis) ≃ₜ Torus b) := by
  let := A.torusMulAction
  let _ : Finite A.translationSubgroup := Finite.of_surjective
    A.translationsOfKernel.rangeRestrict A.translationsOfKernel.rangeRestrict_surjective
  obtain ⟨b, hb, ⟨e⟩⟩ := exists_translationQuotient_homeomorph A.translationSubgroup
  exact ⟨b, hb, ⟨A.linearKernelQuotientHomeomorph.trans e⟩⟩

private theorem linearTorus_preserves_translationSubgroup (g : G) {t : Torus basis}
    (ht : t ∈ A.translationSubgroup) : A.linearTorus g t ∈ A.translationSubgroup := by
  obtain ⟨k, rfl⟩ := ht
  let h : A.linear.ker := ⟨g * k.toMul.val * g⁻¹, by
    change A.linear (g * k.toMul.val * g⁻¹) = 1
    rw [map_mul, map_mul, show A.linear k.toMul.val = 1 from k.toMul.property,
      mul_one, map_inv, mul_inv_cancel]⟩
  refine ⟨Additive.ofMul h, ?_⟩
  change A.translation h.val = A.linearTorus g (A.translation k.toMul.val)
  have he : h.val * g = g * k.toMul.val := by
    change g * k.toMul.val * g⁻¹ * g = _
    rw [mul_assoc (g * k.toMul.val), inv_mul_cancel, mul_one]
  have h₁ := A.translation_mul h.val g
  have h₂ := A.translation_mul g k.toMul.val
  change A.translation (h.val * g) =
    A.linearTorus h.val (A.translation g) + A.translation h.val at h₁
  change A.translation (g * k.toMul.val) =
    A.linearTorus g (A.translation k.toMul.val) + A.translation g at h₂
  rw [he, A.linearTorus_eq_of_mem_ker h, add_comm (A.translation g)] at h₁
  exact add_right_cancel (h₁.symm.trans h₂)

private theorem linear_preserves_translationPreimage (g : G) {x : Plane}
    (hx : x ∈ translationPreimage basis A.translationSubgroup) :
    A.linear g x ∈ translationPreimage basis A.translationSubgroup := by
  change ((A.linear g x : Plane) : Torus basis) ∈ A.translationSubgroup
  have h : A.linearTorus g (x : Torus basis) = ((A.linear g x : Plane) : Torus basis) :=
    mapTorus_coe basis (A.linear g).toLinearMap (A.lattice_mem g) x
  rw [← h]
  exact A.linearTorus_preserves_translationSubgroup g hx

variable {b : LatticeBasis}

private theorem lattice_le_of_translationPreimage (hb : lattice b = translationPreimage basis A.translationSubgroup) :
    lattice basis ≤ lattice b :=
  hb ▸ lattice_le_translationPreimage A.translationSubgroup

/-- The quotient map induced by the original lattice's inclusion in the
superlattice of translations. -/
def translationReductionMap (hb : lattice b = translationPreimage basis A.translationSubgroup) :
    Torus basis →+ Torus b :=
  QuotientAddGroup.map (lattice basis).toAddSubgroup (lattice b).toAddSubgroup
    (AddMonoidHom.id Plane) (A.lattice_le_of_translationPreimage hb)

@[simp] theorem translationReductionMap_coe
    (hb : lattice b = translationPreimage basis A.translationSubgroup) (x : Plane) :
    A.translationReductionMap hb (x : Torus basis) = (x : Torus b) := rfl

theorem continuous_translationReductionMap
    (hb : lattice b = translationPreimage basis A.translationSubgroup) :
    Continuous (A.translationReductionMap hb) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientAddGroup.continuous_mk

theorem surjective_translationReductionMap
    (hb : lattice b = translationPreimage basis A.translationSubgroup) :
    Function.Surjective (A.translationReductionMap hb) := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨(x : Torus basis), rfl⟩

theorem translationReductionMap_ker
    (hb : lattice b = translationPreimage basis A.translationSubgroup) :
    (A.translationReductionMap hb).ker = A.translationSubgroup := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [AddMonoidHom.mem_ker, A.translationReductionMap_coe hb, QuotientAddGroup.eq_zero_iff]
    change y ∈ lattice b ↔ _
    rw [hb]
    rfl

/-- The affine action descends to the superlattice, where the kernel of its
linear part acts trivially. -/
def translationReducedAction
    (hb : lattice b = translationPreimage basis A.translationSubgroup) : AffineTorusAction G b where
  linear := A.linear
  lattice_mem g := by
    rintro ⟨z, hz⟩
    change A.linear g z ∈ lattice b
    rw [hb] at hz ⊢
    exact A.linear_preserves_translationPreimage g hz
  translation g := A.translationReductionMap hb (A.translation g)
  translation_mul g h := by
    rw [A.translation_mul, map_add]
    congr 1
    generalize A.translation h = x
    induction x using QuotientAddGroup.induction_on with
    | H y => rfl

theorem translationReducedAction_smul
    (hb : lattice b = translationPreimage basis A.translationSubgroup) (g : G) (x : Torus basis) :
    letI := A.torusMulAction
    letI := (A.translationReducedAction hb).torusMulAction
    A.translationReductionMap hb (g • x) = g • A.translationReductionMap hb x := by
  let := A.torusMulAction
  let := (A.translationReducedAction hb).torusMulAction
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    change A.translationReductionMap hb (A.linearTorus g (y : Torus basis) + A.translation g) =
      (A.translationReducedAction hb).linearTorus g _ + _
    rw [map_add]
    rfl

theorem translationReducedAction_ker_smul
    (hb : lattice b = translationPreimage basis A.translationSubgroup) (g : A.linear.ker) (x : Torus b) :
    letI := (A.translationReducedAction hb).torusMulAction
    g • x = x := by
  let := (A.translationReducedAction hb).torusMulAction
  change (A.translationReducedAction hb).linearTorus g.val x +
    A.translationReductionMap hb (A.translation g.val) = x
  rw [(A.translationReducedAction hb).linearTorus_eq_of_mem_ker g]
  have he : A.translation g.val ∈ (A.translationReductionMap hb).ker := by
    rw [A.translationReductionMap_ker]
    exact ⟨Additive.ofMul g, rfl⟩
  rw [AddMonoidHom.mem_ker.mp he, add_zero]

private theorem reducedTranslation_eq_of_linear_eq
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    {g h : G} (he : A.linear g = A.linear h) :
    (A.translationReducedAction hb).translation g = (A.translationReducedAction hb).translation h := by
  let B := A.translationReducedAction hb
  let k : A.linear.ker := ⟨g * h⁻¹, by
    change A.linear (g * h⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]⟩
  have hk : B.translation k.val = 0 := by
    change A.translationReductionMap hb (A.translation k.val) = 0
    apply AddMonoidHom.mem_ker.mp
    rw [A.translationReductionMap_ker]
    exact ⟨Additive.ofMul k, rfl⟩
  have hkg : k.val * h = g := by
    change g * h⁻¹ * h = g
    rw [mul_assoc, inv_mul_cancel, mul_one]
  change B.translation g = B.translation h
  rw [← hkg, B.translation_mul]
  change B.linearTorus k.val (B.translation h) + B.translation k.val = _
  rw [B.linearTorus_eq_of_mem_ker k, hk, add_zero]

private noncomputable def linearRepresentative (L : A.linear.range) : G :=
  Function.surjInv A.linear.rangeRestrict_surjective L

private theorem linear_linearRepresentative (L : A.linear.range) :
    A.linear (A.linearRepresentative L) = L.val :=
  congrArg Subtype.val (Function.surjInv_eq A.linear.rangeRestrict_surjective L)

/-- After factoring out translations, the image of the linear action acts
affinely on the torus of the superlattice. -/
noncomputable def pointGroupAction
    (hb : lattice b = translationPreimage basis A.translationSubgroup) :
    AffineTorusAction A.linear.range b where
  linear := A.linear.range.subtype
  lattice_mem L z := by
    change L.val (z : Plane) ∈ lattice b
    rw [← A.linear_linearRepresentative L]
    exact (A.translationReducedAction hb).lattice_mem (A.linearRepresentative L) z
  translation L := (A.translationReducedAction hb).translation (A.linearRepresentative L)
  translation_mul L M := by
    let B := A.translationReducedAction hb
    have hlin : A.linear (A.linearRepresentative (L * M)) =
        A.linear (A.linearRepresentative L * A.linearRepresentative M) := by
      rw [map_mul, A.linear_linearRepresentative, A.linear_linearRepresentative,
        A.linear_linearRepresentative]
      rfl
    change B.translation (A.linearRepresentative (L * M)) = _
    rw [A.reducedTranslation_eq_of_linear_eq hb hlin, B.translation_mul]
    congr 1
    generalize B.translation (A.linearRepresentative M) = x
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      simp only [mapTorus_coe, B, translationReducedAction]
      exact congrArg (fun L : Plane ≃ₗᵢ[ℝ] Plane => ((L y : Plane) : Torus b))
        (A.linear_linearRepresentative L)

theorem pointGroupAction_smul
    (hb : lattice b = translationPreimage basis A.translationSubgroup) (g : G) (x : Torus b) :
    letI := (A.translationReducedAction hb).torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    (A.linear.rangeRestrict g) • x = g • x := by
  let := (A.translationReducedAction hb).torusMulAction
  let := (A.pointGroupAction hb).torusMulAction
  have he : A.linear (A.linearRepresentative (A.linear.rangeRestrict g)) = A.linear g :=
    A.linear_linearRepresentative (A.linear.rangeRestrict g)
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    change (A.pointGroupAction hb).linearTorus (A.linear.rangeRestrict g) (y : Torus b) +
        (A.translationReducedAction hb).translation (A.linearRepresentative (A.linear.rangeRestrict g)) =
      (A.translationReducedAction hb).linearTorus g (y : Torus b) +
        (A.translationReducedAction hb).translation g
    rw [A.reducedTranslation_eq_of_linear_eq hb he]
    rfl

theorem translationReductionMap_smul
    (hb : lattice b = translationPreimage basis A.translationSubgroup) (g : G) (x : Torus basis) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    A.translationReductionMap hb (g • x) = A.linear.rangeRestrict g • A.translationReductionMap hb x := by
  let := A.torusMulAction
  let := (A.pointGroupAction hb).torusMulAction
  rw [A.pointGroupAction_smul, A.translationReducedAction_smul]

private theorem translationReductionMap_orbitRel_iff
    (hb : lattice b = translationPreimage basis A.translationSubgroup) (x y : Torus basis) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    MulAction.orbitRel G (Torus basis) x y ↔
      MulAction.orbitRel A.linear.range (Torus b)
        (A.translationReductionMap hb x) (A.translationReductionMap hb y) := by
  let := A.torusMulAction
  let := (A.pointGroupAction hb).torusMulAction
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨A.linear.rangeRestrict g, (A.translationReductionMap_smul hb g y).symm.trans (congrArg _ hg)⟩
  · rintro ⟨L, hL⟩
    obtain ⟨g, rfl⟩ := A.linear.rangeRestrict_surjective L
    change A.linear.rangeRestrict g • A.translationReductionMap hb y =
      A.translationReductionMap hb x at hL
    have hxy : x - g • y ∈ (A.translationReductionMap hb).ker := by
      apply AddMonoidHom.mem_ker.mpr
      rw [map_sub, A.translationReductionMap_smul, hL, sub_self]
    rw [A.translationReductionMap_ker] at hxy
    obtain ⟨k, hk⟩ := hxy
    change A.translation k.toMul.val = x - g • y at hk
    refine ⟨k.toMul.val * g, ?_⟩
    change (k.toMul.val * g) • y = x
    rw [mul_smul]
    change k.toMul • (g • y) = x
    rw [A.kernel_smul_eq, hk]
    abel

/-- Dividing out the translations replaces the original affine quotient by
the quotient of the superlattice torus by the point group. -/
noncomputable def translationReducedOrbitHomeomorph [Finite G]
    (hb : lattice b = translationPreimage basis A.translationSubgroup) :
    letI := A.torusMulAction
    letI := (A.pointGroupAction hb).torusMulAction
    MulAction.orbitRel.Quotient G (Torus basis) ≃ₜ
      MulAction.orbitRel.Quotient A.linear.range (Torus b) := by
  let B := A.pointGroupAction hb
  let := A.torusMulAction
  let := B.torusMulAction
  let f : MulAction.orbitRel.Quotient G (Torus basis) →
      MulAction.orbitRel.Quotient A.linear.range (Torus b) :=
    Quotient.map' (A.translationReductionMap hb) fun x y => (A.translationReductionMap_orbitRel_iff hb x y).mp
  have hf₁ : Function.Injective f := by
    intro u v
    induction u using Quotient.inductionOn with
    | _ x =>
      induction v using Quotient.inductionOn with
      | _ y =>
        intro h
        exact Quotient.sound ((A.translationReductionMap_orbitRel_iff hb x y).mpr (Quotient.exact h))
  have hf₂ : Function.Surjective f := by
    intro v
    induction v using Quotient.inductionOn with
    | _ y =>
      obtain ⟨x, rfl⟩ := A.surjective_translationReductionMap hb y
      exact ⟨Quotient.mk'' x, rfl⟩
  have hf : Continuous f := continuous_quot_map _ (A.continuous_translationReductionMap hb)
  let _ : Finite A.linear.range := Finite.of_surjective _ A.linear.rangeRestrict_surjective
  let _ : ContinuousConstSMul A.linear.range (Torus b) := ⟨fun L => by
    change Continuous (fun x => B.linearTorus L x + B.translation L)
    apply Continuous.add _ continuous_const
    exact (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
      (QuotientAddGroup.continuous_mk.comp (B.linear L).continuous)⟩
  let e := Equiv.ofBijective f ⟨hf₁, hf₂⟩
  have hcont : Continuous e := hf
  exact hcont.homeoOfEquivCompactToT2

/-- Every finite affine torus quotient has a presentation in which the
linear part of the acting group is injective. -/
theorem exists_pointGroup_presentation [Finite G] :
    letI := A.torusMulAction
    ∃ (b : LatticeBasis) (hb : lattice b = translationPreimage basis A.translationSubgroup),
      letI := (A.pointGroupAction hb).torusMulAction
      Nonempty (MulAction.orbitRel.Quotient G (Torus basis) ≃ₜ
        MulAction.orbitRel.Quotient A.linear.range (Torus b)) := by
  let := A.torusMulAction
  obtain ⟨b, hb, _⟩ := A.exists_linearKernelQuotient_torus
  exact ⟨b, hb, ⟨A.translationReducedOrbitHomeomorph hb⟩⟩

/-- A cyclic affine action with injective rotational linear part fixes a
common point of the torus. -/
theorem exists_common_fixedPoint_of_cyclic_rotations [IsCyclic G]
    (hlinear : Function.Injective A.linear)
    (hpos : ∀ g, 0 < LinearMap.det (A.linear g).toLinearMap) :
    letI := A.torusMulAction
    ∃ x : Torus basis, ∀ g : G, g • x = x := by
  let := A.torusMulAction
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  by_cases hg₁ : g = 1
  · refine ⟨0, fun h => ?_⟩
    obtain ⟨k, rfl⟩ := hg h
    simp [hg₁]
  let L := A.linear g
  have hL : L ≠ 1 := fun h => hg₁ (hlinear (h.trans (map_one A.linear).symm))
  let _ : Fact (finrank ℝ Plane = 2) := ⟨by simp [finrank_euclideanSpace]⟩
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  obtain ⟨θ, hθ⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos (hpos g)
  have hθ₀ : θ ≠ 0 := by
    intro hz
    apply hL
    change L = o.rotation θ at hθ
    rw [hθ, hz, o.rotation_zero, LinearIsometryEquiv.one_def]
  let F : Plane →ₗ[ℝ] Plane := LinearMap.id - L.toLinearMap
  have hF : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    change x - L x = 0 at hx
    by_contra hne
    apply hθ₀
    apply (o.rotation_eq_self_iff_angle_eq_zero hne _).mp
    rw [← hθ]
    exact (sub_eq_zero.mp hx).symm
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hF) v
  have hf : g • (y : Torus basis) = (y : Torus basis) := by
    change A.linearTorus g (y : Torus basis) + A.translation g = _
    rw [← hv, ← hy]
    change ((L y : Plane) : Torus basis) + ((y - L y : Plane) : Torus basis) = _
    rw [← QuotientAddGroup.mk_add]
    congr 1
    abel
  refine ⟨(y : Torus basis), fun h => ?_⟩
  have hstab : Subgroup.zpowers g ≤ MulAction.stabilizer G (y : Torus basis) :=
    Subgroup.zpowers_le.mpr hf
  exact hstab (hg h)

/-- Moving the fixed point to the origin turns the affine action into its
linear part. -/
theorem smul_sub_fixedPoint (x₀ : Torus basis)
    (hx₀ : letI := A.torusMulAction; ∀ g : G, g • x₀ = x₀)
    (g : G) (x : Torus basis) :
    letI := A.torusMulAction
    g • x - x₀ = A.linearTorus g (x - x₀) := by
  let := A.torusMulAction
  have h := hx₀ g
  change A.linearTorus g x₀ + A.translation g = x₀ at h
  change A.linearTorus g x + A.translation g - x₀ = _
  rw [map_sub, ← sub_eq_iff_eq_add.mpr h.symm]
  abel

/-- An orientation-preserving point-group presentation of a finite affine
torus quotient has a common fixed point. -/
theorem exists_pointGroup_fixedPoint_of_det_pos [Finite G]
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (hpos : ∀ g, 0 < LinearMap.det (A.linear g).toLinearMap) :
    letI := (A.pointGroupAction hb).torusMulAction
    ∃ x : Torus b, ∀ L : A.linear.range, L • x = x := by
  let _ : Finite A.linear.range := Finite.of_surjective _ A.linear.rangeRestrict_surjective
  have hrot (L : A.linear.range) : 0 < LinearMap.det L.val.toLinearMap := by
    obtain ⟨g, rfl⟩ := A.linear.rangeRestrict_surjective L
    exact hpos g
  let _ := isCyclic_of_finite_rotation_subgroup A.linear.range hrot
  exact (A.pointGroupAction hb).exists_common_fixedPoint_of_cyclic_rotations
    Subtype.val_injective hrot

end AffineTorusAction
end MinMax.FlatTorus
