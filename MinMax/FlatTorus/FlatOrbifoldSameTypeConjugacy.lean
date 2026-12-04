import MinMax.FlatTorus.FlatOrbifoldClassificationUniqueness
import MinMax.FlatTorus.FlatOrbifoldRotationNormalForms
import MinMax.FlatTorus.Winding
import Mathlib.Topology.Maps.Basic

/-!
# Conjugacy of identical reduced flat-orbifold normal forms

Two effective reduced affine torus actions with the same exact normal form
have the same permutation group after passing to their normal-form charts.
Faithfulness then identifies the acting groups and gives an equivariant torus
homeomorphism.
-/

namespace MinMax.FlatTorus

open Function Set

noncomputable section

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

/-- A complete exact witness for a reduced flat-orbifold affine normal form.
Besides the coordinate equations, the predicate records enough generators to
exhaust the acting group. -/
private def IsChartedFlatOrbifoldNormalForm : FlatOrbifoldType → Prop
  | .p1 => ∃ g, A.IsRotationAffineNormalForm g .p1
  | .p2 => ∃ g, A.IsRotationAffineNormalForm g .p2
  | .p3 => ∃ g, A.IsRotationAffineNormalForm g .p3
  | .p4 => ∃ g, A.IsRotationAffineNormalForm g .p4
  | .p6 => ∃ g, A.IsRotationAffineNormalForm g .p6
  | .pm => ∃ s, (∀ k : G, k = 1 ∨ k = s) ∧
      A.IsOtherReversingAffineNormalForm 1 s .pm
  | .cm => ∃ s, (∀ k : G, k = 1 ∨ k = s) ∧
      A.IsOtherReversingAffineNormalForm 1 s .cm
  | .pg => ∃ s, (∀ k : G, k = 1 ∨ k = s) ∧
      A.IsOtherReversingAffineNormalForm 1 s .pg
  | .pmm => ∃ r s, (∀ k : G, k = 1 ∨ k = r ∨ k = s ∨ k = r * s) ∧
      A.IsRotationTwoAffineNormalForm r s .pmm
  | .cmm => ∃ r s, (∀ k : G, k = 1 ∨ k = r ∨ k = s ∨ k = r * s) ∧
      A.IsRotationTwoAffineNormalForm r s .cmm
  | .pmg =>
      let _ := A.torusMulAction
      ∃ r u, (∀ k : G, k = 1 ∨ k = r ∨ k = u ∨ k = r * u) ∧
        ∃ E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis,
          (∀ p, r • E p = E (-p.1 + unitCircleHalf, -p.2)) ∧
          ∀ p, u • E p = E (p.1 + unitCircleHalf, -p.2)
  | .pgg => ∃ r s, (∀ k : G, k = 1 ∨ k = r ∨ k = s ∨ k = r * s) ∧
      A.IsRotationTwoAffineNormalForm r s .pgg
  | .p3m1 => ∃ r s, A.IsOtherReversingAffineNormalForm r s .p3m1
  | .p31m => ∃ r s, A.IsOtherReversingAffineNormalForm r s .p31m
  | .p4m => ∃ r s, A.IsOtherReversingAffineNormalForm r s .p4m
  | .p4g => ∃ r s, A.IsOtherReversingAffineNormalForm r s .p4g
  | .p6m => ∃ r s, A.IsOtherReversingAffineNormalForm r s .p6m

/-- The permutation representation of an affine action, conjugated into a
chosen coordinate chart. -/
def chartedPermHom {X : Type*} [TopologicalSpace X] (E : X ≃ₜ Torus basis) :
    G →* Equiv.Perm X :=
  let _ := A.torusMulAction
  E.symm.toEquiv.permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom G (Torus basis))

@[simp]
theorem chartedPermHom_apply {X : Type*} [TopologicalSpace X]
    (E : X ≃ₜ Torus basis)
    (g : G) (x : X) :
    A.chartedPermHom E g x = E.symm (A.torusMulAction.smul g (E x)) :=
  rfl

/-- Two charted elements define the same permutation when both charts
intertwine them with the same standard map. -/
theorem chartedPermHom_eq_of_intertwines
    {H X : Type*} [Group H] [TopologicalSpace X]
    {b : LatticeBasis} {B : AffineTorusAction H b}
    (EA : X ≃ₜ Torus basis) (EB : X ≃ₜ Torus b)
    (g : G) (h : H) {P : X → X}
    (hA : ∀ p, A.torusMulAction.smul g (EA p) = EA (P p))
    (hB : ∀ p, B.torusMulAction.smul h (EB p) = EB (P p)) :
    A.chartedPermHom EA g = B.chartedPermHom EB h := by
  apply Equiv.ext
  intro p
  rw [chartedPermHom_apply, chartedPermHom_apply, hA p, hB p,
    EA.symm_apply_apply, EB.symm_apply_apply]

/-- Injectivity of the plane linear representation makes the induced affine
action on the torus faithful. -/
theorem torusActionFaithful (hLin : Injective A.linear) :
    Injective (let _ := A.torusMulAction
      MulAction.toPermHom G (Torus basis)) := by
  let _ := A.torusMulAction
  intro g h hPerm
  apply hLin
  have hZero := congrArg (fun p : Equiv.Perm (Torus basis) => p 0) hPerm
  have hTranslation : A.translation g = A.translation h := by
    change A.linearTorus g 0 + A.translation g =
      A.linearTorus h 0 + A.translation h at hZero
    simpa using hZero
  let p : Plane → Torus basis := fun x => x
  have hProjection (x : Plane) :
      p ((A.linear g).toLinearMap x) =
        p ((A.linear h).toLinearMap x) := by
    have hx := congrArg
      (fun p : Equiv.Perm (Torus basis) => p (x : Torus basis)) hPerm
    change A.linearTorus g (x : Torus basis) + A.translation g =
      A.linearTorus h (x : Torus basis) + A.translation h at hx
    rw [hTranslation] at hx
    have hx' := add_right_cancel hx
    exact hx'
  have hComp : p ∘ (A.linear g).toLinearMap =
      p ∘ (A.linear h).toLinearMap := by
    funext x
    exact hProjection x
  have hLift := (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap.eq_of_comp_eq
    (A.linear g).continuous (A.linear h).continuous hComp 0 (by simp)
  apply LinearIsometryEquiv.ext
  intro x
  exact congrFun hLift x

end AffineTorusAction

variable {G H : Type*} [Group G] [Group H] {a b : LatticeBasis}
  {A : AffineTorusAction G a} {B : AffineTorusAction H b}

/-- Equal charted permutation ranges of effective affine torus actions give a
group equivalence and an equivariant homeomorphism. -/
theorem exists_equivariantHomeomorph_of_chartedPermRange_eq
    {X : Type*} [TopologicalSpace X]
    (hLinA : Injective A.linear) (hLinB : Injective B.linear)
    (EA : X ≃ₜ Torus a) (EB : X ≃ₜ Torus b)
    (hRange : (A.chartedPermHom EA).range = (B.chartedPermHom EB).range) :
    ∃ (e : G ≃* H) (f : Torus a ≃ₜ Torus b),
      ∀ g x, f (A.torusMulAction.smul g x) =
        B.torusMulAction.smul (e g) (f x) := by
  let ρA := A.chartedPermHom EA
  let ρB := B.chartedPermHom EB
  have hρA : Injective ρA := by
    intro g h hEq
    apply A.torusActionFaithful hLinA
    exact EA.symm.toEquiv.permCongrHom.injective hEq
  have hρB : Injective ρB := by
    intro g h hEq
    apply B.torusActionFaithful hLinB
    exact EB.symm.toEquiv.permCongrHom.injective hEq
  let e : G ≃* H :=
    (MonoidHom.ofInjective hρA).trans
      ((MulEquiv.subgroupCongr hRange).trans (MonoidHom.ofInjective hρB).symm)
  refine ⟨e, EA.symm.trans EB, ?_⟩
  intro g x
  have he : ρB (e g) = ρA g := by
    change ρB ((MonoidHom.ofInjective hρB).symm
      ((MulEquiv.subgroupCongr hRange) (MonoidHom.ofInjective hρA g))) = ρA g
    rw [MonoidHom.apply_ofInjective_symm]
    rfl
  have hx := congrArg (fun p : Equiv.Perm X => p (EA.symm x)) he
  change EB (EA.symm (A.torusMulAction.smul g x)) =
    B.torusMulAction.smul (e g) (EB (EA.symm x))
  have hx' := congrArg EB hx
  simpa [ρA, ρB] using hx'.symm

/-- Cyclic normal-form charts with the same generator permutation have equal
charted permutation ranges. -/
theorem chartedPermRange_eq_of_cyclic
    {X : Type*} [TopologicalSpace X]
    (EA : X ≃ₜ Torus a) (EB : X ≃ₜ Torus b)
    (g : G) (h : H) (hGenG : ∀ k : G, k ∈ Subgroup.zpowers g)
    (hGenH : ∀ k : H, k ∈ Subgroup.zpowers h)
    (hGenerator : A.chartedPermHom EA g = B.chartedPermHom EB h) :
    (A.chartedPermHom EA).range = (B.chartedPermHom EB).range := by
  ext p
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hGenG k)
    refine ⟨h ^ z, ?_⟩
    rw [← hz, MonoidHom.map_zpow, MonoidHom.map_zpow, hGenerator]
  · rintro ⟨k, rfl⟩
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hGenH k)
    refine ⟨g ^ z, ?_⟩
    rw [← hz, MonoidHom.map_zpow, MonoidHom.map_zpow, hGenerator]

/-- Two-element normal-form charts with the same nontrivial permutation have
equal charted permutation ranges. -/
theorem chartedPermRange_eq_of_two
    {X : Type*} [TopologicalSpace X]
    (EA : X ≃ₜ Torus a) (EB : X ≃ₜ Torus b)
    (s : G) (t : H) (hG : ∀ k : G, k = 1 ∨ k = s)
    (hH : ∀ k : H, k = 1 ∨ k = t)
    (hGenerator : A.chartedPermHom EA s = B.chartedPermHom EB t) :
    (A.chartedPermHom EA).range = (B.chartedPermHom EB).range := by
  ext p
  constructor
  · rintro ⟨k, rfl⟩
    rcases hG k with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨t, hGenerator.symm⟩
  · rintro ⟨k, rfl⟩
    rcases hH k with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨s, hGenerator⟩

/-- Four-element normal-form charts with the same two generator permutations
have equal charted permutation ranges. -/
theorem chartedPermRange_eq_of_four
    {X : Type*} [TopologicalSpace X]
    (EA : X ≃ₜ Torus a) (EB : X ≃ₜ Torus b)
    (r s : G) (u v : H)
    (hG : ∀ k : G, k = 1 ∨ k = r ∨ k = s ∨ k = r * s)
    (hH : ∀ k : H, k = 1 ∨ k = u ∨ k = v ∨ k = u * v)
    (hR : A.chartedPermHom EA r = B.chartedPermHom EB u)
    (hS : A.chartedPermHom EA s = B.chartedPermHom EB v) :
    (A.chartedPermHom EA).range = (B.chartedPermHom EB).range := by
  ext p
  constructor
  · rintro ⟨k, rfl⟩
    rcases hG k with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨u, hR.symm⟩
    · exact ⟨v, hS.symm⟩
    · exact ⟨u * v, by rw [map_mul, map_mul, hR, hS]⟩
  · rintro ⟨k, rfl⟩
    rcases hH k with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨r, hR⟩
    · exact ⟨s, hS⟩
    · exact ⟨r * s, by rw [map_mul, map_mul, hR, hS]⟩

/-- Fully indexed normal-form charts with the same standard maps have equal
charted permutation ranges. -/
theorem chartedPermRange_eq_of_index
    {X I : Type*} [TopologicalSpace X]
    (EA : X ≃ₜ Torus a) (EB : X ≃ₜ Torus b)
    (eA : I ≃ G) (eB : I ≃ H) (P : I → X → X)
    (hA : ∀ i x, A.torusMulAction.smul (eA i) (EA x) = EA (P i x))
    (hB : ∀ i x, B.torusMulAction.smul (eB i) (EB x) = EB (P i x)) :
    (A.chartedPermHom EA).range = (B.chartedPermHom EB).range := by
  have hEq (i : I) : A.chartedPermHom EA (eA i) =
      B.chartedPermHom EB (eB i) := by
    ext x
    simp only [AffineTorusAction.chartedPermHom_apply, hA, hB,
      Homeomorph.symm_apply_apply]
  ext p
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨eB (eA.symm g), ?_⟩
    simpa using (hEq (eA.symm g)).symm
  · rintro ⟨h, rfl⟩
    refine ⟨eA (eB.symm h), ?_⟩
    simpa using hEq (eB.symm h)

/-- Surjective additive maps with the same kernel induce an additive
equivalence of their targets. -/
def addEquivOfSurjectiveOfKerEq
    {X Y Z : Type*} [AddGroup X] [AddGroup Y] [AddGroup Z]
    (F : X →+ Y) (G' : X →+ Z) (hF : Surjective F) (hG : Surjective G')
    (hKer : F.ker = G'.ker) : Y ≃+ Z :=
  (QuotientAddGroup.quotientKerEquivOfSurjective F hF).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hKer).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective G' hG))

@[simp]
theorem addEquivOfSurjectiveOfKerEq_apply
    {X Y Z : Type*} [AddGroup X] [AddGroup Y] [AddGroup Z]
    (F : X →+ Y) (G' : X →+ Z) (hF : Surjective F) (hG : Surjective G')
    (hKer : F.ker = G'.ker) (x : X) :
    addEquivOfSurjectiveOfKerEq F G' hF hG hKer (F x) = G' x := by
  let eF := QuotientAddGroup.quotientKerEquivOfSurjective F hF
  have hx : eF.symm (F x) = QuotientAddGroup.mk x := by
    apply eF.injective
    rw [eF.apply_symm_apply]
    rfl
  change (QuotientAddGroup.quotientKerEquivOfSurjective G' hG)
    (QuotientAddGroup.quotientAddEquivOfEq hKer (eF.symm (F x))) = G' x
  rw [hx]
  rfl

/-- The additive equivalence induced by two continuous surjections with the
same kernel is continuous. -/
theorem continuous_addEquivOfSurjectiveOfKerEq
    (F : UnitAddCircle × UnitAddCircle →+ Torus a)
    (G' : UnitAddCircle × UnitAddCircle →+ Torus b)
    (hContF : Continuous F) (hContG : Continuous G')
    (hF : Surjective F) (hG : Surjective G') (hKer : F.ker = G'.ker) :
    Continuous (addEquivOfSurjectiveOfKerEq F G' hF hG hKer) := by
  let e := addEquivOfSurjectiveOfKerEq F G' hF hG hKer
  have hClosed : IsClosedMap F := by
    intro s hs
    exact (hs.isCompact.image hContF).isClosed
  have hQuotient : Topology.IsQuotientMap F := hClosed.isQuotientMap hContF hF
  have hComp : Continuous (e ∘ F) := by
    have he : e ∘ F = G' := by
      funext x
      exact addEquivOfSurjectiveOfKerEq_apply F G' hF hG hKer x
    rw [he]
    exact hContG
  exact hQuotient.continuous_iff.mpr hComp

/-- The additive equivalence induced by two continuous surjections with the
same kernel is a homeomorphism. -/
def centeredNormalFormHomeomorph
    (F : UnitAddCircle × UnitAddCircle →+ Torus a)
    (G' : UnitAddCircle × UnitAddCircle →+ Torus b)
    (hContF : Continuous F) (hContG : Continuous G')
    (hF : Surjective F) (hG : Surjective G') (hKer : F.ker = G'.ker) :
    Torus a ≃ₜ Torus b :=
  (continuous_addEquivOfSurjectiveOfKerEq F G' hContF hContG hF hG hKer).homeoOfEquivCompactToT2

@[simp]
theorem centeredNormalFormHomeomorph_apply
    (F : UnitAddCircle × UnitAddCircle →+ Torus a)
    (G' : UnitAddCircle × UnitAddCircle →+ Torus b)
    (hContF : Continuous F) (hContG : Continuous G')
    (hF : Surjective F) (hG : Surjective G') (hKer : F.ker = G'.ker)
    (x : UnitAddCircle × UnitAddCircle) :
    centeredNormalFormHomeomorph F G' hContF hContG hF hG hKer (F x) = G' x :=
  addEquivOfSurjectiveOfKerEq_apply F G' hF hG hKer x

namespace AffineTorusAction

/-- Any two effective reduced affine torus actions with the same complete
flat-orbifold normal form are equivariantly homeomorphic. -/
private theorem exists_equivariantHomeomorph_of_same_chartedNormalForm
    [Finite G] [Finite H] (hLinA : Injective A.linear)
    (hLinB : Injective B.linear) {kind : FlatOrbifoldType}
    (hA : A.IsChartedFlatOrbifoldNormalForm kind)
    (hB : B.IsChartedFlatOrbifoldNormalForm kind) :
    ∃ (e : G ≃* H) (f : Torus a ≃ₜ Torus b),
      ∀ g x, f (A.torusMulAction.smul g x) =
        B.torusMulAction.smul (e g) (f x) := by
  cases kind <;>
    simp only [IsChartedFlatOrbifoldNormalForm, IsRotationAffineNormalForm,
      IsRotationTwoAffineNormalForm, IsOtherReversingAffineNormalForm] at hA hB
  · rcases hA with ⟨g, hGroupA, EA, hgA⟩
    rcases hB with ⟨h, hGroupB, EB, hgB⟩
    have hRange := chartedPermRange_eq_of_two EA EB (A := A) (B := B) 1 1
      (fun k => Or.inl (hGroupA k)) (fun k => Or.inl (hGroupB k)) (by simp)
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq
      hLinA hLinB EA EB hRange
  · rcases hA with ⟨g, _, hGenA, EA, hgA⟩
    rcases hB with ⟨h, _, hGenB, EB, hgB⟩
    have hGenerator := A.chartedPermHom_eq_of_intertwines EA EB g h hgA hgB
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_cyclic EA EB g h hGenA hGenB hGenerator)
  · rcases hA with ⟨g, _, hGenA, EA, hgA⟩
    rcases hB with ⟨h, _, hGenB, EB, hgB⟩
    have hGenerator := A.chartedPermHom_eq_of_intertwines EA EB g h hgA hgB
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_cyclic EA EB g h hGenA hGenB hGenerator)
  · rcases hA with ⟨g, _, hGenA, r, hr, EA, hrA⟩
    rcases hB with ⟨h, _, hGenB, u, hu, EB, huB⟩
    have hGenRA : ∀ k : G, k ∈ Subgroup.zpowers r := by
      intro k
      rcases hr with rfl | rfl
      · exact hGenA k
      · simpa only [Subgroup.zpowers_inv] using hGenA k
    have hGenUB : ∀ k : H, k ∈ Subgroup.zpowers u := by
      intro k
      rcases hu with rfl | rfl
      · exact hGenB k
      · simpa only [Subgroup.zpowers_inv] using hGenB k
    have hGenerator := A.chartedPermHom_eq_of_intertwines EA EB r u hrA huB
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_cyclic EA EB r u hGenRA hGenUB hGenerator)
  · rcases hA with ⟨g, _, hGenA, EA, hgA⟩
    rcases hB with ⟨h, _, hGenB, EB, hgB⟩
    have hGenerator := A.chartedPermHom_eq_of_intertwines EA EB g h hgA hgB
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_cyclic EA EB g h hGenA hGenB hGenerator)
  · rcases hA with ⟨s, hGroupA, EA, hsA⟩
    rcases hB with ⟨t, hGroupB, EB, htB⟩
    have hGenerator := A.chartedPermHom_eq_of_intertwines EA EB s t hsA htB
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_two EA EB s t hGroupA hGroupB hGenerator)
  · rcases hA with ⟨s, hGroupA, FA, hContA, hSurjA, hKerA, xA, hsA⟩
    rcases hB with ⟨t, hGroupB, FB, hContB, hSurjB, hKerB, xB, htB⟩
    have hsA' (p : UnitAddCircle × UnitAddCircle) :
        A.torusMulAction.smul s (xA + FA p) = xA + FA (p.1, -p.2) :=
      hsA p
    have htB' (p : UnitAddCircle × UnitAddCircle) :
        B.torusMulAction.smul t (xB + FB p) = xB + FB (p.1, -p.2) :=
      htB p
    have hKer : FA.ker = FB.ker := by
      ext p
      simp only [AddMonoidHom.mem_ker]
      rw [hKerA p, hKerB p]
    let L : Torus a ≃ₜ Torus b :=
      centeredNormalFormHomeomorph FA FB hContA hContB hSurjA hSurjB hKer
    let EA : Torus a ≃ₜ Torus a := Homeomorph.addLeft xA
    let EB : Torus a ≃ₜ Torus b := L.trans (Homeomorph.addLeft xB)
    have hL (p : UnitAddCircle × UnitAddCircle) : L (FA p) = FB p :=
      centeredNormalFormHomeomorph_apply FA FB hContA hContB hSurjA hSurjB hKer p
    have hGenerator : A.chartedPermHom EA s = B.chartedPermHom EB t := by
      apply Equiv.ext
      intro q
      obtain ⟨p, rfl⟩ := hSurjA q
      simp only [chartedPermHom_apply]
      rw [show EA (FA p) = xA + FA p by rfl]
      rw [show EB (FA p) = xB + FB p by simp [EB, hL]]
      rw [hsA' p, htB' p]
      rw [← show EA (FA (p.1, -p.2)) = xA + FA (p.1, -p.2) by rfl,
        EA.symm_apply_apply]
      rw [← show EB (FA (p.1, -p.2)) = xB + FB (p.1, -p.2) by simp [EB, hL],
        EB.symm_apply_apply]
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_two EA EB s t hGroupA hGroupB hGenerator)
  · rcases hA with ⟨s, hGroupA, EA, hsA⟩
    rcases hB with ⟨t, hGroupB, EB, htB⟩
    have hGenerator := A.chartedPermHom_eq_of_intertwines EA EB s t hsA htB
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_two EA EB s t hGroupA hGroupB hGenerator)
  · rcases hA with ⟨r, s, hGroupA, EA, hrA, hsA⟩
    rcases hB with ⟨u, v, hGroupB, EB, huB, hvB⟩
    have hR := A.chartedPermHom_eq_of_intertwines EA EB r u hrA huB
    have hS := A.chartedPermHom_eq_of_intertwines EA EB s v hsA hvB
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_four EA EB r s u v hGroupA hGroupB hR hS)
  · rcases hA with ⟨r, s, hGroupA, EA, hrA, hsA⟩
    rcases hB with ⟨u, v, hGroupB, EB, huB, hvB⟩
    have hR := A.chartedPermHom_eq_of_intertwines EA EB r u hrA huB
    have hS := A.chartedPermHom_eq_of_intertwines EA EB s v hsA hvB
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_four EA EB r s u v hGroupA hGroupB hR hS)
  · rcases hA with ⟨r, s, hGroupA, EA, hrA, hsA⟩
    rcases hB with ⟨u, v, hGroupB, EB, huB, hvB⟩
    have hR := A.chartedPermHom_eq_of_intertwines EA EB r u hrA huB
    have hS := A.chartedPermHom_eq_of_intertwines EA EB s v hsA hvB
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_four EA EB r s u v hGroupA hGroupB hR hS)
  · rcases hA with ⟨r, s, hGroupA, EA, hrA, hsA⟩
    rcases hB with ⟨u, v, hGroupB, EB, huB, hvB⟩
    have hR := A.chartedPermHom_eq_of_intertwines EA EB r u hrA huB
    have hS := A.chartedPermHom_eq_of_intertwines EA EB s v hsA hvB
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_four EA EB r s u v hGroupA hGroupB hR hS)
  · rcases hA with ⟨r, s, EA, eA, hrA, hsA, hAllA⟩
    rcases hB with ⟨u, v, EB, eB, huB, hvB, hAllB⟩
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_index EA EB eA eB triangularNegativeSwapDihedralMap
        hAllA hAllB)
  · rcases hA with ⟨r, s, EA, eA, hrA, hsA, hAllA⟩
    rcases hB with ⟨u, v, EB, eB, huB, hvB, hAllB⟩
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_index EA EB eA eB triangularSwapDihedralMap hAllA hAllB)
  · rcases hA with ⟨r, s, EA, eA, hrA, hsA, hAllA⟩
    rcases hB with ⟨u, v, EB, eB, huB, hvB, hAllB⟩
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_index EA EB eA eB (squareDihedralMap false) hAllA hAllB)
  · rcases hA with ⟨r, s, EA, eA, hrA, hsA, hAllA⟩
    rcases hB with ⟨u, v, EB, eB, huB, hvB, hAllB⟩
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_index EA EB eA eB (squareDihedralMap true) hAllA hAllB)
  · rcases hA with ⟨r, s, EA, eA, hrA, hsA, hAllA⟩
    rcases hB with ⟨u, v, EB, eB, huB, hvB, hAllB⟩
    exact exists_equivariantHomeomorph_of_chartedPermRange_eq hLinA hLinB EA EB
      (chartedPermRange_eq_of_index EA EB eA eB hexagonalDihedralMap hAllA hAllB)

private theorem isChartedNormalForm_of_hasFlatOrbifoldNormalForm
    {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
    {kind : FlatOrbifoldType} (h : A.HasFlatOrbifoldNormalForm kind) :
    A.IsChartedFlatOrbifoldNormalForm kind := by
  rcases h with ⟨_, r, hR⟩ | ⟨r, s, hr, hs, hOrder, hCard, hKind⟩
  · cases kind <;> first | exact ⟨r, hR⟩ | exact False.elim hR
  · have hNontrivial (hTwo : orderOf (A.linear r) = 2) : r ≠ 1 := by
      intro hOne
      rw [hOne, map_one, orderOf_one] at hTwo
      omega
    have hReverse (u : G) (hu : u = s ∨ u = r * s) : LinearMap.det (A.linear u).toLinearMap < 0 := by
      rcases hu with rfl | rfl
      · exact hs
      · let d := determinantHom.comp A.linear
        change 0 < d r at hr
        change d s < 0 at hs
        change d (r * s) < 0
        rw [map_mul]
        exact mul_neg_of_pos_of_neg hr hs
    cases kind <;> first
    | exact False.elim (hKind.elim id id)
    | exact ⟨s, A.eq_one_or_reversing_of_rotationCard_one hCard hs, hKind.resolve_left id⟩
    | exact ⟨r, s, A.cases_of_rotationCard_two hCard hr (hNontrivial hOrder) hs, hKind.resolve_right id⟩
    | exact ⟨r, s, hKind.resolve_left id⟩
    | obtain ⟨u, hu, E, hR, hU⟩ := hKind.resolve_right id
      exact ⟨r, u, A.cases_of_rotationCard_two hCard hr (hNontrivial hOrder) (hReverse u hu), E, hR, hU⟩

/-- Two finite reduced actions with the same named type are conjugate by an
equivariant torus homeomorphism. -/
theorem exists_equivariantHomeomorph_of_same_normalForm
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H] {a b : LatticeBasis}
    {A : AffineTorusAction G a} {B : AffineTorusAction H b}
    (hLinA : Injective A.linear) (hLinB : Injective B.linear) {kind : FlatOrbifoldType}
    (hA : A.HasFlatOrbifoldNormalForm kind) (hB : B.HasFlatOrbifoldNormalForm kind) :
    ∃ (e : G ≃* H) (f : Torus a ≃ₜ Torus b),
      ∀ g x, f (A.torusMulAction.smul g x) = B.torusMulAction.smul (e g) (f x) :=
  exists_equivariantHomeomorph_of_same_chartedNormalForm hLinA hLinB
    (A.isChartedNormalForm_of_hasFlatOrbifoldNormalForm hA)
    (B.isChartedNormalForm_of_hasFlatOrbifoldNormalForm hB)

end AffineTorusAction

end

end MinMax.FlatTorus
