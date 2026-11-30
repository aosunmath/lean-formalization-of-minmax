import MinMax.VolumeSpectrum.ProjectiveChambers
import MinMax.VolumeSpectrum.MixedEdgeCochains
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Pullbacks of quotient covers

The pullback of a finite quotient cover has compact total space over a
compact base. The singular edge power detects the induced double cover.
-/

namespace MinMax.CoverPullback

open Filter Function Set Topology
open SingularCoverCocycle ProjectiveSignSimplices

variable {W X Y G : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [AddGroup G] [AddAction G Y]
variable (b : C(W, X)) {π : Y → X} (hπ : IsAddQuotientCoveringMap π G)

/-- The space of base points paired with a lift of their image. -/
def Pullback (_ : IsAddQuotientCoveringMap π G) (b : C(W, X)) := {z : W × Y // b z.1 = π z.2}

instance : TopologicalSpace (Pullback hπ b) :=
  inferInstanceAs (TopologicalSpace {z : W × Y // b z.1 = π z.2})

instance [T2Space W] [T2Space Y] : T2Space (Pullback hπ b) :=
  inferInstanceAs (T2Space {z : W × Y // b z.1 = π z.2})

/-- Projection to the base of a pullback cover. -/
def project : C(Pullback hπ b, W) :=
  ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩

/-- The chosen lift of the image in the original cover. -/
def lift : C(Pullback hπ b, Y) :=
  ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩

theorem lift_spec (z : Pullback hπ b) :
    π (lift b hπ z) = b (project b hπ z) :=
  z.property.symm

/-- The original covering action on the second coordinate. -/
instance addAction : AddAction G (Pullback hπ b) where
  vadd g z := ⟨(z.val.1, g +ᵥ z.val.2), z.property.trans (hπ.map_vadd g).symm⟩
  zero_vadd z := Subtype.ext (Prod.ext rfl (zero_vadd G z.val.2))
  add_vadd g k z := Subtype.ext (Prod.ext rfl (add_vadd g k z.val.2))

theorem lift_vadd (g : G) (z : Pullback hπ b) :
    lift b hπ (g +ᵥ z) = g +ᵥ lift b hπ z :=
  rfl

theorem project_vadd (g : G) (z : Pullback hπ b) :
    project b hπ (g +ᵥ z) = project b hπ z :=
  rfl

private theorem isOpenMap_project : IsOpenMap (project b hπ) := by
  intro S hS
  change IsOpen (S : Set {z : W × Y // b z.1 = π z.2}) at hS
  obtain ⟨O, hO, hEq⟩ := isOpen_induced_iff.mp hS
  change Subtype.val ⁻¹' O = S at hEq
  rw [← hEq]
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨⟨w, y⟩, hwy⟩, ho, rfl⟩
  obtain ⟨U, V, hU, hV, hw, hy, huv⟩ := isOpen_prod_iff.mp hO w y ho
  let N := U ∩ b ⁻¹' (π '' V)
  have hN : IsOpen N := hU.inter ((hπ.isOpenQuotientMap.isOpenMap V hV).preimage b.continuous)
  apply mem_of_superset (hN.mem_nhds ⟨hw, ⟨y, hy, hwy.symm⟩⟩)
  rintro x ⟨hx, y', hy', hp⟩
  exact ⟨⟨(x, y'), hp.symm⟩, huv ⟨hx, hy'⟩, rfl⟩

/-- Pulling back along any continuous map gives a quotient cover for the
same group, acting on the second coordinate. -/
theorem isAddQuotientCoveringMap_project :
    IsAddQuotientCoveringMap (project b hπ) G where
  __ := (show IsOpenQuotientMap (project b hπ) from {
    continuous := (project b hπ).continuous
    surjective := fun w => by
      obtain ⟨y, hy⟩ := hπ.surjective (b w)
      exact ⟨⟨(w, y), hy.symm⟩, rfl⟩
    isOpenMap := isOpenMap_project b hπ }).isQuotientMap
  continuous_const_vadd g := by
    exact ((project b hπ).continuous.prodMk
      ((hπ.continuous_const_vadd g).comp (lift b hπ).continuous)).subtype_mk _
  apply_eq_iff_mem_orbit {z₁ z₂} := by
    constructor
    · intro hz
      have hp : π (lift b hπ z₁) = π (lift b hπ z₂) := by
        rw [lift_spec b hπ z₁, lift_spec b hπ z₂, hz]
      obtain ⟨g, hg⟩ := hπ.apply_eq_iff_mem_orbit.mp hp
      exact ⟨g, Subtype.ext (Prod.ext hz.symm hg)⟩
    · rintro ⟨g, rfl⟩
      exact project_vadd b hπ g z₂
  disjoint z := by
    obtain ⟨U, hU, hdisj⟩ := hπ.disjoint (lift b hπ z)
    refine ⟨lift b hπ ⁻¹' U, (lift b hπ).continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
    rintro g ⟨q, ⟨p, hp, rfl⟩, hq⟩
    exact hdisj g ⟨lift b hπ (g +ᵥ p), ⟨lift b hπ p, hp, rfl⟩, hq⟩

/-- For a finite group, the total space over a compact parameter space
is compact, by closedness of the projection and finiteness of its fibers. -/
theorem compactSpace [Finite G] [CompactSpace W] : CompactSpace (Pullback hπ b) := by
  let h := isAddQuotientCoveringMap_project b hπ
  have hclosed : IsClosedMap (project b hπ) := by
    intro S hS
    apply h.toIsQuotientMap.isCoinducing.isClosed_preimage.mp
    have hsat : project b hπ ⁻¹' (project b hπ '' S) = ⋃ g : G, (fun z => g +ᵥ z) ⁻¹' S := by
      ext z
      change (∃ p ∈ S, project b hπ p = project b hπ z) ↔ _
      rw [mem_iUnion]
      constructor
      · rintro ⟨p, hp, he⟩
        obtain ⟨g, rfl⟩ := h.apply_eq_iff_mem_orbit.mp he
        exact ⟨g, hp⟩
      · rintro ⟨g, hg⟩
        exact ⟨g +ᵥ z, hg, project_vadd b hπ g z⟩
    rw [hsat]
    exact isClosed_iUnion_of_finite (fun g => hS.preimage (h.continuous_const_vadd g))
  have hproper : IsProperMap (project b hπ) := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨h.continuous, hclosed, fun w => ?_⟩
    obtain ⟨e, he⟩ := h.surjective w
    have hEq : project b hπ ⁻¹' {w} = range (fun g : G => g +ᵥ e) := by
      ext z
      change project b hπ z = w ↔ _
      rw [← he, h.apply_eq_iff_mem_orbit]
      rfl
    rw [hEq]
    exact (finite_range _).isCompact
  exact ⟨by simpa only [preimage_univ] using hproper.isCompact_preimage (isCompact_univ : IsCompact (univ : Set W))⟩

section DoubleCover

variable [AddAction (ZMod 2) Y]
variable {q : Y → X} (hq : IsAddQuotientCoveringMap q (ZMod 2))
variable (g : X → Y) (hg : ∀ x, q (g x) = x)

private def sectionFromOriginal (w : W) : Pullback hq b :=
  ⟨(w, g (b w)), (hg (b w)).symm⟩

private theorem project_sectionFromOriginal (w : W) :
    project b hq (sectionFromOriginal b hq g hg w) = w :=
  rfl

private theorem edgeCochain_project (σ : C(Simplex 1, W)) :
    edgeCochain (isAddQuotientCoveringMap_project b hq)
      (sectionFromOriginal b hq g hg) (project_sectionFromOriginal b hq g hg) σ =
    edgeCochain hq g hg (b.comp σ) := by
  let h := isAddQuotientCoveringMap_project b hq
  let s := sectionFromOriginal b hq g hg
  let hs := project_sectionFromOriginal b hq g hg
  obtain ⟨F, ⟨hF₀, hF⟩, _⟩ :=
    existsUnique_simplexLift h.isCoveringMap σ 0 (s (σ (.single 0))) (hs _)
  obtain ⟨a, ha⟩ := h.apply_eq_iff_mem_orbit.mp
    ((congrFun hF (.single 1)).trans (hs (σ (.single 1))).symm)
  have hf : q ∘ (lift b hq).comp F = b.comp σ := by
    funext x
    exact (lift_spec b hq (F x)).trans (congrArg b (congrFun hF x))
  have hstart : (0 : ZMod 2) +ᵥ g (b (σ (.single 0))) = lift b hq (F (.single 0)) := by
    rw [zero_vadd, hF₀]
    rfl
  have hend : a +ᵥ g (b (σ (.single 1))) = lift b hq (F (.single 1)) :=
    congrArg (lift b hq) ha
  exact (edgeCochain_eq_of_lift h s hs σ F hF 0 a (by rw [zero_vadd, hF₀]) ha).trans
    (edgeCochain_eq_of_lift hq g hg (b.comp σ) ((lift b hq).comp F) hf 0 a hstart hend).symm

private theorem edgePower_project {n : ℕ} (σ : C(Simplex n, W)) :
    edgePower (isAddQuotientCoveringMap_project b hq)
      (sectionFromOriginal b hq g hg) (project_sectionFromOriginal b hq g hg) σ =
    edgePower hq g hg (b.comp σ) := by
  simp only [edgePower, edgeCochain_project, ContinuousMap.comp_assoc]

omit g hg in
/-- Detection by a map into a double-cover base is detection by the identity
map of the parameter space with its pulled-back cover. -/
theorem detectsCoverPower_project {n : ℕ} (hDetect : DetectsCoverPower hq n b) :
    DetectsCoverPower (isAddQuotientCoveringMap_project b hq) n (ContinuousMap.id W) := by
  let h := isAddQuotientCoveringMap_project b hq
  intro t ht
  simp only [ContinuousMap.id_comp]
  refine ⟨fun σ => sum_edgePower_faces_eq_zero h t ht (n + 1) σ, ?_⟩
  rintro ⟨φ, hφ⟩
  let g (x : X) := Classical.choose (hq.surjective x)
  have hg (x : X) : q (g x) = x := Classical.choose_spec (hq.surjective x)
  let s := sectionFromOriginal b hq g hg
  let hs := project_sectionFromOriginal b hq g hg
  obtain ⟨ψ, hψ⟩ := exists_coboundary_of_mixed_section_choices h n s hs (fun _ => t) (fun _ => ht)
  apply (hDetect g hg).2
  refine ⟨fun σ => ψ σ + φ σ, funext fun σ => ?_⟩
  have hdiff : edgePower h s hs σ + edgePower h t ht σ = coboundary ψ σ := by
    simpa only [mixedEdgePower_eq_prod, edgePower] using hψ σ
  rw [← edgePower_project b hq g hg σ]
  simp only [coboundary, Finset.sum_add_distrib]
  change edgePower h s hs σ = coboundary ψ σ + coboundary φ σ
  have htφ : edgePower h t ht σ = coboundary φ σ := congrFun hφ σ
  have hz (a : ZMod 2) : a + a = 0 :=
    (congrArg (a + ·) (ZMod.neg_eq_self_mod_two a)).symm.trans (add_neg_cancel a)
  rw [← hdiff, ← htφ, add_assoc, hz, add_zero]

omit g hg in
/-- Detection by the pulled-back double cover implies detection by the original map. -/
theorem detectsCoverPower_of_project {n : ℕ}
    (hDetect : DetectsCoverPower (isAddQuotientCoveringMap_project b hq) n (ContinuousMap.id W)) :
    DetectsCoverPower hq n b := by
  intro g hg
  let s := sectionFromOriginal b hq g hg
  let hs := project_sectionFromOriginal b hq g hg
  obtain ⟨hCocycle, hNonzero⟩ := hDetect s hs
  have he : (fun σ : C(Simplex (n + 1), W) => edgePower (isAddQuotientCoveringMap_project b hq)
      s hs ((ContinuousMap.id W).comp σ)) = (fun σ => edgePower hq g hg (b.comp σ)) := by
    funext σ
    rw [ContinuousMap.id_comp]
    exact edgePower_project b hq g hg σ
  rw [he] at hCocycle hNonzero
  exact ⟨hCocycle, hNonzero⟩

end DoubleCover

end MinMax.CoverPullback
