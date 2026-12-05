import MinMax.VolumeSpectrum.CoverPowerOverBase

/-! # Detection under composition of double-cover pullbacks -/

namespace MinMax.CoverPullback

open ProjectiveSignSimplices

variable {V W X Y : Type*} [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace X] [TopologicalSpace Y] [AddAction (ZMod 2) Y]

/-- A parameter map into a pulled-back double cover detects its power
exactly when the composite parameter map detects the original power. -/
theorem detectsCoverPower_iff_comp
    (b : C(W, X)) {q : Y → X} (hq : IsAddQuotientCoveringMap q (ZMod 2))
    (c : C(V, W)) (n : ℕ) :
    DetectsCoverPower (isAddQuotientCoveringMap_project b hq) n c ↔
      DetectsCoverPower hq n (b.comp c) := by
  let h := isAddQuotientCoveringMap_project b hq
  let s := isAddQuotientCoveringMap_project c h
  let t := isAddQuotientCoveringMap_project (b.comp c) hq
  let F : C(Pullback h c, Pullback hq (b.comp c)) :=
    ⟨fun z => ⟨(z.val.1, z.val.2.val.2), (congrArg b z.property).trans z.val.2.property⟩,
      ((project c h).continuous.prodMk ((lift b hq).continuous.comp (lift c h).continuous)).subtype_mk _⟩
  let L (z : Pullback hq (b.comp c)) : Pullback hq b :=
    ⟨(c z.val.1, z.val.2), z.property⟩
  have hL : Continuous L :=
    ((c.continuous.comp (project (b.comp c) hq).continuous).prodMk
      (lift (b.comp c) hq).continuous).subtype_mk _
  let R : C(Pullback hq (b.comp c), Pullback h c) :=
    ⟨fun z => ⟨(z.val.1, L z), rfl⟩,
      ((project (b.comp c) hq).continuous.prodMk hL).subtype_mk _⟩
  constructor
  · intro hd
    apply detectsCoverPower_of_project (b.comp c) hq
    exact detectsCoverPower_of_equivariant_map_over_base s t F (fun _ => rfl) (fun _ _ => rfl)
      (detectsCoverPower_project c h hd)
  · intro hd
    apply detectsCoverPower_of_project c h
    exact detectsCoverPower_of_equivariant_map_over_base t s R (fun _ => rfl) (fun _ _ => rfl)
      (detectsCoverPower_project (b.comp c) hq hd)

end MinMax.CoverPullback
