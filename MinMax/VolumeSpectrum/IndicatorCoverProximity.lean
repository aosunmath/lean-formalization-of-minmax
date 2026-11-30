import MinMax.VolumeSpectrum.CoverPowerOverBase
import MinMax.VolumeSpectrum.IndicatorCover

/-!
# Pairing the sheets of nearby indicator families

Two complement classes at distance less than half the total area have
unique nearby choices of orientation. These choices give a continuous
map of the two pulled-back double covers.
-/

namespace MinMax.IndicatorFilling

open Function MeasureTheory ProjectiveSignSimplices Set Topology

variable {S X : Type*} [MeasurableSpace S] [TopologicalSpace X]
variable (μ : Measure S) [IsFiniteMeasure μ] (hμ : μ univ ≠ 0)
variable (b c : C(X, ComplementQuotient μ))

/-- The unique orientation pairing is continuous and equivariant when the
two branches at each parameter are uniformly closer than half the area. -/
theorem exists_equivariant_coverPullback_map_of_close
    (hClose : ∀ x : X, ∃ f g : IndicatorFilling μ, project μ f = b x ∧ project μ g = c x ∧
      dist f g < μ.real univ / 2) :
    let hq := isAddQuotientCoveringMap_project μ hμ
    ∃ T : C(CoverPullback.Pullback hq b, CoverPullback.Pullback hq c),
      (∀ x, CoverPullback.project c hq (T x) = CoverPullback.project b hq x) ∧
      ∀ (a : ZMod 2) x, T (a +ᵥ x) = a +ᵥ T x := by
  classical
  let hq := isAddQuotientCoveringMap_project μ hμ
  let B := CoverPullback.Pullback hq b
  let base := CoverPullback.project b hq
  let lift := CoverPullback.lift b hq
  let k := μ.real univ / 2
  have hUnique (f g g' : IndicatorFilling μ) (he : project μ g = project μ g')
      (h : dist f g < k) (h' : dist f g' < k) : g = g' := by
    rcases (project_eq_iff μ).mp he with heq | heq
    · exact heq
    · have hDist : dist g g' = μ.real univ := by
        rw [heq, dist_comm, dist_complement]
      have hTri := dist_triangle g f g'
      rw [dist_comm g f, hDist] at hTri
      dsimp only [k] at h h'
      linarith
  have hNear (z : B) : ∃ g : IndicatorFilling μ, project μ g = c (base z) ∧ dist (lift z) g < k := by
    obtain ⟨f, g, hf, hg, hd⟩ := hClose (base z)
    have he := (CoverPullback.lift_spec b hq z).trans hf.symm
    rcases (project_eq_iff μ).mp he with h | h
    · exact ⟨g, hg, by rw [h]; exact hd⟩
    · have hComp := (project_eq_iff μ).mpr (Or.inr (rfl : complement μ g = complement μ g))
      refine ⟨complement μ g, hComp.trans hg, ?_⟩
      rw [h, (isometry_complement μ).dist_eq]
      exact hd
  let d := c.comp base
  let Y := CoverPullback.Pullback hq d
  let p := CoverPullback.project d hq
  let l := CoverPullback.lift d hq
  let A : Set Y := {y | dist (lift (p y)) (l y) < k}
  let P : A → B := p ∘ Subtype.val
  have hA : IsOpen A := isOpen_lt ((lift.continuous.comp p.continuous).dist l.continuous) continuous_const
  have hPCont : Continuous P := p.continuous.comp continuous_subtype_val
  have hPOpen : IsOpenMap P :=
    (CoverPullback.isAddQuotientCoveringMap_project d hq).isOpenQuotientMap.isOpenMap.comp hA.isOpenMap_subtype_val
  have hPB : Bijective P := by
    constructor
    · intro y z he
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext he
      have hy := CoverPullback.lift_spec d hq y.val
      have hz := CoverPullback.lift_spec d hq z.val
      change project μ (l y.val) = d (P y) at hy
      change project μ (l z.val) = d (P z) at hz
      apply hUnique (lift (P y)) (l y.val) (l z.val)
        (hy.trans ((congrArg d he).trans hz.symm)) y.property
      rw [he]
      exact z.property
    · intro z
      obtain ⟨g, hg, hd⟩ := hNear z
      exact ⟨⟨⟨(z, g), hg.symm⟩, hd⟩, rfl⟩
  let E := (Equiv.ofBijective P hPB).toHomeomorphOfContinuousOpen hPCont hPOpen
  let g (z : B) := l (E.symm z).val
  have hgClass (z : B) : project μ (g z) = c (base z) := by
    have he : p (E.symm z).val = z := E.apply_symm_apply z
    exact (CoverPullback.lift_spec d hq (E.symm z).val).trans (congrArg d he)
  have hgNear (z : B) : dist (lift z) (g z) < k := by
    have he : p (E.symm z).val = z := E.apply_symm_apply z
    have hd : dist (lift (p (E.symm z).val)) (g z) < k := (E.symm z).property
    rwa [he] at hd
  let T : C(B, CoverPullback.Pullback hq c) := ⟨fun z => ⟨(base z, g z), (hgClass z).symm⟩,
    (base.continuous.prodMk (l.continuous.comp (continuous_subtype_val.comp E.symm.continuous))).subtype_mk _⟩
  refine ⟨T, fun _ => rfl, ?_⟩
  intro a z
  by_cases ha : a = 0
  · simp [ha]
  · apply Subtype.ext
    change (base (a +ᵥ z), g (a +ᵥ z)) = (base z, a +ᵥ g z)
    apply Prod.ext
    · rfl
    · change g (a +ᵥ z) = a +ᵥ g z
      apply hUnique (lift (a +ᵥ z))
      · rw [hgClass, show base (a +ᵥ z) = base z from rfl, hq.map_vadd, hgClass]
      · exact hgNear (a +ᵥ z)
      · change dist (CoverPullback.lift b hq (a +ᵥ z)) (a +ᵥ g z) < k
        rw [CoverPullback.lift_vadd, vadd_eq_complement_of_ne_zero μ ha,
          vadd_eq_complement_of_ne_zero μ ha, (isometry_complement μ).dist_eq]
        exact hgNear z

/-- A sufficiently close change of parameter family preserves detection. -/
theorem detectsCoverPower_iff_of_close_families
    (hClose : ∀ x : X, ∃ f g : IndicatorFilling μ, project μ f = b x ∧ project μ g = c x ∧
      dist f g < μ.real univ / 2) (n : ℕ) :
    DetectsCoverPower (isAddQuotientCoveringMap_project μ hμ) n b ↔
      DetectsCoverPower (isAddQuotientCoveringMap_project μ hμ) n c := by
  let hq := isAddQuotientCoveringMap_project μ hμ
  have h (b₀ c₀ : C(X, ComplementQuotient μ))
      (hc : ∀ x : X, ∃ f g : IndicatorFilling μ, project μ f = b₀ x ∧ project μ g = c₀ x ∧
        dist f g < μ.real univ / 2) : DetectsCoverPower hq n b₀ → DetectsCoverPower hq n c₀ := by
    intro hDetect
    obtain ⟨T, hT, hEquiv⟩ := exists_equivariant_coverPullback_map_of_close μ hμ b₀ c₀ hc
    apply CoverPullback.detectsCoverPower_of_project c₀ hq
    exact detectsCoverPower_of_equivariant_map_over_base
      (CoverPullback.isAddQuotientCoveringMap_project b₀ hq)
      (CoverPullback.isAddQuotientCoveringMap_project c₀ hq) T hT hEquiv
      (CoverPullback.detectsCoverPower_project b₀ hq hDetect)
  refine ⟨h b c hClose, h c b (fun x => ?_)⟩
  obtain ⟨f, g, hf, hg, hd⟩ := hClose x
  exact ⟨g, f, hg, hf, (dist_comm g f).trans_lt hd⟩

end MinMax.IndicatorFilling
