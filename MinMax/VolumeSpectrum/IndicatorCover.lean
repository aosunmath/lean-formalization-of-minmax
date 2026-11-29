import MinMax.VolumeSpectrum.NegativeFilling
import MinMax.VolumeSpectrum.ProjectiveObstruction
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Covering.Quotient

/-!
# The double cover of indicator fillings

Measurable fillings are considered up to equality almost everywhere. Their
complements give a free isometric involution, and the quotient map is a
two-sheeted cover. This provides a concrete cover for the (L^1) filling
model.
-/

namespace MinMax

open Filter MeasureTheory Set Topology

variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- The real (L^1) functions taking values zero or one almost everywhere. -/
abbrev IndicatorFilling := {f : Lp ℝ 1 μ // ∀ᵐ x ∂μ, f x = 0 ∨ f x = 1}

namespace IndicatorFilling

/-- Set complement as an isometry of the indicator fillings. -/
noncomputable def complement (f : IndicatorFilling μ) : IndicatorFilling μ := by
  let one := Lp.const 1 μ (1 : ℝ)
  refine ⟨one - f.val, ?_⟩
  filter_upwards [f.property, Lp.coeFn_sub one f.val, Lp.coeFn_const (p := 1) (μ := μ) (1 : ℝ)]
    with x h01 hsub hone
  change one x = 1 at hone
  change (one - f.val) x = one x - f.val x at hsub
  rw [hsub, hone]
  rcases h01 with h | h <;> simp [h]

@[simp] theorem complement_complement (f : IndicatorFilling μ) :
    complement μ (complement μ f) = f := by
  apply Subtype.ext
  change Lp.const 1 μ (1 : ℝ) - (Lp.const 1 μ (1 : ℝ) - f.val) = f.val
  abel

theorem isometry_complement : Isometry (complement μ) := by
  apply Isometry.of_dist_eq
  intro f g
  let c := Lp.const 1 μ (1 : ℝ)
  change dist (c - f.val) (c - g.val) = dist f.val g.val
  rw [dist_eq_norm, dist_eq_norm, show (c - f.val) - (c - g.val) = -(f.val - g.val) by abel,
    norm_neg]

/-- A filling and its complement are separated by the whole mass of the
underlying space. -/
theorem dist_complement (f : IndicatorFilling μ) :
    dist f (complement μ f) = μ.real univ := by
  change dist f.val (complement μ f).val = _
  rw [Lp.dist_def, eLpNorm_one_eq_lintegral_enorm
    ((Lp.aestronglyMeasurable f.val).sub (Lp.aestronglyMeasurable (complement μ f).val))]
  have h : (fun x => ‖f.val x - (complement μ f).val x‖ₑ) =ᵐ[μ] fun _ => 1 := by
    let c := Lp.const 1 μ (1 : ℝ)
    filter_upwards [f.property, Lp.coeFn_sub c f.val, Lp.coeFn_const (p := 1) (μ := μ) (1 : ℝ)]
      with x h01 hsub hc
    change c x = 1 at hc
    have hs : (complement μ f).val x = c x - f.val x := hsub
    rcases h01 with h₀ | h₁
    · simp [hs, hc, h₀]
    · simp [hs, hc, h₁]
  simp only [Pi.sub_apply]
  rw [lintegral_congr_ae h, lintegral_const, one_mul, measureReal_def]

theorem ne_complement (hμ : μ univ ≠ 0) (f : IndicatorFilling μ) :
    f ≠ complement μ f := by
  intro h
  have hd := dist_complement μ f
  rw [← h, dist_self, measureReal_def] at hd
  exact (ENNReal.toReal_pos hμ (measure_ne_top μ univ)).ne' hd.symm

/-- The nonzero element of (\mathbb Z/2) acts by complement. -/
noncomputable instance : AddAction (ZMod 2) (IndicatorFilling μ) where
  vadd a f := if a = 0 then f else complement μ f
  zero_vadd f := ite_eq_left rfl
  add_vadd a b f := by
    change (if a + b = 0 then f else complement μ f) =
      (if a = 0 then (if b = 0 then f else complement μ f)
        else complement μ (if b = 0 then f else complement μ f))
    have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    have hsum : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
      simp [hsum]

theorem vadd_eq_complement_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) (f : IndicatorFilling μ) :
    a +ᵥ f = complement μ f := ite_eq_right ha

/-- Indicator fillings modulo complementation. -/
abbrev ComplementQuotient := AddAction.orbitRel.Quotient (ZMod 2) (IndicatorFilling μ)

/-- The quotient map from indicators to their unoriented filling classes. -/
noncomputable def project (f : IndicatorFilling μ) : ComplementQuotient μ := Quotient.mk'' f

theorem project_eq_iff {f g : IndicatorFilling μ} :
    project μ f = project μ g ↔ f = g ∨ f = complement μ g := by
  constructor
  · intro heq
    obtain ⟨a, ha⟩ := Quotient.exact heq
    by_cases h : a = 0
    · exact Or.inl (by simpa [h] using ha.symm)
    · exact Or.inr (ha.symm.trans (vadd_eq_complement_of_ne_zero μ h g))
  · rintro (rfl | rfl)
    · rfl
    · apply Quotient.sound
      exact ⟨1, vadd_eq_complement_of_ne_zero μ (by decide) _⟩

theorem isAddQuotientCoveringMap_project (hμ : μ univ ≠ 0) :
    IsAddQuotientCoveringMap (project μ) (ZMod 2) where
  __ := isQuotientMap_quotient_mk'
  continuous_const_vadd a := by
    by_cases ha : a = 0
    · subst a
      simp only [zero_vadd]
      exact continuous_id
    · simpa only [vadd_eq_complement_of_ne_zero μ ha] using (isometry_complement μ).continuous
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint f := by
    obtain ⟨u, v, hu, hv, hfu, hfv, hdisjoint⟩ := t2_separation (ne_complement μ hμ f)
    let U := u ∩ complement μ ⁻¹' v
    have hU : IsOpen U := hu.inter (hv.preimage (isometry_complement μ).continuous)
    refine ⟨U, hU.mem_nhds ⟨hfu, hfv⟩, fun a ha => ?_⟩
    by_contra hn
    obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := ha
    have hzu : complement μ z ∈ v := hz.2
    have hya : a +ᵥ z ∈ u := hy.1
    rw [vadd_eq_complement_of_ne_zero μ hn] at hya
    exact Set.disjoint_left.mp hdisjoint hya hzu

theorem isCoveringMap_project (hμ : μ univ ≠ 0) : IsCoveringMap (project μ) :=
  (isAddQuotientCoveringMap_project μ hμ).isCoveringMap

theorem t2Space_complementQuotient (hμ : μ univ ≠ 0) : T2Space (ComplementQuotient μ) := by
  apply (t2Space_iff_of_isOpenQuotientMap (isAddQuotientCoveringMap_project μ hμ).isOpenQuotientMap).mpr
  have he : {p : IndicatorFilling μ × IndicatorFilling μ | project μ p.1 = project μ p.2} =
      {p | p.1 = p.2} ∪ {p | p.1 = complement μ p.2} := by
    ext p
    exact project_eq_iff μ
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst ((isometry_complement μ).continuous.comp continuous_snd))

/-- A sequence that approaches the two lifts of a fixed class projects
to that class in the limit. -/
theorem tendsto_project_of_dist_tendsto_zero (hμ : μ univ ≠ 0)
    (f g : ℕ → IndicatorFilling μ) (a : IndicatorFilling μ)
    (hg : ∀ n, project μ (g n) = project μ a)
    (hDist : Tendsto (fun n => dist (f n) (g n)) atTop (𝓝 0)) :
    Tendsto (fun n => project μ (f n)) atTop (𝓝 (project μ a)) := by
  apply tendsto_def.mpr
  intro s hs
  let q := project μ
  have hq := (isAddQuotientCoveringMap_project μ hμ).continuous
  have hs' : q ⁻¹' s ∈ 𝓝 a := hq.continuousAt.preimage_mem_nhds hs
  have hcomp : project μ (complement μ a) = project μ a := (project_eq_iff μ).mpr (Or.inr rfl)
  have hsComp : s ∈ 𝓝 (project μ (complement μ a)) := by rwa [hcomp]
  have hs'' : q ⁻¹' s ∈ 𝓝 (complement μ a) := hq.continuousAt.preimage_mem_nhds hsComp
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hs'
  obtain ⟨t, ht, hBall'⟩ := Metric.mem_nhds_iff.mp hs''
  have hSmall : ∀ᶠ n in atTop, dist (f n) (g n) < min r t :=
    hDist.eventually (gt_mem_nhds (lt_min hr ht))
  filter_upwards [hSmall] with n hn
  rcases (project_eq_iff μ).mp (hg n) with he | he
  · rw [he] at hn
    exact hBall (Metric.mem_ball.mpr (hn.trans_le (min_le_left r t)))
  · rw [he] at hn
    exact hBall' (Metric.mem_ball.mpr (hn.trans_le (min_le_right r t)))

/-- The pullback of the complement cover along a projectivized filling
family is the antipodal cover of the parameter sphere. -/
theorem exists_projective_pullback {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (hμ : μ univ ≠ 0)
    (F : C(EquivariantSphere.UnitSphere E, Lp ℝ 1 μ))
    (h01 : ∀ v, ∀ᵐ x ∂μ, F v x = 0 ∨ F v x = 1)
    (hodd : ∀ v, F (EquivariantSphere.antipode v) = Lp.const 1 μ (1 : ℝ) - F v) :
    ∃ b : C(EquivariantSphere.AntipodalQuotient E, ComplementQuotient μ),
      ∃ e : EquivariantSphere.UnitSphere E ≃ₜ
          {z : EquivariantSphere.AntipodalQuotient E × IndicatorFilling μ //
            b z.1 = project μ z.2},
        (∀ v, (e v).val.1 = EquivariantSphere.projectivize v) ∧
        ∀ v, (e v).val.2.val = F v := by
  let S := EquivariantSphere.UnitSphere E
  let : CompactSpace S := isCompact_iff_compactSpace.mp (by
    have hS : ({v : E | ‖v‖ = 1} : Set E) = Metric.sphere 0 1 := by
      ext v
      simp only [Metric.mem_sphere, dist_zero_right, mem_ofPred_eq]
    have hc : IsCompact ({v : E | ‖v‖ = 1} : Set E) := by
      rw [hS]
      exact isCompact_sphere (0 : E) 1
    exact hc)
  let I : C(S, IndicatorFilling μ) := ⟨fun v => ⟨F v, h01 v⟩, F.continuous.subtype_mk h01⟩
  have hI (v : S) :
      I (EquivariantSphere.antipode v) = complement μ (I v) := Subtype.ext (hodd v)
  let q : C(S, EquivariantSphere.AntipodalQuotient E) :=
    ⟨EquivariantSphere.projectivize, EquivariantSphere.isOpenQuotientMap_projectivize.continuous⟩
  have hq : IsQuotientMap q := EquivariantSphere.isOpenQuotientMap_projectivize.isQuotientMap
  let Fq : C(S, ComplementQuotient μ) :=
    ⟨project μ ∘ I, (isAddQuotientCoveringMap_project μ hμ).continuous.comp I.continuous⟩
  have hfact : Function.FactorsThrough Fq q := by
    intro u v huv
    rcases EquivariantSphere.projectivize_eq_iff.mp huv with rfl | h
    · rfl
    · change project μ (I u) = project μ (I v)
      rw [h, hI]
      exact (project_eq_iff μ).mpr (Or.inr rfl)
  let b := hq.lift Fq hfact
  have hb (v : S) : b (q v) = project μ (I v) :=
    congrArg (fun f : C(S, ComplementQuotient μ) => f v) (hq.lift_comp Fq hfact)
  let Pullback := {z : EquivariantSphere.AntipodalQuotient E × IndicatorFilling μ //
    b z.1 = project μ z.2}
  let lift : S → Pullback := fun v => ⟨(q v, I v), hb v⟩
  have hinj : Function.Injective lift := by
    intro u v huv
    rcases EquivariantSphere.projectivize_eq_iff.mp
      (congrArg (fun z : Pullback => z.val.1) huv) with h | h
    · exact h
    · have heq : I u = I v := congrArg (fun z : Pullback => z.val.2) huv
      rw [h, hI] at heq
      exact (ne_complement μ hμ (I v) heq.symm).elim
  have hsurj : Function.Surjective lift := by
    rintro ⟨⟨x, f⟩, h⟩
    obtain ⟨v, rfl⟩ := hq.surjective x
    have heq := (hb v).symm.trans h
    rcases (project_eq_iff μ).mp heq with hv | hv
    · exact ⟨v, Subtype.ext (Prod.ext rfl hv)⟩
    · refine ⟨EquivariantSphere.antipode v, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact EquivariantSphere.projectivize_eq_iff.mpr (Or.inr rfl)
      · change I (EquivariantSphere.antipode v) = f
        rw [hI, hv, complement_complement]
  let e := Equiv.ofBijective lift ⟨hinj, hsurj⟩
  have he : Continuous e := (hq.continuous.prodMk I.continuous).subtype_mk hb
  exact ⟨b, he.homeoOfEquivCompactToT2, fun _ => rfl, fun _ => rfl⟩

end IndicatorFilling

variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- The negative sublevel filling as an indicator-valued point. -/
noncomputable def negativeIndicatorFilling (f : C(X, ℝ)) : IndicatorFilling μ := by
  refine ⟨negativeFilling μ f, ?_⟩
  filter_upwards [indicatorConstLp_coeFn
    (p := 1) (hs := measurableSet_negativeSet f) (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with x hx
  change (negativeFilling μ f) x = (negativeSet f).indicator (fun _ => (1 : ℝ)) x at hx
  by_cases h : x ∈ negativeSet f <;> simp [hx, h]

theorem negativeIndicatorFilling_neg (f : C(X, ℝ)) (hf : μ {x | f x = 0} = 0) :
    negativeIndicatorFilling μ (-f) = IndicatorFilling.complement μ (negativeIndicatorFilling μ f) :=
  Subtype.ext (negativeFilling_neg μ f hf)

end MinMax
