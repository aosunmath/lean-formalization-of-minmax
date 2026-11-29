import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Distributional variation on an interval

A continuous real function with finitely many interior zeros has a negative sublevel
indicator whose distributional derivative has at most one unit jump at each zero.
The boundary terms use the interior traces, so isolated zero values add no variation.
-/

open Set MeasureTheory intervalIntegral

namespace MinMax

/-- The real-valued indicator of the negative sublevel set. -/
noncomputable def negativeIndicator {X : Type*} (f : X → ℝ) (x : X) : ℝ :=
  if f x < 0 then 1 else 0

@[simp] theorem negativeIndicator_comp {X Y : Type*} (f : Y → ℝ) (g : X → Y) (x : X) :
    negativeIndicator (f ∘ g) x = negativeIndicator f (g x) := rfl

theorem negativeIndicator_mul_eq_indicator {X : Type*} (f g : X → ℝ) :
    (fun x => negativeIndicator f x * g x) = {x | f x < 0}.indicator g := by
  ext x
  by_cases hx : f x < 0 <;> simp [negativeIndicator, Set.indicator, hx]

private theorem negativeIndicator_cases (f : ℝ → ℝ) (x : ℝ) :
    negativeIndicator f x = 0 ∨ negativeIndicator f x = 1 := by
  unfold negativeIndicator
  split <;> simp

private theorem negativeIndicator_eq_of_zero_free {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : Continuous f) (hfree : ∀ z ∈ Ioo a b, f z ≠ 0)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hx0 : f x ≠ 0) (hy0 : f y ≠ 0) :
    negativeIndicator f x = negativeIndicator f y := by
  have hsame : f x < 0 ↔ f y < 0 := by
    have hno (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
        (huneg : f u < 0) (hvpos : 0 < f v) : False := by
      have hvalue : (0 : ℝ) ∈ uIcc (f u) (f v) := by
        rw [uIcc_of_le (huneg.le.trans hvpos.le)]
        exact ⟨huneg.le, hvpos.le⟩
      obtain ⟨z, hz, hzero⟩ := intermediate_value_uIcc hf.continuousOn hvalue
      rcases le_total u v with huv | hvu
      · rw [uIcc_of_le huv] at hz
        have huz : u < z := hz.1.lt_of_ne (by rintro rfl; exact huneg.ne hzero)
        have hzv : z < v := hz.2.lt_of_ne (by rintro rfl; exact hvpos.ne' hzero)
        exact hfree z ⟨hu.1.trans_lt huz, hzv.trans_le hv.2⟩ hzero
      · rw [uIcc_comm, uIcc_of_le hvu] at hz
        have hvz : v < z := hz.1.lt_of_ne (by rintro rfl; exact hvpos.ne' hzero)
        have hzu : z < u := hz.2.lt_of_ne (by rintro rfl; exact huneg.ne hzero)
        exact hfree z ⟨hv.1.trans_lt hvz, hzu.trans_le hu.2⟩ hzero
    constructor
    · intro hxneg
      by_contra hynot
      exact hno x y hx hy hxneg ((le_of_not_gt hynot).lt_of_ne hy0.symm)
    · intro hyneg
      by_contra hxnot
      exact hno y x hy hx hyneg ((le_of_not_gt hxnot).lt_of_ne hx0.symm)
  simp only [negativeIndicator, hsame]

private theorem intervalIntegrable_negativeIndicator_mul {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun x => negativeIndicator f x * g x) volume a b := by
  rw [intervalIntegrable_iff]
  have hg' := intervalIntegrable_iff.mp (hg.intervalIntegrable (μ := volume) a b)
  have hs : MeasurableSet {x | f x < 0} := measurableSet_lt hf.measurable measurable_const
  rw [negativeIndicator_mul_eq_indicator]
  exact hg'.indicator hs

/-- The distributional variation of the negative sublevel indicator inside an interval
is bounded by the number of its interior zeros. The boundary terms use values in
`{0, 1}` and agree with the endpoint indicator values whenever the endpoints are nonzero. -/
theorem negativeIndicator_intervalIntegral_sub_traces_le
    {f ψ ψ' : ℝ → ℝ} (hf : Continuous f) (hderiv : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hc : Continuous ψ') {K : ℝ} (hK : 0 ≤ K) {a b : ℝ} (hab : a < b)
    (hψ : ∀ x ∈ Icc a b, |ψ x| ≤ K) (zeros : Finset ℝ)
    (hzeros : ∀ z, z ∈ zeros ↔ z ∈ Ioo a b ∧ f z = 0) :
    ∃ l r : ℝ, (l = 0 ∨ l = 1) ∧ (r = 0 ∨ r = 1) ∧
      (f a ≠ 0 → l = negativeIndicator f a) ∧ (f b ≠ 0 → r = negativeIndicator f b) ∧
      |(∫ x in a..b, negativeIndicator f x * ψ' x) - (r * ψ b - l * ψ a)| ≤
        (zeros.card : ℝ) * K := by
  classical
  induction zeros using Finset.strongInductionOn generalizing a b with
  | _ zeros ih =>
    by_cases hempty : zeros = ∅
    · subst zeros
      have hfree (x : ℝ) (hx : x ∈ Ioo a b) : f x ≠ 0 := by
        intro hzero
        simpa using (hzeros x).2 ⟨hx, hzero⟩
      let m := (a + b) / 2
      have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      let c := negativeIndicator f m
      have heq (x : ℝ) (hx : x ∈ Icc a b) (hx0 : f x ≠ 0) :
          negativeIndicator f x = c :=
        negativeIndicator_eq_of_zero_free hf hfree hx (Ioo_subset_Icc_self hm) hx0 (hfree m hm)
      refine ⟨c, c, negativeIndicator_cases .., negativeIndicator_cases .., ?_, ?_, ?_⟩
      · exact fun ha => (heq a (left_mem_Icc.mpr hab.le) ha).symm
      · exact fun hb => (heq b (right_mem_Icc.mpr hab.le) hb).symm
      · have hi : (∫ x in a..b, negativeIndicator f x * ψ' x) = ∫ x in a..b, c * ψ' x := by
          apply integral_congr_Ioo_of_le hab.le
          intro x hx
          change negativeIndicator f x * ψ' x = c * ψ' x
          rw [heq x (Ioo_subset_Icc_self hx) (hfree x hx)]
        rw [hi, intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
          (hc.intervalIntegrable a b), mul_sub, sub_self, abs_zero]
        simp
    · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hzab := ((hzeros z).1 hz).1
      let left := zeros.filter (· < z)
      let right := zeros.filter (z < ·)
      have hleft : left ⊂ zeros := Finset.filter_ssubset.mpr ⟨z, hz, lt_irrefl z⟩
      have hright : right ⊂ zeros := Finset.filter_ssubset.mpr ⟨z, hz, lt_irrefl z⟩
      have hmemleft (x : ℝ) : x ∈ left ↔ x ∈ Ioo a z ∧ f x = 0 := by
        simp only [left, Finset.mem_filter, hzeros, mem_Ioo]
        constructor
        · rintro ⟨⟨⟨hax, _⟩, hx0⟩, hxz⟩
          exact ⟨⟨hax, hxz⟩, hx0⟩
        · rintro ⟨⟨hax, hxz⟩, hx0⟩
          exact ⟨⟨⟨hax, hxz.trans hzab.2⟩, hx0⟩, hxz⟩
      have hmemright (x : ℝ) : x ∈ right ↔ x ∈ Ioo z b ∧ f x = 0 := by
        simp only [right, Finset.mem_filter, hzeros, mem_Ioo]
        constructor
        · rintro ⟨⟨⟨_, hxb⟩, hx0⟩, hzx⟩
          exact ⟨⟨hzx, hxb⟩, hx0⟩
        · rintro ⟨⟨hzx, hxb⟩, hx0⟩
          exact ⟨⟨⟨hzab.1.trans hzx, hxb⟩, hx0⟩, hzx⟩
      obtain ⟨l, r₁, hl, hr₁, hla, _, hint₁⟩ :=
        ih left hleft hzab.1 (fun x hx => hψ x ⟨hx.1, hx.2.trans hzab.2.le⟩) hmemleft
      obtain ⟨l₂, r, hl₂, hr, _, hrb, hint₂⟩ :=
        ih right hright hzab.2 (fun x hx => hψ x ⟨hzab.1.le.trans hx.1, hx.2⟩) hmemright
      have hdisjoint : Disjoint left right := by
        rw [Finset.disjoint_left]
        intro x hx hy
        exact (hmemleft x |>.1 hx).1.2.not_gt (hmemright x |>.1 hy).1.1
      have hunion : left ∪ right = zeros.erase z := by
        ext x
        simp only [left, right, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro (⟨hx, hlt⟩ | ⟨hx, hgt⟩)
          · exact ⟨hlt.ne, hx⟩
          · exact ⟨hgt.ne', hx⟩
        · rintro ⟨hxz, hx⟩
          rcases lt_or_gt_of_ne hxz with hlt | hgt
          · exact Or.inl ⟨hx, hlt⟩
          · exact Or.inr ⟨hx, hgt⟩
      have hcard : left.card + right.card + 1 = zeros.card := by
        rw [← Finset.card_union_of_disjoint hdisjoint, hunion, Finset.card_erase_add_one hz]
      have hcardReal : (left.card : ℝ) + (right.card : ℝ) + 1 = (zeros.card : ℝ) := by
        exact_mod_cast hcard
      have hjump : |(r₁ - l₂) * ψ z| ≤ K := by
        rcases hr₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl <;>
          first | simpa using hK | simpa using (hψ z (Ioo_subset_Icc_self hzab))
      have hadd := integral_add_adjacent_intervals
        (intervalIntegrable_negativeIndicator_mul hf hc a z)
        (intervalIntegrable_negativeIndicator_mul hf hc z b)
      refine ⟨l, r, hl, hr, hla, hrb, ?_⟩
      rw [← hadd, show
        (∫ x in a..z, negativeIndicator f x * ψ' x) +
          (∫ x in z..b, negativeIndicator f x * ψ' x) - (r * ψ b - l * ψ a) =
        ((∫ x in a..z, negativeIndicator f x * ψ' x) - (r₁ * ψ z - l * ψ a)) +
          ((∫ x in z..b, negativeIndicator f x * ψ' x) - (r * ψ b - l₂ * ψ z)) +
          (r₁ - l₂) * ψ z by ring]
      refine (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _) |>.trans ?_
      calc
        _ ≤ (left.card : ℝ) * K + (right.card : ℝ) * K + K := by gcongr
        _ = (zeros.card : ℝ) * K := by rw [← hcardReal]; ring

/-- On a closed period with nonzero endpoints, the endpoint contributions cancel. -/
theorem negativeIndicator_periodIntegral_le {f ψ ψ' : ℝ → ℝ}
    (hf : Continuous f) (hderiv : ∀ x, HasDerivAt ψ (ψ' x) x) (hc : Continuous ψ')
    {K a b : ℝ} (hK : 0 ≤ K) (hab : a < b) (hψ : ∀ x ∈ Icc a b, |ψ x| ≤ K)
    (hfperiod : f a = f b) (hψperiod : ψ a = ψ b) (ha : f a ≠ 0)
    (zeros : Finset ℝ) (hzeros : ∀ z, z ∈ zeros ↔ z ∈ Ioo a b ∧ f z = 0) :
    |∫ x in a..b, negativeIndicator f x * ψ' x| ≤ (zeros.card : ℝ) * K := by
  obtain ⟨l, r, _, _, hl, hr, hbound⟩ :=
    negativeIndicator_intervalIntegral_sub_traces_le hf hderiv hc hK hab hψ zeros hzeros
  have heq : l = r := by rw [hl ha, hr (hfperiod ▸ ha), negativeIndicator, negativeIndicator, hfperiod]
  simpa [heq, hψperiod] using hbound

private theorem shortInterval_zeros {f : UnitAddCircle → ℝ} {a b : ℝ}
    (hlen : b ≤ a + 1) (hfinite : {t | f t = 0}.Finite) :
    ∃ zeros : Finset ℝ, (∀ z, z ∈ zeros ↔ z ∈ Ioo a b ∧ f z = 0) ∧
      zeros.card ≤ {t | f t = 0}.ncard := by
  let roots := {z : ℝ | z ∈ Ioo a b ∧ f z = 0}
  have hm : MapsTo ((↑) : ℝ → UnitAddCircle) roots {t | f t = 0} := fun _ hz => hz.2
  have hinj : InjOn ((↑) : ℝ → UnitAddCircle) roots := by
    intro x hx y hy hxy
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
      ⟨hx.1.1.le, hx.1.2.trans_le hlen⟩ ⟨hy.1.1.le, hy.1.2.trans_le hlen⟩).mp hxy
  have hroots := hfinite.of_injOn hm hinj
  refine ⟨hroots.toFinset, fun z => hroots.mem_toFinset, ?_⟩
  rw [← ncard_eq_toFinset_card _ hroots]
  exact ncard_le_ncard_of_injOn _ hm hinj hfinite

/-- A test vanishing at the ends of a short interval sees at most one unit of
variation for each zero on the parameter circle. -/
theorem negativeIndicator_shortIntervalIntegral_le {f : UnitAddCircle → ℝ}
    (hf : Continuous f) (hfinite : {t | f t = 0}.Finite) {ψ ψ' : ℝ → ℝ}
    (hderiv : ∀ x, HasDerivAt ψ (ψ' x) x) (hc : Continuous ψ')
    {K a b : ℝ} (hK : 0 ≤ K) (hab : a < b) (hlen : b ≤ a + 1)
    (hψ : ∀ x ∈ Icc a b, |ψ x| ≤ K) (ha : ψ a = 0) (hb : ψ b = 0) :
    |∫ x in a..b, negativeIndicator f (x : UnitAddCircle) * ψ' x| ≤
      ({t | f t = 0}.ncard : ℝ) * K := by
  obtain ⟨zeros, hzeros, hcard⟩ := shortInterval_zeros hlen hfinite
  obtain ⟨l, r, _, _, _, _, hbound⟩ :=
    negativeIndicator_intervalIntegral_sub_traces_le
      (hf.comp (AddCircle.continuous_mk' 1)) hderiv hc hK hab hψ zeros hzeros
  calc
    _ ≤ (zeros.card : ℝ) * K := by simpa [ha, hb] using hbound
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hK

/-- The distributional variation of a negative sublevel indicator on the circle
is at most the number of distinct zeros of the underlying function. -/
theorem negativeIndicator_circleIntegral_le {f ψ δ : UnitAddCircle → ℝ}
    (hf : Continuous f) (hfinite : {t | f t = 0}.Finite)
    (hnonzero : ∃ t, f t ≠ 0) (hδ : Continuous δ)
    (hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ψ (y : UnitAddCircle)) (δ x) x)
    {K : ℝ} (hK : 0 ≤ K) (hψ : ∀ t, |ψ t| ≤ K) :
    |∫ t, negativeIndicator f t * δ t| ≤ ({t | f t = 0}.ncard : ℝ) * K := by
  obtain ⟨t, ht⟩ := hnonzero
  let a : ℝ := AddCircle.equivIco (1 : ℝ) 0 t
  have ha : f (a : UnitAddCircle) ≠ 0 := by simpa [a] using ht
  obtain ⟨zeros, hzeros, hcard⟩ :=
    shortInterval_zeros (a := a) (b := a + 1) le_rfl hfinite
  rw [← UnitAddCircle.intervalIntegral_preimage a (fun t => negativeIndicator f t * δ t)]
  calc
    _ ≤ (zeros.card : ℝ) * K :=
      negativeIndicator_periodIntegral_le (f := fun x : ℝ => f (x : UnitAddCircle))
        (hf.comp (AddCircle.continuous_mk' 1)) hderiv
        (hδ.comp (AddCircle.continuous_mk' 1)) hK (lt_add_of_pos_right a zero_lt_one) (fun x _ => hψ x)
        (congrArg f (AddCircle.coe_add_period (1 : ℝ) a).symm)
        (congrArg ψ (AddCircle.coe_add_period (1 : ℝ) a).symm) ha zeros hzeros
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hK

end MinMax
