import MinMax.VolumeSpectrum.EquivariantSphere
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The projective map induced by an odd sphere map

The quotient of the unit sphere by its antipodal involution carries the
quotient topology. An odd sphere map on a double cover identifies that cover
with the pullback of the antipodal projection.
-/

namespace MinMax.EquivariantSphere

open Function Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- The unit sphere, represented by the vectors of norm one. -/
abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := {v : E // ‖v‖ = 1}

/-- The antipodal transformation on the unit sphere. -/
def antipode (v : UnitSphere E) : UnitSphere E :=
  ⟨-v.val, (norm_neg v.val).trans v.property⟩

theorem antipode_antipode (v : UnitSphere E) : antipode (antipode v) = v :=
  Subtype.ext (neg_neg v.val)

/-- The equivalence relation identifying antipodal points. -/
def antipodalSetoid (E : Type*) [NormedAddCommGroup E] : Setoid (UnitSphere E) where
  r v w := v = w ∨ v = antipode w
  iseqv :=
    ⟨fun _ => Or.inl rfl, fun h => by
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ((antipode_antipode _).symm.trans (congrArg antipode h).symm),
      fun hab hbc => by
        rcases hab with rfl | hab
        · exact hbc
        rcases hbc with rfl | hbc
        · exact Or.inr hab
        · exact Or.inl (hab.trans ((congrArg antipode hbc).trans (antipode_antipode _)))⟩

/-- Real projective space in its antipodal-sphere presentation. -/
abbrev AntipodalQuotient (E : Type*) [NormedAddCommGroup E] := Quotient (antipodalSetoid E)

/-- The antipodal quotient map from the unit sphere. -/
def projectivize (v : UnitSphere E) : AntipodalQuotient E := Quotient.mk'' v

theorem continuous_antipode : Continuous (antipode : UnitSphere E → UnitSphere E) :=
  (continuous_neg.comp continuous_subtype_val).subtype_mk (fun v =>
    (norm_neg v.val).trans v.property)

theorem projectivize_eq_iff {v w : UnitSphere E} :
    projectivize v = projectivize w ↔ v = w ∨ v = antipode w :=
  Quotient.eq''

theorem isOpenQuotientMap_projectivize : IsOpenQuotientMap (projectivize : UnitSphere E → _) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', ?_⟩
  intro u hu
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen (projectivize ⁻¹' (projectivize '' u))
  have heq : projectivize ⁻¹' (projectivize '' u) = u ∪ antipode ⁻¹' u := by
    ext v
    constructor
    · rintro ⟨w, hw, he⟩
      rcases projectivize_eq_iff.mp he with rfl | hwv
      · exact Or.inl hw
      · right
        change antipode v ∈ u
        exact hwv ▸ hw
    · rintro (hv | hv)
      · exact ⟨v, hv, rfl⟩
      · exact ⟨antipode v, hv, projectivize_eq_iff.mpr (Or.inr rfl)⟩
  rw [heq]
  exact hu.union (hu.preimage continuous_antipode)

instance : T2Space (AntipodalQuotient E) := by
  apply (t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_projectivize).mpr
  simpa only [projectivize_eq_iff, ← Set.ofPred_or, Function.comp_apply] using
    (isClosed_eq continuous_fst continuous_snd).union
      (isClosed_eq continuous_fst (continuous_antipode.comp continuous_snd))

/-- An odd unit map descends to the base and identifies the original double
cover with the pullback of the projective quotient map. -/
theorem exists_projective_pullback [NormedSpace ℝ E] {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]
    {π : Y → X} {τ : Y → Y} (hπ : IsQuotientMap π)
    (hproj : ∀ y, π (τ y) = π y) (hfiber : ∀ {y z}, π y = π z → y = z ∨ y = τ z)
    {F : Y → E} (hF : Continuous F) (hunit : ∀ y, ‖F y‖ = 1) (hodd : ∀ y, F (τ y) = -F y) :
    ∃ b : C(X, AntipodalQuotient E),
      ∃ e : Y ≃ₜ {x : X × UnitSphere E // b x.1 = projectivize x.2},
        (∀ y, (e y).val.1 = π y) ∧ (∀ y, (e y).val.2.val = F y) := by
  let unit (y : Y) : UnitSphere E := ⟨F y, hunit y⟩
  have hunit_cont : Continuous unit := hF.subtype_mk hunit
  have hunitτ (y : Y) : unit (τ y) = antipode (unit y) := Subtype.ext (hodd y)
  let projMap : C(Y, AntipodalQuotient E) :=
    ⟨projectivize ∘ unit, continuous_quotient_mk'.comp hunit_cont⟩
  have hfactors : FactorsThrough projMap π := by
    intro y z h
    rcases hfiber h with rfl | h
    · rfl
    · change projectivize (unit y) = projectivize (unit z)
      rw [h]
      exact Quotient.sound (show unit (τ z) = unit z ∨ unit (τ z) = antipode (unit z)
        from Or.inr (hunitτ z))
  let πc : C(Y, X) := ⟨π, hπ.continuous⟩
  have hπc : IsQuotientMap πc := hπ
  let b := hπc.lift projMap hfactors
  have hb (y : Y) : b (π y) = projectivize (unit y) :=
    congrArg (fun f : C(Y, AntipodalQuotient E) => f y) (hπc.lift_comp projMap hfactors)
  let Pullback := {x : X × UnitSphere E // b x.1 = projectivize x.2}
  let lift : Y → Pullback := fun y => ⟨(π y, unit y), hb y⟩
  have hinj : Injective lift := by
    intro y z he
    rcases hfiber (congrArg (fun x : Pullback => x.val.1) he) with h | h
    · exact h
    · have hz : F z = -F z := (congrArg (fun x : Pullback => x.val.2.val) he).symm.trans
        ((congrArg F h).trans (hodd z))
      have hzero : (2 : ℝ) • F z = 0 := by
        rw [two_smul]
        nth_rw 1 [hz]
        exact neg_add_cancel _
      have hFz : F z = 0 := (smul_eq_zero.mp hzero).resolve_left two_ne_zero
      exact (zero_ne_one (by simpa only [hFz, norm_zero] using hunit z)).elim
  have hsurj : Surjective lift := by
    rintro ⟨⟨x, v⟩, hx⟩
    obtain ⟨y, rfl⟩ := hπ.surjective x
    have hv : projectivize (unit y) = projectivize v := (hb y).symm.trans hx
    have hrel : unit y = v ∨ unit y = antipode v := Quotient.exact hv
    rcases hrel with h | h
    · exact ⟨y, Subtype.ext (Prod.ext rfl h)⟩
    · refine ⟨τ y, Subtype.ext (Prod.ext (hproj y) ?_)⟩
      change unit (τ y) = v
      rw [hunitτ, h, antipode_antipode]
  let e := Equiv.ofBijective lift ⟨hinj, hsurj⟩
  have hcont : Continuous e := (hπ.continuous.prodMk hunit_cont).subtype_mk (fun y => hb y)
  exact ⟨b, hcont.homeoOfEquivCompactToT2, fun _ => rfl, fun _ => rfl⟩

end MinMax.EquivariantSphere
