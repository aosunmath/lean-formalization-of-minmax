import MinMax.FlatTorus.LocalOrbitGeometry
import MinMax.FlatTorus.QuotientIndicatorFlatMetric
import MinMax.FlatTorus.QuotientSpectrum
import MinMax.FlatTorus.Spectrum

/-! # The torus polygon formula as the order-one quotient case -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open scoped ENNReal

/-- The one-element group used for the trivial affine action. -/
abbrev TrivialGroup := Multiplicative (ZMod 1)

/-- The affine action of the one-element group. -/
noncomputable def trivialAction (basis : LatticeBasis) : AffineTorusAction TrivialGroup basis where
  linear := 1
  lattice_mem _ z := z.property
  translation _ := 0
  translation_mul _ _ := by simp

theorem trivialAction_effective (basis : LatticeBasis) :
    ∀ g : TrivialGroup, (trivialAction basis).linear g = 1 → (trivialAction basis).translation g = 0 → g = 1 :=
  fun g _ _ => Subsingleton.elim g 1

private theorem trivialGroup_smul {X : Type*} [MulAction TrivialGroup X] (g : TrivialGroup) (x : X) :
    g • x = x := by
  rw [Subsingleton.elim g (1 : TrivialGroup), one_smul]

private theorem trivialGroup_orbitRel_iff {X : Type*} [MulAction TrivialGroup X] (x y : X) :
    MulAction.orbitRel TrivialGroup X x y ↔ x = y := by
  constructor
  · rintro ⟨g, hg⟩
    exact hg.symm.trans (trivialGroup_smul g y)
  · rintro rfl
    exact ⟨1, one_smul _ _⟩

private noncomputable def trivialGroupOrbitEquiv (X : Type*) [MulAction TrivialGroup X] :
    MulAction.orbitRel.Quotient TrivialGroup X ≃ X where
  toFun := Quotient.lift id fun x y h => (trivialGroup_orbitRel_iff x y).mp h
  invFun := Quotient.mk''
  left_inv x := Quotient.inductionOn' x fun _ => rfl
  right_inv _ := rfl

/-- Every torus polygon is invariant under the one-element group. -/
noncomputable def trivialInvariantPolygon {basis : LatticeBasis} (P : LatticePolygon basis) :
    @InvariantPolygon TrivialGroup basis _ (trivialAction basis).frequencyMulAction := by
  let _ := (trivialAction basis).frequencyMulAction
  exact ⟨P, fun g _ h => by simpa only [trivialGroup_smul g] using h⟩

/-- All lattice points are compatible, and each constitutes a single orbit
for the trivial action. -/
theorem orbitCount_trivialAction {basis : LatticeBasis}
    (P : @InvariantPolygon TrivialGroup basis _ (trivialAction basis).frequencyMulAction) :
    letI := (trivialAction basis).frequencyMulAction
    P.orbitCount (trivialAction basis).frequencyPhase = P.polygon.latticePointCount := by
  let A := trivialAction basis
  let _ := A.frequencyMulAction
  have hCompatible (z : lattice basis) : A.frequencyPhase.Compatible z := by
    intro g _
    rw [Subsingleton.elim g (1 : TrivialGroup), FrequencyPhase.phase_one]
  let S := A.frequencyPhase.compatibleFrequencies P.frequencies
  let e : S ≃ P.polygon.latticePoints :=
    { toFun := fun z => ⟨z.val, z.property.1⟩
      invFun := fun z => ⟨z.val, z.property, hCompatible z.val⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card (MulAction.orbitRel.Quotient TrivialGroup S) =
    Fintype.card P.polygon.latticePoints
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((trivialGroupOrbitEquiv S).trans e)

theorem quotientCost_trivialAction {basis : LatticeBasis}
    (P : @InvariantPolygon TrivialGroup basis _ (trivialAction basis).frequencyMulAction) :
    letI := (trivialAction basis).frequencyMulAction
    P.quotientCost = P.polygon.halfPerimeter := by
  let _ := (trivialAction basis).frequencyMulAction
  rw [InvariantPolygon.quotientCost, Nat.card_eq_fintype_card, Fintype.card_unique]
  simp

/-- The order-one quotient polygon infimum is the ordinary torus polygon
infimum, including the same threshold and perimeter normalization. -/
theorem quotientPolygonWidth_trivialAction (basis : LatticeBasis) (p : ℕ) :
    letI := (trivialAction basis).frequencyMulAction
    quotientPolygonWidth (trivialAction basis).frequencyPhase p = polygonWidth basis p := by
  let A := trivialAction basis
  let _ := A.frequencyMulAction
  apply le_antisymm
  · apply le_iInf
    intro P
    let Q := trivialInvariantPolygon P.val
    have hQ : p + 1 ≤ Q.orbitCount A.frequencyPhase := by
      rw [orbitCount_trivialAction]
      exact P.property
    have h := iInf_le
      (fun R : {R : InvariantPolygon TrivialGroup basis // p + 1 ≤ R.orbitCount A.frequencyPhase} =>
        R.val.quotientCost) ⟨Q, hQ⟩
    exact h.trans_eq (quotientCost_trivialAction Q)
  · apply le_iInf
    intro Q
    have hQ : p + 1 ≤ Q.val.polygon.latticePointCount := by
      simpa only [orbitCount_trivialAction] using Q.property
    rw [quotientCost_trivialAction]
    exact iInf_le (fun P : {P : LatticePolygon basis // p + 1 ≤ P.latticePointCount} =>
      P.val.halfPerimeter) ⟨Q.val.polygon, hQ⟩

/-- The quotient projection for the trivial group preserves distance. -/
theorem isometry_torusOrbitProjection_trivialAction (basis : LatticeBasis) :
    letI := (trivialAction basis).torusMulAction
    letI := (trivialAction basis).orbitMetric
    Isometry (torusOrbitProjection TrivialGroup basis) := by
  let A := trivialAction basis
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  apply Isometry.of_dist_eq
  intro x y
  change dist (Quotient.mk'' x : TorusOrbit TrivialGroup basis) (Quotient.mk'' y) = dist x y
  change orbitRepresentativeDist TrivialGroup (Torus basis) x y = dist x y
  obtain ⟨g, hg⟩ := exists_orbitRepresentativeDist_eq TrivialGroup (Torus basis) x y
  simpa only [trivialGroup_smul g] using hg

/-- Trivial quotient area is the pushforward of the original torus area
by its bijective isometric projection. -/
theorem torusOrbitArea_trivialAction (basis : LatticeBasis) :
    letI := (trivialAction basis).torusMulAction
    torusOrbitArea TrivialGroup basis = (latticeArea basis).map (torusOrbitProjection TrivialGroup basis) := by
  let _ := (trivialAction basis).torusMulAction
  rw [torusOrbitArea, Nat.card_eq_fintype_card, Fintype.card_unique]
  simp

/-- Every torus indicator is the pullback of a filling on the quotient
by the one-element group. -/
theorem surjective_liftTorusOrbitFilling_trivialAction (basis : LatticeBasis) :
    letI := (trivialAction basis).torusMulAction
    Surjective (liftTorusOrbitFilling (G := TrivialGroup) (basis := basis)) := by
  let A := trivialAction basis
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let e : Torus basis ≃ᵢ TorusOrbit TrivialGroup basis := {
    toEquiv := (trivialGroupOrbitEquiv (Torus basis)).symm
    isometry_toFun := isometry_torusOrbitProjection_trivialAction basis }
  let E := e.toHomeomorph.toMeasurableEquiv
  let μ := latticeArea basis
  let ν := torusOrbitArea TrivialGroup basis
  have hE : MeasurePreserving E μ ν := by
    refine ⟨E.measurable, ?_⟩
    change μ.map (torusOrbitProjection TrivialGroup basis) = ν
    exact (torusOrbitArea_trivialAction basis).symm
  intro f
  let u := f.val ∘ E.symm
  have hu : MemLp u 1 ν := (Lp.memLp f.val).comp_measurePreserving hE.symm
  let g : IndicatorFilling ν := ⟨hu.toLp u, by
    filter_upwards [hu.coeFn_toLp, hE.symm.quasiMeasurePreserving.ae f.property] with q hq h01
    rw [hq]
    exact h01⟩
  refine ⟨g, Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [liftTorusOrbitFilling_ae g, hE.quasiMeasurePreserving.ae hu.coeFn_toLp] with x hx hg
  change (liftTorusOrbitFilling g).val x = g.val (E x) at hx
  change g.val (E x) = f.val (E.symm (E x)) at hg
  rw [hx, hg, E.symm_apply_apply]

/-- Lifting from the quotient by the one-element group identifies its
flat filling classes isometrically with the torus flat filling classes. -/
noncomputable def trivialQuotientFlatFillingEquiv (basis : LatticeBasis) :
    letI := (trivialAction basis).torusMulAction
    letI := quotientLiftedIndicatorFlatMetric (G := TrivialGroup) (basis := basis)
    letI := torusIndicatorFlatMetric (basis := basis)
    IndicatorFilling.ComplementQuotient (torusOrbitArea TrivialGroup basis) ≃ᵢ
      IndicatorFilling.ComplementQuotient (latticeArea basis) := by
  let _ := (trivialAction basis).torusMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := TrivialGroup) (basis := basis)
  let _ := torusIndicatorFlatMetric (basis := basis)
  let F := liftTorusOrbitFillingClass (G := TrivialGroup) (basis := basis)
  have hF : Isometry F := by
    apply Isometry.of_dist_eq
    intro a b
    change torusIndicatorFlatDist (F a) (F b) = torusIndicatorFlatDist (F a) (F b) / (Nat.card TrivialGroup : ℝ)
    rw [Nat.card_eq_fintype_card, Fintype.card_unique, Nat.cast_one, div_one]
  have hSurj : Surjective F := by
    intro c
    obtain ⟨f, rfl⟩ := Quotient.mk''_surjective c
    obtain ⟨g, rfl⟩ := surjective_liftTorusOrbitFilling_trivialAction basis f
    exact ⟨IndicatorFilling.project (torusOrbitArea TrivialGroup basis) g, liftTorusOrbitFillingClass_project g⟩
  exact { toEquiv := Equiv.ofBijective F ⟨hF.injective, hSurj⟩, isometry_toFun := hF }

end MinMax.FlatTorus.AffineTorusAction
