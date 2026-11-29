import MinMax.FlatTorus.QuotientFillingLift
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Descent of invariant indicators

A measurable representative of an almost-everywhere invariant indicator
can be made invariant everywhere by taking the intersection of its finite
orbit of level-one sets. Borel descent then gives a unique quotient filling.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Every almost-everywhere invariant torus indicator is the pullback of a
unique quotient indicator. -/
theorem existsUnique_quotientFilling_of_ae_affineInvariant
    (F : IndicatorFilling (latticeArea basis))
    (hF : ∀ g : G, ∀ᵐ x ∂latticeArea basis, F.val (A.smulHomeomorph g⁻¹ x) = F.val x) :
    letI := A.torusMulAction
    ∃! f : IndicatorFilling (torusOrbitArea G basis), liftTorusOrbitFilling f = F := by
  let := A.torusMulAction
  let := A.orbitMetric
  classical
  let μ := latticeArea basis
  let ν := torusOrbitArea G basis
  let q := torusOrbitProjection G basis
  have hq : Measurable q := (continuous_torusOrbitProjection G basis).measurable
  have hqSurj : Surjective q := Quotient.mk''_surjective
  let hFast := Lp.aestronglyMeasurable F.val
  let R := hFast.mk F.val
  have hR := hFast.ae_eq_mk
  let S := {x : Torus basis | ∀ g : G, R (g • x) = 1}
  have hS : MeasurableSet S := by
    have he : S = ⋂ g : G, {x : Torus basis | R (g • x) = 1} := by
      ext x
      simp [S]
    rw [he]
    exact MeasurableSet.iInter fun g => measurableSet_eq_fun
      (hFast.measurable_mk.comp (A.isometry_smul g).continuous.measurable) measurable_const
  have hSat (g : G) (x : Torus basis) : g • x ∈ S ↔ x ∈ S := by
    change (∀ k : G, R (k • g • x) = 1) ↔ (∀ k : G, R (k • x) = 1)
    constructor
    · intro h k
      simpa only [← mul_smul, mul_assoc, inv_mul_cancel, mul_one] using h (k * g⁻¹)
    · intro h k
      rw [← mul_smul]
      exact h (k * g)
  let T := q '' S
  have hPre : q ⁻¹' T = S := by
    apply subset_antisymm ?_ (subset_preimage_image q S)
    rintro x ⟨y, hy, he⟩
    obtain ⟨g, hg⟩ := Quotient.exact he
    change g • x = y at hg
    exact (hSat g x).mp (hg.symm ▸ hy)
  have hT : MeasurableSet T := (hq.measurableSet_preimage_iff_of_surjective hqSurj).mp (hPre.symm ▸ hS)
  let p : Lp ℝ 1 ν := indicatorConstLp 1 hT (measure_ne_top ν T) 1
  have hp : p =ᵐ[ν] T.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
  let f : IndicatorFilling ν := ⟨p, by
    filter_upwards [hp] with z hz
    by_cases h : z ∈ T
    · exact Or.inr (hz.trans (indicator_of_mem h _))
    · exact Or.inl (hz.trans (indicator_of_notMem h _))⟩
  have hAct (g : G) : ∀ᵐ x ∂μ, R (g • x) = F.val x := by
    have hmp := A.measurePreserving_flatArea_torusMulAction g
    filter_upwards [hmp.quasiMeasurePreserving.ae hR, hF g⁻¹] with x hx hInv
    rw [inv_inv] at hInv
    exact hx.symm.trans hInv
  have hQ : MeasurePreserving q μ ((Nat.card G : ℝ≥0∞) • ν) :=
    ⟨hq, map_latticeArea_torusOrbitProjection⟩
  have he : liftTorusOrbitFilling f = F := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [liftTorusOrbitFilling_ae f, hQ.quasiMeasurePreserving.ae
      (Measure.ae_smul_measure hp (Nat.card G : ℝ≥0∞)), ae_all_iff.mpr hAct, F.property]
      with x hx hpq hAll h01
    have hMem : q x ∈ T ↔ F.val x = 1 := by
      change x ∈ q ⁻¹' T ↔ _
      rw [hPre]
      constructor
      · intro hs
        exact (hAll 1).symm.trans (hs 1)
      · intro h g
        exact (hAll g).trans h
    change (liftTorusOrbitFilling f).val x = p (q x) at hx
    rw [hx, hpq]
    rcases h01 with h | h
    · exact (indicator_of_notMem (fun hx' => zero_ne_one (h.symm.trans (hMem.mp hx'))) _).trans h.symm
    · exact (indicator_of_mem (hMem.mpr h) _).trans h.symm
  exact ⟨f, he, fun j hj => liftTorusOrbitFilling_injective (hj.trans he.symm)⟩

/-- The quotient filling space is homeomorphic to the almost-everywhere
invariant subspace of torus fillings. -/
noncomputable def quotientFillingHomeomorphInvariant :
    letI := A.torusMulAction
    IndicatorFilling (torusOrbitArea G basis) ≃ₜ
      {F : IndicatorFilling (latticeArea basis) //
        ∀ g : G, ∀ᵐ x ∂latticeArea basis, F.val (A.smulHomeomorph g⁻¹ x) = F.val x} := by
  let := A.torusMulAction
  let source := IndicatorFilling (torusOrbitArea G basis)
  let target := {F : IndicatorFilling (latticeArea basis) //
    ∀ g : G, ∀ᵐ x ∂latticeArea basis, F.val (A.smulHomeomorph g⁻¹ x) = F.val x}
  let F (f : source) : target := ⟨liftTorusOrbitFilling f, fun g => A.ae_affineInvariant_liftTorusOrbitFilling g f⟩
  have hInj : Injective F := fun _ _ h => liftTorusOrbitFilling_injective (congrArg Subtype.val h)
  have hSurj : Surjective F := by
    intro f
    obtain ⟨g, hg, _⟩ := A.existsUnique_quotientFilling_of_ae_affineInvariant f.val f.property
    exact ⟨g, Subtype.ext hg⟩
  let e := Equiv.ofBijective F ⟨hInj, hSurj⟩
  refine ⟨e, continuous_liftTorusOrbitFilling.subtype_mk _, ?_⟩
  apply isEmbedding_liftTorusOrbitFilling.isInducing.continuous_iff.mpr
  change Continuous (liftTorusOrbitFilling ∘ (e.symm : target → source))
  have he : liftTorusOrbitFilling ∘ (e.symm : target → source) = Subtype.val :=
    funext fun f => congrArg (fun g : target => g.val) (e.apply_symm_apply f)
  rw [he]
  exact continuous_subtype_val

end MinMax.FlatTorus.AffineTorusAction
