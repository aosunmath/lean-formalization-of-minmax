import MinMax.FlatTorus.LocalOrbitGeometry
import MinMax.FlatTorus.QuotientBoundaryMeasure
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient

/-! # The covering of the regular locus of an affine torus quotient -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Set Topology unitInterval

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The quotient orbits with trivial affine stabilizer. -/
def regularOrbitLocus : letI := A.torusMulAction; Set (TorusOrbit G basis) :=
  letI := A.torusMulAction
  torusOrbitProjection G basis '' {x | MulAction.stabilizer G x = ⊥}

/-- Every representative of a regular orbit has trivial stabilizer. -/
theorem stabilizer_eq_bot_of_projection_mem_regularOrbitLocus (x : Torus basis) :
    letI := A.torusMulAction
    torusOrbitProjection G basis x ∈ A.regularOrbitLocus → MulAction.stabilizer G x = ⊥ := by
  let _ := A.torusMulAction
  rintro ⟨y, hy, h⟩
  have hOrbit : MulAction.orbitRel G (Torus basis) x y := Quotient.exact' h.symm
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hOrbit)
  rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj, show MulAction.stabilizer G y = ⊥ from hy,
    Subgroup.map_bot]

variable [Finite G]

/-- A sufficiently small torus ball over a regular orbit projects isometrically. -/
theorem exists_isometry_projection_ball_of_regularOrbit (x : Torus basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    torusOrbitProjection G basis x ∈ A.regularOrbitLocus →
      ∃ r > (0 : ℝ), Isometry (fun y : Metric.ball x r => torusOrbitProjection G basis y.val) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hx
  have hStab := A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus x hx
  have hFree (g : G) (hg : A.smulHomeomorph g x = x) : g = 1 := by
    have hm : g ∈ MulAction.stabilizer G x := hg
    rwa [hStab, Subgroup.mem_bot] at hm
  obtain ⟨r, hr, hIso, _⟩ := A.exists_quotientBoundaryMeasure_apply_of_trivial_stabilizer
    (0 : MeasureTheory.VectorMeasure (Torus basis) Plane) (by simp) x hFree
  exact ⟨r, hr, hIso⟩

/-- The affine quotient projection is a covering map over its regular locus. -/
theorem isCoveringMapOn_regularOrbitLocus :
    letI := A.torusMulAction
    IsCoveringMapOn (torusOrbitProjection G basis) A.regularOrbitLocus := by
  let _ := A.torusMulAction
  let _ : ContinuousConstSMul G (Torus basis) := ⟨fun g => (A.isometry_smul g).continuous⟩
  exact isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := Torus basis)

/-- Every path in the regular locus has a unique continuous lift from
each chosen starting point over its initial orbit. -/
theorem existsUnique_lift_of_regularOrbitPath : letI := A.torusMulAction
    ∀ (γ : C(I, TorusOrbit G basis)) (x : Torus basis),
      (∀ t, γ t ∈ A.regularOrbitLocus) → torusOrbitProjection G basis x = γ 0 →
      ∃! Γ : C(I, Torus basis), (∀ t, torusOrbitProjection G basis (Γ t) = γ t) ∧ Γ 0 = x := by
  let _ := A.torusMulAction
  intro γ x hγ hx
  let U := A.regularOrbitLocus
  let q := torusOrbitProjection G basis
  let p : q ⁻¹' U → U := U.restrictPreimage q
  have hp : IsCoveringMap p := A.isCoveringMapOn_regularOrbitLocus.isCoveringMap_restrictPreimage
  let γ' : C(I, U) := ⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩
  let x' : q ⁻¹' U := ⟨x, by change q x ∈ U; rw [show q x = γ 0 from hx]; exact hγ 0⟩
  have hx' : γ' 0 = p x' := Subtype.ext hx.symm
  let Γ := hp.liftPath γ' x' hx'
  let Γ₀ : C(I, Torus basis) := ⟨fun t => (Γ t).val, continuous_subtype_val.comp Γ.continuous⟩
  refine ⟨Γ₀, ⟨fun t => ?_, congrArg Subtype.val (hp.liftPath_zero γ' x' hx')⟩, ?_⟩
  · exact congrArg Subtype.val (congrFun (hp.liftPath_lifts γ' x' hx') t)
  · intro H ⟨hH, hxH⟩
    have hHU (t : I) : H t ∈ q ⁻¹' U := by
      change q (H t) ∈ U
      rw [show q (H t) = γ t from hH t]
      exact hγ t
    let H' : C(I, q ⁻¹' U) := ⟨fun t => ⟨H t, hHU t⟩, H.continuous.subtype_mk hHU⟩
    have hComp : p ∘ H' = γ' := funext fun t => Subtype.ext (hH t)
    have h₀ : H' 0 = x' := Subtype.ext hxH
    have hEq : H' = Γ := (hp.eq_liftPath_iff' hx').mpr ⟨hComp, h₀⟩
    ext t
    exact congrArg Subtype.val (congrArg (fun f : C(I, q ⁻¹' U) => f t) hEq)

/-- The interior of a quotient arc lifts on the regular covering, with a
specified lift of any interior point. -/
theorem existsUnique_lift_of_regularOrbitArcInterior : letI := A.torusMulAction
    ∀ (γ : C(I, TorusOrbit G basis)) (t₀ : Ioo (0 : ℝ) 1) (x : Torus basis),
      (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
      torusOrbitProjection G basis x = γ ⟨t₀, Ioo_subset_Icc_self t₀.property⟩ →
      ∃! Γ : C(Ioo (0 : ℝ) 1, Torus basis), Γ t₀ = x ∧
        ∀ t : Ioo (0 : ℝ) 1,
          torusOrbitProjection G basis (Γ t) = γ ⟨t, Ioo_subset_Icc_self t.property⟩ := by
  let _ := A.torusMulAction
  intro γ t₀ x hγ hx
  let D := Ioo (0 : ℝ) 1
  let j : C(D, I) := ⟨fun t => ⟨t, Ioo_subset_Icc_self t.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let _ : ContractibleSpace D := (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨t₀, t₀.property⟩
  let _ : LocallyPathConnectedSpace D := isOpen_Ioo.locallyPathConnectedSpace
  have hf (t : D) : (γ.comp j) t ∈ A.regularOrbitLocus := hγ (j t) t.property
  obtain ⟨Γ, ⟨hΓ₀, hΓ⟩, hu⟩ :=
    A.isCoveringMapOn_regularOrbitLocus.existsUnique_continuousMap_lifts (γ.comp j) hx hf
  exact ⟨Γ, ⟨hΓ₀, congrFun hΓ⟩, fun F ⟨hF₀, hF⟩ => hu F ⟨hF₀, funext hF⟩⟩

end MinMax.FlatTorus.AffineTorusAction
