import MinMax.FlatTorus.TorusPolyhedralBoundaryKernel
import MinMax.FlatTorus.TorusPolyhedralFlatCompletion
import MinMax.FlatTorus.TorusPolyhedralSaturation
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Mod-two reduction of projected polyhedral boundaries -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

/-- The subgroup of projected one-chains that are boundaries of projected two-chains. -/
noncomputable abbrev TorusPolyhedralBoundaries (basis : LatticeBasis) :=
  (torusPolyhedralBoundary basis).range

/-- The subgroup of even projected polyhedral boundaries. -/
noncomputable def evenTorusPolyhedralBoundaries (basis : LatticeBasis) :
    AddSubgroup (TorusPolyhedralBoundaries basis) :=
  (nsmulAddMonoidHom (2 : ℕ) : TorusPolyhedralBoundaries basis →+ TorusPolyhedralBoundaries basis).range

/-- Projected polyhedral boundaries reduced modulo twice a boundary. -/
abbrev TorusPolyhedralBoundariesModTwo (basis : LatticeBasis) :=
  TorusPolyhedralBoundaries basis ⧸ evenTorusPolyhedralBoundaries basis

/-- Equal polyhedral parity classes have oriented boundaries differing by
twice an oriented polyhedral boundary. -/
theorem torusPolyhedralParity_eq_iff_even_polyhedral_boundary (u v : torusPolyhedralDensities basis) :
    torusPolyhedralParity u = torusPolyhedralParity v ↔ ∃ w : torusPolyhedralDensities basis,
      torusPolyhedralBoundary basis u - torusPolyhedralBoundary basis v =
        torusPolyhedralBoundary basis w + torusPolyhedralBoundary basis w := by
  constructor
  · intro h
    have hu := ae_integer_of_mem_torusPolyhedralDensities u.property
    have hv := ae_integer_of_mem_torusPolyhedralDensities v.property
    obtain ⟨w, hw, hB⟩ := (densityParityFilling_project_eq_iff_even_areaDensityBoundary _ _ hu hv).mp h
    obtain ⟨k, hk, _⟩ := exists_integerConstant_of_same_areaDensityBoundary (ae_integerDensity_sub hu hv)
      (ae_integerDensity_add hw hw) (fun ω => by rw [map_sub, map_add, hB, two_mul])
    have hwTwo : (2 : ℝ) • w ∈ torusPolyhedralDensities basis := by
      have hwEq : (2 : ℝ) • w = (u.val - v.val) - Lp.const 1 (latticeArea basis) (k : ℝ) := by
        rw [two_smul, ← hk]
        abel
      rw [hwEq]
      exact sub_mem (sub_mem u.property v.property) (torusPolyhedralDensities_const_int k)
    let W : torusPolyhedralDensities basis := ⟨w, mem_torusPolyhedralDensities_of_two_smul_mem hw hwTwo⟩
    refine ⟨W, ?_⟩
    rw [← map_sub]
    apply (existsUnique_torusPolyhedralBoundary (u - v)).unique (torusPolyhedralBoundary_apply (u - v))
    intro ω
    let U := torusPolyhedralBoundary basis W
    change areaDensityBoundary ω.val ω.property (u.val - v.val) = vectorMeasureOneFormEval (U.val + U.val) ω.val
    rw [map_sub, hB, vectorMeasureOneFormEval_add _ _ ω.val.continuous.measurable ω.val.norm_coe_le_norm,
      ← torusPolyhedralBoundary_apply W ω, two_mul]
  · rintro ⟨w, h⟩
    exact torusPolyhedralParity_eq_of_even_polyhedral_boundary u v w h

private noncomputable def parityOfBoundary (U : TorusPolyhedralBoundaries basis) :
    IndicatorFilling.ComplementQuotient (latticeArea basis) :=
  torusPolyhedralParity U.property.choose

private theorem parityOfBoundary_eq_of_evenDifference (U V W : TorusPolyhedralBoundaries basis)
    (h : U - V = W + W) : parityOfBoundary U = parityOfBoundary V := by
  apply torusPolyhedralParity_eq_of_even_polyhedral_boundary _ _ W.property.choose
  rw [U.property.choose_spec, V.property.choose_spec, W.property.choose_spec]
  exact congrArg (fun Z : TorusPolyhedralBoundaries basis => Z.val) h

/-- Mod-two polyhedral boundary classes map to unoriented torus fillings. -/
noncomputable def torusParityOfPolyhedralBoundary :
    TorusPolyhedralBoundariesModTwo basis → IndicatorFilling.ComplementQuotient (latticeArea basis) :=
  Quotient.lift parityOfBoundary fun U V h => by
    have he : (QuotientAddGroup.mk U : TorusPolyhedralBoundariesModTwo basis) = QuotientAddGroup.mk V :=
      Quotient.sound h
    have hMem : U - V ∈ evenTorusPolyhedralBoundaries basis :=
      QuotientAddGroup.eq_iff_sub_mem.mp he
    obtain ⟨W, hW⟩ := hMem
    have hDiff : U - V = W + W := by
      change 2 • W = U - V at hW
      rw [← hW, two_nsmul]
    exact parityOfBoundary_eq_of_evenDifference U V W hDiff

/-- The map on a boundary is exactly the parity of any polyhedral filling of it. -/
theorem torusParityOfPolyhedralBoundary_mk_boundary (u : torusPolyhedralDensities basis) :
    torusParityOfPolyhedralBoundary (basis := basis)
      (QuotientAddGroup.mk ⟨torusPolyhedralBoundary basis u, ⟨u, rfl⟩⟩) = torusPolyhedralParity u := by
  let U : TorusPolyhedralBoundaries basis := ⟨torusPolyhedralBoundary basis u, ⟨u, rfl⟩⟩
  change parityOfBoundary U = torusPolyhedralParity u
  apply torusPolyhedralParity_eq_of_even_polyhedral_boundary _ _ 0
  rw [U.property.choose_spec]
  simp [U]

/-- Mod-two reduction of oriented projected boundaries injects into the
unoriented torus filling classes. -/
theorem torusParityOfPolyhedralBoundary_injective :
    Function.Injective (torusParityOfPolyhedralBoundary (basis := basis)) := by
  intro U V h
  obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective U
  obtain ⟨V, rfl⟩ := QuotientAddGroup.mk_surjective V
  change torusPolyhedralParity U.property.choose = torusPolyhedralParity V.property.choose at h
  obtain ⟨W, hW⟩ := (torusPolyhedralParity_eq_iff_even_polyhedral_boundary _ _).mp h
  rw [QuotientAddGroup.eq_iff_sub_mem]
  refine ⟨⟨torusPolyhedralBoundary basis W, ⟨W, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  change 2 • torusPolyhedralBoundary basis W = U.val - V.val
  rw [two_nsmul, ← hW, U.property.choose_spec, V.property.choose_spec]

/-- The image of reduction modulo twice a polyhedral boundary is precisely
the projected polyhedral parity classes. -/
theorem range_torusParityOfPolyhedralBoundary :
    range (torusParityOfPolyhedralBoundary (basis := basis)) = range torusPolyhedralParity := by
  apply Subset.antisymm
  · rintro _ ⟨U, rfl⟩
    obtain ⟨V, rfl⟩ := QuotientAddGroup.mk_surjective U
    exact ⟨V.property.choose, rfl⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨_, torusParityOfPolyhedralBoundary_mk_boundary u⟩

/-- The polyhedral reduction map has dense image in the torus flat space. -/
theorem denseRange_torusParityOfPolyhedralBoundary :
    letI := torusIndicatorFlatMetric (basis := basis)
    DenseRange (torusParityOfPolyhedralBoundary (basis := basis)) := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  change Dense (range (torusParityOfPolyhedralBoundary (basis := basis)))
  rw [range_torusParityOfPolyhedralBoundary]
  exact denseRange_torusPolyhedralParity

end MinMax.FlatTorus
