import MinMax.FlatTorus.TorusPolyhedralBoundaryKernel
import MinMax.FlatTorus.TorusPolyhedralFlatCompletion
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Mod-two reduction of projected polyhedral boundaries -/

namespace MinMax.FlatTorus

open Set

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
