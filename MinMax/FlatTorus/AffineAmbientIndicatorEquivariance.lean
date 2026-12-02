import MinMax.FlatTorus.AffineFixedIndicatorClasses
import MinMax.FlatTorus.AffineAmbientPolyhedralFlatAction

/-! # Equivariance of the indicator boundary map in the ambient flat group -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set UniformSpace

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem torusIndicatorBoundaryInAmbientCompletion_of_polyhedralIndicator
    (f : IndicatorFilling (latticeArea basis)) (hf : f.val ∈ torusPolyhedralDensities basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ f) =
      (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis ⟨f.val, hf⟩) : TorusAmbientFlatChains basis) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let u : torusPolyhedralDensities basis := ⟨f.val, hf⟩
  have hP : torusPolyhedralParity u = IndicatorFilling.project (latticeArea basis) f := by
    unfold torusPolyhedralParity
    congr 1
    exact Subtype.ext (densityParity_eq_of_indicator f)
  rw [← hP, ← torusParityOfPolyhedralBoundary_boundaryModTwo u, torusIndicatorBoundaryInAmbientCompletion_polyhedral]
  change (torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis u) : TorusAmbientFlatChains basis) = _
  rw [torusPolyhedralBoundaryInclusion_boundaryModTwo]

private theorem pushPolyhedralBoundaryModTwo_unsigned (g : G) (u v : torusPolyhedralDensities basis)
    (hv : v.val = A.transportDensity g 1 u.val) :
    torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis (A.pushPolyhedralFilling g u)) =
      torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis v) := by
  let δ := LinearMap.det (A.linear g).toLinearMap
  rcases det_isometry_eq_one_or_neg_one (A.linear g) with h | h
  · have hEq : A.pushPolyhedralFilling g u = v := by
      apply Subtype.ext
      change A.transportDensity g δ u.val = v.val
      rw [show δ = 1 from h, hv]
    rw [hEq]
  · have hEq : A.pushPolyhedralFilling g u = -v := by
      apply Subtype.ext
      change A.transportDensity g δ u.val = -v.val
      rw [show δ = -1 from h, hv]
      simp [transportDensity]
    let Z := torusPolyhedralBoundary basis v
    rw [hEq, map_neg]
    exact (torusPolyhedralOneChainModTwo_eq_iff _ _).mpr ⟨-Z, by change -Z - Z = -Z + -Z; abel⟩

/-- Affine pushforward on the ambient flat group corresponds to unsigned
transport of the complement class of the filling. -/
theorem pushAmbientFlatChain_indicatorBoundary (g : G) :
    letI := torusAmbientPolyhedralFlatGroup basis
    ∀ c : IndicatorFilling.ComplementQuotient (latticeArea basis),
      A.pushAmbientFlatChain g (torusIndicatorBoundaryInAmbientCompletion basis c) =
        torusIndicatorBoundaryInAmbientCompletion basis (A.transportIndicatorComplementClass g c) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusIndicatorFlatMetric (basis := basis)
  let J := torusIndicatorBoundaryInAmbientCompletion basis
  let F := A.transportIndicatorComplementClass g
  let T := A.pushAmbientFlatChain g
  have hJ : Continuous J := isometry_torusIndicatorBoundaryInAmbientCompletion.continuous
  have hF : Continuous F := A.continuous_transportIndicatorComplementClass g
  have hD : DenseRange (torusPolyhedralParity (basis := basis)) := denseRange_torusPolyhedralParity
  apply isClosed_property hD (p := fun c => T (J c) = J (F c)) (isClosed_eq (T.continuous.comp hJ) (hJ.comp hF))
  intro u
  let f := densityParityFilling u.val (ae_integer_of_mem_torusPolyhedralDensities u.property)
  let f' := A.transportIndicatorFilling g f
  have hf : f.val ∈ torusPolyhedralDensities basis := densityParity_mem_torusPolyhedralDensities u
  have hf' : f'.val ∈ torusPolyhedralDensities basis := A.transportDensity_one_mem_polyhedral g hf
  change T (J (IndicatorFilling.project _ f)) = J (F (IndicatorFilling.project _ f))
  have hF' : F (IndicatorFilling.project _ f) = IndicatorFilling.project _ f' := rfl
  rw [hF']
  dsimp only [J, T]
  rw [torusIndicatorBoundaryInAmbientCompletion_of_polyhedralIndicator f hf,
    torusIndicatorBoundaryInAmbientCompletion_of_polyhedralIndicator f' hf', A.pushAmbientFlatChain_coe,
    A.pushPolyhedralOneChainModTwo_mk, A.pushPolyhedralOneChain_boundary,
    A.pushPolyhedralBoundaryModTwo_unsigned g ⟨f.val, hf⟩ ⟨f'.val, hf'⟩ rfl]

end MinMax.FlatTorus.AffineTorusAction
