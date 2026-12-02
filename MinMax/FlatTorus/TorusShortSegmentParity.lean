import MinMax.FlatTorus.TorusShortSegmentCoefficients
import MinMax.FlatTorus.TorusPolyhedralCyclesModTwo

/-! # Carrier independence of mod-two short segment chains -/

namespace MinMax.FlatTorus.ShortTorusSegment

variable {basis : LatticeBasis}

/-- Short projected segments with equal carriers represent the same mod-two polyhedral chain. -/
theorem modTwoChain_eq_of_carrier_eq (P Q : ShortTorusSegment basis) (h : Q.carrier = P.carrier) :
    torusPolyhedralOneChainModTwo basis ⟨Q.vectorMeasure, Q.vectorMeasure_mem_polyhedral⟩ =
      torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩ := by
  let U : torusPolyhedralOneChains basis := ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩
  let V : torusPolyhedralOneChains basis := ⟨Q.vectorMeasure, Q.vectorMeasure_mem_polyhedral⟩
  change torusPolyhedralOneChainModTwo basis V = torusPolyhedralOneChainModTwo basis U
  rcases P.vectorMeasure_eq_or_neg_of_carrier_eq Q h with hV | hV
  · rw [show V = U from Subtype.ext hV]
  · apply (torusPolyhedralOneChainModTwo_eq_iff _ _).mpr
    refine ⟨-U, ?_⟩
    rw [show V = -U from Subtype.ext hV]
    abel

end MinMax.FlatTorus.ShortTorusSegment
