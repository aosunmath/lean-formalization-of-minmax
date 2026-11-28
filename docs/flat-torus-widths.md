# Widths of two-dimensional tori and their finite quotients

This roadmap follows Ao Sun’s [supplied manuscript](../paper/flat-torus-widths.tex) by LaTeX label. The first
geometric target is `main_thm_omega_p`, followed by the quotient formula
`thm:affine`.

## Conventions

- The torus is the closed flat surface ℝ²/Λ for a full-rank Euclidean lattice Λ. The ambient dimension is two and the cycles have dimension one.
- The torus cycle space is the component of zero in the space of flat mod-2 cycles. Its points are the boundaries of finite-perimeter sets. A cycle has two complementary fillings, whose double cover has characteristic class λ.
- A p-sweepout has a finite cubical or simplicial parameter complex, is flat-continuous, has no concentration of mass, and pulls back λ to a class with nonzero p-th cup power. The lower obstruction is stated for bounded-mass families continuous in the stronger 𝐅 topology. Its use for the width requires interpolation that preserves detection and controls maximal mass.
- For Q = (ℝ²/Λ)/G, cycles are relative to the mirror boundary, and cone points are interior. The factor in the exact quotient formula uses the order of the group in the given presentation.

## Exact formulas

| Manuscript result | Lean work and remaining dependencies |
| --- | --- |
| `main_thm_omega_p` | `polygonWidth` is the infimum of half the Cauchy perimeter over centrally symmetric lattice polygons with at least p + 1 lattice points. `width_eq_polygonWidth` proves the comparison given the geometric upper bound, slice obstruction, and associated-polygon perimeter bound. `exists_polygonWidth_minimizer` proves attainment at every index. Instantiate the comparison hypotheses for the cycle space. |
| `cor:torus-pairs` | The lattice-point count and the paired equality for polygon values are proved. Transferring the result to the volume spectrum requires the torus comparison for geometric sweepouts. |
| `thm:torus-upper` | `torusCharacter` constructs the modes from lattice determinants. `finrank_realFourierSpace` identifies the real dimension with the lattice-point count, and `latticeLine_zero_bound` bounds the zeros of a nonzero restriction by the difference of its integer frequency bounds. `primitiveLatticeLine_zero_bound` gives the sharp directional-width bound on the zero count along a primitive closed lattice line. The integrated mass comparison and the estimate controlling mass by two projections are proved for a finite measure with a measurable unit field. Establish the BV slicing inequalities and their uniform local versions for the actual nodal sets. Construct the projective nodal family and verify continuity and cup-power detection via the filling double cover. |
| `def:asso polygon`, `lem_per_bound_by_mass` | Build integral current representatives with the same mass as the mod-2 cycle. Identify integral homology with Λ and use the convex hull of their half-homology classes. Pair representatives with constant one-forms. Once the generator pairings are supplied as integrals over a common unit tangent field, `halfPerimeter_le_measure_of_generator_representations` gives the perimeter bound. |
| `lem:closedgraph`, `prop_equiv_maps`, `thm_low_lattice_no_sweepout` | Prove compactness and stability of the representative classes in the stated topologies. Construct the local equivariant maps to S⁰ or S¹ using the manuscript’s filling-area cocycles. Extend the local maps and assemble a map of double covers to the antipodal sphere Sᵖ⁻¹. Prove the resulting p-th cup-power vanishing and the interpolation step. |
| `lem:fourier-count`, `thm:affine` | `FrequencyPhase.Compatible` and `FrequencyPhase.orbitCount` give the abstract compatible orbit count. `quotientPolygonWidth` uses that count and the degree-normalized perimeter. The infimum is attained whenever the orbit threshold has a competitor, and `width_eq_quotientPolygonWidth` proves the conditional comparison. Construct the geometric twisted lattice action and the affine phase on the dual lattice. Identify the invariant real Fourier dimension with the number of compatible frequency orbits. Lift relative finite-perimeter fillings and verify mass scaling, no concentration, and detection. Prove the equivariant area and obstruction lemmas, including the case where an orbit contains a frequency and its negative. |

## Reusable foundations

- **Topology.** Parameter complexes, mod-2 cup products and pullback, double covers and their characteristic classes, and the projective-space detection and vanishing calculations.
- **Geometric measure theory.** Finite-perimeter sets and local perimeter, integral and mod-2 currents, flat and 𝐅 convergence, compactness, slicing, and interpolation with mass control.
- **Flat geometry.** Quotient metrics, dual lattices and covolume, Fourier modes, orbit counting, and integral geometry for lattice polygons.

The current polygon model uses a finite generating set and its convex hull.
The count includes the origin and every lattice point in the hull, including
boundary points. The cost is the integral of the support function over
unoriented directions, so the full perimeter of a segment is twice its length.
Extended nonnegative reals give an infimum even when the competitor type is
empty. For the torus formula `exists_count_ge` supplies competitors at every index
and `polygonWidth_ne_top` proves finiteness. The exact centered-segment
formula and the projection bound on any point of the polygon give finite
perimeter sublevels and hence minimizers.

## Further targets in the manuscript

- `prop_C_p_bound_by_perimeter`. Formalize the zonotope encoding and the determinant and Pick formulas, including degenerate cases.
- `lem:1stw_sys`. The first two polygon values are proved to equal twice the length of a shortest nonzero lattice vector. The corresponding statements about Almgren–Pitts widths follow once the geometric torus comparison is established.
- `thm:flat_rigidity` and the quotient classification appendix. Recover the torus shape from its spectrum and formalize examples of the quotient formula.
- `thm:main_weyl`, `thm:quotient-transfer`, and `thm:quotient`. Record these as later targets. The supplied version states these results in its introduction and omits their proofs. The asymptotic arguments require a companion proof source. The quotient transfer uses the degree of the canonical translation cover.
