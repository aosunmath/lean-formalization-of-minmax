# Lean formalization of minmax

A Lean 4 and Mathlib project for geometric min-max theory. The first target is
Ao Sun’s *Widths of two-dimensional tori and their finite quotients*.

The paper computes the Almgren–Pitts volume spectrum on a flat two-torus using
centrally symmetric lattice polygons. For a finite isometric quotient, the
formula counts compatible frequency orbits and divides by the degree of the
quotient map.

## Manuscript

The supplied manuscript is available as a [PDF](paper/flat-torus-widths.pdf),
with its [LaTeX source](paper/flat-torus-widths.tex) and [BibTeX bibliography](paper/GMT.bib).
Build the manuscript by running `latexmk -pdf flat-torus-widths.tex` in `paper/`.

## Current Lean results

- [Width.lean](MinMax/VolumeSpectrum/Width.lean) defines the infimum of the maximal mass of admissible sweepouts and proves general comparison lemmas.
- [LatticePolygon.lean](MinMax/FlatTorus/LatticePolygon.lean) defines planar lattice polygons, proves that their lattice-point sets are finite with odd cardinality, and constructs polygons meeting every count threshold.
- [Perimeter.lean](MinMax/FlatTorus/Perimeter.lean) defines half the Cauchy perimeter, computes it on centered segments, and proves that each finite sublevel contains finitely many lattice polygons.
- [Spectrum.lean](MinMax/FlatTorus/Spectrum.lean) proves that the polygon variational value is attained and agrees in pairs, and derives the torus comparison from explicit geometric hypotheses.
- [Systole.lean](MinMax/FlatTorus/Systole.lean) proves that the first two polygon values equal twice the lattice systole.
- [Fourier.lean](MinMax/FlatTorus/Fourier.lean) constructs the torus characters and proves that the real trigonometric polynomial space has dimension equal to the polygon’s lattice-point count, and bounds the zeros of a nonzero restriction to a lattice line.
- [DirectionalWidth.lean](MinMax/FlatTorus/DirectionalWidth.lean) identifies the full lattice frequency range with the directional width divided by the absolute lattice determinant.
- [ProjectionIntegral.lean](MinMax/FlatTorus/ProjectionIntegral.lean) proves the integration step that turns directional inequalities into mass and perimeter bounds.
- [ProjectionControl.lean](MinMax/FlatTorus/ProjectionControl.lean) gives a uniform mass bound from absolute projections onto two independent directions.
- [FrequencyOrbits.lean](MinMax/FlatTorus/FrequencyOrbits.lean) defines stabilizer compatibility, proves that it is preserved by the action, and defines the compatible orbit count.
- [QuotientSpectrum.lean](MinMax/FlatTorus/QuotientSpectrum.lean) defines the degree-normalized polygon value, proves attainment when a competitor exists, and proves the conditional quotient comparison.

The Almgren–Pitts realization of the sweepout system and the geometric
hypotheses of the comparison theorem are open formalization tasks. See the
[paper roadmap](docs/flat-torus-widths.md) for the proof dependencies.

## Build

Install Lean via [Elan](https://github.com/leanprover/elan). The
`lean-toolchain` and Lake manifest pin Lean and Mathlib.

```sh
lake exe cache get
lake build
```

Import the library with `import MinMax`.
