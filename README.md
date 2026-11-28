# Lean formalization of minmax

A Lean 4 and Mathlib project for geometric min-max theory. The first target is
Ao Sun’s *Widths of two-dimensional tori and their finite quotients*.

The paper computes the Almgren–Pitts volume spectrum on a flat two-torus using
centrally symmetric lattice polygons. For a finite isometric quotient, the
formula counts compatible frequency orbits and divides by the degree of the
quotient map.

## Current Lean results

- [Width.lean](MinMax/VolumeSpectrum/Width.lean) defines the infimum of the maximal mass of admissible sweepouts and proves general comparison lemmas.
- [LatticePolygon.lean](MinMax/FlatTorus/LatticePolygon.lean) defines planar lattice polygons, proves that their lattice-point sets are finite with odd cardinality, and constructs polygons meeting every count threshold.
- [Perimeter.lean](MinMax/FlatTorus/Perimeter.lean) defines half the Cauchy perimeter and proves monotonicity under inclusion.
- [Spectrum.lean](MinMax/FlatTorus/Spectrum.lean) defines the polygon variational value, proves its paired-index equality, and derives the torus comparison from explicit upper-bound, obstruction, and perimeter hypotheses.
- [FrequencyOrbits.lean](MinMax/FlatTorus/FrequencyOrbits.lean) defines stabilizer compatibility, proves that it is preserved by the action, and defines the compatible orbit count.
- [QuotientSpectrum.lean](MinMax/FlatTorus/QuotientSpectrum.lean) defines the degree-normalized polygon value and proves the conditional quotient comparison.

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
