# Lean formalization of minmax

A Lean 4 and Mathlib project for geometric min-max theory.

## Manuscript

Ao Sun’s *Widths of two-dimensional tori and their finite quotients* gives exact
formulas for the Almgren–Pitts widths of flat two-tori and their finite isometric
quotients. The torus formula minimizes the half-perimeter of centrally symmetric
lattice polygons subject to a lattice-point threshold. For finite quotients, the
threshold counts compatible frequency orbits and the perimeter cost is divided
by the degree of the quotient map. [PDF](paper/flat-torus-widths.pdf), [LaTeX source](paper/flat-torus-widths.tex), [BibTeX bibliography](paper/GMT.bib)

Build the manuscript by running `latexmk -pdf flat-torus-widths.tex` in `paper/`.

## Verification scope

**Lean verification is complete for the stated scope.** Lean verifies 32 of the
manuscript’s 35 numbered results, as well as the classification of all 17
quotient types. The three higher-order asymptotic theorems in the Applications
section are outside this scope. The verification report maps each manuscript
label to the relevant Lean files and records the formal definitions, hypotheses,
and proof dependencies. [Verification report](docs/flat-torus-widths.md#manuscript-theorem-status)

## Lean development

The formalization was developed with Archon Horizon. It builds the lattice
polygon and Fourier calculations, constructs sweepouts and the filling double
cover, and proves the lower bounds using cup powers. Lean connects these results
to the geometric cycle spaces by proving that the intrinsic quotient currents
give the same relative flat distance as the formal cycle space. The comparison
includes representatives with finite signed boundary on the whole quotient.
[Development history](docs/flat-torus-widths.md#verification-history), [comparison with classical currents](docs/flat-torus-widths.md#comparison-with-classical-currents)

The strict local build at the verified revision passed 9,974 jobs. A subsequent
axiom audit of 40 key declarations found only `propext`, `Classical.choice`, and
`Quot.sound`. [Verified commit](https://github.com/aosunmath/lean-formalization-of-minmax/commit/45c668f3ca7b677843ae29d8cddaa287ab5dcd27)

- Exact flat torus widths for [cubical sweepouts](MinMax/FlatTorus/TorusIntegralFlatSpectrum.lean) and [simplicial sweepouts](MinMax/FlatTorus/TorusIntegralFlatSimplicialSpectrum.lean).
- Exact [finite-quotient widths](MinMax/FlatTorus/QuotientIntrinsicMetricSpectrum.lean) and the [intrinsic relative flat-distance comparison](MinMax/FlatTorus/QuotientIntrinsicMetricFlatComparison.lean).
- [Realization of all 17 quotient types](MinMax/FlatTorus/FlatOrbifoldRealizations.lean) and [classification up to affine conjugacy](MinMax/FlatTorus/FlatOrbifoldAffineClassification.lean).

## Check the Lean code

To check the Lean formalization, clone the repository, check out commit
`45c668f`, and run `lake build --wfail` from the repository root. Install Lean
through Elan first. The `lean-toolchain` file and Lake manifest pin Lean and its
dependencies. The cache command fetches prebuilt Mathlib artifacts. [Elan](https://github.com/leanprover/elan)

```sh
git clone https://github.com/aosunmath/lean-formalization-of-minmax.git
cd lean-formalization-of-minmax
git checkout 45c668f
lake exe cache get Mathlib
lake build --wfail
```

Import the library with `import MinMax`.
