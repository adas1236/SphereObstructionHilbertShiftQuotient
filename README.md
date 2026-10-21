# SphereObstructionHilbertShiftQuotient

This repository contains a Lean 4 formalization of an obstruction to Hilbert embeddability for a quotient of the Hilbert sphere by the bilateral shift.

Let $H = \ell_2(\mathbb{Z})$, let $S(H)$ be the corresponding unit sphere and let $T$ be the bilateral shift. The main result proves that the quotient $S(H)/ \langle T \rangle$, equipped with the chordal quotient metric, has infinite Hilbert distortion. The formalization also proves the corresponding statement for the angular quotient metric and records the finite-profile consequence: the quotient contains finite subsets with arbitrarily large Hilbert distortion.

The proof follows the blueprint in `blueprint/`: finite pieces of hard flat tori are embedded, after rescaling and controlled error, into higher-rank sphere quotients and then coded into the one-dimensional shift quotient.

The entry point is [`SphereObstructionHilbertShiftQuotient.lean`](SphereObstructionHilbertShiftQuotient.lean).
It gives all the definitions needed to read the main theorem: the real Hilbert
space `shiftHilbertSpace = ℓ²(ℤ; ℝ)`, its unit sphere, the bilateral shift action,
the orbit quotient, the chordal quotient metric, and `hilbertDistortion`.
The main statement is:

```lean
theorem shiftSphereQuotientChordalHilbertDistortion_eq_top :
    (letI : PseudoMetricSpace shiftSphereQuotient := shiftChordalMetric;
      hilbertDistortion shiftSphereQuotient = ⊤)
```

The same file also states `shiftSphereQuotientInfiniteHilbertDistortion` for
both metrics and `shiftSphereQuotientFiniteDistortionProfileUnbounded` for
finite subsets. As in [KaltonPeck](https://github.com/adas1236/KaltonPeck/blob/main/KaltonPeck.lean),
the public definitions and theorems live in the root file, while their proofs
use a separate `Support` library.

## Repository layout

- `SphereObstructionHilbertShiftQuotient.lean` contains the public definitions
  and main theorem statements in the `SphereObstructionHilbertShiftQuotient` namespace.
- `SphereObstructionHilbertShiftQuotient/Support/` contains the proof library
  in the `SphereObstructionHilbertShiftQuotient.Support` namespace:

  | File | Contents |
  | --- | --- |
  | `Basic.lean` | Shared notation and finite-metric embedding predicates. |
  | `Distortion.lean` | Hilbert distortion and finite-subset determination. |
  | `SphereQuotient.lean` | Shift and higher-rank quotients, metrics, and correlation formulas. |
  | `FlatTori.lean` | Flat tori and the Khot–Naor distortion lower bound. |
  | `Summation.lean` | Uniform summation estimates. |
  | `Gaussian.lean` | Gaussian embeddings of finite torus subsets into higher-rank quotients. |
  | `Coding.lean` | Mixed-radix coding into the bilateral shift quotient. |
  | `Obstruction.lean` | Assembly of the infinite-distortion proofs and finite-profile corollary. |

- `blueprint/` contains the informal blueprint for the formalization.
- `home_page/` contains the GitHub Pages wrapper used for generated
  documentation.
- `lakefile.toml` and `lean-toolchain` pin the Lean/Lake project configuration.

## Setup

Install Lean through `elan`, then fetch this repository and build it with Lake.
The Lean version is pinned by `lean-toolchain`; no separate manual version selection is needed.

```bash
git clone https://github.com/adas1236/SphereObstructionHilbertShiftQuotient
cd SphereObstructionHilbertShiftQuotient
lake exe cache get
lake build
```

`lake exe cache get` downloads precompiled mathlib artifacts when available.
If the cache is unavailable, `lake build` will build the needed dependencies locally.

## Useful commands

```bash
lake build
lake env lean SphereObstructionHilbertShiftQuotient.lean
```

The project depends on mathlib, `doc-gen4`, and `checkdecls`, as recorded in `lakefile.toml` and `lake-manifest.json`.
