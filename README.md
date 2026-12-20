# Equality phase • Lean 4 • Phase IV

This cumulative project covers the main claims of manuscript v0.4. Lean and Mathlib are pinned to v4.24.0. All 18 source modules are included.

## Build

In the extracted project with elan, Git and network access run

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Threshold.lean
```

The actual verification used Lean directly with LEAN_PATH pointing at the official Mathlib cache. In an initially binary-free project directory, each module was compiled with warnings treated as errors. A fresh process imported Audit, Parameters, Bridge and Threshold and queried the exported signatures and axioms. See verification.txt. A fresh installation from the network via Lake has not been tested. No compiled objects are bundled.

## Main declarations in EqualityPhase

- threshold in Threshold.lean gives both implications for arbitrary functions b from natural numbers to natural numbers. PolynomialCost means eventually bounded by n^p for some natural p. EnoughPrecision means that for some positive real c, eventually 2^b ≥ c n/log₂ n.
- uniform_cost gives the constants 1/2 and 3 + π/ε on the logarithmic cost when n ≥ 16 and 2^b ≤ n/log₂ n.
- Costs.lean defines the minimum via Nat.find and proves attainability for n ≥ 2 in the stated error regime. Its zero fallback for an empty feasible set never enters those conclusions. Model is any family between DiagonalOnly and Circuit. zeroModel and oneModel are the endpoints. The Hadamard-only restriction is covered by these inclusions.
- theorem2 in Separation.lean uses arbitrary normalized amplitudes in block coordinates. Circuit.lean, Phase.lean and ModularRank.lean provide the determinant, half-circle and rank arguments. Audit.lean constructs a finite exact witness.
- proposition1 in Upper.lean and precision_cost in Parameters.lean are supported by Agreement.lean, Chord.lean and Products.lean.
- Two.two_active in Bridge.lean bounds all instructions by 9n². TwoBit.lean, Combine.lean, Leaves.lean, Tree.lean and Exact.lean implement the balanced commutator construction with two input bits.

The intended application assumes positive register length. The interpretation of the coordinates, the stronger small-error grid-locking claim, the exact diagonal conversion, the numerical tables and originality remain outside these checks.
