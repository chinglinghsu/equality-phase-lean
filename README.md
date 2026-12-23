# Can Finer Phase Resolution Compensate for Restricted Basis Changes? Exact and Approximate Synthesis of the Equality Phase

This repository contains the Lean proofs and Python checks cited in Sections 9–10 of manuscript v0.13, published as [hexagon:2612.05581v1](https://hexagonmath.org/2612.05581v1). The manuscript cites [commit `440e097`](https://github.com/chinglinghsu/equality-phase-lean/tree/440e09785301317f60e5884baa424be26361abe4). The Lean package has its own version, `0.10.0`.

## Reproduce the Lean build

[GitHub Actions run #5](https://github.com/chinglinghsu/equality-phase-lean/actions/runs/50758036508) successfully built all 27 modules at the cited commit, including `ExactLower.lean`. The [Lake configuration](lakefile.toml) lists the modules. The project pins Lean and Mathlib to v4.24.0.

With Git and [elan](https://github.com/leanprover/elan) installed, run the following in a fresh directory to build the cited snapshot.

```sh
git clone https://github.com/chinglinghsu/equality-phase-lean.git
cd equality-phase-lean
git checkout --detach 440e09785301317f60e5884baa424be26361abe4
lake update
lake exe cache get
lake build
```

The [CI workflow](https://github.com/chinglinghsu/equality-phase-lean/blob/440e09785301317f60e5884baa424be26361abe4/.github/workflows/build.yml) runs the three Lake commands above. Lean reports axiom dependencies for selected declarations through embedded `#print axioms` commands. CI does not enforce an axiom allowlist or run the Python checks.

A separate local audit of 16 declarations reported only `propext`, `Classical.choice` and `Quot.sound`. The standalone audit scripts and logs are outside this repository.

## Numerical and symbolic checks

Run these commands from the repository root with Python 3, NumPy and SymPy installed. Compare each output with the corresponding reference file in [scripts/](scripts/).

| Command | Reference output |
| --- | --- |
| `python3 scripts/verify.py` | [results.txt](scripts/results.txt) |
| `python3 scripts/check_b1.py` | [b1-results.txt](scripts/b1-results.txt) |
| `python3 scripts/real_group.py` | [group-results.txt](scripts/group-results.txt) |

The version header and small floating-point residuals in `verify.py` output can vary across environments.

## Exact lower bound

The proof of Theorem 1(i) is in ExactLower.lean. The original 26 modules are byte-for-byte identical to the v0.7 archive. The new module imports Separation and proves EqualityPhase.exact_lower for every grid exponent b, arbitrary data-independent one-qubit unitaries and Close U 0. A basis test fixes the same phase for all blocks. Their determinants give an integer matrix equal to the identity modulo two. The degree-one instance of the shifted rank bound accounts for the common offset.

## Appendix A

- HalfBlocks proves identities on arbitrary complex amplitudes with exact phases. The exchange relation and cancellation yield merge_ok.
- HalfCircuit defines Run on blocks and Executes on full states. Run.full transports the block program to the two original Hadamards and the original interaction restricted by Grid 1. Run.back builds an inverse at equal cost.
- HalfTree proves the eight-instruction leaf, twenty-instruction merge overhead and the final readout with two implemented swaps.
- HalfExact proves the dyadic count, the single-bit case and EqualityPhase.Two.Half.half_exact for every positive length. The conclusion gives total cost at most 66 n² and equality with target 0 on every state. Executes counts all instructions together. The separate three-counter separation theorem still uses Grid 2.

## Earlier results
1. Hadamard.lean defines the normalized matrix, its action, unitarity and the explicit model. The threshold and uniform bounds specialize the generic theory in Costs.lean and Threshold.lean.
2. Counted.lean introduces Two.Runs with separate counts for products and Hadamards at each position. The noHC and compile proofs preserve product count between the first-position language and quarter-grid block circuits.
3. Sharp.lean proves the 27/4 coefficient using a dyadic envelope. The earlier 9 bound remains available.
4. Unified.lean relates two error conventions by coordinate transport. Two.separation compares total cost against product count for n at least 64. The other 18 modules remain as in v0.4.
5. The choice of active coordinates, the grid-locking strengthening, exact diagonal conversion, numerical tables and prior-work assessment are not covered by the formal proof. Read the manuscript for the physical scope.
