# Equality phase · Lean 4 · v0.7

The 22 v0.5 Lean sources are unchanged. Four new modules prove Appendix A. Install elan, Git, Python 3.9+ and Bash, then run from the archive root with Lean and Mathlib v4.24.0.

```sh
sha256sum -c SHA256SUMS
lake update
lake exe cache get
bash scripts/check.sh
```

## What was checked

The local Lake build used an empty project output directory and preinstalled Mathlib and dependency objects. The first pass built 25 modules. The second included HalfExact, completing all 26. The offline configuration used for these logs differs from lakefile.toml by omitting the remote require stanza. The upstream package caches were linked into Lake's build search path. Use the normal configuration above on a networked machine.

lake-build.txt records the final Lake invocation and audit. axiom-audit.txt records a separate direct Lean import check using the same Mathlib cache. Both audits check 15 declarations against the allowlist propext, Classical.choice and Quot.sound. The included workflow runs the build and audit together. This archive has no hosted build result. The [earlier run](https://github.com/chinglinghsu/equality-phase-lean/actions/runs/50676048028) was reported for v0.5 compilation only. Its logs were unavailable from the environment preparing this archive.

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
