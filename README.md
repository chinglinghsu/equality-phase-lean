# Equality phase · Lean 4 · v0.10

The proof of Theorem 1(i) is in ExactLower.lean. The original 26 modules are byte-for-byte identical to the v0.7 archive. The new module imports Separation and proves EqualityPhase.exact_lower for every grid exponent b, arbitrary data-independent one-qubit unitaries and Close U 0. A basis test fixes the same phase for all blocks. Their determinants give an integer matrix equal to the identity modulo two. The degree-one instance of the shifted rank bound accounts for the common offset.

## Reproduce

Install elan, Git, Python 3.9+ and Bash. Run from this directory with the pinned Lean and Mathlib v4.24.0.

```sh
sha256sum -c SHA256SUMS
lake update
lake exe cache get
bash scripts/check.sh
```

The local Lake build used an offline configuration omitting the remote require stanza with the preinstalled Mathlib dependencies linked in its search path. The final build replayed existing modules and built ExactLower. The file lake-build.txt includes the audit of 16 declarations. The separate direct Lean import used the same dependency cache and produced axiom-audit.txt. Both checks allow only propext, Classical.choice and Quot.sound.

The [earlier commit](https://github.com/chinglinghsu/equality-phase-lean/tree/0616450dfb432665c67dcdf559b4cf041e482682) and [hosted compilation](https://github.com/chinglinghsu/equality-phase-lean/actions/runs/50690443271) cover 26 modules. They exclude ExactLower.lean. This archive adds it to the Lake roots and scripts/audit.py. No remote release or hosted build of v0.10 is claimed. The introductory lattice argument and the positive-error grid-locking bound are outside the audit.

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
