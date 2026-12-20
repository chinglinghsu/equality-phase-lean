# Equality phase • Lean 4 • v0.5

## Reproduce the proofs

Install elan and Git, extract this archive and work from its root. Use Python 3.9+ and Bash for the audit. Lean and Mathlib are pinned to v4.24.0.

```sh
sha256sum -c SHA256SUMS
lake update
lake exe cache get
bash scripts/check.sh
```

The script builds the project, imports Unified in a fresh Lean process, and checks 12 declarations against the allowed dependencies propext, Classical.choice and Quot.sound. The workflow in .github/workflows/verify.yml runs this sequence from a networked checkout on pushes, pull requests and manual dispatch. No credentials or write permissions are required for the proof check.

## Local evidence and limits

- verification.txt records a clean direct compilation of all 22 modules with warnings treated as errors, followed by a separate import and axiom audit. SHA256SUMS covers the sources and two configuration files.
- lake-build.txt records a second build in a separate output tree with Lake. The test used an offline copy of the TOML configuration with the remote require stanza removed and links to the official Mathlib v4.24.0 cache in the build search path. The 22 project sources were byte-identical. The two tests share the toolchain and dependency cache.
- axiom-audit.txt records the check script with that offline configuration. The networked lake update was blocked by a TLS certificate error during the Git clone. The hosted GitHub workflow has not been run. The included TOML retains the normal upstream dependency.
- The compiled objects are omitted. The formal claims are independent of Python numerical tests in the manuscript archive.

## Reading order

1. Hadamard.lean defines the normalized matrix, its action, unitarity and the explicit model. The threshold and uniform bounds specialize the generic theory in Costs.lean and Threshold.lean.
2. Counted.lean introduces Two.Runs with separate counts for products and Hadamards at each position. The noHC and compile proofs preserve product count between the first-position language and quarter-grid block circuits.
3. Sharp.lean proves the 27/4 coefficient using a dyadic envelope. The earlier 9 bound remains available.
4. Unified.lean relates two error conventions by coordinate transport. Two.separation compares total cost against product count for n at least 64. The other 18 modules remain as in v0.4.
5. The choice of active coordinates, the grid-locking strengthening, exact diagonal conversion, numerical tables and prior-work assessment are not covered by the formal proof. Read the manuscript for the physical scope.
