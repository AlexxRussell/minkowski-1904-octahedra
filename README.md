# Translative Packing Density, Discrete Obstructions, and Local Compensation for Regular Octahedra

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))  
**Date:** 31 December 2026  
**GitHub Release:** [v1.0.0](https://github.com/AlexxRussell/minkowski-1904-octahedra/releases/tag/v1.0.0)  
**Zenodo DOI:** [`10.5281/zenodo.25839531`](https://doi.org/10.5281/zenodo.25839531)

## Summary

We settle Parts 1 and 3 of Minkowski's 1904 regular octahedron packing problem and establish local compensation theorems toward Part 2 (leaving the global rotated density problem open). Every translative packing in R^3 with pairwise L1 separation >= 6 has strict local cell volume >= 38 inside ||x - p||_1 < 9/2 and upper cube density <= 18/19 (sharp, with integer corollary D >= 38 m^3 k and exact 8-star equality classification); a 38-point double-ball anticode forces D >= 38k for discrete coset packings; and a divergence-field method proves local compensation under arbitrary rotations for assigned ties with k <= 7 outsiders and for strict cells with m + k <= 17, m <= 8, or m + k = 18 with m >= 10. Verified via exact integer intervals under UBSan, 32 stock Lean v4.37.1 module-mode declarations, and an 84-module pure-Init Lean v4.33.1 compressed rectangular certificate.

## Repository Layout

- `paper/minkowski-octahedra.tex` and `paper/minkowski-octahedra.pdf`: archival manuscript (31 December 2026).
- `CITATION.cff`, `ZENODO_METADATA.json`, `SHA256SUMS`, `LICENSE`: citation metadata and digests.
- `lean/`: Lean 4.37.1 formalization.
- `verify/`: deterministic verification scripts.

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. Every theorem reported as formally verified was independently checked by the unmodified stock Lean 4.37.1 kernel and `leanchecker` using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Licensing

The manuscript and explanatory prose are licensed under CC-BY-4.0. Original verification code and companion data are licensed under the MIT License (see `LICENSE`).
