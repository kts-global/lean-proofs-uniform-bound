# Lean 4 - Proof - Jacobs.UniformBound (KTS Global)

Jacobs.UniformBound: An Abstract Compactness-to-Uniform-Bound Schema in Lean. Version 1.0.0.

## Scope
This release provides two abstract Lean results: a local-to-global boundedness theorem for a bound-monotone predicate on a compact set, and a schema producing a monotone bound from compact admissible sublevels and local boundedness.

Accompanying records report successful declaration checks, axiom dependencies on propext, Classical.choice and Quot.sound, and no reported sorryAx.

The results are conditional on explicitly stated hypotheses. This release does not establish application-specific compactness or local boundedness and adds no Navier-Stokes regularity result.

## Declarations covered (file `Jacobs/UniformBound.lean`, module `Jacobs.UniformBound`)
- `Jacobs.bounded_on_compact_of_locally_bounded`
- `Jacobs.uniform_bound_schema`

## Build
```
lake build Jacobs
lake env lean evidence/Census.lean
```
Toolchain `leanprover/lean4:v4.34.1`; Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`; all dependency revisions are pinned in `lake-manifest.json`.

## Verification status
A. Historical records (supplied, written 2026-11-13, node `michael-server`), in `receipts/`: both declarations PASS, owner verdict `ACCEPTED_STANDARD_AXIOMS`, axioms propext, Classical.choice, Quot.sound, no sorryAx. The environment record states that five dependency pins (plausible, aesop, Qq, LeanSearchClient, importGraph) differed from the canonical set on that node; their revisions were not recorded and are not recovered here.

B. Fresh check for this release (2026-12-04, Linux x86_64, Lean 4.34.1), in `evidence/`: `lake build Jacobs` exit 0; `#print axioms` for both declarations exit 0, axioms propext, Classical.choice, Quot.sound, no sorryAx. This used the pins in `lake-manifest.json`, which are not claimed to equal the historical node's environment. A newly computed hash does not independently verify the historical byte-equality assertion in the owner-check record.

## Attribution
Builder-authored support infrastructure (Tim Jacobs, KTS Global, namespace `Jacobs`); not CHAOS-originated mathematics. Source mathematics: Terence Tao (arXiv:0710.1604, the compactness route from a qualitative statement to a quantitative bound) and Charles L. Fefferman (official problem statement). The source file also credits OpenAI and KTS Global; it imports none of their declarations. No federation coordinate or deployed operational role is assigned.

## Notes
`entry.json` is the supplied manifest, unmodified; it lists the source as `lean4/UniformBound.lean`, which in this package is `Jacobs/UniformBound.lean`.

## Citation
Version DOI (v1.0.0): https://doi.org/10.5281/zenodo.24816446. Concept DOI (all versions): https://doi.org/10.5281/zenodo.24816445. The v1.0.0 tag and Zenodo archive contain the commit before this metadata-only update.

## Licence
Apache-2.0, see `LICENSE` and `NOTICE`.
