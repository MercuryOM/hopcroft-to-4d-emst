# Lean companion to the four-dimensional EMST reduction

MercuryOM · Supplement to [v1.1-preprint](https://github.com/MercuryOM/hopcroft-to-4d-emst/tree/e07cd4907bdc1fdd8fc4a736a5f20481f4aa8e72) · Research material, no external peer review.

The paper asks whether any labelled planar point lies on any input line. An exact four-dimensional Euclidean minimum spanning tree oracle suffices to decide this and recover a pair of original indices. The Lean development checks the ordinary EMST reduction of Sections 1–3 in a finite random-order model with explicit expected query prices. The accompanying [model argument in Chinese](lean/Model.md) relates this model to the paper's exact real RAM.

The [paper](../../preprints/v1.1-preprint/emst.pdf) and [source archive](../../preprints/v1.1-preprint/EMST-source.zip) are unchanged. Their verification statements describe the original preprint. This later supplement adds evidence for the scope below. The v1.0 draft allowed coincident labelled sites. Here global tags make sites distinct even for repeated objects. The bound on the expected number of children uses 8 in place of the earlier 9.

## Reading guide

| Claim | Source and entry points in namespace EM |
|---|---|
| Nonzero line normals, normalization, safe filtering, labelled lift and both threshold boundaries | [Lift](lean/Lift.lean), [Gap](lean/Gap.lean) — identity, gap. With the common term and score removed, the tagged residual lies between −2t² and 12t². |
| Distinct sites, including repetitions and proportional equations | [Distinct](lean/Distinct.lean), [Query](lean/Query.lean) — distinct, scan_ok |
| Arbitrary minimum-total-length tree, including ties | [TreeCut](lean/TreeCut.lean), [Interface](lean/Interface.lean) — any_tree, oracle_consistent, scan_iff, tree_linear |
| Balanced groups, shrinking size, positive bounds, termination and original indices | [Partition](lean/Partition.lean), [Solve](lean/Solve.lean), [Top](lean/Top.lean) — shrink_size, walk, solve, reduction, iff_found |
| Uniform permutation records and independent subtrees | [Records](lean/Records.lean), [Average](lean/Average.lean), [ProductMean](lean/ProductMean.lean) — record_bound, harmonic_lt, calls_bound, joint_cost |
| Adaptive charge and asymptotic transfer | [Meter](lean/Meter.lean), [Rates](lean/Rates.lean), [Randomized](lean/Randomized.lean) — invoice_total, transfer_big, transfer_little, randomized_reduction |

For each finite sample the solver returns an incident pair or certifies absence. The mean charge is bounded by an explicit recurrence. It preserves expected bounds of the form O(n^α log^c(2n)) for fixed α ≥ 1, c ≥ 0, and o(n^(4/3)). [Exact types and axioms](reference/types-axioms.log) are supplied.

**Interface assumptions.** Oracle.get returns an optimal edge set with indexed endpoints on distinct nonempty inputs. Meter.valid bounds the expected price for each such query by T at its size. Local work is charged R(n+1) per invocation at size cap n. These interfaces are separate in Lean. A real implementation needs an always-correct, almost surely terminating oracle with fresh bits, the stated worst-input expected time envelope, and a sufficiently large R. All optimal trees induce the same threshold decision. Fixing the potential permutation tree thus fixes the queried inputs up to null events, allowing conditional expectation over fresh oracle bits. Uniform orders can be sampled by rejection with finite expected cost. These implementation and probability bridges are written arguments. The ordinary algorithm need not halt on every exceptional bit stream.

No Lean claim is made for Sections 4–5, separate end-to-end closest-pair or threshold solver variants, bit complexity, RAM compilation, or a faster EMST algorithm. The standalone finite checks in the preprint remain examples.

## Rebuild on Windows x86-64

Use Python 3.11+ with assertions enabled, Git, and the [Lean toolchain](lean/lean-toolchain) including leanexport and leanchecker. The script uses one Lean worker. It expects a matching built Mathlib workspace. No dependencies are fetched or edited by the audit. Exact Git revisions are in [dependencies.json](lean/dependencies.json).

For a fresh dependency workspace, install the specified toolchain with elan, create a separate Lake project with a git requirement on mathlib4 at commit `c27054354a5b5b5c99b64672e14ffaab7d8ba28b`, resolve with Lake and populate its matching Mathlib binary cache. Retain Git metadata for all packages. The directory supplied below must contain mathlib and the other eight named packages directly. Only the audit on prebuilt dependencies has been tested here.

From this supplement directory, set the paths to your installation in PowerShell. EMST_BIN defaults to the standard elan location for the pinned version.

~~~powershell
$env:EMST_PACKAGES = 'C:\path\to\project\.lake\packages'
python -B lean/audit.py
~~~

Each run creates a fresh directory under lean/isolated. The script checks project sources, ordered imports, toolchain and dependency revisions, 47 axiom reports, then exports the selected dependency closure for Lean's default kernel. Inspect lean/evidence/audit.json and replay.log. Use `--keep` to retain proof.jsonl. [Baseline](reference/baseline.json) records the target names, proof hashes and prior export. Byte-level export reproducibility is secondary to a successful kernel replay. Imported dependencies use their existing compiled artifacts.

For the paper, extract EMST-source.zip and run `python -B build.py --checks-only` there. With a populated Tectonic cache, use `python -B build.py --offline` to repeat the checks and build the PDF. See BUILD.md inside that archive.

Generative AI contributed substantially to the mathematical work, proof code, documentation and internal checks. All rights reserved for original contributions. External dependencies retain their own licenses.
