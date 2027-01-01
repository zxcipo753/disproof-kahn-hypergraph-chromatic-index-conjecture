# A linear gap between the chromatic and fractional chromatic indices of uniform multihypergraphs

**Qian Peng** (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and **Peiwei Wu** · **v1.3.1** · First released December 13, 2026 (revised December 14, 2026)

[Release v1.3.1](https://github.com/zxcipo753/disproof-kahn-hypergraph-chromatic-index-conjecture/releases/tag/v1.3.1) · [Zenodo concept DOI 10.5281/zenodo.25130548](https://doi.org/10.5281/zenodo.25130548) · [Manuscript source](main.tex) · [Citation](CITATION.cff)

This repository contains the manuscript, finite Python verification scripts, and release metadata for our disproof of Kahn's Conjecture 1.2 on the asymptotic equivalence of the ordinary and fractional chromatic indices of uniform multihypergraphs for every fixed uniformity $k\ge 3$.

Version 1.3.1 preserves the mathematical results of v1.3.0 ([10.5281/zenodo.25160216](https://doi.org/10.5281/zenodo.25160216)) and accompanies them with the Lean 4 formalization archive (`kahn-hypergraph-chromatic-index-disproof-lean4-v131.tar.gz`, SHA-256 `16c5e00d84a66686dfff65b482afb5e31435a15b2ece3631f74728a325d612d8`) distributed on Zenodo and on GitHub Release `v1.3.1`.

## Summary of results

Write $D$ for the maximum degree, $F=\chi'_f(H)$ for the fractional chromatic index, and $C_j$ for the maximum $j$-codegree (counting parallel copies).

- **Theorem 1 and Corollary 1.** For every integer $q\ge 2$ there is a triple system with $D=F=C_2=C_3=3q$ and $\chi'_\ell(H)\ge \chi'(H)\ge D + D/3\,111\,903$. Adjoining $k-3$ private vertices to each support gives $C_j=D$ for every $1\le j\le k$, disproving Kahn's Conjecture 1.2 for every uniformity $k\ge 3$.
- **Theorem 2.** Restricting multiplicities to $1$ or at least $D/8$ costs at most $13$ in the lower bound; for $D>8$ the heavy part is $D$-edge-colorable and the light part satisfies $F(H_{\mathrm{light}})=D$ and $\chi'_\ell(H_{\mathrm{light}})\le D+2$, while the full system eventually violates both hypotheses (H1) and (H2) of the bounded-codegree and ball-growth theorem for each fixed $0<\gamma\le 1$.
- **Theorem 3 and Lemma 5.** For all integers $D\ge 3$ and $1\le u\le D$ there is a $D$-regular tripartite triple system $R$ with $C_2=C_3=u$, linear distinct supports, and a double cover by $2D$ perfect matchings. Replacing every edge by $b\ge 1$ copies yields $\chi'_f(bR)=bD$, $\chi'(bR)=bD$ for even $b$, and $bD+u/400\,000\,000\le \chi'(bR)\le bD+\lfloor D/3\rfloor$ for odd $b$.
- **Corollary 2.** Shorter $d$-digit mode addresses preserve Theorem 3 on $O(dD^3 4^{d\lceil D^{1/d}\rceil})$ vertices, yielding linear excess $\Omega_\varepsilon(D)$ on $\exp(O_\varepsilon(D^\varepsilon))$ vertices and near-linear excess $\Omega_\varepsilon(D^{1-\varepsilon})$ on $D^{O_\varepsilon(1)}$ vertices.
- **Theorem 4, Theorem 5, Proposition 1, and Proposition 2.** Pure large multiplicities ($\ge D/8$) still force excess $\Omega(\sqrt D)$; blow-ups of cubic bipartite expanders on $O(b)$ vertices by $b$-cliques exhibit sharp list excess $\Theta(\sqrt b)$ above $2b$; and bipartite list-coloring and random-sampling upper bounds are established in Sections 8–9.

## Lean 4 formalization and verification scope

The companion Lean 4 archive (`kahn-hypergraph-chromatic-index-disproof-lean4-v131.tar.gz`) contains the `KahnDisproof` library (64 modules in Lean 4.35.0 with Mathlib), the compressed proof export (`proof.ndjson.xz`), clean-run transcripts, `SCOPE.md`, `verification.json`, `replay.sh`, and the offline checker `audit.py`.

It formalizes all fourteen numbered statements of `main.tex`:

| Manuscript statement | Label | Lean declarations |
| --- | --- | --- |
| Theorem 1 | `thm:main` | `KahnDisproof.kahn_disproof_triples` |
| Corollary 1 | `cor:all` | `KahnDisproof.kahn_disproof_all_uniformities`, `KahnDisproof.kahn_conjecture_false` |
| Lemma 1 | `lem:escape` | `KahnDisproof.Escape.escape` |
| Lemma 2 | `lem:ports` | `KahnDisproof.Ports.matching_ports`, `KahnDisproof.Ports.cycle_decode` |
| Lemma 3 | `lem:test` | `KahnDisproof.Tests.ordered_pairs`, `KahnDisproof.Tests.intersection_test` |
| Lemma 4 | `lem:mode` | `KahnDisproof.Gadget.matching_mode` |
| Theorem 2 | `thm:split` | `KahnDisproof.kahn_heavy_light_split`, `KahnDisproof.Gadget.eventual_failure`, `KahnDisproof.Gadget.large_threshold` |
| Theorem 3 | `thm:cap` | `KahnDisproof.Digit.cap`, `KahnDisproof.replication_values` |
| Lemma 5 | `lem:transfer` | `KahnDisproof.Replacement.existence` |
| Corollary 2 | `cor:size` | `KahnDisproof.Digit.shorter`, `KahnDisproof.Digit.subexponential`, `KahnDisproof.Digit.polynomial` |
| Theorem 4 | `thm:pure` | `KahnDisproof.Pure.existence` |
| Theorem 5 | `thm:cubic` | `KahnDisproof.Cubic.existence`, `KahnDisproof.Cubic.distinct_bound` |
| Proposition 1 | `prop:disc` | `KahnDisproof.bipartite_lists` |
| Proposition 2 | `prop:sample` | `KahnDisproof.sample_lists`, `KahnDisproof.Sampling.coloring` |

### Modeling and audit scope notes

- **Conventions and fractional index attainment.** In `Definitions.lean` and `Indices.lean`, maximum-degree and codegree predicates pair uniform upper bounds with explicit attaining witnesses for positive parameters (taking the empty maximum to be zero where applicable). Fractional chromatic index attainment uses finite-dimensional compactness over nonnegative matching weights with exact unit coverage on every job, certifying both feasible covers and matching lower bounds.
- **Self-contained Proposition 1.** `Compression.lean`, `RowBounds.lean`, `Budgets.lean`, `Signing.lean`, `SplitPalette.lean`, and `Bipartite.lean` establish Proposition 1 via an explicit finite counting and successive-restriction argument with no external discrepancy axiom.
- **Export closure and axioms.** The compressed proof stream exports 579 named public roots (with four explicit private Petersen helper lemmas in their dependency closure and zero project opaque declarations). Verification uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and passes clean builds, `leanchecker`, paranoid export replay, and the unmodified Rust typechecker `nanoda_bin`. Detailed clause-by-clause notes appear in `SCOPE.md` inside the Lean archive.

## Release files

| File | Purpose |
| --- | --- |
| [main.tex](main.tex) | Self-contained manuscript source and bibliography |
| `main.pdf` | Compiled manuscript |
| [verify_kahn_disproof.py](verify_kahn_disproof.py) | Finite Python verification checks for the main construction |
| [check_extensions.py](check_extensions.py) | Finite Python verification checks for replacement arrays, transversals, and moments |
| [CITATION.cff](CITATION.cff) | Citation metadata |
| [.zenodo.json](.zenodo.json) | Archival metadata |
| [LICENSE](LICENSE) | MIT license |
| [SHA256SUMS.txt](SHA256SUMS.txt) | SHA-256 checksums for the release files |

The companion Lean 4 formalization archive `kahn-hypergraph-chromatic-index-disproof-lean4-v131.tar.gz` is attached to Zenodo and GitHub Release `v1.3.1`.

## Reproduction

Run the finite Python checks and compile the manuscript from the release root:

```sh
python3 -W error -I -B verify_kahn_disproof.py
python3 -W error -I -B check_extensions.py
shasum -a 256 -c SHA256SUMS.txt
tectonic main.tex
```

After extracting `kahn-hypergraph-chromatic-index-disproof-lean4-v131.tar.gz`, run the offline bundle audit (standard library only):

```sh
python3 -W error -IB audit.py
python3 -W error -IBO audit.py
```

To replay the Lean 4 build and independent kernel checks from scratch on a machine with Lean 4.35.0, pinned Mathlib dependencies, `leanchecker`, and `nanoda_bin`, follow `SCOPE.md` and run `bash replay.sh` in a fresh staging directory.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
