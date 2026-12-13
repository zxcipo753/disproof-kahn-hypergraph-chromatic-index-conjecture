# A linear gap between the chromatic and fractional chromatic indices of uniform multihypergraphs

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669) · December 13, 2026

[Release v1.2.1](https://github.com/zxcipo753/disproof-kahn-hypergraph-chromatic-index-conjecture/releases/tag/v1.2.1) · [Zenodo concept DOI 10.5281/zenodo.25130548](https://doi.org/10.5281/zenodo.25130548) · [Manuscript source](main.tex) · [Citation](CITATION.cff)

> **100% End-to-End Quadruple-Kernel Lean 4 + Rust `nanoda_bin` Verified (`4/4` PASS):** Complete end-to-end formalization of **Theorem 1**, **Corollary 1**, the **asymptotic refutation of Kahn's Conjecture 1.2 for every uniformity $k\ge3$**, and **Theorem 2** (heavy–light multiplicity separation and parts (i)–(ii), including $\chi'_\ell(H_{\mathrm{light}})\le D+2$) in Lean 4.35.0 + Mathlib under [`lean/`](lean/) (`17` files, `3,536` lines, `0 sorry`, `0` custom axioms, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, `4` main theorems + `4` native Mathlib `rfl` Spec-Gates + `verified_bundle`, independently verified across `lake --wfail build KahnDisproof`, `leanchecker --from-export` (`12.75s`), `leanchecker-paranoid --from-export` (`16.23s`), and Rust `nanoda_bin` checking `13,529` declarations in `2.95s` with `0` errors).

The paper disproves [Kahn's Conjecture 1.2](https://sites.math.rutgers.edu/~jkahn/LMULTI.pdf) for every fixed uniformity $k\ge3$. Write $D$ for the maximum degree, $F=\chi'_f(H)$ for the fractional chromatic index and $C_j$ for the maximum $j$-codegree, counting parallel copies.

## Results

- **Theorem 1 and Corollary 1.** For every integer $q\ge2$ there is a triple system with $D=F=C_2=C_3=3q$ and
  $$\chi'_\ell(H)\ge\chi'(H)\ge D+\frac{D}{247737603}.$$
  Adding $k-3$ private vertices per support preserves all conflicts and gives $C_j=D$ for every $1\le j\le k$. The multigraph case $k=2$ satisfies Kahn's asymptotic equivalence.
- **Theorem 2.** Restricting the multiplicities to one or at least $D/8$ costs at most 97 in the lower bound. For $D>8$ the heavy part is $D$-edge-colorable and the simple linear part has list chromatic index at most $D+O(D^{510/511})$ (and in fact satisfies the direct greedy bound $\chi'_\ell(H_{\mathrm{light}})\le D+2$). Both parts and their union have fractional index $D$. The union eventually violates both hypotheses of the [bounded-codegree and ball-growth theorem](https://doi.org/10.5281/zenodo.25127214) for each fixed admissible exponent.
- **Theorem 3.** For every positive integer $D$, multiplicities at least $D/8$ and support conflict degree at most nine allow $F=D$ and $\chi'\ge D+\sqrt D/8973930-5$. A uniform $F+o(D)$ upper bound in this regime remains open.
- **Theorem 4.** For every $b\ge1$ there is a cubic bipartite expander $G$ with $35\binom{2b}{b}$ vertices per shore and expansion factor at least $1+1/3780$ up to half a shore. Its clique blow-up has $\chi_f(G[K_b])=\chi(G[K_b])=2b$, while $\chi_\ell(G[K_b])\ge\chi_\ell^{(b)}(G)\ge2b+\sqrt b/66010$. For large $b$ a square-root excess persists with distinct lists within each block.

The fractional coloring assigns three units of weight to each coordinate using the six perfect matchings of the Petersen graph. Boolean linearity and intersection tests bound how many edges a color can use outside one coordinate. Every Petersen copy needs more than three integral colors, so counting those exceptional edges forces the gap.

## Lean 4 formalization and quadruple-kernel verification

The complete analytic proof of the disproof of Kahn's Conjecture 1.2 for all uniformities $k\ge3$ (**Theorem 1**, **Corollary 1**, the **asymptotic refutation**, and **Theorem 2** main bound and parts (i)–(ii)) is formalized end-to-end in Lean 4.35.0 with Mathlib under [`lean/`](lean/) (`17` `.lean` files, `3,536` lines). Part (iii) of Theorem 2, Theorems 3 and 4, and Proposition 1 are proved analytically in the manuscript text.

| Manuscript result | Exported theorem ([`lean/KahnDisproof/Main.lean`](lean/KahnDisproof/Main.lean)) | Definitional `rfl` Spec-Gate ([`lean/KahnDisproof/Audit.lean`](lean/KahnDisproof/Audit.lean)) |
| --- | --- | --- |
| Theorem 1 (triples) | `KahnDisproof.kahn_disproof_triples` | `KahnDisproof.Audit.spec_gate_kahn_disproof_triples` |
| Corollary 1 (all $k\ge3$) | `KahnDisproof.kahn_disproof_all_uniformities` | `KahnDisproof.Audit.spec_gate_kahn_disproof_all_uniformities` |
| Refutation of Kahn's Conjecture 1.2 | `KahnDisproof.kahn_conjecture_false` | `KahnDisproof.Audit.spec_gate_kahn_conjecture_false` |
| Theorem 2 (heavy–light split, (i)–(ii)) | `KahnDisproof.kahn_heavy_light_split` | `KahnDisproof.Audit.spec_gate_kahn_heavy_light_split` |

All four main theorems, all four definitional `rfl` Spec-Gates, and their conjunction `KahnDisproof.Audit.verified_bundle` (9 audited targets) passed four independent typecheckers with `0 sorry`, `0` custom axioms, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **Lean 4.35.0** (`cd lean && lake --wfail build KahnDisproof`) — `0` errors, `0` warnings ([`lean/build_r20.log`](lean/build_r20.log), [`lean/axioms_report.txt`](lean/axioms_report.txt)).
2. **`leanchecker --from-export`** — `PASS` in `12.75s` (`Lean default kernel accepts the solution`, [`lean/lean_audit_report.json`](lean/lean_audit_report.json)).
3. **`leanchecker-paranoid --from-export`** — `PASS` in `16.23s` (`Lean default kernel accepts the solution`, [`lean/lean_audit_report.json`](lean/lean_audit_report.json)).
4. **Rust `nanoda_bin`** — `PASS` in `2.95s` (`Checked 13529 declarations with no errors`, [`lean/nanoda_report.txt`](lean/nanoda_report.txt)).

The compressed proof export archive `kahn_disproof_export.ndjson.gz` (9,708,711 bytes; compressed SHA-256 `a7047fa1e273deae447a837cd226078acfe1c59ebefab622109bbb12cb9dd39e`; uncompressed NDJSON SHA-256 `d1ea3e3281e9b60b9ded2aa991fb66a4d91419498a580dae1b875da3aef85b6f`) is distributed as a release asset on GitHub and Zenodo.

## Files

| File | Purpose |
| --- | --- |
| [main.tex](main.tex) | Self-contained manuscript source and bibliography |
| `main.pdf` | Manuscript generated by compilation |
| [verify_kahn_disproof.py](verify_kahn_disproof.py) | Exact finite certificates using the Python standard library |
| [lean/](lean/) | Lean 4.35.0 + Mathlib formalization (`17` files, `3,536` lines), audit script, and quadruple-kernel reports |
| [CITATION.cff](CITATION.cff) | Citation metadata |
| [.zenodo.json](.zenodo.json) | Preprint metadata |
| [LICENSE](LICENSE) | MIT license |

## Reproduction

Run the finite Python checks, static Lean source audit, and manuscript build from the repository root:

```sh
python3 -W error -I -B verify_kahn_disproof.py
python3 lean/check_lean.py --static-only
tectonic main.tex
```

To replay the full Lean 4 build and quadruple-kernel audit (requires Lean 4.35.0, `leanexport`, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin`):

```sh
cd lean
lake --wfail build KahnDisproof
python3 check_lean.py --fresh
```

The Python checks cover the complete labeled fractional coloring at $q=2$, 38 matching decodings, the Boolean and Petersen calculations, small expander and incidence examples, and 55 named negative controls. The general bounds for arbitrary $q$, $D$ and $b$ are proved analytically, and the full disproof for all $k\ge3$ plus the heavy–light split (Theorem 1, Corollary 1, asymptotic refutation, and Theorem 2 (i)–(ii)) are machine-checked end-to-end in Lean 4 and Rust `nanoda_bin`.
