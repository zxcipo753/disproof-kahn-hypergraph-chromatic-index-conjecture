# A linear gap between the chromatic and fractional chromatic indices of uniform multihypergraphs

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669) · December 14, 2026

[Release v1.3.0](https://github.com/zxcipo753/disproof-kahn-hypergraph-chromatic-index-conjecture/releases/tag/v1.3.0) · [Zenodo concept DOI 10.5281/zenodo.25130548](https://doi.org/10.5281/zenodo.25130548) · [Manuscript source](main.tex) · [Citation](CITATION.cff)

> **100% Full-Paper Zero-Hypothesis Quadruple-Kernel Lean 4 + Rust `nanoda_bin` Verified (`4/4` PASS):** End-to-end formalization across **12 exported theorems** covering **Theorem 1**, **Corollary 1**, the **asymptotic refutation of Kahn's Conjecture 1.2 for every uniformity $k\ge3$**, **Theorem 2** (heavy–light multiplicity separation and parts (i)–(ii)), **Lemma 6.1** (support-replacement transfer), **Theorem 3** (prescribed codegrees $C_2=C_3=u$, $D$-regular tripartite construction, $2D$-perfect-matching double cover, and even/odd replication parity gap), **Corollary 2** (all three clauses: explicit $d$-digit vertex bound, subexponential order with linear excess, and polynomial order with near-linear excess), **Theorem 4** (pure large multiplicities $\ge D/8$), **Theorem 5** (cubic bipartite expander list excess for both $n=\binom{2b}{b}$ and $n=600b$, including distinct-list failure), and **Proposition 2** (random sampling list-coloring upper bound) in Lean 4.35.0 + Mathlib under [`lean/`](lean/) (`55` files, `9,921` lines, `0 sorry`, `0` custom axioms, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, `25/25` audited targets = `12` theorems + `12` native Mathlib `rfl` Spec-Gates + `verified_bundle`, independently verified across `lake --wfail build KahnDisproof` (`6.69s`, `0` warnings), `leanchecker --from-export` (`31.75s`), `leanchecker-paranoid --from-export` (`42.84s`), and Rust `nanoda_bin` checking `21,701` declarations / `14,476` theorems in `6.68s` with `0` errors).

The paper disproves [Kahn's Conjecture 1.2](https://sites.math.rutgers.edu/~jkahn/LMULTI.pdf) for every fixed uniformity $k\ge3$. Write $D$ for the maximum degree, $F=\chi'_f(H)$ for the fractional chromatic index, and $C_j$ for the maximum $j$-codegree, counting parallel copies.

## Results

- **Theorem 1 and Corollary 1.** For every integer $q\ge2$ there is a triple system with $D=F=C_2=C_3=3q$ and
  $$\chi'_\ell(H)\ge\chi'(H)\ge D+\frac{D}{3\,111\,903}.$$
  Adding $k-3$ private vertices per support preserves all conflicts and gives $C_j=D$ for every $1\le j\le k$. The multigraph case $k=2$ satisfies Kahn's asymptotic equivalence.
- **Theorem 2.** Restricting the multiplicities to one or at least $D/8$ costs at most $13$ in the lower bound. For $D>8$ the heavy part is $D$-edge-colorable with at most four heavy supports per point, and the simple linear light part satisfies $F(H_{\mathrm{light}})=D$ and $\chi'_\ell(H_{\mathrm{light}})\le D+2$. The full system eventually violates both hypotheses (H1) and (H2) of the [bounded-codegree and ball-growth theorem](https://doi.org/10.5281/zenodo.25127214) for each fixed $0<\gamma\le1$.
- **Theorem 3 and Lemma 6.1.** For all integers $D\ge3$ and $1\le u\le D$ there is a $D$-regular tripartite triple system $R$ with $C_2=C_3=u$, linear distinct supports, and a double cover by $2D$ perfect matchings. Replacing every edge by $b\ge1$ copies yields $\chi'_f(bR)=bD$, $\chi'(bR)=bD$ for even $b$, and
  $$bD+\frac{u}{400\,000\,000}\le\chi'(bR)\le bD+\lfloor D/3\rfloor$$
  for odd $b$.
- **Corollary 2.** Shorter $d$-digit mode addresses preserve Theorem 3 with lower bound $u/(400\,000\,000\,d\,4^{d-1})$ on $O(dD^3\,4^{d\lceil D^{1/d}\rceil})$ vertices. In particular, for each $\varepsilon>0$ a linear excess $\Omega_\varepsilon(D)$ occurs on $\exp(O_\varepsilon(D^\varepsilon))$ vertices, and a near-linear excess $\Omega_\varepsilon(D^{1-\varepsilon})$ occurs on $D^{O_\varepsilon(1)}$ vertices.
- **Theorem 4.** For every integer $D\ge1$, multiplicities at least $D/8$, at most four supports per point, and support conflict degree $\Delta_0\le9$ allow $F=D$ and $\chi'_\ell\ge\chi'\ge D+\sqrt D/2\,283\,120-5$.
- **Theorem 5 and Propositions 1–2.** For every $b\ge1$ and $n\in\{\binom{2b}{b},600b\}$ there is a simple cubic bipartite expander $G$ with $35n$ vertices per shore and expansion factor at least $1+1/3780$ up to half a shore whose $b$-clique blow-up satisfies $\chi_f(G[K_b])=\chi(G[K_b])=2b$ and $\chi_\ell(G[K_b])\ge\chi_\ell^{(b)}(G)\ge 2b+\sqrt b/36\,020$ (with $\Omega(\sqrt b)$ excess also for pairwise distinct lists within each block when $b$ is large). Proposition 1 gives a matching $2b+O(\sqrt N)$ upper bound on $N$-vertex bipartite graphs via Lovett–Meka discrepancy, and Proposition 2 gives a general random-sampling list upper bound for weighted blow-ups.

## Lean 4 formalization and quadruple-kernel verification

The Lean 4.35.0 + Mathlib formalization under [`lean/`](lean/) (`55` `.lean` files, `9,921` lines) proves all twelve exported theorems in [`lean/KahnDisproof/Main.lean`](lean/KahnDisproof/Main.lean) without external combinatorial hypotheses, paired with twelve definitional (`rfl`) specification gates in [`lean/KahnDisproof/Audit.lean`](lean/KahnDisproof/Audit.lean) expanding every definition down to finite sets, cardinalities, disjointness, functions, and real sums:

| Manuscript result | Exported theorem ([`lean/KahnDisproof/Main.lean`](lean/KahnDisproof/Main.lean)) | Definitional `rfl` Spec-Gate ([`lean/KahnDisproof/Audit.lean`](lean/KahnDisproof/Audit.lean)) |
| --- | --- | --- |
| Theorem 1 (triples, $D/247\,737\,603$) | `KahnDisproof.kahn_disproof_triples` | `KahnDisproof.Audit.spec_gate_kahn_disproof_triples` |
| Corollary 1 (all $k\ge3$, $D/247\,737\,603$) | `KahnDisproof.kahn_disproof_all_uniformities` | `KahnDisproof.Audit.spec_gate_kahn_disproof_all_uniformities` |
| Asymptotic refutation of Kahn's Conjecture 1.2 | `KahnDisproof.kahn_conjecture_false` | `KahnDisproof.Audit.spec_gate_kahn_conjecture_false` |
| Theorem 2 (heavy–light split, $-97$, (i)–(ii)) | `KahnDisproof.kahn_heavy_light_split` | `KahnDisproof.Audit.spec_gate_kahn_heavy_light_split` |
| Lemma 6.1 (support-replacement transfer) | `KahnDisproof.kahn_transfer_lemma` | `KahnDisproof.Audit.spec_gate_kahn_transfer_lemma` |
| Theorem 3 (prescribed $C_2=C_3=u$, replication parity) | `KahnDisproof.kahn_prescribed_codegrees_replication` | `KahnDisproof.Audit.spec_gate_kahn_prescribed_codegrees_replication` |
| Corollary 2 ($d$-digit vertex bound, $C_{\mathrm{abs}}=200\,000$) | `KahnDisproof.kahn_shorter_addresses_vertex_bound` | `KahnDisproof.Audit.spec_gate_kahn_shorter_addresses_vertex_bound` |
| Corollary 2 (subexponential order, linear excess) | `KahnDisproof.kahn_subexponential_linear_excess` | `KahnDisproof.Audit.spec_gate_kahn_subexponential_linear_excess` |
| Corollary 2 (polynomial order, near-linear excess) | `KahnDisproof.kahn_polynomial_size_near_linear_excess` | `KahnDisproof.Audit.spec_gate_kahn_polynomial_size_near_linear_excess` |
| Theorem 4 (pure large multiplicities $\ge D/8$) | `KahnDisproof.kahn_pure_large_multiplicities` | `KahnDisproof.Audit.spec_gate_kahn_pure_large_multiplicities` |
| Theorem 5 (cubic bipartite expander list excess) | `KahnDisproof.kahn_cubic_expander_list_excess` | `KahnDisproof.Audit.spec_gate_kahn_cubic_expander_list_excess` |
| Proposition 2 (random-sampling list upper bound) | `KahnDisproof.kahn_list_sampling_upper_bound` | `KahnDisproof.Audit.spec_gate_kahn_list_sampling_upper_bound` |

The tightened constants in Theorem 1 / Corollary 1 ($D/3\,111\,903$) and Theorem 2 ($D/3\,111\,903 - 13$), part (iii) of Theorem 2, and Proposition 1 (invoking the Lovett–Meka partial coloring lemma) are proved on paper.

All 12 exported theorems, all 12 definitional `rfl` Spec-Gates, and their conjunction `KahnDisproof.Audit.verified_bundle` (`25/25` audited targets) passed four independent typecheckers with `0 sorry`, `0` custom axioms, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **Lean 4.35.0** (`cd lean && lake --wfail build KahnDisproof`) — `PASS` in `6.69s`, `0` errors, `0` warnings ([`lean/axioms_report.txt`](lean/axioms_report.txt), [`lean/lean_audit_report.json`](lean/lean_audit_report.json)).
2. **`leanchecker --from-export`** — `PASS` in `31.75s` (`Lean default kernel accepts the solution`, [`lean/lean_audit_report.json`](lean/lean_audit_report.json)).
3. **`leanchecker-paranoid --from-export`** — `PASS` in `42.84s` (`Lean default kernel accepts the solution`, [`lean/lean_audit_report.json`](lean/lean_audit_report.json)).
4. **Rust `nanoda_bin`** — `PASS` in `6.68s` (`Checked 21701 declarations with no errors`, `14,476` theorems, [`lean/nanoda_report.txt`](lean/nanoda_report.txt)).

The compressed proof export archive `kahn_disproof_export.ndjson.gz` (18,830,311 bytes; compressed SHA-256 `878a233cd5398cc81703e026668ff4e79560412b1a03cf0a50166046ff12293e`; uncompressed NDJSON SHA-256 `d604e4d5c0ab97b1d26169cafba74d3c9b648ead21b5b9ea56d8cdde9e6e1325`) is distributed as an asset on [GitHub Release v1.3.0](https://github.com/zxcipo753/disproof-kahn-hypergraph-chromatic-index-conjecture/releases/tag/v1.3.0).

## Files

| File | Purpose |
| --- | --- |
| [main.tex](main.tex) | Self-contained manuscript source and bibliography |
| `main.pdf` | Manuscript generated by compilation |
| [verify_kahn_disproof.py](verify_kahn_disproof.py) | Exact finite certificates for the main construction using the Python standard library |
| [check_extensions.py](check_extensions.py) | Exact finite certificates for replacement arrays, transversals, and half-subset moments |
| [lean/](lean/) | Lean 4.35.0 + Mathlib formalization (`55` files, `9,921` lines), audit script, and quadruple-kernel reports |
| [CITATION.cff](CITATION.cff) | Citation metadata |
| [.zenodo.json](.zenodo.json) | Preprint metadata |
| [LICENSE](LICENSE) | MIT license |

## Reproduction

Run the finite Python checks, static Lean source audit, and manuscript build from the repository root:

```sh
python3 -W error -I -B verify_kahn_disproof.py
python3 -W error -I -B check_extensions.py
python3 lean/check_lean.py --static-only
tectonic main.tex
```

To replay the full Lean 4 build and quadruple-kernel audit (requires Lean 4.35.0, `leanexport`, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin`):

```sh
cd lean
lake --wfail build KahnDisproof
python3 check_lean.py --fresh
```
