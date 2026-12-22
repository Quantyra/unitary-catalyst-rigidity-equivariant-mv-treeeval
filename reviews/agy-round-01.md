# Independent Prepublication Review Report — AGY Lens (Resources & Reproducibility, `round-01`)

- **Preprint:** `unitary-catalyst-rigidity-equivariant-mv-treeeval` (`v2.0.0`, superseding `v1.0.0` DOI `10.5281/zenodo.25489901` under Concept DOI `10.5281/zenodo.25489900`)
- **Frozen Candidate Commit:** `8872163729e3f1a64fb889deba67cd4b0d7f3926`
- **Immutable Frozen Directory:** `<FROZEN_SNAPSHOT>`
- **Assigned Lens:** AGY — Resources & Reproducibility (`round-01`)
- **Epistemic Status:** Informal AI-assisted mathematics accompanied by exact executable finite witnesses (`formal_coverage = 0`; neither formally verified in Lean/Coq/Isabelle nor peer-reviewed). Ordinary total-language $\mathsf{BPP}$ vs. $\mathsf{BQP}$ and general sub-$O(t/\sqrt{\log t})$ simulation of unrestricted $\mathsf{BPTIME}[t]$ / $\mathsf{BQTIME}[t]$ remain **strictly open**.

---

## 1. Verdict & Severity Tally

- **VERDICT:** `GO-WITH-NOTES`
- **SEVERITY TALLY:** `BLOCKER: 0 | MAJOR: 0 | MINOR: 2` *(plus 4 informational `NOTE` items below)*

**Summary Assessment:** Across a complete line-by-line audit of all 7 tracked text files, a full visual inspection of all 71 pages of [manuscript.pdf](../manuscript.pdf), live zero-float execution of [verify.py](../verify.py) (`exit 0`, `0` warnings, `222` categorized assertions, `9,212,383` inner witness evaluations, bit-identical canonical digest), and twin isolated deterministic Tectonic `0.17.0` rebuilds (`exit 0`, `0` TeX warnings, bit-for-bit SHA-256 match with the frozen PDF), the `v2.0.0` mathematical candidate is reproducible, internally consistent, leak-free, and epistemically honest. No mathematical errors, arithmetic-contract violations, or reproducibility failures were found. Two minor non-blocking hygiene/defensive-coding improvements (`MINOR`) and four non-defect informational notes (`NOTE`) are documented below.

---

## 2. Numbered Findings

### Finding 1 — `MINOR`: Missing `(0, 0)` guard and signed negative-index bypass on inlined fast-path $V_{q^2-1}$ writes and active-set checks

- **Location:**
  - [verify.py](../verify.py#L4589-L4597) (`active_indices_v48` and `oblivious` threshold `< 48`)
  - [verify.py](../verify.py#L5887-L5895) (`active_indices_v960` and threshold `< 960`)
  - [verify.py](../verify.py#L6619-L6636) (`_mv6_mul_node_reused_3reg._get_pair`, `_set_pair`, and leaf diagonal update)
  - [verify.py](../verify.py#L8535-L8585) (`GeneralCatalyticMVEngine.active_indices`, `read_slot`, `oblivious_read_virtual_traced`)
  - [verify.py](../verify.py#L8788-L8791) and [verify.py](../verify.py#L8947-L8956) (`GeneralCatalyticMVEngine.mul_node_reused_3reg` non-oblivious leaf and shear writes)
- **Technical Explanation:**
  While `phi_v48_enc` ([verify.py](../verify.py#L4559-L4562)), `phi_v960_enc` ([verify.py](../verify.py#L5856-L5859)), `GeneralCatalyticMVEngine.phi_enc` ([verify.py](../verify.py#L8539-L8542)), and `GeneralCatalyticMVEngine.write_slot` ([verify.py](../verify.py#L8568-L8571)) explicitly fail closed when `(x, y) == (0, 0)`, four inlined fast-path write sites compute `(q * x + y - 1) ^ sigma` directly without guarding `(x, y) == (0, 0)`:
  1. `_mv6_mul_node_reused_3reg._set_pair` (L6624);
  2. `_mv6_mul_node_reused_3reg` leaf diagonal update (L6636);
  3. `GeneralCatalyticMVEngine.mul_node_reused_3reg` non-oblivious leaf update (L8791);
  4. `GeneralCatalyticMVEngine.mul_node_reused_3reg` non-oblivious non-`V_ones` shear update (L8956).

  Simultaneously, the active-set checks `active_indices_v48`, `active_indices_v960`, and `GeneralCatalyticMVEngine.active_indices` test `(b ^ sigma) < vq_size` without asserting `0 <= (b ^ sigma)`, and `read_slot` / `_get_pair` index `dec_x[v], dec_y[v]` without asserting `0 <= v < vq_size`. Because Python `int` values are arbitrary-precision signed integers, if a hypothetical future bug produced `(x, y) == (0, 0)` at one of those four fast-path sites, it would store `(-1) ^ sigma`. On readback, `(((-1) ^ sigma) ^ sigma) == -1`, which satisfies `-1 < vq_size` (so `check_active_ref` would not catch it) and silently wraps around via Python negative tuple indexing `dec_x[-1], dec_y[-1]` to `(q - 1, q - 1)` instead of raising an exception.

  *Why `MINOR` (not `MAJOR` or `BLOCKER`):* Every mathematical step executed by these routines is an invertible $\mathrm{SL}_2(\mathbb{F}_q)$ shear, diagonal map, or quarter-turn that preserves $V_{q^2-1} = \mathbb{F}_q^2 \setminus \{(0, 0)\}$ bijectively, and all live runs assert exact root outputs and bit-for-bit tape restoration. No current witness or theorem check is invalidated; this is purely defensive fail-closed hardening.
- **Concrete Recommended Fix:**
  1. Add an explicit `if x == 0 and y == 0: raise RuntimeError(...)` guard (or route through `write_slot` / `phi_enc`) at L6624, L6636, L8791, and L8956.
  2. Tighten active-set predicates to `0 <= (b ^ sigma) < vq_size` (at L4589, L4597, L5887, L5895, L8537, L8583) and validate `0 <= v < vq_size` inside `read_slot` / `_get_pair` before indexing `dec_x[v], dec_y[v]`.

---

### Finding 2 — `MINOR`: Table 3 (`\label{tab:finite-dc}`) is not referenced in prose

- **Location:** [manuscript.tex](../manuscript.tex#L468-L485) (`\label{tab:finite-dc}`, rendered on [manuscript.pdf](../manuscript.pdf) p. 22)
- **Technical Explanation:**
  Cross-reference auditing across all 114 `\label{...}` definitions and 339 `\ref{...}` / `\eqref{...}` invocations in [manuscript.tex](../manuscript.tex) confirmed zero undefined references and zero label/prefix mismatches, and 20 of the 21 tables are cited in prose (`1`–`4` times each). Table 3 (`tab:finite-dc`, summarizing the complete all-$d_C \ge 2$ exact infidelity $C^*_\eta(d_C)$ and trace-distance $C^*_D(d_C)$ closure) is the sole table with `0` `\ref{tab:finite-dc}` references in the body text.
- **Concrete Recommended Fix:**
  Insert a brief explicit pointer in Section 2.2—for example, `(summarized in Table~\ref{tab:finite-dc})` at the end of Theorem 2 or in the concluding summary sentence of its proof ([manuscript.tex](../manuscript.tex#L464-L466)).

---

### Finding 3 — `NOTE`: Tight vertical line spacing in Table 18 (`\arraystretch{0.83}`)

- **Location:** [manuscript.tex](../manuscript.tex#L1671-L1688) (`\label{tab:verifier-catalog}`, rendered on [manuscript.pdf](../manuscript.pdf) p. 66)
- **Technical Explanation:**
  To fit all 9 modules of Table 18 cleanly onto a single page with `0` TeX warnings, [manuscript.tex](../manuscript.tex#L1671) sets `\renewcommand{\arraystretch}{0.83}`. Visual inspection of PDF p. 66 confirms the table is fully legible with no text clipping or margin overflow, though superscripts/subscripts in the dense `M1` description cell (`p_D^* = 121/170`, `U_{\mathrm{circ}}^{(d_C)}`, `U_{\mathrm{magic}}^{(1,2)}`) come visually very close to adjacent wrapped lines.
- **Concrete Recommended Fix:**
  Optional cosmetic polish in a future revision: slightly increase `\arraystretch` (e.g., `0.90`–`0.95`) or trim a few redundant parenthetical characters in row `M1` if vertical breathing room is desired.

---

### Finding 4 — `NOTE`: Distinction between full-matrix unitary verification and exact scalar Kraus/Gram verification in Module `M1`

- **Location:** [verify.py](../verify.py#L2587-L2885), [manuscript.tex](../manuscript.tex#L464), [README.md](../README.md#L55)
- **Technical Explanation:**
  In `M1`, `U_{25/16}`, `U_{121/63}`, `U_{361/160}`, `U_\lambda`, `U_{\varepsilon;5}`, `U^{(3)}`, `U^{(4)}`, `U_{\mathrm{ent}}`, and the $d_W = 1$ witnesses $V_C = \operatorname{diag}(i, 1, \dots, 1)$ are constructed as explicit unitary matrices over $\mathbb{Q}(\zeta_8)$ with full unitarity, Kraus extraction, Gram matrix, and pivoted Hermitian $LDL^\dagger$ PSD checks. By contrast, the fixed-$d_W = d_C$ circle family $U_{\mathrm{circ}}^{(d_C)}(\vartheta)$ ([verify.py](../verify.py#L2591-L2624)) and the $C^*_D(2, 3, 4)$ measure-and-flip / measure-and-reset / affine Kraus-rank compression witnesses ([verify.py](../verify.py#L2669-L2871)) are checked via exact scalar `Fraction` identities (Kraus completeness, Gram diagonal entries, Choi determinant $\det B_a = 0$, $150$-step quartic bisection with $< 2^{-100}$ interval width, and $7$-point sampled maximum regressions) without instantiating explicit Stinespring unitary matrices on $\mathbb{C}^{d_W d_C}$. Both [manuscript.tex](../manuscript.tex#L464) ("fixed-$d_W = d_C$ circle identities ($U_{\mathrm{circ}}^{(d_C)}(\vartheta)$)" and "exact affine Gram-rank ... and trace-preservation checks") and [README.md](../README.md#L55) describe this accurately; recorded solely for reader clarity.
- **Concrete Recommended Fix:**
  No fix required for `v2.0.0`. Optionally, a future version could add explicit small-dimension Stinespring unitary matrix checks for $d_C = 2$ ($a = 256/179$, $d_W = 3$) over an algebraic extension if desired.

---

### Finding 5 — `NOTE`: Pre-freeze metadata placeholders and documented `SOURCE_DATE_EPOCH` 1-day offset

- **Location:** [README.md](../README.md#L70-L79), [CITATION.cff](../CITATION.cff#L6-L18), [.zenodo.json](../.zenodo.json#L5-L12)
- **Technical Explanation:**
  1. As expected for this immutable pre-Three-Lens mathematical candidate, the fresh `v2.0.0` Zenodo version DOI and `v2.0.0` review-evidence files (`review.md`, `review-evidence.json`, `reviews/`) are absent pending post-Three-Lens release assembly, while the superseded `v1.0.0` DOI (`10.5281/zenodo.25489901`) and Concept DOI (`10.5281/zenodo.25489900`) are accurately cited.
  2. The deterministic PDF build timestamp `SOURCE_DATE_EPOCH=1797811200` corresponds to `2026-12-21T00:00:00Z` (`/CreationDate(D:20261221000000-00'00')` in [manuscript.pdf](../manuscript.pdf)), one day earlier than the `v2.0.0` release date (`2026-12-22`). This is transparently documented in [README.md](../README.md#L70) and does not affect reproducibility.
- **Concrete Recommended Fix:**
  No action needed in the frozen mathematical candidate; populate `v2.0.0` DOI and review-evidence bundle normally at post-Three-Lens release assembly.

---

### Finding 6 — `NOTE`: Structural scope of `M7` finite Model-A witnesses vs. Open Obligations `O1`–`O4` and `lean-certification-plan.md`

- **Location:** [manuscript.tex](../manuscript.tex#L1395-L1470) (Tables 12–14, `O1`–`O4`), [lean-certification-plan.md](../lean-certification-plan.md#L1-L32), [verify.py](../verify.py#L9640-L10980)
- **Technical Explanation:**
  Verified that [manuscript.tex](../manuscript.tex) (Section 5.4, Table 12, Table 13, Open Obligations `O1`–`O4`), [README.md](../README.md), [lean-certification-plan.md](../lean-certification-plan.md), and [verify.py](../verify.py) consistently separate:
  - discharged arbitrary-$r$ algebraic constructions (Model B pending `(B1)`–`(B5)`);
  - finite Model-A Toy TM / literal padded HPR Lemma 3.6 binary gather / bijective $b = 2$ Bennett / macroscopic schedule-descriptor witnesses (with full disclosure of materialized vs. streamed structures in Table 12, and noting that `ReversibleGateTracer` checks macroscopic descriptor invariance rather than CPython opcode or elementary bit-level gate compilation); and
  - the explicitly open general Model-A compiler obligations `O1`–`O4`, with `formal_coverage = 0`.
  [lean-certification-plan.md](../lean-certification-plan.md) is an accurate non-claiming roadmap matching every v2.0.0 theorem and module.
- **Concrete Recommended Fix:**
  None required.

---

## 3. Verification Scope, Executed Commands, Artifacts, and Limitations

### 3.1 Complete Inventory & Pre-/Post-Execution Integrity Check

Every file in the frozen directory was hashed before and after all operations; **zero files were created, modified, or deleted** (and zero `__pycache__` directories were emitted):

| File | Bytes | Lines | Verified SHA-256 (Pre & Post) | Audit Status |
|---|---:|---:|---|---|
| [.zenodo.json](../.zenodo.json) | 16,309 | 129 | `e2db3e764cf1e53d60c23e92746b569202c3b12e0930e188f8fbba80c6669c52` | Read 100%; valid JSON (19 `related_identifiers`), XML/HTML-well-formed `<p>` description, 0 LaTeX leaks |
| [CITATION.cff](../CITATION.cff) | 2,318 | 26 | `0568c103aee944d8b6c4390534860a3b2e67202069fb3041c2368c02f5ab2c1d` | Read 100%; CFF 1.2.0 keys valid, 0 tabs, 0 LaTeX leaks (structural check; no PyYAML installed) |
| [LICENSE](../LICENSE) | 18,656 | 395 | `9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94` | Read 100%; standard CC BY 4.0 legal text |
| [README.md](../README.md) | 37,787 | 83 | `282a7815200ccadb36395400a6419b8e3a6c6f0d10aa08ac550268ce4de7be14` | Read 100%; matches `verify.py` & `manuscript.tex` numbers/hashes exactly |
| [lean-certification-plan.md](../lean-certification-plan.md) | 18,889 | 32 | `37c4eee3bcc387dd64d61cfa3f780f96c1d57ce76d191df7b585c721c59742d2` | Read 100%; aligned with v2.0.0 theorem inventory and `formal_coverage = 0` |
| [manuscript.tex](../manuscript.tex) | 369,138 | 1,901 | `2dfb521200f585fa32bf079bc068062dc039845068919538291c0941501ae3ef` | Read 100%; 16 thms, 5 props, 1 cor, 1 rem, 27/27 bib cited, 114 labels / 339 refs |
| [verify.py](../verify.py) | 511,508 | 11,858 | `ea66914a74ccd0dc3615a3d111a1fe4ab61b340493137336ae2e2651edb404fe` | Read 100%; executed live; 0 unused imports/defs/globals/methods; read-only I/O |
| [manuscript.pdf](../manuscript.pdf) | 720,898 | 71 pp. | `737d049a7b11b65d44cc45c9518fefb370c95badf2b21ad74b58d917cca3a392` | Visual inspection of 71/71 pages; raw + 145/145 zlib-decompressed streams scanned; rebuilt bit-for-bit |

### 3.2 Live Exact Python Verification (`verify.py`)

- **Command Executed** (inside `<FROZEN_SNAPSHOT>`, Python `3.14.10`):
  ```powershell
  python -O -u -B -W error verify.py
  ```
- **Exit Code:** `0` (`0` warnings)
- **Measured Runtime:** `180.543 s` wall-clock (`elapsed : 179424.024 ms` internal script timer)
- **Verbatim Key Output Lines:**
  ```text
  === QUANTITATIVE UNITARY CATALYST RIGIDITY & EQUIVARIANT MV CATALYTIC TREEEVAL VERIFIER (v2.0.0) ===
  python_version          : 3.14.10
  source_sha256           : ea66914a74ccd0dc3615a3d111a1fe4ab61b340493137336ae2e2651edb404fe
  formal_coverage         : 0
  ordinary_bpp_vs_bqp     : STRICTLY_OPEN
  general_sub_bd          : STRICTLY_OPEN
  m0_diag_counts          : ast=108406, bc_objs=1146, bc_instrs=175384
  m1_sec2_rigidity_digest : 99ac91a5a8f6bf64
  m2_sec3_cdft_digest     : dec82c4d67c6c075
  m3_sec4_5_m6_v48_digest : 2a476a15a76a773d
  m4_sec4_5_m30_v960_dig  : 426841a3b2405d61
  m5_sec5_3reg_qcsp_dig   : e6e5803c9b6d8ba2
  m6_sec4_5_genr_r4_dig   : 387aa27e2d601396
  m7_sec5_modela_toytm_dg : 064f138078a76483
  m8_sec6_wedge_digest    : bafb7bb9d8e1bb0b
  section_checks          : [('INIT', 0), ('M0_CONTRACT_AND_SELF_AUDIT', 25), ('M1_SEC2_CATALYST_RIGIDITY_AND_TRICHOTOMY', 45), ('M2_SEC3_COHERENT_CATALYTIC_DFT', 15), ('M3_SEC4_5_TWOPRIME_M6_V48_TREEEVAL', 20), ('M4_SEC4_5_THREEPRIME_M30_V960_TREEEVAL', 17), ('M5_SEC5_3REG_REUSE_COHERENT_QCSPACE_AND_LEDGER', 29), ('M6_SEC4_5_GENERAL_R_AND_LIVE_R4_V44520', 24), ('M7_SEC5_FINITE_MODEL_A_TOY_TM_AND_GATHER_SUITE', 11), ('M8_SEC6_WILLIAMS_BENDANIEL_WEDGE_AND_PROXIES', 36)]
  section_inner_evals     : [('INIT', 0), ('M0_CONTRACT_AND_SELF_AUDIT', 0), ('M1_SEC2_CATALYST_RIGIDITY_AND_TRICHOTOMY', 2255), ('M2_SEC3_COHERENT_CATALYTIC_DFT', 1073), ('M3_SEC4_5_TWOPRIME_M6_V48_TREEEVAL', 35313), ('M4_SEC4_5_THREEPRIME_M30_V960_TREEEVAL', 65383), ('M5_SEC5_3REG_REUSE_COHERENT_QCSPACE_AND_LEDGER', 540), ('M6_SEC4_5_GENERAL_R_AND_LIVE_R4_V44520', 9077486), ('M7_SEC5_FINITE_MODEL_A_TOY_TM_AND_GATHER_SUITE', 10388), ('M8_SEC6_WILLIAMS_BENDANIEL_WEDGE_AND_PROXIES', 19945)]
  category_checks         : [('primitive_self_audit', 25), ('theorem_witness', 190), ('tradeoff_probe', 7)]
  inner_witness_evals     : 9212383
  total_checks_passed     : 222
  canonical_digest        : 84a411ca0a13fb4e95c730c2114820a5ec19882e4ad7f718df1a9e94fdece98d
  elapsed                 : 179424.024 ms
  STATUS                  : PASS
  ```
- **Exact Cross-Document Match:** Every digest (`m1`–`m8` and `canonical_digest`), `source_sha256`, `m0_diag_counts`, `section_checks`, `category_checks`, and `section_inner_evals` matches [README.md](../README.md) and Tables 18–20 of [manuscript.tex](../manuscript.tex) bit-for-bit.

### 3.3 Deterministic Isolated Tectonic PDF Rebuild

- **Tool & Environment:** `tectonic` (`Tectonic 0.17.0`), `SOURCE_DATE_EPOCH=1797811200`, executed in two fresh external `%TEMP%` directories containing only a copy of [manuscript.tex](../manuscript.tex) (both temp directories deleted afterward).
- **Run 1 (`tectonic manuscript.tex`):**
  - `exit=0`, elapsed `10.425 s`, output size `720,898` bytes.
  - Built SHA-256: `737d049a7b11b65d44cc45c9518fefb370c95badf2b21ad74b58d917cca3a392` — **exact bit-for-bit match** with frozen [manuscript.pdf](../manuscript.pdf).
  - Stderr note: one benign environment message (`Fontconfig error: Cannot load default config file: No such file: (null)`), unrelated to TeX compilation.
- **Run 2 (`tectonic --keep-logs manuscript.tex`):**
  - `exit=0`, elapsed `15.980 s`, built SHA-256: `737d049a7b11b65d44cc45c9518fefb370c95badf2b21ad74b58d917cca3a392` — **exact bit-for-bit match**.
  - Log line count: `446`; `Output written on manuscript.xdv (71 pages, 686216 bytes).`
  - **TeX warnings / errors:** `0` (`overfull`, `underfull`, `undefined`, `multiply defined`, `missing character`, `warning`, `error` scan matched only the benign package banner `Package: infwarerr 2019/12/03 v1.5 Providing info/warning/error messages (HO)`).

### 3.4 Hygiene, Leak, Static-Code, and Analytical Checks Performed

- **Encoding & Line-Ending Hygiene:** All 7 tracked text files are valid UTF-8 with no BOM, LF-only (`0` CR/CRLF bytes), and a single trailing `\n` (`0` trailing blank lines). Pure ASCII across `.zenodo.json`, `CITATION.cff`, `lean-certification-plan.md`, `manuscript.tex`, and `verify.py` (non-ASCII limited to `·` in [README.md](../README.md#L3) and standard curly quotes in [LICENSE](../LICENSE#L381)).
- **Leak Scan (Text + Raw PDF + 145/145 FlateDecode PDF Streams):** Scanned for local filesystem paths (`<local-path-and-token-leak-pattern>`, `<macos-home-prefix>`, `<local-path-and-token-leak-pattern>`, `.quantyra`), secret/token prefixes, internal workspace names, and stray metadata. Result: **0 genuine leaks**. PDF Info dictionary contains only expected publication metadata (`/Author` Daniel Fredriksen, `/Creator(LaTeX with hyperref)`, `/Producer(xdvipdfmx (0.1))`, `/CreationDate(D:20261221000000-00'00')`, and 21 public `/URI` links).
- **Static & Read-Only I/O Audit of `verify.py`:** Confirmed `0` unused imports, `0` unused top-level defs/globals/methods, `0` bare `assert`s, `0` `ast.Div`/`ast.Pow`/`float`/`complex`, and sole `open()` call at [verify.py](../verify.py#L1086) reading `abspath(__file__)` in `"rb"` mode for Module `M0`.
- **Mathematical & Cross-Table Audit:** Independently verified all 16 theorems, 5 propositions, 1 corollary, and 1 remark across Sections 2–6 (including the v2.0.0 averaged-complement weighted 4-angle proof of $C^*_\eta(d_C)$, two-parameter variational $C^*_D(d_C)$ proof with envelope identities and affine Kraus-rank compression, 4-line stabilizer-weight bound, first-lobe `(H2)` tightness proof, universal antipodal decoder factorization $P_{2m',\gamma}$, 1-bit MSB XOR mask guarantee, $\lceil\log_2 q\rceil + 2r + 7$ control-stack itemization, tail-certified 3-prime $n = 720$ and 4-prime $n = 5040$ crossovers, `U_root_rev`, Section 5.4 Toy TM / HPR Lemma 3.6 / `O1`–`O4`, and Section 6 Proposition 4–5 / Theorems 14–16), as well as arithmetic consistency of Tables 1–21.

### 3.5 Operations Explicitly Not Performed & Review Limitations

1. **Additional Python interpreter/flag matrix rows:** Only the required command `python -O -u -B -W error verify.py` on Python `3.14.10` was executed live. The other three rows of Table 20 (`3.14.10` without `-O`, and `3.13.7` with/without `-O`) were not re-executed in this review (note that Module `M0` internally compiles and recursively audits `verify.py` bytecode across both `optimize=0` and `optimize=1`).
2. **YAML library validation of `CITATION.cff`:** `PyYAML` is not installed in the active Python `3.14.10` environment, so [CITATION.cff](../CITATION.cff) was verified structurally and line-by-line rather than via a third-party YAML parser.
3. **Primary-literature web verification:** No web fetches or external DOI/arXiv lookups were performed (primary-literature cross-checking is assigned to the independent Grok lens).
4. **Formal machine-checked proof:** `formal_coverage = 0`; exact Python witnesses certify finite algebraic instances, bit-level executions, and tail-certified integer optimizations, not universal quantification over infinite families (which rests on informal human/AI mathematical proofs).
