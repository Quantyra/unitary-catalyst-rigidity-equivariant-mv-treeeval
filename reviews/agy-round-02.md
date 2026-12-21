# Independent Prepublication Review — Resources and Reproducibility Lens (AGY, `round-02`)

**Preprint slug:** `unitary-catalyst-rigidity-equivariant-mv-treeeval` (`v1.0.0`, December 21, 2026)  
**Frozen candidate commit:** `8ff6eba60ac8e35659212a77f70a53b332068688`  
**Immutable snapshot audited:** `<FROZEN_SNAPSHOT>`  
**Reviewer lens:** Resources and Reproducibility (AGY)

---

## 1. Verdict and Severity Tally

- **Verdict:** `GO-WITH-NOTES`
- **Severity tally:** `BLOCKER: 0 | MAJOR: 0 | MINOR: 2` *(plus 2 informational `NOTE`s)*

**Executive assessment:** Every tracked file in the immutable frozen snapshot was read in full, all 12 theorems, 6 propositions, 1 corollary, 1 remark, 18 tables, Model-B circuit-compilation qualifications, and the conditional Model-A 8-obligation ledger were audited mathematically and against executable code, and all 49 pages of [manuscript.pdf](../manuscript.pdf) were inspected visually. Live execution of [verify.py](../verify.py) passed across all four interpreter/flag combinations (`Python 3.14.10` and `Python 3.13.7`, both with and without `-O`, under `-u -B -W error`) with exit code `0`, `0` warnings, `166` categorized assertions, `124,168` inner witness evaluations, and bit-identical canonical digest `090f8441c77efe42d5bda9d16a22369c8ab32073a3c17b4c5569f82b631a096a`. Isolated Tectonic `0.17.0` rebuilds with `SOURCE_DATE_EPOCH=1797811200` reproduced [manuscript.pdf](../manuscript.pdf) bit-for-bit (`519,035` bytes, `49` pages, SHA-256 `520f6fba429824771a730cca415b6fd92fa9165ce2176867ff05f6541bbe3998`, `0` final-pass TeX warnings in `manuscript.log`). UTF-8/LF/no-BOM hygiene and raw + FlateDecode PDF leak scans are completely clean. Epistemic boundaries (`formal_coverage = 0`, ordinary $\mathsf{BPP}$ vs. $\mathsf{BQP}$ strictly open, general sub-$O(t/\sqrt{\log t})$ strictly open, Model-B compilation items (B1)–(B5), conditional Model-A Obligations 1–8) are maintained consistently across all files. Two non-blocking `MINOR` presentation/code-hygiene items and two informational `NOTE`s are documented below.

---

## 2. Numbered Findings

### Finding 1 — `MINOR`: Ambiguous column headers and caption phrasing for bit-length entries in Table 11
- **Location:** [manuscript.tex](../manuscript.tex#L1089-L1105) (Table 11, PDF p. 38); code source [verify.py](../verify.py#L5928-L5950) (`qcspace_scaling`).
- **Explanation:** Table 11's caption states `(all table entries are bit-lengths)` while its column headers read `$\log_2 t$`, `Clean $s_{\mathrm{clean}}$`, `$s_{\mathrm{W+CM}}$`, `$2$-prime $\log_2 d_2$`, `$3$-prime $\log_2 d_3$`, `Height $h$`, and `Clock $\log_2 T_{\mathrm{gate}}$` without a `b`/`bits` suffix (in contrast to Table 14 on p. 44, which explicitly labels bit-length columns `$S_{\mathrm{free}}$ b`, `$F_2$ b`, etc.). Comparing against `verify.py` lines 5931–5949:
  1. Column 1 (`32, 64, 128, 1{,}024, 4{,}096`) is the integer value $\log_2 t$ itself, not a bit-length (`t.bit_length() == log_t + 1` and `log_t.bit_length()` is `6..13`).
  2. Columns 2, 3, and 6 report single-logarithmic bit-lengths (`s_clean.bit_length()`, `s_williams_cm.bit_length()`, `h_val.bit_length()`), whereas Columns 4, 5, and 7 report *bit-lengths of the exponents* (`log2_d2.bit_length()`, `log2_d3.bit_length()`, `log2_tgate.bit_length()`), which are double-logarithmic in $d_2, d_3, T_{\mathrm{gate}}$. For example, at $\log_2 t = 32$, $\log_2 d_2 = \lfloor\sqrt{2^{16}\cdot 16}\rfloor = 1024$ (so $d_2 \approx 2^{1024}$), and the table displays `11` $= (1024).\mathrm{bit\_length}()$. Without consulting `verify.py`, a reader can easily misread `11` as $\log_2 d_2 = 11$ ($d_2 = 2^{11}$).
- **Recommended fix:** Add explicit bit-length markers to Columns 2–7 (e.g., `$s_{\mathrm{clean}}$ b`, `$s_{\mathrm{W+CM}}$ b`, `$(\log_2 d_2)$ b`, `$(\log_2 d_3)$ b`, `$h$ b`, `$(\log_2 T_{\mathrm{gate}})$ b`) and clarify in the caption that Column 1 gives $\log_2 t$ while Columns 2–7 give integer bit-lengths of the named quantities (so Columns 4, 5, and 7 are bit-lengths of the exponents $\log_2 d_2$, $\log_2 d_3$, and $\log_2 T_{\mathrm{gate}}$).

### Finding 2 — `MINOR`: Unused import and seven unreachable helper definitions in `verify.py`
- **Location:** [verify.py](../verify.py#L39) (`from math import gcd`), [verify.py](../verify.py#L82) (`ALLOWED_MATH_NAMES`), [verify.py](../verify.py#L486) (`qo_is_rational`), [verify.py](../verify.py#L3878) (`_f31_eval_exp_from_pairs`), [verify.py](../verify.py#L4531) (`_f7_eval_exp_pairs`), [verify.py](../verify.py#L4588) (nested `_read_reg`), [verify.py](../verify.py#L4728) (nested `_read_reg`), [verify.py](../verify.py#L4855) (`_decode_mv6_output_parity`), and [verify.py](../verify.py#L4874) (`_decode_mv30_output_parity`).
- **Explanation:** Static AST call-graph reachability from module scope and `main()` confirms that `162/167` top-level functions are live, leaving 5 unreachable top-level helpers, 2 unused nested `_read_reg` closures, and 1 unused `math.gcd` import (left over from refactoring to slot-based evaluators and scalar `out_reg` decoding in `U_{\mathrm{root,rev}}`; note `_mv_decode_parity_from_output_reg` at line 5060 *is* live and exhaustively tested). All unused functions are still AST- and bytecode-audited by Module `M0` and contain zero forbidden constructs, so there is no soundness or reproducibility impact.
- **Recommended fix:** In a future maintenance release (not required for `v1.0.0`, since modifying `verify.py` rotates `source_sha256`, AST/bytecode diagnostic counts, and the canonical digest across `manuscript.tex` and `README.md`), remove the unused import and 7 dead definitions and regenerate the pinned hashes.

### Finding 3 — `NOTE`: Temporary Pass-1 Tectonic `Underfull \hbox` warnings before `.aux` resolution (0 final-pass warnings)
- **Location:** [manuscript.tex](../manuscript.tex#L65-L66) (Abstract, paragraph 2); [README.md](../README.md#L52).
- **Explanation:** On a fresh build without pre-existing `.aux`/`.out` files, Tectonic `0.17.0` prints two Pass-1 warnings (`Underfull \hbox (badness 1168)` and `(badness 1005)` at lines 65–66) because `\ref`/`\cite` resolve to `??`/`[?]` during Pass 1, plus a Windows portable-Tectonic environment notice (`Fontconfig error: Cannot load default config file: No such file: (null)`). On Passes 2 and 3, once cross-references resolve, both TeX warnings disappear completely, leaving `0` TeX warnings in `manuscript.log`. [README.md](../README.md#L52) already reports this accurately as `0 final-pass TeX warnings in manuscript.log`.
- **Recommended fix:** None required; recorded for build-log transparency.

### Finding 4 — `NOTE`: Inline `\binom` used as $2 \times 2$ matrix shorthand in three inline formulas
- **Location:** [manuscript.tex](../manuscript.tex#L435) ($V = HTH$), [manuscript.tex](../manuscript.tex#L553) ($M$ on $A \times T$), and [manuscript.tex](../manuscript.tex#L1210) (column-stochastic counterexample $P$).
- **Explanation:** Visually legible in [manuscript.pdf](../manuscript.pdf) (pp. 14, 19, 42), though `\bigl(\begin{smallmatrix}...\end{smallmatrix}\bigr)` is semantically cleaner LaTeX for inline matrices than `\binom{...}{...}`.
- **Recommended fix:** Optional cosmetic cleanup in a future revision.

---

## 3. Mathematical, Resource, and Code-to-Manuscript Audit Summary

All core theorems, propositions, corollaries, remarks, tables, and executable witnesses were audited end-to-end:

- **Section 2 (Theorems 1–2, Corollary 1; `M1`):** Verified the variational bound $\eta_{\max} \le \varepsilon$, exact $4$-angle orthogonal-pair cancellation retaining perpendicular leakage $P_\perp$ (Eq. (11)), finite-dimensional operator-norm bound $\|\Delta\|_{\mathrm{op}}^2 \le c_{d_C}\eta_{\max} \le c_{d_C}\varepsilon < 4\varepsilon$ with $c_{d_C} = 1 + 3(1 - 1/d_C)^2$, exact $2$-design/Schur normalized Frobenius identity (Eq. (7)) and $\|\ket{\bar{\phi}}_W\| > 0$-guarded unit-state bounds (Eqs. (6), (8)), multi-input Gram defect (Eq. (9)) with clean-input-only counterexample $U_{\mathrm{ctrlZ}}$, asymptotic optimality of constant $4$ for $d_W \ge 2$ via $U_\varepsilon^{(m)}$, exact $O(\sqrt{\varepsilon})$ vs. $O(\varepsilon)$ Corollary 1 dichotomy (including $D_{\max} = \sqrt{1 - \operatorname{dist}(0, \operatorname{conv}\operatorname{spec}(D_C))^2}$ and $3$-eigenvalue strict-inequality controls in $\mathbb{Q}(\zeta_3)$ and $\mathbb{Q}(\zeta_8)$), and Theorem 2 closed-form $\ket{+^m}$ blowups ($HTH$ stabilizer Rényi-2 magic $2^{-M_2} = 3/4$, $X$, $-I_W$).
- **Section 3 (Theorems 3–4, Proposition 1, Remark 1; `M2`):** Verified principal-root hypotheses and the singular $\mathbb{F}_5 \times \mathbb{F}_5, \omega = (2, 1)$ counterexample, reversible masked-accumulator Cooley–Tukey butterflies over $\mathbb{F}_5, \mathbb{Z}[\zeta_8]/9, \mathbb{F}_{17}, \mathbb{Z}[\zeta_8]/17$ (exhaustive $16/16$ and $256/256$ plus independent $\mathbb{Q}(\zeta_8)$ coherent output checks), exact Tier-1 purity vs. restoration fidelity criteria (Eq. (18)) and the disjoint-coset purity-$1$/fidelity-$0$ regression, Tier-2 exact uncompensated character fidelity $F = |\sum_t |\beta_t|^2 \chi(t)|^2$ and right-to-left conjugation order $S_{-a} P_\theta S_a P_\theta^{-1}$, Tier-3 exact Cartesian rank-$1$ minor separability (Eq. (21)) and $\mathbb{F}_5$ indicator counterexample, Proposition 1 zero-clean-output $U_{\mathrm{quad2}}$ and Wilson $p$-shift indicator, and Remark 1's $\mathsf{NC}^1$ uniform iterated-ring-addition depth qualification.
- **Section 4 (Propositions 2–4, Theorems 5–6; `M3`–`M4`):** Independently verified prime-field Babai–Frankl barriers, Lucas+CRT $\mathbb{Z}_6$ and $\mathbb{Z}_{30}$ Grolmusz families, floor-balanced existential bounds ($\log_2 d = O(L^{1/2}(\log L)^{1/2})$ and $O(L^{1/3}(\log L)^{2/3})$), all rows of Table 6 Panel A ($M \in \{7, 8, 9\}$ with strict minimality), domain-validated streaming colexicographic unranking ($46{,}972$ coordinates on $n = 34$), compact CRT-sum families ($N = 12, d = 5$; $N \in \{30, 72\}, d = 10$), all 8 surviving pairs and both analytical tail branches ($D_{\mathrm{stop}} = 16$, Tail 1 $\binom{715}{16}$ [$108$b], Tail 2 $\binom{717}{358}$ [$712$b], unique global minimizer $(3, 2, 29{,}331)$ [$104$b, `tie_count == 1`]) of the Theorem 6 Global Integer Crossover at $(3, 2, 1), n = 720$ (independently confirmed via separate exact integer evaluation), and the sparse $\mathbb{F}_7$ and antipodal $\mathbb{F}_{31}$ decoders.
- **Section 5 (Theorems 7–9, Table 8, Section 5.4 Model-B / Model-A Ledger; `M3`–`M5`):** Verified exact diagonal-torus equivariance $\psi_q(gx, g^{-1}y) = g\psi_q(x, y)$ and $\mathrm{SL}_2(\mathbb{F}_q)$-invariance of $V_{48}$ and $V_{960}$, XOR pigeonhole top-bit canonical mask guarantees ($K = \lceil\frac{4}{3}R\rceil$ / $2$-bit masks; $K = \lceil\frac{16}{15}R\rceil$ / $4$-bit masks), exact asymmetric call recurrences $C_6(w) = 1 + 20 C_6(L) + 60 C_6(R)$ and $C_{30}(w) = 1 + 40 C_{30}(L) + 280 C_{30}(R)$, fixed-stored-mask active-set invariance vs. mid-computation canonical-mask jump (`[50]^6 [0]^{14}` arithmetic trace verified step-by-step), HPR-style $3$-register multiplicative $3$-shear recursion (including missing-$XY$ regression and naive raw-core crash at call `2,610`), involutive zero-clean-target $U_{\mathrm{root,rev}}$ ($U_{\mathrm{root,rev}}^2 = I$ on the promised initialized auxiliary subspace), exact factored unitary lifting $U_{\mathrm{bin}} = W_{\mathrm{comp}} \otimes I_{\mathrm{cat}}$ with $\rho_{cc'}$ strict-dephasing criterion, honest separation of Model B's five uniform $\mathsf{QCL}$ compilation items (B1)–(B5) and Model A's eight conditional obligations, and the reversible nonzero-success counter $\mathbf{1}[A > 0]$ beating XOR on $A = 2$.
- **Section 6 (Propositions 5–6, Theorems 10–12; `M6`):** Verified Proposition 5's two-way Williams interface, Theorem 10's fan-out-$2$ bias collapse and exact $(1/4, 3/4) \mapsto (1 - \frac{3}{4}2^{-q}, \frac{3}{4}2^{-q})$ inversion, black-box support threshold $\lceil(1-\varepsilon)2^b\rceil$, existential $k = b$ independence threshold with $\mu_{1/2}$ mixture control and Rao–ABI bound, Hoeffding small-bias union bound ($M > \frac{(b+1)\ln 2}{2\varepsilon^2}$ with exact factor-of-2 cancellation for $|{\text{bias}}| \le 2\varepsilon$), column-pigeonhole $M \ge \lceil\log_2 b\rceil$ necessity, $b = 6$ bent control ($M = 28$), Theorem 11's read-once $\ell_1$-rounding stability and uniform $(b, w)$-block-read-once deterministic space $O((b + w + \log t)\log(2T))$ via Nisan's PRG (live $G_3/\mathbb{F}_4$, `16,384` seeds, `3,280` distinct tapes), Theorem 12's $2^{k/2}$ Hadamard $\ell_1$/Walsh-$\ell_\infty$ amplification ($k = 1..8$), Proposition 6's exact integer unimodality proof and all minimizers in Table 14 (independently confirmed), and the $3$-qubit $8$-gate path-pair identity $\Pr[q_0 = 1] = \frac{1}{2} - \frac{\sqrt{2}}{4}$.
- **Cross-file consistency & Table 16 arithmetic:** Verified all 88 LaTeX labels vs. 71 referenced labels (`0` undefined refs), `23/23` bibliography entries cited (`0` missing, `0` uncited), all 13 `.zenodo.json` `related_identifiers` consistent with the manuscript bibliography, balanced `<p>` tags with `0` bare `<`/`>` in `.zenodo.json`, exact match of all recorded SHA-256 hashes and canonical digests across [manuscript.tex](../manuscript.tex) and [README.md](../README.md), and exact arithmetic match of all 7 module inner-evaluation breakdowns in Table 16 (`0 + 1,918 + 1,073 + 35,313 + 65,383 + 536 + 19,945 = 124,168`).

---

## 4. Verification Scope, Executed Commands, Reproducibility Evidence, and Limitations

### 4.1 Frozen File Manifest and Text Hygiene Audit

All 8 files in the immutable frozen directory were verified before and after all operations (`8/8` exact SHA-256 matches, `0` stray files or `__pycache__` directories created):

| File | Bytes | Lines | UTF-8 / BOM / CRLF / Lone CR / Trailing NL | Verified SHA-256 |
|---|---:|---:|---|---|
| [.zenodo.json](../.zenodo.json) | `11,992` | `98` | UTF-8 / no BOM / `0` CRLF / `0` CR / single LF | `21cd8ba8cf93029ae04a5796c6728ddd5cb7731a925de6e58e8354966b2e4621` |
| [CITATION.cff](../CITATION.cff) | `1,951` | `26` | UTF-8 / no BOM / `0` CRLF / `0` CR / single LF | `dbcca05f5d9e052b230072c5f41a7d22abe6372ad84bffff370c706c864dcf07` |
| [LICENSE](../LICENSE) | `18,656` | `395` | UTF-8 / no BOM / `0` CRLF / `0` CR / single LF | `9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94` |
| [README.md](../README.md) | `25,309` | `61` | UTF-8 / no BOM / `0` CRLF / `0` CR / single LF | `e715ec3e63aad181d72b3b7d38801d006438112ea949b073682644aa410753bd` |
| [lean-certification-plan.md](../lean-certification-plan.md) | `15,763` | `40` | UTF-8 / no BOM / `0` CRLF / `0` CR / single LF | `23d7c5950db6bc8d95fbfe21d97c104deb2a02334a45331588f6c66f83dd7627` |
| [manuscript.pdf](../manuscript.pdf) | `519,035` | `49 pp.` | PDF (`119/119` FlateDecode streams valid) | `520f6fba429824771a730cca415b6fd92fa9165ce2176867ff05f6541bbe3998` |
| [manuscript.tex](../manuscript.tex) | `247,433` | `1,512` | UTF-8 / no BOM / `0` CRLF / `0` CR / single LF | `09df1a4cc649504e378787887325139b86d95422c8212028ca54c40459487fef` |
| [verify.py](../verify.py) | `283,142` | `6,882` | UTF-8 / no BOM / `0` CRLF / `0` CR / single LF | `8caf0d25e8c6b02ec4fb014ec0a49f2fb8792a44e19506e4d0942c6f9205f060` |

### 4.2 Live `verify.py` Execution Results (4-Way Dual-Python Matrix)

Executed directly inside `<FROZEN_SNAPSHOT>`:

| # | Exact Command | Python | Exit | Wall / Internal Time | Observed AST / Bytecode | Checks / Inner Evals | Canonical Digest |
|---|---|---|---:|---|---|---|---|
| 1 | `python -O -u -B -W error verify.py` | `3.14.10` | `0` | `49.946 s` / `49668.067 ms` | `ast=59260, bc_objs=736, bc_instrs=94032` | `166` / `124,168` | `090f8441c77efe42d5bda9d16a22369c8ab32073a3c17b4c5569f82b631a096a` |
| 2 | `python -u -B -W error verify.py` | `3.14.10` | `0` | `49.620 s` / `49381.386 ms` | `ast=59260, bc_objs=736, bc_instrs=94032` | `166` / `124,168` | `090f8441c77efe42d5bda9d16a22369c8ab32073a3c17b4c5569f82b631a096a` |
| 3 | `py -3.13 -O -u -B -W error verify.py` | `3.13.7` | `0` | `50.852 s` / `50459.789 ms` | `ast=59260, bc_objs=736, bc_instrs=85678` | `166` / `124,168` | `090f8441c77efe42d5bda9d16a22369c8ab32073a3c17b4c5569f82b631a096a` |
| 4 | `py -3.13 -u -B -W error verify.py` | `3.13.7` | `0` | `49.105 s` / `48802.851 ms` | `ast=59260, bc_objs=736, bc_instrs=85678` | `166` / `124,168` | `090f8441c77efe42d5bda9d16a22369c8ab32073a3c17b4c5569f82b631a096a` |

Key stdout lines (identical across all 4 runs, modulo `python_version`, `bc_instrs`, and `elapsed`):
```text
source_sha256           : 8caf0d25e8c6b02ec4fb014ec0a49f2fb8792a44e19506e4d0942c6f9205f060
formal_coverage         : 0
ordinary_bpp_vs_bqp     : STRICTLY_OPEN
general_sub_bd          : STRICTLY_OPEN
m1_sec2_rigidity_digest : b9977b2e65192188
m2_sec3_cdft_digest     : dec82c4d67c6c075
m3_sec4_5_m6_v48_digest : 2a476a15a76a773d
m4_sec4_5_m30_v960_dig  : 426841a3b2405d61
m5_sec5_3reg_qcsp_dig   : e6e5803c9b6d8ba2
m6_sec6_wedge_digest    : 6bfd0e19d3e2a299
section_checks          : [('INIT', 0), ('M0_CONTRACT_AND_SELF_AUDIT', 23), ('M1_SEC2_CATALYST_RIGIDITY_AND_TRICHOTOMY', 28), ('M2_SEC3_COHERENT_CATALYTIC_DFT', 15), ('M3_SEC4_5_TWOPRIME_M6_V48_TREEEVAL', 20), ('M4_SEC4_5_THREEPRIME_M30_V960_TREEEVAL', 17), ('M5_SEC5_3REG_REUSE_COHERENT_QCSPACE_AND_LEDGER', 27), ('M6_SEC6_WILLIAMS_BENDANIEL_WEDGE_AND_PROXIES', 36)]
section_inner_evals     : [('INIT', 0), ('M0_CONTRACT_AND_SELF_AUDIT', 0), ('M1_SEC2_CATALYST_RIGIDITY_AND_TRICHOTOMY', 1918), ('M2_SEC3_COHERENT_CATALYTIC_DFT', 1073), ('M3_SEC4_5_TWOPRIME_M6_V48_TREEEVAL', 35313), ('M4_SEC4_5_THREEPRIME_M30_V960_TREEEVAL', 65383), ('M5_SEC5_3REG_REUSE_COHERENT_QCSPACE_AND_LEDGER', 536), ('M6_SEC6_WILLIAMS_BENDANIEL_WEDGE_AND_PROXIES', 19945)]
category_checks         : [('primitive_self_audit', 23), ('theorem_witness', 139), ('tradeoff_probe', 4)]
inner_witness_evals     : 124168
total_checks_passed     : 166
canonical_digest        : 090f8441c77efe42d5bda9d16a22369c8ab32073a3c17b4c5569f82b631a096a
STATUS                  : PASS
```

### 4.3 Isolated Deterministic Tectonic PDF Rebuild

Copied `manuscript.tex` to two fresh external temporary directories under `$env:TEMP`, set `$env:SOURCE_DATE_EPOCH='1797811200'`, and ran `tectonic` (`Tectonic 0.17.0`), removing temp directories afterward:

- **Build 1 (`tectonic manuscript.tex`):** Exit code `0`, elapsed `3.131 s`, `519,035` bytes, SHA-256 `520f6fba429824771a730cca415b6fd92fa9165ce2176867ff05f6541bbe3998` — **exact bit-for-bit match** to frozen [manuscript.pdf](../manuscript.pdf).
- **Build 2 (`tectonic --keep-logs manuscript.tex`):** Exit code `0`, elapsed `3.228 s`, `519,035` bytes, identical SHA-256 `520f6fba429824771a730cca415b6fd92fa9165ce2176867ff05f6541bbe3998`. `manuscript.log` (`436` lines) recorded `Output written on manuscript.xdv (49 pages, 459452 bytes)` with **0 final-pass TeX warnings** (see Finding 3 regarding two transient Pass-1 `Underfull \hbox` lines before `.aux` resolution).

### 4.4 Leak Scan and PDF Stream / Metadata Inspection

- **Text files:** Scanned all 7 text files for local paths, usernames, hostnames, secrets/tokens, draft markers (`TODO`/`FIXME`/`PLACEHOLDER`), and internal review/model names. **0 leaks** (only false-positive substring `sk-` inside the English phrase `mask-shift` in `manuscript.tex` lines 929, 1024, 1317).
- **PDF raw & FlateDecode streams:** Parsed all `119` indirect objects by exact `/Length`; `119/119` FlateDecode streams decompressed cleanly (`1,953,772` total decompressed bytes, `0` failures). Verified `/Type/Pages/Count 49` and PDF `/Info` metadata in `ObjStm 945`: `/Creator(LaTeX with hyperref)`, `/Producer(xdvipdfmx (0.1))`, `/CreationDate(D:20261221000000-00'00')`, `/Author` = `Daniel Fredriksen`, `/Title` = exact manuscript title, `/ID[<56ec47fe6a8d8f190df198b6c9a4cf11><56ec47fe6a8d8f190df198b6c9a4cf11>]`. **0 leaks** across raw PDF bytes and all decompressed `ObjStm` and page content streams (only false-positive `sk-` in `Mask-shift` / `mask-shift` and binary font glyph bytes `XXX` inside a `Type1C` font stream).
- **Visual PDF inspection:** Inspected all 49 rendered pages via PDF image rendering; zero overfull tables, margin overflows, or broken cross-references.

### 4.5 Scope Limitations and Operations Explicitly Not Performed

- **No formal theorem-prover kernel verification:** As explicitly stated in the preprint (`formal_coverage = 0`), no Lean 4, Coq, or Isabelle proof exists yet ([lean-certification-plan.md](../lean-certification-plan.md) is prospective only).
- **No external primary-literature web retrieval:** Assigned to the Grok lens; no web queries or external service calls were executed under this AGY lens review, so bibliographic metadata for external 2025–2026 preprints was audited strictly for internal cross-file consistency rather than live web resolution.
- **No third-party YAML parser for `CITATION.cff`:** `PyYAML` is not installed in the system Python environment; [CITATION.cff](../CITATION.cff) was audited by complete manual inspection against CFF `1.2.0` rules.
- **No physical-RAM asymptotic Turing-machine profiling:** Consistent with Section 1.2 item 4 of [manuscript.tex](../manuscript.tex#L194-L195), `verify.py` certifies finite exact algebraic identities and witness constructions, not asymptotic physical RAM usage of streaming Turing machines, and Proposition 5 is audited analytically as a reduction to Williams (2025).
- **No edits, git writes, external messages, or subagent delegations** were performed.
