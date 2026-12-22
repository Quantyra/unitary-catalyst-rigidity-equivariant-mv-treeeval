I'll start with targeted citation searches on the prior-work claims this lens has to check, using snippets only.

Citation hits match the main 2025–2026 papers. Next I’ll pin theorem numbers, the Bravyi constant, and the BQUCL naming.

The citation checks that snippets can settle are consistent with the manuscript’s main attributions. One naming mismatch is real, and several internal locators stay unverified. I am writing that up as the review.

**Verdict: GO-WITH-NOTES**

**BLOCKER: 0 | MAJOR: 0 | MINOR: 1**

Ordinary total-language BPP versus BQP stays open. The manuscript, `README.md`, `CITATION.cff`, `.zenodo.json`, and `lean-certification-plan.md` all say so, and nothing in the prior-work record checked here equates or separates them. This is informal AI-assisted mathematics with executable checks (`formal_coverage = 0`). The v2.0.0 version DOI is described as pending. The post-assembly files `review.md`, `review-evidence.json`, and `reviews/` are absent from this frozen snapshot on purpose.

## Findings

### 1. MINOR — Published class name is QUCL; the manuscript introduces BQUCL as if TQC 2025 coined it

**Where:** `manuscript.tex`, the catalytic-channel definition that cites “Definitions 18–22” and “p. 23, preceding the proof of Theorem 4”; the calibration paragraph after the trichotomy (“QCL ⊆ EQP (Theorem 2), TC¹ ⊆ QCL (Theorem 3), and BQUCL ⊆ DQC (Theorem 4)”); `.zenodo.json` keyword `BQUCL` and the sentence “unitary BQ_U CL on p. 23, and Thms. 2–4”; bibliography item `bfmssst25`.

**What the sources say.** LIPIcs TQC 2025, volume 350, DOI `10.4230/LIPIcs.TQC.2025.11`, and the deposited front matter, are “Quantum Catalytic Space” by Buhrman, Folkertsma, Mertz, Speelman, Strelchuk, Subramanian, and Tupker, full version `arXiv:2506.16324`. That front matter states:

- Theorem 2: quantum catalytic logspace always runs in quantum polynomial time, with no error. Mapping that sentence to QCL ⊆ EQP is fair. The paper’s own words are “polynomial time without any error.”
- Theorem 3: TC¹ ⊆ QCL. This matches the manuscript.
- The unitary result is worded “unitary quantum catalytic logspace (QUCL),” and both QUCL and classical catalytic logspace sit in the one-clean-qubit model (DQC1). The token BQUCL does not appear in any snippet returned for this paper.

**Why this is minor.** The containment the manuscript uses — unitary-until-final-measurement catalytic logspace with exact catalyst reset sits inside DQC₁ — matches the published abstract. Bounded error on the decision bit, with exact catalyst reset, is how this manuscript defines BQUCL, and that reading is spelled out in the calibration paragraph. What is not accurate is the claim that TQC 2025 introduces the acronym BQUCL on page 23. The published prose uses QUCL. Classical CL ⊆ DQC1 is in the same source sentence and is not claimed here.

**Same citation, not upgraded.** Snippets did not surface “Theorem 4,” “page 23,” “Definitions 18–22,” or “Definitions 11–13 of arXiv:2506.16324.” Those pins are not contradicted. A site search on `arxiv.org/html/2506.16324` returned no usable HTML fragment.

**Fix.** Cite the published name QUCL for the unitary-until-final-measurement class. Keep BQUCL only as this paper’s abbreviation, and say in one clause that bounded error is on the decision outcome. Re-check page 23 and the definition numbers against the LIPIcs PDF and the arXiv version before archival, or delete those pins.

### 2. NOTE — Morrison Orozco–Sheffield–Williams identity is right; Corollary 4.6 / Lemma 5.1 were not in the snippets

**Where:** `manuscript.tex` introduction and the catalytic-DFT section, citation `msw26`; `.zenodo.json` “Cor. 4.6 and Sec. 5.1 / Lemma 5.1”; bibliography item `msw26`.

**Confirmed.** `arXiv:2610.24377` (17 October 2026) is Adelmo Morrison Orozco, Nathan Sheffield, and Ryan Williams, “Computing faster with a full memory: Catalytic algorithms break time-space lower bounds.” The abstract gives sorting and the discrete Fourier transform in time \(n^{1+o(1)}\) with \(O(\log n)\) free space and polynomial catalytic space, in an output model whose non-catalytic time–space product is \(\Omega(n^2)\), and matrix multiplication in \(n^{\omega+o(1)}\) against an \(\Omega(n^3)\) product. That is the result this manuscript calibrates against.

**Not confirmed.** No snippet contained “Corollary 4.6,” “Lemma 5.1,” “Section 5.1,” dirty-XOR, or two-pass XOR. The sharper line Time \(=\widetilde O(NT)\), CleanSpace \(=O(\log N+\log T+S)\), DirtySpace \(=\widetilde O(N\log|R|)\) for \((S,T)\)-uniform rings is sharper than the abstract. It is not contradicted.

**Fix.** Confirm Corollary 4.6, Section 5.1, and Lemma 5.1 on the PDF before archival, or cite the abstract’s resource statement if those labels moved.

### 3. NOTE — HPR Lemma 3.6 and the square-root free-space use of Theorem 5.1 match; several other HPR pins do not appear in snippets

**Where:** introduction; binary-tape section and the conditional ledger; bibliography `hpr26` (“Lemma 3.6 on p. 17, Theorem 5.1 on p. 32”); `.zenodo.json` “HPR Theorem 5.1 (p. 32 … Lemma 3.6 (p. 17)”).

**Confirmed from `arXiv:2602.14320v3` HTML.** Authors Alexandra Henzinger, Edward Pyne, Seyoon Ragavan. The abstract gives TreeEval in \(O(\log n)\) free space, polynomial time, and \(2^{O(\log^\varepsilon n)}\) catalytic space, and an improved simulation of time by catalytic space via Williams (STOC 2025). The same abstract says the Cook–Mertz STOC 2020 algorithm, run on a catalytic tape, uses \(O(\log n)\) free space, polynomial time, and \(O(\sqrt n)\) catalytic space, while STOC 2024 uses \(O(\log n\log\log n)\) space and \(n^{O(\log\log n)}\) time. The manuscript’s “as observed in hpr26” for the catalytic reading of Cook–Mertz 2020 is accurate.

Lemma 3.6 in that HTML is the reduction from constant-arity TreeEval to binary TreeEval: a complete binary gadget of height \(\lceil\log r\rceil\), children split as evenly as possible, dummy slots valued \(0^{\ell'}\), root value equal to the original root padded with zeros, workspace \(O(h\log r+\ell r)\), at most one access per requested bit. The manuscript’s “binary gather-gadget” and “literal padded” 4-leaf language is a finite special case of that gadget (arity 4 gives height 2). The finite \(f_3\) / \(g_3=f_3\bmod 4\) / \(V_{48}\) suite is this paper’s witness. General Model-A compilation is left OPEN under O1–O4. “Literal” should be read as this padded special case, not as a line-by-line copy of HPR’s implicit bit-access algorithm. Snippets do not contradict that reading.

A later proof fragment says: apply Theorem 5.1 with \(b(T)=\lceil\sqrt{T}\rceil\), hold the enumeration in \(O(\sqrt{T})\) free space, compose with Lemma 3.6, and run the algorithm of Corollary 4.7. So “Theorem 5.1 yields \(O(\sqrt{t})\) free space” matches the v3 text that was retrieved. The catalytic \(2^{O(t^\varepsilon)}\) transfer is the abstract’s TreeEval bound pushed through that simulation.

**Not confirmed, not contradicted.** Remark 3.3, Lemma 4.6, Theorem 4.1, Corollary 4.2, Corollary 5.2, “page 17,” and “page 32.” The retrieved proof cites Corollary 4.7 inside the square-root-space argument. If Corollary 5.2 is the named simulation corollary, the manuscript’s pair “Theorem 5.1, Corollary 5.2” can still be right. The HTML fragment does not display that label.

The sharper catalytic bit-length \(\log_2 s_{\mathrm{cat}}=O_{M,r}(T^{1/(2r)}(\log T)^{1-1/r})\) is this paper’s parameter combination: Grolmusz/HPR dimension \(\log_2 d=O(L^{1/r}(\log L)^{1-1/r})\) with a block scale \(L\sim T^{1/2}\). It is not attributed as a theorem already stated by HPR. HPR’s published form is \(2^{O(t^\varepsilon)}\). Model A stays open.

**Fix.** Confirm Remark 3.3, Lemma 4.6, Theorem 4.1, Corollaries 4.2 and 5.2, and the two page pins on v3. If the simulation corollary is numbered differently from 5.2, change the number.

### 4. NOTE — Williams Lemma 2.1 is the \((k+1)\)-tape block-respecting conversion; fan-in, page pins, and the JACM article number were not in the snippets

**Where:** conditional ledger (“Williams Lemma 2.1 (p. 5), §3.2 (pp. 12–13),” fan-in \(2(k+1)\)); bibliography `williams25` (“J. ACM 73 (2026), no. 3, Article 16”); the two-way Williams proposition.

**Confirmed.** `arXiv:2502.17779`, Ryan Williams, “Simulating Time With Square-Root Space,” STOC 2025. For \(t(n)\ge n\), every multitape Turing machine running in time \(t\) is simulated in space \(O(\sqrt{t\log t})\), with no constructibility assumption on the main theorem. Secondary summaries also attribute a 2026 JACM version, without an article number. The HTML uses Lemma 2.1 for the block-respecting conversion and states that the new machine has \(p=\ell+1\) tapes. That is the \((k+1)\)-tape claim. Section 3.2 is the computation-graph reduction. Cook–Mertz STOC 2024, pages 1268–1278, \(O(\log n\cdot\log\log n)\) space, matches `cm24`.

**Not confirmed.** Time-constructibility as a hypothesis printed inside Lemma 2.1 itself, the exact fan-in \(2(k+1)\), PDF pages 5 and 12–13, and “J. ACM 73 (2026), no. 3, Article 16.” None of these is contradicted. The two-way proposition is labeled as an interface reduction and says it does not assume a log-space time-bound constructor. That matches the way the main theorem removes constructibility while the block-respecting lemma is stated for a chosen block length.

**Fix.** Confirm the JACM article number and the two page pins on the version cited. If the fan-in \(2(k+1)\) is this paper’s reading of “up to two predecessor blocks per tape,” say so next to the citation.

### 5. NOTE — Bravyi–Browne–Calpin–Campbell–Gosset–Howard, Quantum 2019, is the right paper, and the constant matches

**Where:** the stabilizer-only rigidity theorem, the sentence citing “Section 6” of `bcg19`; `.zenodo.json` “Bravyi et al., Quantum 2019, arXiv:1808.00128.”

**Confirmed.** Quantum 3, 181 (2019), DOI `10.22331/q-2019-09-02-181`, arXiv:1808.00128, “Simulation of quantum circuits by low-rank stabilizer decompositions.” Section 6 of the HTML is stabilizer fidelity and stabilizer extent, including multiplicativity on stabilizer-aligned states. The same paper records
\[
F(T)=|\langle+|T\rangle|^2=\cos^2(\pi/8)=\frac12+\frac{1}{2\sqrt2}\approx 0.853,
\]
which equals \((2+\sqrt2)/4\), and records \(F(T^{\otimes n})=F(T)^n\). The manuscript’s sentence that the multiplicative upper bound already follows from Section 6, and that the new piece is a self-contained 4-line weight proof plus the catalytic operator-norm separation, matches that paper. \(((2+\sqrt2)/4)^2<3/4\), so the comparison with \((\sqrt3/2)^{n_C}\) is valid. This is not a defect.

### 6. NOTE — Other bibliography items that match, and pins that were not opened

These matched at the level of authors, year, title, and the theorem this manuscript uses:

- Ben Daniel, `arXiv:2611.01884v2` (23 November 2026): bounded-error multitape time \(t\) in deterministic space \(O(t/\sqrt{\log t})\), no constructibility assumption; the same bound for BQTIME with polynomial-time computable amplitudes and for postselected quantum time with algebraic amplitudes. The manuscript’s hypotheses match the abstract, and the paper says it does not break that bound.
- Buhrman, Cleve, Koucký, Loff, Speelman, STOC 2014: catalytic space. ECCC TR14-053 matches the bib title.
- S. Cook, McKenzie, Wehr, Braverman, Santhanam, TOCT 2012, “Pebbles and branching programs for tree evaluation.”
- Cook–Mertz, STOC 2020 and STOC 2024: the two resource bounds in the introduction match HPR’s summary and the STOC 2024 record.
- Grolmusz, Combinatorica 20 (2000), 71–86: superpolynomial set systems with intersections restricted modulo 6. The shape \(\exp(c(\log h)^r/(\log\log h)^{r-1})\) is the balanced exponent the manuscript writes as \(\log_2 d=O_{p_1,\ldots,p_r}(L^{1/r}(\log L)^{1-1/r})\).
- Babai–Frankl, *Linear Algebra Methods in Combinatorics*, version 2, 1992, is a real preliminary version. Using it for the polynomial restriction method, and Dvir–Gopalan–Yekhanin, SIAM J. Comput. 2011, for matching-vector codes, is the right split. Babai–Frankl beats are reserved to \((2,1)\) at \(n=250\), \((3,2,1)\) at \(n=720\), and \((3,2,1,1)\) at \(n=5040\).
- Nisan, Combinatorica 12 (1992), 449–461, is the space-bounded PRG. The block-read-once bound is presented as an interface to a block-version of that generator.
- Alon–Babai–Itai, J. Algorithms 1986, is the MIS paper that uses \(k\)-wise independence. The support lower bound is the standard Rao / \(k\)-wise bound. Citing ABI next to Rao is loose and acceptable. Naor–Naor 1993, Alon–Goldreich–Håstad–Peralta 1992, and Ta-Shma STOC 2017 are the right small-bias citations for the contrast in the wedge section.
- Dankert–Cleve–Emerson–Livine, Phys. Rev. A 80, 012304 (2009), and Gross–Audenaert–Eisert, J. Math. Phys. 48, 052104 (2007), are the usual citations behind “stabilizer states form a complex projective 2-design.”
- Knill–Laflamme, Phys. Rev. Lett. 81 (1998), 5672–5675, is the one-clean-qubit paper. The macro \(\mathsf{DQC}_1\) matches DQC1.
- Lange–McKenzie–Tapp, J. Comput. System Sci. 60 (2000), 354–367, is used only as a listed route for obligation B3, which stays open.
- Fefferman–Remscrim, STOC 2021, arXiv:2006.03530, and Watrous, Comput. Complexity 12 (2003), 48–84, are the right space-bounded quantum citations.
- Leone–Oliviero–Hamma, Phys. Rev. Lett. 128, 050402, arXiv:2106.12587, is the stabilizer Rényi entropy paper. The numerical \(3/4\) example in the trichotomy table was not recomputed from that paper.

**Not retrieved.** Web search did not return a record for `10.5281/zenodo.25489901` or `10.5281/zenodo.25448918`. Absence of a hit does not impeach those DOIs. It does mean the exact tensor-factorization theorem attributed to Fredriksen, Zenodo `10.5281/zenodo.25448918`, was not checked against that deposit. Internal cross-references are consistent: `README.md`, `CITATION.cff`, `.zenodo.json`, and `lean-certification-plan.md` all point at the same two DOIs and all say the v2.0.0 version DOI is pending.

### 7. NOTE — Scope boundaries that were checked and that the text already keeps

Counted labels in `manuscript.tex`: 16 theorems, 5 propositions, 1 corollary, 1 remark. The overview table’s count is right.

These claims stay inside the hypotheses as written, on the algebra that can be checked by hand:

- \(C^*_2=25/16\), \(C^*_3=121/63\), \(C^*_4=361/160\), and \(C^*_{d_C}=4(1-1/d_C)^2\) for \(d_C\ge 5\), from \(t_0=(3d_C-2)/(d_C-1)^2\) and \(t_*=\max\{1,t_0\}\), with \(t_0\le 1\) exactly when \(d_C\ge 5\).
- The Householder ratio \((160/121)/(512/605)=25/16\).
- \(\eta\le D\) for a pure target, from the variational formula at the rank-1 projector.
- The averaged-complement count: each of the \(d_C-1\) leakage coordinates sits in \(d_C-2\) of the projectors, so \(\sum_j L_\perp^{(j)}=(d_C-2)\eta\).
- For \(d_C\ge 5\), the block-diagonal witness has \(\eta_{\max}=D_{\max}\) and ratio \(4(1-1/d_C)^2\), so the two unrestricted constants meet if the infidelity upper bound holds. The constant 4 is a limit as \(d_C\to\infty\), and the text keeps \(C^*_{d_C}<4\).
- The three open fixed-work infidelity pairs \((3,2)\), \((4,2)\), \((4,3)\), and the small-\(d_W\) trace-distance gap at \(d_C\in\{2,3,4\}\), are stated in the abstract, the theorem, the overview table, the epistemic-scope list, the README, the citation file, and the Zenodo description.
- Direct-sum finite-ring DFT is placed in \(\mathsf{NC}^1\subseteq\mathsf{TC}^1\subseteq\mathsf{QCL}\) only under uniform log-depth iterated ring addition.
- No snippet and no claim in the four wrapper files asserts a proof of BPP versus BQP, a Lean proof, or external peer review.

No searched source states these rigidity constants, the Householder witnesses, or the three-pair frontier. That is not a novelty certificate.

The tail-certified uniqueness claims (unique \(m=30\) optimum, unique \(m=6\) optimum, asserted tie-freeness) are internal finite-search theorems. They were not re-run. They are scoped to the named positive-exponent binomial families.

## Verification scope

**Performed.** Web search, snippets only, no URL fetch. Queries:

1. `Bravyi et al Quantum 2019 stabilizer weight ((2+sqrt(2))/4)^n probability`
2. `Henzinger Pyne Ragavan arXiv:2602.14320 Theorem 5.1 Lemma 3.6 matching vector TreeEval`
3. `Buhrman Folkertsma Mertz Speelman Strelchuk catalytic logspace arXiv:2506.16324 QCL EQP TQC 2025`
4. `Morrison Orozco Sheffield Williams catalytic logspace DFT Corollary 4.6 arXiv`
5. `Williams 2025 TIME t SPACE O(sqrt(t log t)) Cook-Mertz tree evaluation`
6. `Ben Daniel 2026 BPTIME deterministic space O(t/sqrt(log t)) arXiv`
7. `site:arxiv.org 2602.14320 Henzinger Pyne Ragavan Lemma 3.6 binary gather`
8. `Cook Mertz 2024 TreeEval O(log n log log n) space catalytic Cook-Mertz 2020`
9. `Buhrman Cleve Koucky Loff Speelman 2014 catalytic space STOC definition`
10. `Grolmusz 2000 superpolynomial size set-systems matching vectors Efremenko Dvir Gopalan Yekhanin`
11. `site:arxiv.org/html/2602.14320v3 "Lemma 3.6" gather OR binary OR arity`
12. `site:arxiv.org/html/2602.14320 "Theorem 5.1" catalytic space sqrt`
13. `"(2 + sqrt(2))/4" OR "((2+√2)/4)" stabilizer Bravyi Gosset probability`
14. `site:arxiv.org/html/2502.17779 "Lemma 2.1" tape OR fan-in Williams square-root space`
15. `site:arxiv.org/html/2610.24377 "Corollary 4.6" OR "Lemma 5.1" DFT dirty XOR`
16. `10.5281/zenodo.25489901 Fredriksen unitary catalyst rigidity`
17. `Babai Frankl linear algebra method polynomial bound uniform intersection theorems 1992`
18. `Bravyi Browne Calpin Campbell Gosset Howard "Simulation of quantum circuits by low-rank stabilizer decompositions" Quantum 2019 stabilizer fidelity`
19. `site:arxiv.org/html/1808.00128 "2+sqrt" OR "stabilizer fidelity" multiplicativity T state Section`
20. `site:arxiv.org/html/2506.16324 "QUCL" OR "BQCL" OR "Theorem 4" DQC`

The `2506.16324` HTML query, one Theorem 5.1 query, and the MSW corollary query returned no usable snippet. The HPR and Bravyi follow-ups did. The QUCL wording comes from the LIPIcs/DNB record.

Local read of the bibliography (`manuscript.tex` lines 1764–1898), all theorem/proposition/corollary/remark labels, the `.zenodo.json` header and description, and a search of `README.md`, `CITATION.cff`, `.zenodo.json`, and `lean-certification-plan.md` for BPP, BQUCL, formal coverage, and the Zenodo DOIs. Hand checks of the \(C^*_{d_C}\) case split, the \(d_C=2\) Householder ratio, the averaged-complement count, \(\eta\le D\), and \((2+\sqrt2)/4=\cos^2(\pi/8)\).

**Not performed.** No URL fetch, no PDF download, no local shell, no execution of `verify.py`, no Tectonic rebuild, no git write, no edit of frozen sources, no subagent. The full proofs of the trace-distance quartics, the Pell sequence, the crossover tails, the MSB covering argument, and the wedge were not re-derived line by line. Assertion counts 222 and \(9{,}212{,}383\) are the manuscript’s own statement. `verify.py` was not run.

## Limitations

Snippet search samples fragments and can miss an internal label that is present in the PDF. Where a label was missing and nothing retrieved contradicted it, the gap is a NOTE. The one confirmed mismatch is the QUCL / BQUCL name. The complexity citations that snippets could check are accurate, the open-problem disclosures are consistent across the wrapper files, and that one naming pin should be corrected before archival.
