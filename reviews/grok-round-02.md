I'll start the adversarial prior-work check with a tight batch of citation searches, using snippets only.

Citation snippets confirm several headline theorems. Next I will check theorem numbers that often drift, and the paper’s own bibliography and scope language.

The citation checks line up with the paper’s main complexity claims. I am writing the review now, including the two confirmed citation and proof-interface issues.

**GO-WITH-NOTES**

`BLOCKER: 0 | MAJOR: 0 | MINOR: 2`

Ordinary total-language BPP versus BQP stays strictly open. `formal_coverage = 0` is stated consistently. This preprint does not claim a BPP/BQP separation, a Lean proof, or a break of Ben Daniel’s general `O(t/√log t)` bound.

## Findings

### 1. MINOR — Cook–Mertz 2020 is credited with introducing catalytic TreeEval and with two resource readings at once

Reference: `manuscript.tex`, the introduction sentence citing `cm20` and `cm24`. Bibliography entry `cm20` is Cook and Mertz, “Catalytic approaches to the tree evaluation problem,” STOC 2020, pp. 752–760.

- TreeEval is S. Cook et al. (TOCT 2012 / 2009). Catalytic space is Buhrman, Cleve, Koucký, Loff, and Speelman, STOC 2014. That part of the same sentence is accurate.
- The STOC 2020 abstract gives branching programs inspired by catalytic space and applied outside the catalytic-space model. It does not state an `O(log n)` free-space, polynomial-catalytic-space TreeEval algorithm.
- Cook–Mertz STOC 2024 / ECCC TR23-174 attributes the non-catalytic bound `O(log² n / log log n)` to Cook and Mertz (2020) and proves `O(log n · log log n)`. That half matches TR23-174. Henzinger–Pyne–Ragavan (arXiv:2602.14320) separately say a Cook–Mertz STOC 2020 algorithm, run on a catalytic tape, uses `O(log n)` free space, polynomial time, and `O(√n)` catalytic space.

The parenthetical says Cook–Mertz “introduced catalytic tree evaluation” and packs an `O(log n)` free plus polynomial catalytic bound together with the non-catalytic `O(log² n / log log n)` bound under one 2020 citation.

Fix: credit S. Cook et al. for TreeEval; keep Buhrman et al. for catalytic space; split the catalytic-tape reading (`O(log n)` free, `O(√n)` catalytic, as HPR states it) from the non-catalytic `O(log² n / log log n)` bound; keep `O(log n · log log n)` on `cm24`.

### 2. MINOR — Proposition 5 invokes Williams on an input longer than the running time

Reference: Proposition `prop:twoway-williams` in `manuscript.tex`.

Williams, arXiv:2502.17779, states that for every `t(n) ≥ n`, a multitape machine running in time `t` is simulable in space `O(√(t log t))`. The proof builds `M_R` running in time `t(n)` on the read-only input `(x, R)` with `|R| = t(n)`. The combined length is `n + t(n) > t(n)`, so the machine sits outside `time ≥ input length`.

The inclusion is the natural multitape reading: keep the input as `x`, put `R` on a separate two-way read-only tape that `BPSPACE_2way` does not charge, and invoke Williams there. The paper already labels this proposition as an interface reduction. The writeup still cites Theorem 1.1 outside the hypothesis in Williams’s abstract. The added time-constructibility assumption only narrows the claim; Williams does not need it.

Fix: delete the concatenation `(x, R)`. State that `R` is an auxiliary read-only tape, the input length remains `n`, and the workspace is `O(√(t log t))`.

## Notes

**N1. Buhrman et al. theorem numbers.** arXiv:2506.16324 HTML and LIPIcs TQC 2025, vol. 350, DOI `10.4230/LIPIcs.TQC.2025.11`, article 11:1–11:24, match the author list and title. HTML numbering: Theorem 2 is `QCL ⊆ EQP`, Theorem 3 is `TC¹ ⊆ QCL`, Theorem 4 is `BQ_U CL ⊆ DQC_1` (unitary until the final measurement), Theorem 5 is `CL ⊆ DQC_1`. The manuscript’s `BQUCL` matches Theorem 4 if it means `BQ_U CL`. A reader can misread it as measured `BQCL`. HTML Theorem 6 equates measured and unitary catalytic space for `s = Ω(log n)` and `c = 2^{O(s)}`. Recommend typesetting `BQ_U CL` once. Knill–Laflamme PRL 81 (1998) 5672, Watrous, Comput. Complexity 12 (2003) 48–84, and Fefferman–Remscrim STOC 2021 (arXiv:2006.03530) match at title, author, and venue level.

**N2. Morrison Orozco–Sheffield–Williams.** arXiv:2610.24377v1, Adelmo Morrison Orozco, Nathan Sheffield, Ryan Williams. Corollary 4.6, as printed, is time `Õ(nT)`, clean space `O(log n + log T + S)`, dirty space `Õ(n log |K|)`, for an `(S, T)`-uniform ring with a principal `n`th root, `n` a power of two. That matches the quoted bound. The manuscript’s warning that `N^{1+o(1)}` needs `S = O(log N)` and `T = N^{o(1)}` follows from that corollary. Searches did not surface “Section 5.1,” “Lemma 5.1,” or the phrases dirty-XOR and two-pass XOR. Those locators are unverified, not contradicted.

**N3. Henzinger–Pyne–Ragavan.** arXiv:2602.14320. The abstract gives TreeEval in `O(log n)` free space, polynomial time, and `2^{O(log^ε n)}` catalytic space, plus a catalytic time simulation via Williams. A secondary snippet says the Williams reduction shrinks free space by a `√log` factor. The manuscript’s `O(√T)` free space and `2^{O(T^ε)}` catalytic tape is consistent with that snippet. Remark 3.3, Theorem 4.1, Corollary 4.2, Lemma 4.6, Theorem 5.1, and Corollary 5.2 did not appear in snippets. arXiv lists a v3 dated 8 Nov 2026, so those numbers may have moved. ECCC TR26-022 was not checked. The manuscript explicitly disclaims discovery of generic 3-register recursion and generic arbitrary-binary-tape support.

**N4. Other bibliography.** Williams’s `TIME[t] ⊆ SPACE[O(√(t log t))]` statement is confirmed; JACM 73 (2026), no. 3, Article 16 was not. Ben Daniel, arXiv:2611.01884v2, matches the `O(t/√log t)` claim for `BPTIME[t]`, `BQTIME[t]` with polynomial-time computable amplitudes, and `PostBQTIME[t]` with algebraic amplitudes. Lemmas 8–11 were not surfaced; the manuscript says its unit-constant benchmark is not a derivation of those lemmas. Nisan, Combinatorica 12 (1992) 449–461, matches. Grolmusz, Combinatorica 20 (2000) 71–86, matches, and the printed `log₂ d = O_r(L^{1/r}(log L)^{1-1/r})` has the shape of his bound after inversion. Leone–Oliviero–Hamma, PRL 128 (2022) 050402, arXiv:2106.12587: the one-qubit formula `2^{-M_2} = 2^{-n} Σ_P ⟨P⟩^4 = 3/4` for `HTH|0⟩` is the standard normalization. Dvir–Gopalan–Yekhanin and Efremenko page data were not re-opened. ABI 1986 is the maximal-independent-set paper; the binomial support lower bound was not confirmed as a numbered result inside that paper.

**N5. Fredriksen Zenodo.** DOI `10.5281/zenodo.25448918` (20 Dec 2026) did not appear in search on 21 Dec 2026. A one-day-old deposit can be missing from snippets. That is not evidence the DOI is wrong. This frozen snapshot correctly has no final Zenodo DOI and no `review.md` / `reviews/` for this paper.

**N6. Algebra read in source, not re-executed.** `verify.py` was not run. The large binomials and the eight-pair table were not recomputed. The following were read and are structurally sound, conditional on those integers:

- Theorem 1: 4-angle cancellation, `c_{d_C} = 1 + 3(1-1/d_C)^2`, the 2-design identity, and the normalized Frobenius bound `≤ 3ε` for `d_C ≥ 2`. The `‖φ̄‖ > 0` guard and the `U_ctrlZ` separation are stated. Sharpness of 4 is only the `d_C → ∞` limit.
- Corollary 1: for a pure phase kickback, `η_max = D_max² ≤ ε²` and the chord bound is `≤ 2 D_max ≤ 2ε`. The `d_C ≥ 3` strict examples are correctly described.
- Theorem 2 closed forms, including `γ = (1+ζ_8)/2` and `D² = 1/8 − √2/16`.
- The four-step masked DFT restores `T` when `F_N` is bijective. The hypothesis `ω^{N/2} = −1` is not redundant in a general ring. Remark 1 correctly refuses to put a balanced tree of `O(log L)`-depth ring additions in `NC¹` without iterated addition.
- `S_6 = {1,3,4}` and `S_30 = {1,6,10,15,16,21,25}` match the printed CRT coefficients. Both decoder expansions check out modulo 7 and 31.
- Crossover tails: every feasible `m = 6` triple has `n' ≥ 715`; `D ≥ 16` is eliminated by `binom(715,16)` on the lower half and `binom(2D+1, D)` on the upper half. Uniqueness is only inside the stated positive-exponent family. The manuscript says so. Bit lengths 61, 104, and 715 and the ratio `7,794,015,631,783` are consistent with the printed integers.
- `ψ_q` is diagonal-torus equivariant. `SL_2` invariance of the punctured plane is the fact that invertible matrices fix the origin. The pigeonholes `K = ⌈4R/3⌉` and `K = ⌈16R/15⌉` match. The call counts match five passes with `s_dec ∈ {4,8}`. The `[50]^6[0]^{14}` trace is an in-range witness that the canonical mask can move while the stored mask’s active set does not.
- The strict-dephasing criterion is necessary and sufficient for the printed family `ρ_{cc'}`, and purity and fidelity drop together for that family.
- Shared-coin inversion: shared `(1/4, 3/4)` versus independent `(1 − (3/4)2^{-q}, (3/4)2^{-q})`. At `q = 1` the decisions cross `1/2` with error `3/8 > 1/6`. The even-weight distribution is `(b−1)`-wise independent and fails split-parity by `1/2`.

No counterexample turned up against the quantified guards that were fully read: full tensor factorization needs every work basis input; normalized `ψ_0` needs `‖φ̄‖ > 0`; `U_root,rev² = I` is only on the promised subspace; block-read-once space does not derandomize two-way or shared-coin machines; `F_r` and `G_r` are conditional dense-summary proxies. BPP versus BQP openness and `formal_coverage = 0` agree across `manuscript.tex`, `README.md`, `CITATION.cff`, `.zenodo.json`, and `lean-certification-plan.md`.

## Verification scope

Web search only, no URL fetch, about twenty queries, including `site:arxiv.org` follow-ups on arXiv:2506.16324 theorem numbers and arXiv:2602.14320 lemma labels. Read of the theorem statements named above, the bibliography, and the scope files.

Not done: `verify.py` (166 assertions, 124,168 inner evaluations); recomputation of `binom(720,359)` and the eight-pair minimizer; fetch of LIPIcs or arXiv PDFs; Lean; any edit or publication. Internal HPR and MSW labels that did not appear in snippets stay unverified.
