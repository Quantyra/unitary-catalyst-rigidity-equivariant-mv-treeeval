# Lens: Proofs and Quantifiers. Prepublication review of `unitary-catalyst-rigidity-equivariant-mv-treeeval` v1.0.0 (round-02)

**Verdict: GO-WITH-NOTES**

**Severity tally: BLOCKER: 0 | MAJOR: 0 | MINOR: 9**

I re-derived the proof steps of all twelve theorems, six propositions, the corollary and the remark by hand. I found no mathematical error in any of them. The nine MINOR findings fall into three groups:

- places where a table caption or the abstract says something is "certified" that `verify.py` does not actually compute;
- one overclaim, in the abstract and `.zenodo.json`, about "beating Babai–Frankl";
- some wording in the clean-space accounting and one proof that needs a sentence of padding.

---

## 1. What I checked by hand and found correct

**Section 2 (Theorems 1–2, Corollary 1)**
- **Step 1.** The variational bound η ≤ D holds with Q = |τ⟩⟨τ|.
- **Step 3.** I re-expanded ⟨u₋(ω)|A|u₊(ω)⟩ = ½(d_a + ωb_a − ω̄c_a). Averaging over ω ∈ {1, i, −1, −i} cancels the first- and second-harmonic cross terms. The P_⊥ term sums to 2‖P_⊥Au‖² + 2‖P_⊥Av‖². So eq. `eq:four-angle-exact` is exact, and so is `eq:pair-diff-bound`.
- **Step 4.**
  - The Cauchy–Schwarz factor (d−1)/d² checks out.
  - The orthogonal split gives ‖Δτ‖² = ‖φ_τ − φ̄‖² + η(τ).
  - These give 4a·η_max + (1−a)·η(τ) ≤ (1 + 3a)·η_max, which is c_{d_C}.
  - The normalized op-norm bound holds because 1 − r ≤ 1 − r².
- **Step 5.** The 2-design trace identity is (|Tr A|² + Tr A†A)/(d(d+1)). The Frobenius identity (1/d)‖Δ‖_F² = 1 − ‖φ̄‖² holds, and so does 2(1 − r) ≤ 2(d+1)η̄/d ≤ 3ε for d ≥ 2.
- **Step 6 (Gram defect).** The cross terms vanish because Tr_C Δ_x = 0.
- **Part (5) witness.**
  - η(τ) = 2(1 − Re α)·p(1 − p).
  - D = |1 − α|·√(p(1 − p)).
  - (Δ†Δ)₀₀ = (1 − 1/d)²·(|1 − α|² + |β|²) = 4(1 − 1/d)²·η_max.
  - The other diagonal entries are (|1 − α|² + |β|²)/d² ≤ (Δ†Δ)₀₀.
- **Tables.**
  - Every entry of Table `tab:rigidity-witnesses` checks out (c₂ = 7/4, c₄ = 43/16, c₈ = 211/64, and the Frobenius values 4η(d−1)/d²).
  - The |β|² sums at ε = 1/64, 1/16 and 1/4 are correct.
  - The U_ent values are correct: η(τ) = (4p + 60p²)/289, G = diag(65, 1)/289, and η̄ = 22/289.
- **Corollary 1.** The chord identity |λ_j − λ_k|²/4 = 1 − |(λ_j + λ_k)/2|² holds. The numerical-range argument is right. The ζ₈ control has weights summing to 1, a mean of 0, and a maximum chord² of 2 + √2.
- **Theorem 2.** ρ_out = ½[[1, γ̄], [γ, 1]] is correct. With HTH: γ = (1 + ζ₈)/2, and the Bloch vector is (0, −√2/2, √2/2), so 2^{−M₂} = 3/4.

**Section 3 (Theorems 3–4, Proposition 1)**
- The radix-2 factorization argument is right, and Hypothesis (3) does imply that the sums vanish.
- The F₅ × F₅ counterexample checks out: the second component has a root-1 DFT of 1 + 4 ≡ 0.
- In the 4-step masked accumulator, Y ends as Y₀ + F(X) and T is restored on every basis state.
- **Tier 1.** The purity and fidelity formulas are correct, as is the coset argument. The disjoint-coset witness holds: F₄(4,4,4,4) = (1,0,0,0) and F₄(0,4,4,4) = (2,1,1,1).
- **Tier 2.** The right-to-left order is correct and gives χ(+a), while the reversed order gives χ(−a). The fidelities 1/2 and 1/9 are correct.
- **Tier 3.** The rank-1 argument via diag(α)·M·diag(β) is correct. The F₅ counterexample M = [[−1, 1], [−1, 1]] is correct.
- The finite-difference identity and the Wilson indicator are correct.

**Section 4 (Theorems 5–6, Propositions 2–4)**
- The Lucas digit argument is right, and so are the CRT images, S₆ = {1, 3, 4}, and S₃₀ = {1, 6, 10, 15, 16, 21, 25}.
- The rank of J − I is correct. The polynomial-method bound C(d+s, s) is valid, though not the tightest available.
- I recomputed C(d+3, 3) for d = 2,604,126 exactly: it is 2,943,308,137,555,883,504, which matches.
- The bounds in the balanced-family proof hold: w ≥ M^r, r_max < n/2, and C(Mw, w−1) > M^{w−1}.
- Every Panel A row is correct (M = 7, 8, 9; (a, b, c); n; d bits 248/253/281; lower bounds 3,598/5,397/10,797).
- Crossover tails:
  - n′ ≥ 715 follows from C(n′, k) < 2^{n′}.
  - Tail 1: C(715, 16) is about 107.2 bits, which beats B at 104 bits.
  - Tail 2: w′ ≥ 2(D + 1), and C(2D+1, D) is increasing.
  - There are exactly 8 residual pairs, and per pair d₆ increases with n′.
  - My log₂ estimates agree with all 8 rows of Table `tab:crossover-8pairs`.
- Decoders:
  - P₆ = (1 + X)(1 + 3X²), and its values at γ^k are (1, 0, 4, 0, 0, 1).
  - (X² − 9)(X² − 8)(X² − 5) ≡ X⁶ + 9X⁴ + 2X² + 12, 48 ≡ 17, and 17⁻¹ = 11, which give the coefficients (8, 8, 22, 22, 6, 6, 11, 11).

**Section 5 (Theorems 7–9)**
- The 3-shear product equals diag(g, g⁻¹).
- ψ_q is equivariant in both cases (x ≠ 0 and x = 0).
- Pigeonhole bound: q² − 1 = 2^w − 2^{w−t}, each block is inactive under exactly one top-bit mask, and so Σ|A_σ| = (2^t − 1)K ≥ 2^t·R.
- Snake call counts:
  - 20/60 and 40/280 per node.
  - 4,881, 1,681 and 6,481 for the height-2 trees.
  - 13,121 = 1 + 40·321 + 280.
  - 33,681 for the height-3 spine.
  - 5,248 = 2(8·321 + 56).
- The `[50]^6[0]^14` mask-shift trace is correct: 34 → (5, 0) → (1, 0) → 6 → 22.
- Both translation regressions are correct.
- The injectivity argument via P_m(1) = 1 is correct.
- The ρ_cc′ kernel argument holds, and purity < 1 if and only if F < 1.
- The induction behind 3-register reuse is sound, as is the U_root,rev involution on the promised subspace.

**Section 6 (Theorems 10–12, Propositions 5–6)**
- (1/4, 3/4) and (1 − 3p/4, 3p/4) are correct.
- The D_S support bound is correct, and so is the μ_even spectrum.
- The mixture spectrum is 1[a = 0] + δ·1[a = 1^b].
- The Rao/ABI Gram argument holds.
- Parseval with Cauchy–Schwarz gives the stated bound.
- The Hoeffding constant (b + 1)·ln 2/(2ε²) is right for a deviation of 2ε.
- The bent function has |μ̂| = 4/28 = 1/7, and Parseval holds with equality.
- The ℓ₁ telescoping argument is right.
- The Nisan parameters, the strictness example, the H^{⊗k} norms, and the path-pair amplitude (1/4)·ω^{q₁+q₂}·(−1)^{q₁}·(1 − ω) are all correct.
- Proposition 6:
  - The unimodality case split holds.
  - The minimizer lies in {⌊√t⌋, ⌊√t⌋ + 1}.
  - I recomputed F₂(2³², 440) = 10,810,306 exactly and spot-checked b* = 2499 and the G₂ b* values.

**Counts.**
- Per-module check counts are 23, 28, 15, 20, 17, 27 and 36, for 166 in total.
- Category counts are 23, 139 and 4.
- Inner evaluations are 0, 1,918, 1,073, 35,313, 65,383, 536 and 19,945, for 124,168.
- I reconciled every one of these against the `record_inner_witness` and `check` calls in `verify.py`.

---

## 2. Findings

**1. MINOR: overclaim that the compact CRT-sum families beat Babai–Frankl**

- **Where:**
  - The abstract, "Third" paragraph: "…plus compact CRT-sum families beating prime-field Babai–Frankl bounds".
  - `.zenodo.json`: "compact CRT-sum families (Proposition 3) beating prime-field Babai-Frankl barriers".
  - Theorem `thm:grolmusz-mv`(1) and Proposition `prop:crt-sum-mv`(2) ("72 > C(12, 2) = 66").
- **Why it fails:** At matched |S|, the prime-field bound of Proposition 2(3) is far larger than the compact families:
  - m = 6, d = 5, |S| = 3: the bound is C(8, 3) = 56, which exceeds N = 12.
  - m = 30, d = 10, |S| = 7: the bound is C(17, 7) = 19,448, which exceeds N = 72.
- **What they do beat:** Only the rank barriers of Proposition 2(1)–(2), N ≤ d.
- **Why the caveat is not enough:** The "72 > 66" comparison uses s = 2, which does not apply to a 7-element S. The in-body caveat admits this, but the abstract and Zenodo text do not.
- **Fix:** Say "beating prime-field rank (N ≤ d) barriers". Reserve "beating Babai–Frankl" for the (2,1), n = 250 instance (vs C(d+3, 3)) and the n = 720 instance (vs C(d+7, 7)). Drop the 72-vs-66 comparison, or label it as illustrative only.

**2. MINOR: the 4-angle P_⊥ identity is never actually tested with nonzero leakage**

- **Where:** The caption of Table `tab:rigidity-witnesses` ("exhaustive 4-angle P_⊥-retaining identities"), and `verify.py:1325–1358`.
- **Why it fails:**
  - In all 12 instances U_ε^{(m)}, the Kraus blocks A_a are diagonal. So b_a = c_a = 0, P_⊥A_a|e_j⟩ = 0, and η(e_j) = 0. Only the |d_a|² term is ever exercised.
  - When d_C = 2 there is no P_⊥ at all.
  - U_ent, the only off-diagonal witness, never goes through the 4-angle check.
- **What this means:** The identity's distinguishing terms (the b/c cross-term cancellation and the P_⊥ leakage) have no executable coverage. The analytic proof is still correct.
- **Fix:** Run the 4-angle check on U_ent (where c₁ = 8/17 ≠ 0) and on one non-diagonal unitary with d_C ≥ 3. Include non-basis orthogonal pairs. Or narrow the caption.

**3. MINOR: Table 2 boundary-control values are not computed**

- **Where:** The rows `U = I` and `I_W⊗Z_C` of Table `tab:rigidity-witnesses`, and `verify.py:1509–1535`.
- **Why it fails:**
  - The code checks only unitarity, φ̄ = 0, and η = 0 over the 6 design states.
  - The inequality `F0 <= c2_fac*F0 <= c2_fac*eps_pos_id < 4*eps_pos_id` is a statement about constants only.
  - The table's values η_max = 1, ‖Δ‖²_op = 1, c·η = 7/4 and d⁻¹‖Δ‖²_F = 1 are never computed.
- **Fix:** Compute G, η over the design, and the Frobenius norm for both rows. Drop the constant-only inequality.

**4. MINOR: per-row crossover data is not pinned in the verifier**

- **Where:**
  - Table `tab:crossover-8pairs`: the minimal n_req, d₆ bits and margins for the 7 eliminated pairs.
  - Panel B of `tab:mv-crossover`: the tail sizes 108 and 712 bits.
  - Theorem 5(1): the exact N = 4,778,297,805,535,254,000.
- **Why it fails:** `prove_exact_m6_global_min_dim_for_N` (`verify.py:3686–3752`) returns only the winner, d_stop, the minimum tail, the pair count and the tie count. The (2,1) check (`verify.py:3251–3257`) asserts only N > bound.
- **What I could confirm:** My independent log₂ estimates match every row. Even so, the captions claim these rows are "certified via exact integer binary search".
- **Fix:** Return and pin the per-pair (n_req, d₆, bit length) tuples, the tail values, and the exact N.

**5. MINOR: clean-space accounting for U_root,rev**

- **Where:**
  - Theorem `thm:3reg-reuse`(3), "Allocate only clean scalar accumulators … (total O(log N + log q) clean bits)".
  - The abstract and README, "O(log N + log q) clean scalars".
- **Why it fails:**
  - Stage 1 invokes Part (2), which carries an O(h log q) child-Λ stack.
  - Procedure 2 also uses the t_q-bit mask register and O(log K) rank and scan counters.
  - Table `tab:conditional-ledger` lists these separately; the theorem text does not.
- **Fix:** State total clean space as O(h log q + log N + log K + t_q). With h, b = O(log n) this is still O(log n).

**6. MINOR: wording of the ambient-space extension**

- **Where:** Theorem `thm:3reg-reuse`(3), the closing parenthetical "(a full ambient-space unitary extension acts as identity on invalid encodings and nonzero ancillas)".
- **Why it fails:** Procedure 2 as written does not act as the identity off the promise subspace. For example, with acc₁ ≠ 0 initially, acc₁ + Λ can equal 0 and the inverse is undefined; a nonzero M corrupts slot selection.
- **Fix:** Say that U restricted to the promise subspace is a permutation, and so *admits* a unitary extension. Note that implementing a promise-controlled extension at gate level belongs with items (B1)–(B5).

**7. MINOR: input-length padding in Proposition 5**

- **Where:** The proof of Proposition `prop:twoway-williams`.
- **Why it fails:** Williams's Theorem 1.1 is applied to an input (x, R) of length n + t(n), which exceeds the time bound t(n). The theorem's hypothesis t ≥ (input length) is not literally met.
- **Fix:** Add one sentence: either run the bound with t′ = n + t ≤ 2t, or note that M reads at most t cells of R. Either way the space is still O(√(t log t)).

**8. MINOR: the Tier-1 "both match" claim is half-verified**

- **Where:** Theorem `thm:cdft-tiers`(1) and live witness (i): "both entangled witnesses … match `eq:tier1-purity` identically".
- **Why it fails:** `verify.py:2156–2186` independently recomputes the purity formula only. The fidelity half of `eq:tier1-purity`, F = Σ_a p_a·|⟨ψ|S_a|ψ⟩|², is just pinned to 1/4.
- **Fix:** Add the fidelity-formula cross-check, or say "purity formula".

**9. MINOR: notation collisions inside proofs**

- **Where:** Definition `def:qcspace`, the proof of Theorem `thm:rigidity`, and Section 5.
- **What collides:**
  - c_a means (1/d_C)·Tr A_a in Definition 1, ⟨v|A_a|u⟩ in Step 3, and the means c₀, c₁ again in Part (5).
  - d_a sits next to d_C.
  - r is both the prime count and the snake row; R is the pair budget, the right child and a ring; K is the isometry and the block count.
- **Fix:** Rename the Step-3 quantities (e.g. β_a, γ_a), and use distinct symbols in Section 5.

**Notes (no severity)**

- **N1. η_max values are partly hardcoded.**
  - `eta_max_want` in `verify.py:1231–1254` is checked as attained at (|0⟩ + |1⟩)/√2. It is checked as an upper bound only over the finite probe sets of 6, 28 and 120 states.
  - The global supremum rests on η = 2(1 − Re α)·p(1 − p), which I re-derived and found correct.
  - Likewise, U_ent's 64/289 is the maximum over 6 states, with the global maximum following from analytic monotonicity.
- **N2. The d_C = 8 Schur check is tautological.** At d_C = 8, `schur_exact` (`verify.py:1321–1323`) compares two forms of the same algebraic identity, so only d_C ∈ {2, 4} independently test a 2-design.
- **N3. "Coherent executions" are branchwise simulations.** They are branchwise classical permutation simulations with exact amplitude bookkeeping. That is valid by linearity, but it is not a gate-level unitary simulation.
- **N4. Two Section-2 bounds are analytic only.** Corollary 1(1)'s arbitrary-pair bound 4(1 − 1/d)·√η and eq. `eq:norm-op-bound` are not executed by `verify.py`.
- **N5. Theorem 11(2) is essentially Nisan (1992).** It is a direct instantiation of Nisan's generator for a one-way branching program of space b + w + log t. Saying it "beats Ben Daniel" compares a bound for a restricted class against a bound for the general class. Saying so explicitly would help.
- **N6. "Exactly 303/43 bits" are bit-length differences.** The log₂ ratios are about 303.06 and about 42.83.
- **N7. Theorem 1(5) is restricted to d_C = 2^m for no reason.** The witness works for any d_C ≥ 2.
- **N8. Hypothesis (2) of Section 3 is redundant given (3), and vice versa.**
- **N9. "Exhaustive" butterflies cover binary inputs only.** The 16/16 and 256/256 checks are exhaustive over binary inputs. Bijectivity on all of R^N is analytic.
- **N10. Literature claims are outside this lens.** I could not check the claims about bfmssst25 (Theorems 2–4), msw26 (Corollary 4.6, Lemma 5.1), hpr26 (Remark 3.3, Lemma 4.6, Theorem 4.1, Corollary 4.2, Theorem 5.1, Corollary 5.2), bendaniel26, williams25 (J. ACM venue) and fredriksen26. Several postdate my knowledge. These are deferred to the Grok lens.

**Wrapper files**
- `README.md`, `CITATION.cff` and `lean-certification-plan.md` match the manuscript's numbering: Theorems 1–12, Propositions 1–6, Section 5.4, the (B1)–(B5) items and Obligations 1–8.
- Their counts (166 checks, 124,168 inner evaluations, 6,882 lines) and scope disclaimers also match.
- None of them overclaims, except `.zenodo.json` on Finding 1.
- Absent DOI and review files: expected per governance.

---

## 3. Scope, method and limitations

- **What I did:** A packet-only, read-only audit. I read `manuscript.tex`, `README.md`, `CITATION.cff`, `.zenodo.json` and `lean-certification-plan.md` as supplied. I read all 6,882 lines of the frozen `verify.py` with the Read tool. I made all derivations and arithmetic checks by hand.
- **What I did not do:**
  - **I did not execute `verify.py`.** Its PASS status, digests and timings are unverified by me.
  - I did not compute any SHA-256.
  - I did not rebuild the PDF or check the page count or PDF hash.
  - I did no web or literature lookups.
  - I made no edits, git operations or external calls, and used no subagents.
- **References:** I cite the manuscript by `\label` and section, because it was supplied inline. I cite `verify.py` by exact line number.
- **Standing caveats:** Ordinary BPP vs BQP remains strictly open; nothing here bears on it. This is informal AI-assisted mathematics (formal_coverage = 0).
