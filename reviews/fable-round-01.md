# Fable lens (proofs and quantifiers), round 01: `unitary-catalyst-rigidity-equivariant-mv-treeeval` v2.0.0

**Verdict: `GO-WITH-NOTES`**

**Severity tally: `BLOCKER: 0 | MAJOR: 0 | MINOR: 5`** (plus 9 NOTEs)

I re-derived every proof in Section 2 by hand, including all the new v2.0.0 closure arguments, and found no mathematical error. The algebra and sign/phase/normalization choices check out, as do the rational constants and the stated quantifiers. The main gaps are elsewhere:

- `verify.py` checks the new trace-distance channels (the $C^*_D$ attainment witnesses) only as closed-form numbers, not as actual constructed channels, while the manuscript says the channels themselves were checked.
- One upper-bound step is never written out, and a nearby check is labeled as if it supported that step.
- A few framing and wrapper claims are worded more broadly than what was shown.

I could not write a plan file or call ExitPlanMode in this session, so the report is below. I edited nothing and ran nothing.

---

## 1. What I verified, and how

**Method.** I read the manuscript, README, CITATION.cff, .zenodo.json and lean-certification-plan.md in full. I used the Read tool on parts of the frozen `verify.py`: lines 1–150 (the check scaffolding), 2300–3367 (Module M1: Theorem 2, Theorem 3, the start of Theorem 4) and 11650–11858 (end of M8 and `main()`). **I did not execute `verify.py`**, ran no shell commands, and did no web or literature lookups.

**Proofs re-derived line by line (all hold):**

- **Theorem 1 (rigidity):**
  - Step 3, the weighted 4-angle identity (eq. `four-angle-exact`): the harmonic cross-terms cancel because $\sum_\omega\omega=\sum_\omega\omega^2=0$, and the decomposition $p=p^2+p(1-p)$ redistributes the $L_\perp$ terms correctly.
  - Step 4: the averaged-complement identity (eq. `avg-complement-lperp`); $a_d\kappa_d=(d-1)(d-2)/d^2$; $t_0=(3d-2)/(d-1)^2$; $t_0\le1$ exactly when $d\ge5$.
  - The constants: $C^*_2,C^*_3,C^*_4 = 25/16,\ 121/63,\ 361/160$; $C^*_d\le(1+a)^2<1+3a<4$; strict inequality for $d\ge3$.
  - Step 5: the 2-design identity and $d^{-1}\|\Delta\|_F^2=1-r^2$. Step 6: the Gram defect.
  - Part (5): the off-diagonal block has eigenvalues $\pm|1-\alpha|\sqrt{p(1-p)}$, and $(\Delta^\dagger\Delta)_{00}=4a_d\eta_{\max}$.
- **Theorem 2 (closure):**
  - The three Householder witnesses: every listed number checks, including $\eta_{\max}$, $G_{00}$, the ratios, $D^2_{\max}=64/85$ at $p=121/170$, and $14^2+6^2=232$.
  - The general-ansatz formulas, $\|\Delta\|^2=|1-\alpha|^2(a_d+z)$, and the optimal $z$ values $3/8,\ 6/25,\ 3/58$.
  - The circle-family identities $2\mathrm{Re}(1-\alpha)=(1+z)|1-\alpha|^2$ and $1-|\alpha|^2=z|1-\alpha|^2$; the $U_\lambda$ dilation; the $d_W=1$ eigenphase bound.
  - The trace-distance Gram identity (eq. `td-gram`). I re-did the $\omega$/$j$-averaged two-parameter bound (eq. `td-twoparam`) from scratch, including $0\le R\le L\le x$.
  - $d_C=2$: exact coefficient match with $\sqrt{3/7}$; the measure-and-flip $G=\mathrm{diag}(7/8,11/24)$; $D(p)^2=21/64-\tfrac59(p-\tfrac34)^2$.
  - The quartic expansions $Q_2$, $Q_3$ and their endpoint signs. $p(u-\tfrac{1-u}{n})=\tfrac{1-A}{A}S$ is equivalent to $Q_n(s)=0$. The slack ratio is $(s-1)/\sqrt{sP}<1$.
  - The attaining channel's $G$ and $D(r)$ (from the spectrum: a $2\times2$ block plus $(n-1)$ copies of $tr/n$). $(\sqrt\phi)''=-1/(4\phi^{3/2})$. Both stationarity conditions hold; the $\partial_r$ one reduces to an identity that holds for every $s$. The envelope argument is valid because $f(p,\cdot)$ is strictly concave.
  - Affine compression: $\det B_a=a(256-179a)/192$; the rank-3 Kraus vectors $(11,-21)/\sqrt{537}$; $(1-a)^2+a(2-t-a)+at=1$.
  - Independent numeric spot checks: $s_2\approx1.9382$ gives $\approx1.9101$; $s_3\approx1.1336$ gives $\approx2.2557$.
- **Theorem 3:** the stabilizer-weight proof (subgroup average gives a projector of rank $2^{|J|}/|G_s(J)|$, then a random-subset argument gives $((1+t)/2)^n$). $\Delta^\dagger\Delta=2(1-2^{-n})^2P_T+2^{1-2n}(I-P_T)$. The $\lambda$-mixed triangle and convexity bound $(2-\lambda)/\lambda$.
- **Theorem 4:**
  - Fresh-work telescoping; reused-work Frobenius telescoping.
  - $R_y(\theta)\lvert y_+\rangle=e^{-i\theta}\lvert y_+\rangle$; $\bar V=\cos a\,R_y(a)$; $F_L^2$ in closed form.
  - The two-case first-lobe lower bound, including $h(a)=a\tan a+\ln\cos a>0$.
  - Table 4 numbers at $L=2,8,16,17,32,33$, and $F_2^2=832/625$ for $\sin a=4/5$.
- **Rest of Section 2:** Corollary 1 (both parts, plus both 3-eigenvalue controls); Theorem 5.
- **Section 3:** Theorems 6–7 and Proposition 1 (Tier-1/2/3 identities; the $\mathbb F_5\times\mathbb F_5$ control; $F_4(4,4,4,4)=(1,0,0,0)$ and $F_4(0,4,4,4)=(2,1,1,1)$; the $1/9$ fidelity; the finite-difference/Wilson identity).
- **Section 4:**
  - Proposition 2 and Theorem 8 (Lucas digit argument; CRT idempotents for $m=6,30,210$; $N$ and $d$ at $n=8,9,34,250$; the balanced-family inequality chain).
  - Proposition 3.
  - Theorem 9: the tail-1/tail-2 logic is sound. Surviving-pair counts are 8, 8 and 15. Bit-lengths 61, 715, 412, 104, 84, 5034, 1207, 154, 161, 333 are consistent to $\pm1$ bit by Stirling estimates.
  - Theorem 10: the antipodal pairing $s\leftrightarrow s+m'$; the $P_6$ example and its value list.
- **Section 5:** Theorem 11 (MSB covering; the $\mathcal M_q$ counting; optimality via $W_{\rm all}$; block total $71{,}656+8{,}388{,}608=8{,}460{,}264$). Theorem 12 (frame bits $14/18/23/29$; recurrences; snake closure $s-1+m-D_r\equiv0$; shear composition matching eq. `sl2-3shear`; the $[50]^6[0]^{14}$ trace). Theorem 13 (injectivity; the $\rho_{cc'}$ criterion). I checked these for internal consistency only.
- **Section 6:** Proposition 4; Theorems 14–16 (Hoeffding constant; Parseval; the bent spectrum $\pm1/7$); Proposition 5 (floor/ceiling unimodality and the candidate set $\{\lfloor\sqrt t\rfloor,\lfloor\sqrt t\rfloor+1\}$; $F_2(2^{32},440)=10{,}810{,}306$; $G_2$ minimizers 9 and 19).
- **Accounting:** all inner-evaluation sums (M1 2,255, M2 1,073, M3–M8, total 9,212,383) and check counts (222 = 25+190+7) are internally consistent. The digest and source SHA match across the manuscript and README.

---

## 2. Findings

**F1 — MINOR.** *The new $C^*_D$ channels are checked as formulas, not as built channels.*
- **Where:** manuscript Theorem 2 proof, closing paragraph of Part (5) ("Finite instances of all constructions above … the $d_C=2$ measure-and-flip $\sqrt{7/3}$ channel, … affine Gram-rank and trace-preservation checks … are checked in Module M1"); `verify.py` lines 2674–2871.
- **Issue:**
  - For $d_C=2$, `G00_2`/`G11_2` are hand-entered scalar formulas (lines 2679–2680), and $D(p)$ uses the hand-derived diagonal $2p/3-1/8$ (line 2741). No Kraus matrices are built, so `_gram_delta_from_kraus` / `dm_exact_rank2_trace_dist_sq` are never applied. The rank-3 compressed channel ($a=256/179$) is likewise never built.
  - For $d_C=3,4$, the attaining $(n+2)$- and $(n+1)$-Kraus channels are never built either. $G_{00}=2A+(1-A)t$ and $D(r)$ are evaluated from the closed forms. The "affine trace-preservation checks" (lines 2860–2871) are the scalar identity $(1-a)^2+a(2-t-a)+at=1$, which holds trivially. The "7-point sampled maximum regression" samples the same analytic $D(r)$, so it is not an independent check.
  - The two-parameter upper bound (eq. `td-twoparam`) has no executable check for $n=2,3$. The only related assertion is the $P-1$ identity, which holds for every $s$.
  - The math is correct (I re-derived it). The issue is that the prose overstates what was executed, for the headline v2.0.0 result.
- **Fix:** Either reword to "closed-form expressions checked", or materialize the channels:
  1. Build the Kraus lists (over $\mathbb Q(\sqrt{\cdot})$, or the squared-amplitude Choi form).
  2. Verify $\sum A^\dagger A=I$ and compute $G$ with `_gram_delta_from_kraus`.
  3. For $d_C=3,4$, check $D(r)$ at rational $r$ against the exact spectrum of $\mathcal E(\rho)-\rho$ (characteristic polynomial of the $2\times2$ block plus the $(n-1)$ eigenvalues $tr/n$).
  4. Check the exact averaged identity in the first line of eq. `td-twoparam` on one or two explicit Kraus sets, e.g. $U_{121/63}$, at rational $(p,u)$.

**F2 — MINOR.** *The "$n_C\le 96$" stabilizer claim is purely scalar, and the "Jensen regression" can never fail.*
- **Where:** abstract ("scalar-verified in $\mathbb Q(\sqrt2)$ through $n_C=96$"); Theorem 3 proof parenthetical; `.zenodo.json`; README; `verify.py` lines 3205–3252.
- **Issue:**
  - The loop only checks $\beta^{-2n}>(4/3)^n$, which is $\beta^2<3/4$ raised to the $n$th power, plus magnitude thresholds. No stabilizer state with $n_C\ge3$ is ever touched; the bound for $n_C\ge3$ rests on the analytic proof alone.
  - The "naive Jensen shortcut" rejection checks $p_+^2>A_+^4$ with $p_+=A_+=\beta$, which is just $\beta^2>\beta^4$ and holds for any $0<\beta<1$.
  - The check is correctly labeled `tradeoff_probe`, but readers can misread the abstract wording as verification of the stabilizer bound at $n_C=96$.
- **Fix:** Reword to "the bound is enumerated over all stabilizer states at $n_C=1,2$; for $n_C\le96$ only the scalar separation formula is evaluated". Drop the Jensen regression or explain what failure mode it guards against.

**F3 — MINOR.** *The $d_C\ge5$ trace-distance upper bound is never stated, and a check is labeled as if it supported it.*
- **Where:** Theorem 2 Part (3) and its proof (the parenthetical "whereas $g_n(1)>\frac{2n+1}{n^2}$ for all $n\ge4$, matching $Q_n(1)>0$ and $C^*_D(d_C)=4a_d$ for $d_C\ge5$"); `verify.py` lines 2873–2879 ("$Q_n(1)>0$ confirms crossover vanishes and $C^*_D(d_C)=4(1-1/d_C)^2$").
- **Issue:**
  - The upper bound $C^*_D(d_C)\le4a_d$ for $d_C\ge5$ actually follows in one line from Step 1 of Theorem 1 ($\eta_{\max}\le D_{\max}$) and Theorem 1(2) ($\|\Delta\|^2\le C^*_{d_C}\eta_{\max}$). The proof never says this. It is only implicit in "Combining Parts (1)–(3) with Theorem 1".
  - The text and code tie the result to $Q_n(1)>0$, which proves nothing about $C^*_D$. The check only covers $n\in\{4,\dots,7\}$ anyway.
- **Fix:** Add the sentence "$\|\Delta\|_{\rm op}^2\le C^*_{d_C}\eta_{\max}\le C^*_{d_C}D_{\max}$, so $C^*_D(d_C)\le C^*_\eta(d_C)$ for every $d_C$; equality for $d_C\ge5$ via $U_{\varepsilon;d_C}$". Relabel the $Q_n(1)$ check as a consistency remark.

**F4 — MINOR.** *"Entire rigidity frontier" and "closure" are worded more broadly than what was proved.*
- **Where:** abstract and Theorem 2(5) ("narrowing the entire unresolved rigidity frontier strictly to fixed small-$d_W$ regimes"); README; `.zenodo.json`; CITATION.cff.
- **Issue:**
  - What is closed is the pair of constants $\|\Delta\|_{\rm op}^2/\eta_{\max}$ and $\|\Delta\|_{\rm op}^2/D_{\max}$. Other rigidity questions the paper itself raises stay open and are outside this "frontier": the normalized-state version, the multi-step reused-work ratio outside the first lobe, and quantitative $\lambda$-mixed constants.
  - "Closure" for $d_W=1$ means the value is determined ($4a_d$), not that it equals $C^*_{d_C}$. Table 3 marks $d_C=2$ "Closed ($\forall d_W\ge1$)" even though $C^*_\eta(2,1)=1\ne25/16$.
- **Fix:** Say "the frontier of the constants $C^*_\eta(d_C,d_W)$ and $C^*_D(d_C,d_W)$", and say "value determined" for the $d_W=1$ cases.

**F5 — MINOR.** *README claims a Python version range that wasn't tested.*
- **Where:** README Reproducibility section, "Requires Python 3.10+".
- **Issue:** Only 3.13.7 and 3.14.10 are reported as tested. The M0 bytecode self-audit depends on the CPython version's opcode set ("legacy-opcode controls"), so behavior on 3.10–3.12 is unverified.
- **Fix:** Say "Tested on Python 3.13.7 and 3.14.10 (3.10+ syntax; other versions untested)".

### NOTEs (no action strictly required)

- **N1 — The Pell sequence is redundant.** Theorem 2(4) frames it as "closing $d_C=2$ at minimal $d_W=2$". But $U_{\rm circ}^{(2)}(\vartheta)$ already attains $25/16$ exactly at $d_W=d_C=2$ (Theorem 2(2); Table 3). The Pell sequence's real contribution is rationality over $\mathbb Q(i)$; say so.
- **N2 — The Pell ratio has an exact formula.** For the $1+1$ family, ratio $=(1+4\hat z)(1-\hat z)$ exactly, where $\hat z:=\sin^2\theta/|1-e^{2i\phi}\cos\theta|^2$. Stating this makes the $<2^{-49}$ gap self-evident and replaces the loose $O(\phi^2)$ term in eq. `pell-limit`.
- **N3 — An unexplained comparator.** The constant $8673/3844$ in Theorem 2(4) is $f_4(1/20)$, the code's `d4_analytic_ref` (line 3028). Identify it in the text.
- **N4 — $\eta_{\max}$ is assumed, not searched.** For the Householder, $U^{(3)}$ and $U^{(4)}$ witnesses, `verify.py` checks the closed-form vertex $B^2/(4A)$ after confirming $\eta$ is quadratic in $p$ at 5 sample vectors (lines 2471–2482, 3091–3096). That $\eta$ depends only on $p$ is proved analytically, not executed. This is acceptable but should be disclosed.
- **N5 — Definition clash on $m$.** Definition 2 requires $m$ to be composite; Theorem 10 uses $m=p$ prime and $m=1$. Relax the definition or add a local remark.
- **N6 — A non-sequitur in Theorem 1(1).** The proof says "Since $C^*_{d_C}\le\tilde c<c<4$, $\varepsilon=0$ immediately forces $\Delta=0$." Any finite constant gives this; the bound against 4 is irrelevant.
- **N7 — `verify.py` never asserts its own totals.** `main()` (lines 11811–11854) prints `STATUS: PASS` without checking the expected 222 checks, 9,212,383 evaluations or the digest. Comparison is external (this is disclosed), so a silently skipped code path would still print PASS. Consider asserting the expected counts.
- **N8 — External citations not checked in this lens.** I did not check the future-dated arXiv references (2610.24377, 2611.01884, 2602.14320v3 page/lemma numbers), the TQC Definition 18–22 ↔ arXiv 11–13 mapping, the Williams Lemma 2.1 / §3.2 fan-in claim, or the Bravyi et al. §6 attribution. These belong to the Grok lens.
- **N9 — Wrapper consistency.** README, CITATION.cff, `.zenodo.json` and the Lean plan match the manuscript on constants, theorem/table numbering (16 theorems, 5 propositions; Tables 12 and 14), open-frontier lists, (B1)–(B5), O1–O4, `formal_coverage = 0`, the "BPP vs BQP open" disclaimers, and the v1.0.0 DOI listed as prior version with the v2.0.0 DOI pending. Apart from F2, F4 and F5 I found no overclaims.

---

## 3. Limitations

- **`verify.py` not executed**, by instruction for this lens. Check counts, digests, timings and the bisection digit intervals are taken from the documents and the code text, not from runs.
- **About 1,300 of 11,858 lines of `verify.py` read.** I did not read the M2–M7 code or most of M8: the CDFT tiers, the M3–M6 tree-evaluation engines and crossover minimizers, the M7 Toy TM / Lemma 3.6 gather / Bennett / schedule-descriptor suite, Nisan $G_3$, and the shared-coin DAGs. I checked those claims only for internal consistency with the manuscript.
- **Section 5 and the Model-A ledger (§5.4) were audited at the level of statements and proof sketches only.** Bit-level reversibility, the frame-reconstruction invariants and items O1–O4 were not re-derived beyond the shear composition, call counts and mask arithmetic.
- **Large exact integers** in Theorem 9 ($d_6^*$, $d_{30}^*$, $N(2,1,250)$) were checked only for bit-length and order of magnitude.
- **No PDF build or literature check** (other lenses cover these).

This review does not change the paper's own disclaimers: ordinary BPP vs BQP remains strictly open, and this is informal AI-assisted mathematics with executable checks (`formal_coverage = 0`), not Lean-formalized or peer-reviewed.
