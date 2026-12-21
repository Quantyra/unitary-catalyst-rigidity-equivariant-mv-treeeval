#!/usr/bin/env python3
"""Exact Zero-Float Pure-Stdlib Verifier for:
Quantitative Unitary Catalyst Rigidity and Arbitrary-Binary-Tape Equivariant
Matching-Vector Catalytic Tree Evaluation (v1.0.0, December 21, 2026).

Author: Daniel Fredriksen (Quantyra Inc., ORCID 0009-0002-9123-7435)
License: CC BY 4.0

Arithmetic & Reproducibility Contract:
  * 100% pure Python 3 standard library (zero third-party dependencies).
  * 100% exact integer, rational (Fraction), modular (F_5, F_7, F_17, F_31, Z_6,
    Z_30, Z[zeta_8]/9, Z[zeta_8]/17), and cyclotomic (Q(zeta_8), Q(zeta_3),
    Q(zeta_5), Q(zeta_17)) arithmetic.
  * Zero float or complex literals or calls, zero ast.Div (/), zero ast.Pow (**)
    or pow(), zero bare assert statements.
  * Self-audited in Module 0 via AST traversal and recursive dis bytecode
    inspection across optimize=0 and optimize=1, together with synthetic
    positive controls for every forbidden construct.

Epistemic Scope:
  * formal_coverage = 0 (analytical proofs plus exact finite algebraic witnesses;
    no Lean, Coq, or Isabelle kernel certification is claimed).
  * Ordinary total-language BPP versus BQP remains STRICTLY_OPEN.
  * Breaking Ben Daniel's O(t / sqrt(log t)) deterministic space bound on general
    unrestricted multitape BPTIME[t] or BQTIME[t] remains STRICTLY_OPEN.
  * Space-bounded general-time Williams-to-QCSPACE compilation and arbitrary
    prime-count (r >= 4) extensions are treated strictly as a conditional
    resource-accounting ledger pending eight explicit uniformity, scheduling,
    and general-r obligations documented in Section 5.4 of the manuscript.
"""

import ast
import dis
import sys
import types
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import gcd, isqrt
from os.path import abspath
from time import monotonic_ns


PREPRINT_METADATA = {
    "title": (
        "Quantitative Unitary Catalyst Rigidity and Arbitrary-Binary-Tape "
        "Equivariant Matching-Vector Catalytic Tree Evaluation"
    ),
    "author": "Daniel Fredriksen (Quantyra Inc., ORCID 0009-0002-9123-7435)",
    "version": "1.0.0",
    "date": "2026-12-21",
    "license": "CC-BY-4.0",
    "formal_coverage": 0,
    "ordinary_bpp_vs_bqp": "STRICTLY_OPEN",
    "general_sub_bendaniel_status": "STRICTLY_OPEN",
    "primary_references": (
        "Buhrman et al. TQC 2025 (arXiv:2506.16324, Thms 2-4); "
        "Morrison Orozco-Sheffield-Williams Oct 2026 (arXiv:2610.24377, Cor 4.6, Sec 5.1 / Lemma 5.1); "
        "Henzinger-Pyne-Ragavan Feb 2026 (arXiv:2602.14320, Rem 3.3, Sec 4 Lemma 4.6, Sec 5 Thm 5.1 / Cor 5.2); "
        "Williams STOC 2025 (arXiv:2502.17779, Thms 1.1 & 2.2, Secs 3-4); "
        "Ben Daniel Nov 2026 (arXiv:2611.01884, Thms 1-2, Lemmas 8-11); "
        "Knill-Laflamme PRL 1998; Watrous Comput. Complexity 2003; Fefferman-Remscrim STOC 2021; "
        "Cook-Mertz STOC 2020/2024; Grolmusz Combinatorica 2000; "
        "Babai-Frankl 1992; Nisan Combinatorica 1992; Naor-Naor 1993; "
        "Alon-Babai-Itai 1986; Alon-Goldreich-Hastad-Peralta 1992; Ta-Shma STOC 2017; "
        "Fredriksen 2026 (DOI 10.5281/zenodo.25448918)"
    ),
}

ALLOWED_IMPORTS = frozenset((
    "ast",
    "dis",
    "fractions",
    "hashlib",
    "itertools",
    "math",
    "os.path",
    "sys",
    "time",
    "types",
))

ALLOWED_MATH_NAMES = frozenset(("gcd", "isqrt"))

FORBIDDEN_CALL_NAMES = frozenset((
    "float",
    "complex",
    "pow",
    "eval",
    "exec",
    "__import__",
))

# ---------------------------------------------------------------------------
# Fail-closed check & uninflated categorized check accounting (ZERO assert)
# ---------------------------------------------------------------------------

VALID_CATEGORIES = frozenset((
    "primitive_self_audit",
    "theorem_witness",
    "tradeoff_probe",
))

_CHECK_COUNT = 0
_CURRENT_SECTION = "INIT"
_SECTION_COUNTS = {"INIT": 0}
_SECTION_INNER_EVALS = {"INIT": 0}
_CATEGORY_COUNTS = {
    "primitive_self_audit": 0,
    "theorem_witness": 0,
    "tradeoff_probe": 0,
}
_INNER_WITNESS_EVALS = 0


def set_section(name):
    global _CURRENT_SECTION
    _CURRENT_SECTION = name
    if name not in _SECTION_COUNTS:
        _SECTION_COUNTS[name] = 0
    if name not in _SECTION_INNER_EVALS:
        _SECTION_INNER_EVALS[name] = 0


def record_inner_witness(count=1):
    """Record completed substantive inner witness evaluations (separate from assertions)."""
    global _INNER_WITNESS_EVALS
    _INNER_WITNESS_EVALS += count
    _SECTION_INNER_EVALS[_CURRENT_SECTION] = _SECTION_INNER_EVALS.get(_CURRENT_SECTION, 0) + count


def check(cond, label, category="theorem_witness"):
    global _CHECK_COUNT
    if category not in VALID_CATEGORIES:
        raise RuntimeError("INVALID_CHECK_CATEGORY: " + str(category))
    if type(cond) is not bool:
        raise RuntimeError(
            "CHECK_NON_BOOL [" + _CURRENT_SECTION + "::" + label
            + "]: got " + type(cond).__name__
        )
    if not cond:
        raise RuntimeError(
            "CHECK_FAILED [" + _CURRENT_SECTION + "::" + label + "]"
        )
    _CHECK_COUNT += 1
    _SECTION_COUNTS[_CURRENT_SECTION] = _SECTION_COUNTS.get(_CURRENT_SECTION, 0) + 1
    _CATEGORY_COUNTS[category] += 1


def _bootstrap_fail_closed_guard():
    """Verify check(False, ...) raises RuntimeError even under -O."""
    raised = False
    saved_count = _CHECK_COUNT
    saved_cat = _CATEGORY_COUNTS["primitive_self_audit"]
    try:
        check(False, "bootstrap_sentinel", category="primitive_self_audit")
    except RuntimeError:
        raised = True
    if not raised or _CHECK_COUNT != saved_count or _CATEGORY_COUNTS["primitive_self_audit"] != saved_cat:
        raise RuntimeError("BOOTSTRAP_GUARD_FAILURE: check() did not fail closed")


# ---------------------------------------------------------------------------
# Exact Zero-Float, Zero-Div, Zero-Pow Arithmetic Primitives
# ---------------------------------------------------------------------------

F0 = Fraction(0, 1)
F1 = Fraction(1, 1)
FM1 = Fraction(-1, 1)
FHALF = Fraction(1, 2)
FQUART = Fraction(1, 4)


def fdiv(a, b):
    """Exact rational division a / b without ast.Div."""
    fa = a if type(a) is Fraction else Fraction(a, 1)
    fb = b if type(b) is Fraction else Fraction(b, 1)
    if fb.numerator == 0:
        raise ZeroDivisionError("exact rational division by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def int_pow(base, exp):
    """Exact integer power base^exp (exp >= 0) without ast.Pow or pow()."""
    if exp < 0:
        raise ValueError("int_pow requires exp >= 0")
    res = 1
    cur = base
    e = exp
    while e > 0:
        if e & 1:
            res = res * cur
        e >>= 1
        if e > 0:
            cur = cur * cur
    return res


def mod_pow(base, exp, mod):
    """Exact modular exponentiation base^exp mod mod without pow()."""
    if exp < 0 or mod <= 0:
        raise ValueError("mod_pow requires exp >= 0 and mod > 0")
    res = 1 % mod
    cur = base % mod
    e = exp
    while e > 0:
        if e & 1:
            res = (res * cur) % mod
        e >>= 1
        if e > 0:
            cur = (cur * cur) % mod
    return res


def mod_inv_prime(a, p):
    """Exact modular inverse a^{-1} mod p (prime p) via repeated squaring."""
    a_mod = a % p
    if a_mod == 0:
        raise ZeroDivisionError("inverse of 0 mod p")
    return mod_pow(a_mod, p - 2, p)


def ceil_div_int(a, b):
    if b <= 0:
        raise ValueError("ceil_div_int requires b > 0")
    return (a + b - 1) // b


def ilog2_ceil(n):
    if n < 1:
        raise ValueError("ilog2_ceil requires n >= 1")
    return (n - 1).bit_length()


def ilog2_floor(n):
    if n < 1:
        raise ValueError("ilog2_floor requires n >= 1")
    return n.bit_length() - 1


def colex_unrank_subset(rank, k, n):
    """Stream-unrank the rank-th k-subset of {0..n-1} in colexicographic order
    using sequential binomial arithmetic (no materialized subset table).
    Strictly validates n >= 0, 0 <= k <= n, and 0 <= rank < binom_int(n, k)."""
    if n < 0 or k < 0 or k > n:
        raise ValueError("COLEX_INVALID_SUBSET_SIZE")
    max_rank = binom_int(n, k)
    if rank < 0 or rank >= max_rank:
        raise ValueError("COLEX_INVALID_RANK")
    rem = rank
    out = []
    hi = n - 1
    for j in range(k, 0, -1):
        lo_x = j - 1
        hi_x = hi
        while lo_x < hi_x:
            mid = (lo_x + hi_x + 1) // 2
            if binom_int(mid, j) <= rem:
                lo_x = mid
            else:
                hi_x = mid - 1
        out.append(lo_x)
        rem -= binom_int(lo_x, j)
        hi = lo_x - 1
    out.reverse()
    return tuple(out)


def colex_rank_subset(sub):
    """Exact colexicographic rank sum_{j=0}^{k-1} C(x_j, j+1) of sorted tuple sub."""
    tot = 0
    for j, x in enumerate(sub):
        tot += binom_int(x, j + 1)
    return tot


def icbrt_floor(n):
    """Exact integer floor(n^{1/3}) for n >= 0 via Newton/binary search."""
    if n < 0:
        raise ValueError("icbrt_floor requires n >= 0")
    if n < 2:
        return n
    lo = 1
    hi = 1 << ((n.bit_length() + 2) // 3)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def binom_int(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    res = 1
    for i in range(1, k + 1):
        res = (res * (n - k + i)) // i
    return res


def fmt_ms(elapsed_ns):
    whole_ms = elapsed_ns // 1_000_000
    frac_us = (elapsed_ns % 1_000_000) // 1_000
    return f"{whole_ms}.{frac_us:03d} ms"


def fpow(x, exp):
    """Exact integer power of a Fraction without ast.Pow, ast.Div, or pow()."""
    fx = x if type(x) is Fraction else Fraction(x, 1)
    if exp == 0:
        return F1
    if exp < 0:
        if fx.numerator == 0:
            raise ZeroDivisionError("negative power of zero")
        fx = Fraction(fx.denominator, fx.numerator)
        exp = -exp
    return Fraction(int_pow(fx.numerator, exp), int_pow(fx.denominator, exp))


def fp_rank(mat, p):
    """Exact rank over prime field F_p via Gaussian elimination."""
    n_rows = len(mat)
    n_cols = len(mat[0]) if n_rows > 0 else 0
    A = [[x % p for x in row] for row in mat]
    rank = 0
    for col in range(n_cols):
        piv = -1
        for r in range(rank, n_rows):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv_pv = mod_inv_prime(A[rank][col], p)
        row_r = A[rank]
        for c in range(col, n_cols):
            if row_r[c]:
                row_r[c] = (row_r[c] * inv_pv) % p
        for r in range(rank + 1, n_rows):
            if A[r][col] != 0:
                fac = A[r][col]
                row_cur = A[r]
                for c in range(col, n_cols):
                    if row_r[c]:
                        row_cur[c] = (row_cur[c] - fac * row_r[c]) % p
        rank += 1
    return rank


# ---------------------------------------------------------------------------
# Exact GF(4) Arithmetic (primitive polynomial x^2 + x + 1 = 0b111)
# ---------------------------------------------------------------------------

def gf4_mul(a, b):
    res = 0
    x = a & 3
    y = b & 3
    for _ in range(2):
        if y & 1:
            res ^= x
        y >>= 1
        x <<= 1
        if x & 4:
            x ^= 0b111
    return res & 3


# ---------------------------------------------------------------------------
# Exact Cyclotomic Field Q(zeta_8): basis (1, omega, omega^2=i, omega^3),
# with omega^4 = -1, sqrt(2) = omega - omega^3
# ---------------------------------------------------------------------------

QO_ZERO = (F0, F0, F0, F0)
QO_ONE = (F1, F0, F0, F0)
QO_MONE = (FM1, F0, F0, F0)
QO_OMEGA = (F0, F1, F0, F0)
QO_I = (F0, F0, F1, F0)
QO_MI = (F0, F0, FM1, F0)
QO_OMEGA3 = (F0, F0, F0, F1)
QO_OMEGA_INV = (F0, F0, F0, FM1)
QO_SQRT2 = (F0, F1, F0, FM1)
QO_INV_SQRT2 = (F0, FHALF, F0, -FHALF)
QO_MINV_SQRT2 = (F0, -FHALF, F0, FHALF)

QO_OMEGA_POWS = (
    QO_ONE,
    QO_OMEGA,
    QO_I,
    QO_OMEGA3,
    QO_MONE,
    (F0, FM1, F0, F0),
    QO_MI,
    QO_OMEGA_INV,
)


def qo_from_frac(f):
    ff = f if type(f) is Fraction else Fraction(f, 1)
    return (ff, F0, F0, F0)


def qo_from_qsqrt2_i(a, b, c, d):
    """Construct (a + b*sqrt(2)) + i*(c + d*sqrt(2)) in Q(zeta_8).
    Recall sqrt(2) = omega - omega^3, i*sqrt(2) = omega + omega^3."""
    return (a, b + d, c, d - b)


def qo_add(x, y):
    if x == QO_ZERO:
        return y
    if y == QO_ZERO:
        return x
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def qo_sub(x, y):
    if y == QO_ZERO:
        return x
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def qo_neg(x):
    if x == QO_ZERO:
        return QO_ZERO
    return (-x[0], -x[1], -x[2], -x[3])


def qo_mul(x, y):
    if x == QO_ZERO or y == QO_ZERO:
        return QO_ZERO
    if x == QO_ONE:
        return y
    if y == QO_ONE:
        return x
    a0, a1, a2, a3 = x
    b0, b1, b2, b3 = y
    return (
        a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1,
        a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
        a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3,
        a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0,
    )


def qo_conj(x):
    return (x[0], -x[3], -x[2], -x[1])


def qo_scale_frac(x, f):
    if f == F0 or x == QO_ZERO:
        return QO_ZERO
    if f == F1:
        return x
    return (x[0] * f, x[1] * f, x[2] * f, x[3] * f)


def qo_abs2(x):
    return qo_mul(x, qo_conj(x))


def qo_inv(x):
    if x == QO_ZERO:
        raise ZeroDivisionError("qo_inv of zero")
    xc = qo_conj(x)
    r = qo_mul(x, xc)
    if r[2] != F0 or (r[1] + r[3]) != F0:
        raise RuntimeError("QO_NORM_NOT_REAL")
    r0, r1 = r[0], r[1]
    denom = r0 * r0 - Fraction(2, 1) * r1 * r1
    if denom == F0:
        raise ZeroDivisionError("qo_inv zero norm")
    r_gal = (r0, -r1, F0, r1)
    return qo_mul(xc, qo_scale_frac(r_gal, fdiv(F1, denom)))


def qo_is_real(x):
    return x[2] == F0 and (x[1] + x[3]) == F0



def qo_is_rational(x):
    return x[1] == F0 and x[2] == F0 and x[3] == F0


def qo_real_parts(x):
    if not qo_is_real(x):
        raise RuntimeError("QO_NOT_REAL")
    return (x[0], x[1])


def qsqrt2_sign(c0, c1):
    if c0 == F0 and c1 == F0:
        return 0
    if c0 >= F0 and c1 >= F0:
        return 1
    if c0 <= F0 and c1 <= F0:
        return -1
    lhs = c0 * c0
    rhs = Fraction(2, 1) * c1 * c1
    if c0 > F0:
        return 1 if lhs > rhs else (-1 if lhs < rhs else 0)
    return 1 if rhs > lhs else (-1 if rhs < lhs else 0)



def qo_real_abs(x):
    """Exact |x| in Q(sqrt(2)) embedded in Q(zeta_8) for real x in Q(zeta_8)."""
    a, b = qo_real_parts(x)
    s = qsqrt2_sign(a, b)
    return qo_neg(x) if s < 0 else x


def qo_real_cmp(x, y):
    """Exact comparison (-1, 0, +1) for real elements x, y in Q(sqrt(2)) <= Q(zeta_8)."""
    diff = qo_sub(x, y)
    a, b = qo_real_parts(diff)
    return qsqrt2_sign(a, b)


def qo_mat_mul(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    out = [[QO_ZERO] * n for _ in range(m)]
    for i in range(m):
        row_a = A[i]
        row_o = out[i]
        for t in range(k):
            a_it = row_a[t]
            if a_it == QO_ZERO:
                continue
            row_b = B[t]
            for j in range(n):
                b_tj = row_b[j]
                if b_tj != QO_ZERO:
                    row_o[j] = qo_add(row_o[j], qo_mul(a_it, b_tj))
    return out


def qo_mat_dagger(A):
    m = len(A)
    n = len(A[0])
    return [[qo_conj(A[i][j]) for i in range(m)] for j in range(n)]


def qo_mat_vec(A, v):
    m = len(A)
    n = len(v)
    out = [QO_ZERO] * m
    for i in range(m):
        acc = QO_ZERO
        row = A[i]
        for j in range(n):
            if row[j] != QO_ZERO and v[j] != QO_ZERO:
                acc = qo_add(acc, qo_mul(row[j], v[j]))
        out[i] = acc
    return out


def qo_inner(u, v):
    acc = QO_ZERO
    for a, b in zip(u, v):
        if a != QO_ZERO and b != QO_ZERO:
            acc = qo_add(acc, qo_mul(qo_conj(a), b))
    return acc


def qo_norm2(v):
    acc = QO_ZERO
    for a in v:
        if a != QO_ZERO:
            acc = qo_add(acc, qo_abs2(a))
    return acc


def qo_trace(A):
    acc = QO_ZERO
    for i in range(len(A)):
        acc = qo_add(acc, A[i][i])
    return acc


def qo_frob2(A):
    acc = QO_ZERO
    for row in A:
        for val in row:
            if val != QO_ZERO:
                acc = qo_add(acc, qo_abs2(val))
    return acc


def qo_is_unitary(U):
    n = len(U)
    prod = qo_mat_mul(qo_mat_dagger(U), U)
    for i in range(n):
        for j in range(n):
            want = QO_ONE if i == j else QO_ZERO
            if prod[i][j] != want:
                return False
    return True


def qo_is_hermitian_psd(M):
    """Exact zero-float PSD certificate for a Hermitian matrix M over Q(zeta_8)
    using pivoted LDL^dagger elimination over Q(zeta_8)."""
    n = len(M)
    for i in range(n):
        for j in range(n):
            if M[i][j] != qo_conj(M[j][i]):
                return False
    A = [list(row) for row in M]
    for k in range(n):
        # Find first positive real diagonal pivot (exact over Q(zeta_8)); reject any negative diagonal
        piv = -1
        for i in range(k, n):
            if not qo_is_real(A[i][i]):
                return False
            sgn = qo_real_cmp(A[i][i], QO_ZERO)
            if sgn < 0:
                return False
            if sgn > 0 and piv == -1:
                piv = i
        if piv == -1:
            # All remaining diagonals are 0; PSD iff all remaining off-diagonals are 0
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] != QO_ZERO:
                        return False
            return True
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for r in range(n):
                A[r][k], A[r][piv] = A[r][piv], A[r][k]
        d_inv = qo_inv(A[k][k])
        for i in range(k + 1, n):
            a_ik = A[i][k]
            if a_ik == QO_ZERO:
                continue
            fac = qo_mul(a_ik, d_inv)
            for j in range(k + 1, n):
                if A[k][j] != QO_ZERO:
                    A[i][j] = qo_sub(A[i][j], qo_mul(fac, A[k][j]))
            A[i][k] = QO_ZERO
            A[k][i] = QO_ZERO
    return True


def dm_purity_qo(rho):
    n = len(rho)
    acc = QO_ZERO
    for i in range(n):
        row_i = rho[i]
        for j in range(n):
            a = row_i[j]
            b = rho[j][i]
            if a != QO_ZERO and b != QO_ZERO:
                acc = qo_add(acc, qo_mul(a, b))
    return acc


def dm_pure_fidelity_qo(rho, pure_sv):
    n = len(pure_sv)
    acc = QO_ZERO
    for i in range(n):
        ci = qo_conj(pure_sv[i])
        if ci == QO_ZERO:
            continue
        row_i = rho[i]
        inner = QO_ZERO
        for j in range(n):
            if row_i[j] != QO_ZERO and pure_sv[j] != QO_ZERO:
                inner = qo_add(inner, qo_mul(row_i[j], pure_sv[j]))
        acc = qo_add(acc, qo_mul(ci, inner))
    return acc


def dm_exact_rank2_trace_dist_sq(rho, sigma):
    """For Hermitian traceless Delta = rho - sigma satisfying exact rank <= 2
    certificate Delta^3 == s * Delta with s = (1/2) Tr(Delta^2), returns (True, s).
    Since spectrum is {+sqrt(s), -sqrt(s), 0..0}, exact trace distance^2 == s."""
    n = len(rho)
    delta = [[qo_sub(rho[i][j], sigma[i][j]) for j in range(n)] for i in range(n)]
    if qo_trace(delta) != QO_ZERO:
        return False, QO_ZERO
    d2 = qo_mat_mul(delta, delta)
    tr_d2 = qo_trace(d2)
    s = qo_scale_frac(tr_d2, FHALF)
    d3 = qo_mat_mul(d2, delta)
    for i in range(n):
        for j in range(n):
            if d3[i][j] != qo_mul(s, delta[i][j]):
                return False, QO_ZERO
    return True, s


# ---------------------------------------------------------------------------
# Exact Cyclotomic Field Q(zeta_p) = Q[X] / (1 + X + ... + X^{p-1}) for prime p
# (used for exact zero-float quadratic 2nd-difference positive control over F_5, F_17)
# ---------------------------------------------------------------------------

def qp_zero(p):
    return (F0,) * (p - 1)


def qp_one(p):
    return (F1,) + (F0,) * (p - 2)


def qp_zeta_pow(k, p):
    r = k % p
    if r == p - 1:
        return (FM1,) * (p - 1)
    return tuple(F1 if i == r else F0 for i in range(p - 1))


def qp_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def qp_scale_frac(a, f):
    if f == F0:
        return (F0,) * len(a)
    return tuple(x * f for x in a)


def qp_mul(a, b, p):
    deg = p - 1
    tmp = [F0] * p
    for i in range(deg):
        ai = a[i]
        if ai == F0:
            continue
        for j in range(deg):
            bj = b[j]
            if bj != F0:
                tmp[(i + j) % p] += ai * bj
    last = tmp[deg]
    return tuple(tmp[k] - last for k in range(deg))


def qp_conj(a, p):
    deg = p - 1
    out = [a[0]] + [F0] * (deg - 1)
    for k in range(1, deg):
        ak = a[k]
        if ak == F0:
            continue
        # conj(zeta^k) = zeta^{p - k}
        r = p - k
        if r == deg:
            for i in range(deg):
                out[i] -= ak
        else:
            out[r] += ak
    return tuple(out)


def qp_dm_purity(rho, p):
    n = len(rho)
    acc = qp_zero(p)
    for i in range(n):
        for j in range(n):
            acc = qp_add(acc, qp_mul(rho[i][j], rho[j][i], p))
    return acc


def qp_dm_pure_fidelity(rho, pure_sv, p):
    n = len(pure_sv)
    acc = qp_zero(p)
    for i in range(n):
        ci = qp_conj(pure_sv[i], p)
        inner = qp_zero(p)
        for j in range(n):
            inner = qp_add(inner, qp_mul(rho[i][j], pure_sv[j], p))
        acc = qp_add(acc, qp_mul(ci, inner, p))
    return acc


# ===========================================================================
# MODULE 0: SOURCE-SPECIFIC AST + RECURSIVE BYTECODE (`dis`) SELF-AUDIT
# ===========================================================================

def _scan_const_no_float(c_obj):
    if type(c_obj) is float or type(c_obj) is complex:
        return 1
    if type(c_obj) is tuple or type(c_obj) is frozenset:
        return sum(_scan_const_no_float(el) for el in c_obj)
    return 0


def _is_assert_opcode(instr):
    return (
        instr.opname == "LOAD_ASSERTION_ERROR"
        or (instr.opname == "LOAD_COMMON_CONSTANT" and instr.argrepr == "AssertionError")
    )


def _is_forbidden_div_or_pow_opcode(instr):
    if instr.opname == "BINARY_OP" and instr.argrepr in ("/", "/=", "**", "**="):
        return True
    if instr.opname in (
        "BINARY_TRUE_DIVIDE",
        "INPLACE_TRUE_DIVIDE",
        "BINARY_POWER",
        "INPLACE_POWER",
    ):
        return True
    return False


def _audit_ast_tree(tree):
    counts = {
        "ast_nodes": 0,
        "bad_assert": 0,
        "bad_div": 0,
        "bad_pow": 0,
        "bad_const": 0,
        "bad_import": 0,
        "bad_call": 0,
    }
    for node in ast.walk(tree):
        counts["ast_nodes"] += 1
        if isinstance(node, ast.Assert):
            counts["bad_assert"] += 1
        elif isinstance(node, ast.Div):
            counts["bad_div"] += 1
        elif isinstance(node, ast.Pow):
            counts["bad_pow"] += 1
        elif isinstance(node, ast.Constant):
            if type(node.value) is float or type(node.value) is complex:
                counts["bad_const"] += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in ALLOWED_IMPORTS:
                    counts["bad_import"] += 1
        elif isinstance(node, ast.ImportFrom):
            mod_name = node.module or ""
            if mod_name not in ALLOWED_IMPORTS:
                counts["bad_import"] += 1
            elif mod_name == "math":
                for alias in node.names:
                    if alias.name not in ALLOWED_MATH_NAMES:
                        counts["bad_import"] += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALL_NAMES:
                counts["bad_call"] += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in (
                "pow", "float", "complex",
            ):
                counts["bad_call"] += 1
    return counts


def _audit_code_object(top_co):
    bc_code_objs = 0
    bc_instrs = 0
    bc_bad_binop = 0
    bc_bad_const = 0
    bc_bad_assert = 0
    stack = [top_co]
    while stack:
        co = stack.pop()
        bc_code_objs += 1
        for cst in co.co_consts:
            if isinstance(cst, types.CodeType):
                stack.append(cst)
            else:
                bc_bad_const += _scan_const_no_float(cst)
        for instr in dis.get_instructions(co):
            bc_instrs += 1
            if _is_forbidden_div_or_pow_opcode(instr):
                bc_bad_binop += 1
            if _is_assert_opcode(instr):
                bc_bad_assert += 1
    return {
        "bc_code_objs": bc_code_objs,
        "bc_instrs": bc_instrs,
        "bc_bad_binop": bc_bad_binop,
        "bc_bad_const": bc_bad_const,
        "bc_bad_assert": bc_bad_assert,
    }



def run_module_0_self_audit():
    """Source-specific AST + recursive dis bytecode audit at opt=0,1 + primitive checks."""
    set_section("M0_CONTRACT_AND_SELF_AUDIT")
    _bootstrap_fail_closed_guard()
    cat0 = "primitive_self_audit"

    src_path = abspath(__file__)
    with open(src_path, "rb") as fh:
        raw_bytes = fh.read()
    src_sha256 = sha256(raw_bytes).hexdigest()
    src_text = raw_bytes.decode("utf-8")
    tree = ast.parse(src_text, filename=src_path)

    ast_res = _audit_ast_tree(tree)
    check(ast_res["ast_nodes"] >= 1000, "ast_walk_nontrivial", cat0)
    check(ast_res["bad_assert"] == 0, "ast_zero_bare_assert", cat0)
    check(ast_res["bad_div"] == 0, "ast_zero_true_div", cat0)
    check(ast_res["bad_pow"] == 0, "ast_zero_pow_operator", cat0)
    check(ast_res["bad_const"] == 0, "ast_zero_float_or_complex_literal", cat0)
    check(ast_res["bad_import"] == 0, "ast_import_allowlist_clean", cat0)
    check(ast_res["bad_call"] == 0, "ast_zero_forbidden_calls_incl_pow", cat0)

    bc_code_objs = 0
    bc_instrs = 0
    bc_bad_binop = 0
    bc_bad_const = 0
    bc_bad_assert = 0
    for opt_level in (0, 1):
        top_co = compile(tree, src_path, "exec", optimize=opt_level)
        res = _audit_code_object(top_co)
        bc_code_objs += res["bc_code_objs"]
        bc_instrs += res["bc_instrs"]
        bc_bad_binop += res["bc_bad_binop"]
        bc_bad_const += res["bc_bad_const"]
        bc_bad_assert += res["bc_bad_assert"]

    check(bc_code_objs >= 20 and bc_instrs >= 1000, "bytecode_audit_nontrivial", cat0)
    check(bc_bad_binop == 0, "bytecode_zero_div_or_pow_ops", cat0)
    check(bc_bad_const == 0, "bytecode_zero_float_or_complex_consts", cat0)
    check(bc_bad_assert == 0, "bytecode_zero_assert_ops", cat0)

    ast_controls = (
        ("assert False", "bad_assert"),
        ("def _f(a, b): return a / b", "bad_div"),
        ("def _f(a, b):\n a /= b\n return a", "bad_div"),
        ("def _f(a, b): return a ** b", "bad_pow"),
        ("def _f(a, b):\n a **= b\n return a", "bad_pow"),
        ("x = 1.5", "bad_const"),
        ("z = 1j", "bad_const"),
        ("y = pow(2, 3)", "bad_call"),
        ("import random", "bad_import"),
    )
    all_ast_hit = all(
        _audit_ast_tree(ast.parse(snip, filename="<ast_ctrl>"))[key] >= 1
        for snip, key in ast_controls
    )
    check(all_ast_hit, "ast_positive_controls_all_9_trigger", cat0)

    bc_controls = (
        ("assert False", "bc_bad_assert"),
        ("def _f(a, b): return a / b", "bc_bad_binop"),
        ("def _f(a, b):\n a /= b\n return a", "bc_bad_binop"),
        ("def _f(a, b): return a ** b", "bc_bad_binop"),
        ("def _f(a, b):\n a **= b\n return a", "bc_bad_binop"),
        ("x = 1.5", "bc_bad_const"),
        ("z = 1j", "bc_bad_const"),
    )
    all_bc_hit = all(
        _audit_code_object(compile(snip, "<bc_ctrl>", "exec", optimize=0))[key] >= 1
        for snip, key in bc_controls
    )
    check(all_bc_hit, "bytecode_positive_controls_all_7_trigger", cat0)

    leg_ok = all(
        _is_forbidden_div_or_pow_opcode(types.SimpleNamespace(opname=op, argrepr=""))
        for op in ("BINARY_TRUE_DIVIDE", "INPLACE_TRUE_DIVIDE", "BINARY_POWER", "INPLACE_POWER")
    )
    check(leg_ok, "legacy_div_pow_opcode_controls_trigger", cat0)

    check(fdiv(Fraction(3, 5), Fraction(9, 10)) == Fraction(2, 3), "prim_fdiv_exact", cat0)
    check(
        int_pow(3, 6) == 729 and fpow(Fraction(2, 3), -2) == Fraction(9, 4)
        and icbrt_floor(1000) == 10 and icbrt_floor(999) == 9,
        "prim_int_pow_fpow_icbrt_exact",
        cat0,
    )
    check(qo_mul(QO_SQRT2, QO_INV_SQRT2) == QO_ONE, "prim_qo_sqrt2_exact", cat0)
    check(qo_mul(QO_OMEGA, qo_inv(QO_OMEGA)) == QO_ONE, "prim_qo_inv_omega_exact", cat0)
    check(
        qo_mul(qo_add(QO_ONE, QO_OMEGA), qo_inv(qo_add(QO_ONE, QO_OMEGA))) == QO_ONE,
        "prim_qo_inv_nontrivial_exact",
        cat0,
    )
    check(
        all((mod_inv_prime(a, p) * a) % p == 1 for p in (5, 7, 17, 31) for a in range(1, p)),
        "prim_mod_inv_f5_f7_f17_f31",
        cat0,
    )
    check(
        qo_is_hermitian_psd([[QO_ONE, QO_I], [QO_MI, QO_ONE]])
        and not qo_is_hermitian_psd([[QO_ONE, qo_from_frac(2)], [qo_from_frac(2), QO_ONE]]),
        "prim_hermitian_psd_certificate_exact",
        cat0,
    )
    check(
        all(qp_mul(qp_zeta_pow(k, p), qp_conj(qp_zeta_pow(k, p), p), p) == qp_one(p) for p in (5, 17) for k in range(p)),
        "prim_qzetap_unitarity_f5_f17_exact",
        cat0,
    )
    colex_neg_hit = True
    for bad_rk in (3, -1):
        raised = False
        try:
            colex_unrank_subset(bad_rk, 2, 3)
        except ValueError:
            raised = True
        if not raised:
            colex_neg_hit = False
    colex_pos_ok = (
        colex_unrank_subset(0, 2, 3) == (0, 1)
        and colex_unrank_subset(1, 2, 3) == (0, 2)
        and colex_unrank_subset(2, 2, 3) == (1, 2)
    )
    check(colex_neg_hit and colex_pos_ok, "prim_colex_unrank_invalid_rank_rejected", cat0)

    return {
        "source_sha256": src_sha256,
        "ast_nodes_diag": ast_res["ast_nodes"],
        "bc_code_objs_diag": bc_code_objs,
        "bc_instrs_diag": bc_instrs,
    }


# ===========================================================================
# MODULE 1 (SECTION 2): EPSILON-APPROXIMATE UNITARY CATALYST RIGIDITY &
#            CLASSICAL-BASIS / MAXIMALLY-MIXED MARGINAL / SUPERPOSITION TRICHOTOMY
# ===========================================================================

def _build_1q_stabilizer_2design():
    """Exact 6-state octahedral 1-qubit stabilizer complex projective 2-design in Q(zeta_8)."""
    inv = QO_INV_SQRT2
    return (
        (QO_ONE, QO_ZERO),
        (QO_ZERO, QO_ONE),
        (inv, inv),
        (inv, qo_neg(inv)),
        (inv, qo_mul(QO_I, inv)),
        (inv, qo_mul(QO_MI, inv)),
    )


def _build_2q_stabilizer_2design():
    """Exact 60-state 2-qubit stabilizer complex projective 2-design in Q(zeta_8).
    36 product states + 24 maximally entangled Bell-orbit states:
      (1/sqrt(2))(|0> tensor |a> + w * |1> tensor |b>) for orthogonal pairs (|a>, |b>)
      in each of the 3 MUB bases (Z, X, Y) and w in {1, i, -1, -i} -> 3 * 2 * 4 = 24 states."""
    s1 = _build_1q_stabilizer_2design()
    states = []
    # 36 product stabilizer states
    for u in s1:
        for v in s1:
            states.append((
                qo_mul(u[0], v[0]),
                qo_mul(u[0], v[1]),
                qo_mul(u[1], v[0]),
                qo_mul(u[1], v[1]),
            ))
    # 24 maximally entangled 2-qubit stabilizer states
    bases = ((s1[0], s1[1]), (s1[2], s1[3]), (s1[4], s1[5]))
    phases = (QO_ONE, QO_I, QO_MONE, QO_MI)
    inv = QO_INV_SQRT2
    for b0, b1 in bases:
        for (a_v, b_v) in ((b0, b1), (b1, b0)):
            for w in phases:
                wb = (qo_mul(w, b_v[0]), qo_mul(w, b_v[1]))
                states.append((
                    qo_mul(inv, a_v[0]),
                    qo_mul(inv, a_v[1]),
                    qo_mul(inv, wb[0]),
                    qo_mul(inv, wb[1]),
                ))
    return tuple(states)


def _verify_exact_2design(states, d_c):
    """Verify exact complex projective 2-design identity entry-by-entry in Q(zeta_8):
    (1/|D|) sum_{tau in D} (|tau><tau|)^{tensor 2} == (I + SWAP) / (d_c*(d_c + 1))."""
    m_cnt = len(states)
    dim2 = d_c * d_c
    lhs = [[QO_ZERO] * dim2 for _ in range(dim2)]
    for sv in states:
        ket2 = [qo_mul(sv[i], sv[j]) for i in range(d_c) for j in range(d_c)]
        for r in range(dim2):
            kr = ket2[r]
            if kr == QO_ZERO:
                continue
            row = lhs[r]
            for c in range(dim2):
                kc = ket2[c]
                if kc != QO_ZERO:
                    row[c] = qo_add(row[c], qo_mul(kr, qo_conj(kc)))
    inv_m = Fraction(1, m_cnt)
    target_scale = Fraction(1, d_c * (d_c + 1))
    ok = True
    for i in range(d_c):
        for j in range(d_c):
            r = i * d_c + j
            for k in range(d_c):
                for l in range(d_c):
                    c = k * d_c + l
                    got = qo_scale_frac(lhs[r][c], inv_m)
                    want_cnt = (1 if (i == k and j == l) else 0) + (1 if (i == l and j == k) else 0)
                    want = qo_from_frac(target_scale * Fraction(want_cnt, 1))
                    if got != want:
                        ok = False
    # Count state-indexed tensor-square vector coordinates (6*4 + 60*16 = 984; distinct from 272 final matrix comparisons)
    record_inner_witness(m_cnt * dim2)
    return ok


def _build_controlled_v_eps_unitary(d_c, alpha, beta):
    """Build exact 1-work-qubit + d_c-catalyst unitary U = V tensor |0><0| + I tensor (I - |0><0|)
    over Q(zeta_8), with V = [[alpha, -conj(beta)], [beta, conj(alpha)]] in SU(2).
    Basis ordering: w * d_c + c (w in {0, 1}, c in {0..d_c-1})."""
    dim = 2 * d_c
    U = [[QO_ZERO] * dim for _ in range(dim)]
    for c in range(d_c):
        if c == 0:
            U[0][0] = alpha
            U[0][d_c] = qo_neg(qo_conj(beta))
            U[d_c][0] = beta
            U[d_c][d_c] = qo_conj(alpha)
        else:
            U[c][c] = QO_ONE
            U[d_c + c][d_c + c] = QO_ONE
    return U


def _extract_kraus_A(U, d_w, d_c, x_in=0):
    """Extract Kraus operators A_a = (<a|_W tensor I_C) U (|x_in>_W tensor I_C) for a in 0..d_w-1."""
    A_list = []
    for a in range(d_w):
        Aa = [
            [U[a * d_c + r][x_in * d_c + c] for c in range(d_c)]
            for r in range(d_c)
        ]
        A_list.append(Aa)
    return A_list


def _reduced_cat_dm_from_kraus(A_list, tau_sv):
    """Compute E_C(|tau><tau|) = sum_a (A_a |tau>)(A_a |tau>)^dagger over Q(zeta_8)."""
    d_c = len(tau_sv)
    rho = [[QO_ZERO] * d_c for _ in range(d_c)]
    for Aa in A_list:
        v = qo_mat_vec(Aa, tau_sv)
        for i in range(d_c):
            vi = v[i]
            if vi == QO_ZERO:
                continue
            row = rho[i]
            for j in range(d_c):
                vj = v[j]
                if vj != QO_ZERO:
                    row[j] = qo_add(row[j], qo_mul(vi, qo_conj(vj)))
    return rho


def _kraus_pure_fidelity(A_list, tau_sv):
    """Exact <tau| E_C(|tau><tau|) |tau> = sum_a |<tau| A_a |tau>|^2 over Q(zeta_8)."""
    acc = QO_ZERO
    for Aa in A_list:
        val = qo_inner(tau_sv, qo_mat_vec(Aa, tau_sv))
        if val != QO_ZERO:
            acc = qo_add(acc, qo_abs2(val))
    return acc


def _outer_ket_bra(sv):
    n = len(sv)
    return [[qo_mul(sv[i], qo_conj(sv[j])) for j in range(n)] for i in range(n)]


def _finite_pair_probe_states(d_c):
    """Construct exact finite probe family S of size d_c*(2*d_c - 1) over Q(zeta_8):
    computational basis |j> plus pairwise (|j> + w|k>)/sqrt(2) for j < k, w in {1, i, -1, -i}."""
    states = []
    for j in range(d_c):
        sv = [QO_ZERO] * d_c
        sv[j] = QO_ONE
        states.append(tuple(sv))
    phases = (QO_ONE, QO_I, QO_MONE, QO_MI)
    for j in range(d_c):
        for k in range(j + 1, d_c):
            for w in phases:
                sv = [QO_ZERO] * d_c
                sv[j] = QO_INV_SQRT2
                sv[k] = qo_mul(w, QO_INV_SQRT2)
                states.append(tuple(sv))
    return tuple(states)


def _block_diag_unitary_from_vlist(v_list):
    """Build U = sum_{tau=0}^{d_c-1} V_tau tensor |tau><tau| on 1 work qubit + d_c catalyst."""
    d_c = len(v_list)
    dim = 2 * d_c
    U = [[QO_ZERO] * dim for _ in range(dim)]
    for t in range(d_c):
        V = v_list[t]
        U[t][t] = V[0][0]
        U[t][d_c + t] = V[0][1]
        U[d_c + t][t] = V[1][0]
        U[d_c + t][d_c + t] = V[1][1]
    return U


def run_module_1_catalyst_rigidity():
    set_section("M1_SEC2_CATALYST_RIGIDITY_AND_TRICHOTOMY")
    records = []

    # ------------------------------------------------------------------
    # 1. Certify exact 1-qubit (6-state) and 2-qubit (60-state) 2-designs in Q(zeta_8)
    # ------------------------------------------------------------------
    d2_1q = _build_1q_stabilizer_2design()
    d2_2q = _build_2q_stabilizer_2design()
    check(len(d2_1q) == 6 and _verify_exact_2design(d2_1q, 2), "sec2_thm1_exact_1q_6state_2design_in_Qzeta8")
    check(len(d2_2q) == 60 and _verify_exact_2design(d2_2q, 4), "sec2_thm1_exact_2q_60state_2design_in_Qzeta8")

    # ------------------------------------------------------------------
    # 2. Theorem 1: Quantitative All-Superposition Unitary Catalyst Rigidity
    #    Exact Q(zeta_8) 1+1, 1+2, and 1+3 qubit unitaries attaining exact
    #    D_max == eps for eps in {0, 1/64, 1/16, 1/4}!
    # ------------------------------------------------------------------
    # Exact SU(2) entries over Q(zeta_8) with |1 - alpha| = 2*eps:
    #   eps = 0    : alpha = 1,               beta = 0
    #   eps = 1/64 : alpha = (157 + 4i)/160,  beta = (-6 + 9*sqrt(2) + i*(27 + 2*sqrt(2)))/160
    #                (|alpha|^2 = 24665/25600, |beta|^2 = 935/25600, sum = 1, |1-alpha| = 1/32 = 2*eps!)
    #   eps = 1/16 : alpha = 7/8,             beta = (-2 + sqrt(2) + i*(1 + 2*sqrt(2)))/8
    #                (|alpha|^2 = 49/64, |beta|^2 = 15/64, sum = 1, |1-alpha| = 1/8 = 2*eps!)
    #   eps = 1/4  : alpha = 1/2,             beta = (sqrt(2) + i)/2
    #                (|alpha|^2 = 1/4, |beta|^2 = 3/4, sum = 1, |1-alpha| = 1/2 = 2*eps!)
    eps_specs = (
        ("0", F0, QO_ONE, QO_ZERO, F0),
        (
            "1/64",
            Fraction(1, 64),
            qo_from_qsqrt2_i(Fraction(157, 160), F0, Fraction(4, 160), F0),
            qo_from_qsqrt2_i(Fraction(-6, 160), Fraction(9, 160), Fraction(27, 160), Fraction(2, 160)),
            Fraction(3, 320),  # exact eta_max = (1 - Re(alpha))/2 = 3/320 = (3/5)*(1/64)
        ),
        (
            "1/16",
            Fraction(1, 16),
            qo_from_frac(Fraction(7, 8)),
            qo_from_qsqrt2_i(Fraction(-2, 8), Fraction(1, 8), Fraction(1, 8), Fraction(2, 8)),
            Fraction(1, 16),
        ),
        (
            "1/4",
            FQUART,
            qo_from_frac(FHALF),
            qo_from_qsqrt2_i(F0, FHALF, FHALF, F0),
            FQUART,
        ),
    )

    rigidity_table = {}
    for m_cat in (1, 2, 3):
        d_c = 1 << m_cat
        probe_states = _finite_pair_probe_states(d_c)
        # Worst-case witness state (|0> + |1>)/sqrt(2)
        w_sv = [QO_ZERO] * d_c
        w_sv[0] = QO_INV_SQRT2
        w_sv[1] = QO_INV_SQRT2
        w_sv = tuple(w_sv)
        w_proj = _outer_ket_bra(w_sv)

        for eps_lbl, eps_val, alp, bet, eta_max_want in eps_specs:
            U = _build_controlled_v_eps_unitary(d_c, alp, bet)
            unit_ok = qo_is_unitary(U)
            A_list = _extract_kraus_A(U, 2, d_c, x_in=0)

            # Mean work vector |phi_bar> = (1/d_c) Tr_C(K)
            inv_dc = Fraction(1, d_c)
            c_vec = [qo_scale_frac(qo_trace(Aa), inv_dc) for Aa in A_list]

            # Residual operators Delta_a = A_a - c_a I_C and Gram matrix G = sum_a Delta_a^dagger Delta_a
            deltas = []
            for a in range(2):
                Da = [
                    [qo_sub(A_list[a][r][c], c_vec[a] if r == c else QO_ZERO) for c in range(d_c)]
                    for r in range(d_c)
                ]
                deltas.append(Da)
            G = [[QO_ZERO] * d_c for _ in range(d_c)]
            for Da in deltas:
                DdD = qo_mat_mul(qo_mat_dagger(Da), Da)
                for r in range(d_c):
                    for c in range(d_c):
                        G[r][c] = qo_add(G[r][c], DdD[r][c])

            # 1. Exact normalized Frobenius defect = (1/d_c) Tr(G) = 1 - ||phi_bar||^2
            frob_normed = qo_scale_frac(qo_trace(G), inv_dc)
            phi_bar_norm2 = qo_norm2(c_vec)
            frob_id_ok = (frob_normed == qo_sub(QO_ONE, phi_bar_norm2))

            # 2. Exact 2-design / Schur average infidelity identity:
            #    (1/d_c)||K - |phi_bar> tensor I||_F^2 == ((d_c + 1)/d_c) * eta_bar
            #    Computed non-tautologically from explicit 2-design sums (m=1: 6 states, m=2: 60 states)
            #    and independent Weingarten trace formula (sum_a (|Tr(A_a)|^2 + Tr(A_a^dag A_a)))/(d_c(d_c+1))
            #    PLUS exhaustive 4-angle orthogonal-pair identity over ALL C(d_c, 2) pairs!
            wein_num = QO_ZERO
            for Aa in A_list:
                tr_a = qo_trace(Aa)
                wein_num = qo_add(wein_num, qo_add(qo_abs2(tr_a), qo_frob2(Aa)))
            eta_bar_wein = qo_sub(QO_ONE, qo_scale_frac(wein_num, Fraction(1, d_c * (d_c + 1))))

            if m_cat == 1:
                design = d2_1q
            elif m_cat == 2:
                design = d2_2q
            else:
                design = None

            if design is not None:
                fid_sum = QO_ZERO
                for tau in design:
                    fid_sum = qo_add(fid_sum, _kraus_pure_fidelity(A_list, tau))
                eta_bar = qo_sub(QO_ONE, qo_scale_frac(fid_sum, Fraction(1, len(design))))
                record_inner_witness(len(design))
                schur_exact = (eta_bar == eta_bar_wein) and (frob_normed == qo_scale_frac(eta_bar, Fraction(d_c + 1, d_c)))
            else:
                eta_bar = eta_bar_wein
                schur_exact = (frob_normed == qo_scale_frac(eta_bar_wein, Fraction(d_c + 1, d_c)))

            # Exhaustive 4-angle orthogonal-pair identity WITH orthogonal leakage retained:
            # sum_{w in {1,i,-1,-i}} eta(u_+(w)) ==
            #   ||phi_j - phi_k||^2 + eta(j) + eta(k) + sum_a (||P_perp A_a |j>||^2 + ||P_perp A_a |k>||^2) <= 4*eta_max!
            basis_etas = []
            for b_i in range(d_c):
                eb = tuple(QO_ONE if idx == b_i else QO_ZERO for idx in range(d_c))
                basis_etas.append(qo_sub(QO_ONE, _kraus_pure_fidelity(A_list, eb)))
            four_angle_ok = True
            for j_p in range(d_c):
                for k_p in range(j_p + 1, d_c):
                    lhs_4 = QO_ZERO
                    for w_ph in (QO_ONE, QO_I, QO_MONE, QO_MI):
                        sv_p = [QO_ZERO] * d_c
                        sv_p[j_p] = QO_INV_SQRT2
                        sv_p[k_p] = qo_mul(w_ph, QO_INV_SQRT2)
                        lhs_4 = qo_add(lhs_4, qo_sub(QO_ONE, _kraus_pure_fidelity(A_list, tuple(sv_p))))
                    phi_diff2 = QO_ZERO
                    pperp_jk = QO_ZERO
                    for Aa in A_list:
                        phi_diff2 = qo_add(phi_diff2, qo_abs2(qo_sub(Aa[j_p][j_p], Aa[k_p][k_p])))
                        for r_o in range(d_c):
                            if r_o != j_p and r_o != k_p:
                                pperp_jk = qo_add(pperp_jk, qo_add(qo_abs2(Aa[r_o][j_p]), qo_abs2(Aa[r_o][k_p])))
                    rhs_4 = qo_add(phi_diff2, qo_add(qo_add(basis_etas[j_p], basis_etas[k_p]), pperp_jk))
                    if (
                        lhs_4 != rhs_4
                        or qo_real_cmp(lhs_4, qo_from_frac(Fraction(4, 1) * eta_max_want)) > 0
                        or qo_real_cmp(
                            qo_add(phi_diff2, qo_add(basis_etas[j_p], basis_etas[k_p])),
                            qo_from_frac(Fraction(4, 1) * eta_max_want),
                        ) > 0
                    ):
                        four_angle_ok = False
            frob_ub_ok = four_angle_ok and (qo_real_cmp(frob_normed, qo_from_frac(Fraction(d_c + 1, d_c) * eps_val)) <= 0)

            # 3. Verify exact worst-case trace distance D_max == eps at (|0>+|1>)/sqrt(2)
            rho_w = _reduced_cat_dm_from_kraus(A_list, w_sv)
            rk2_ok, d2_w = dm_exact_rank2_trace_dist_sq(rho_w, w_proj)
            eta_w = qo_sub(QO_ONE, dm_pure_fidelity_qo(rho_w, w_sv))
            dmax_exact = (rk2_ok and d2_w == qo_from_frac(eps_val * eps_val) and eta_w == qo_from_frac(eta_max_want))

            # Verify ALL finite-pair probe states (6, 28, 120 states) obey 1 - F <= eta_max <= eps
            probe_ok = True
            for tau in probe_states:
                eta_t = qo_sub(QO_ONE, _kraus_pure_fidelity(A_list, tau))
                if qo_real_cmp(eta_t, qo_from_frac(eta_max_want)) > 0:
                    probe_ok = False
            record_inner_witness(len(probe_states))

            # 4. Exact operator norm ||K - |phi_bar> tensor I||_op^2 == 4*(1 - 1/d_c)^2 * eta_max
            #    Certified by eigenvector |0> AND PSD certificate (lam* I - G >= 0)!
            one_m_inv = Fraction(d_c - 1, d_c)
            lam_exact = Fraction(4, 1) * one_m_inv * one_m_inv * eta_max_want
            e0 = [QO_ONE] + [QO_ZERO] * (d_c - 1)
            Ge0 = qo_mat_vec(G, e0)
            eig_ok = (Ge0 == [qo_from_frac(lam_exact)] + [QO_ZERO] * (d_c - 1))
            M_psd = [
                [qo_sub(qo_from_frac(lam_exact) if r == c else QO_ZERO, G[r][c]) for c in range(d_c)]
                for r in range(d_c)
            ]
            op_exact_ok = eig_ok and qo_is_hermitian_psd(M_psd)

            # Improved finite-d_C & asymptotically sharp universal operator-norm upper bound:
            # ||Delta||_op^2 <= c_d * eta_max <= c_d * eps < 4 * eps for all eps > 0 (with c_d * eta_max < 4 * eta_max when eta_max > 0; == 0 at eps == 0!)
            ub_factor = F1 + Fraction(3, 1) * one_m_inv * one_m_inv
            sharp_ub_val = ub_factor * eta_max_want
            sharp_eps_ub = ub_factor * eps_val
            M_ub_psd = [
                [qo_sub(qo_from_frac(sharp_ub_val) if r == c else QO_ZERO, G[r][c]) for c in range(d_c)]
                for r in range(d_c)
            ]
            op_ub_ok = (
                qo_is_hermitian_psd(M_ub_psd)
                and lam_exact <= sharp_ub_val
                and sharp_ub_val <= sharp_eps_ub
                and (
                    (eps_val == F0 and lam_exact == F0 and sharp_ub_val == F0)
                    or (
                        eps_val > F0
                        and sharp_eps_ub < Fraction(4, 1) * eps_val
                        and (eta_max_want == F0 or sharp_ub_val < Fraction(4, 1) * eta_max_want)
                    )
                )
            )
            # Normalized unit-vector |psi_0> = |phi_bar>/||phi_bar|| Frobenius bound:
            # Writing c := 2*(d_c+1)/d_c <= 3 and r := ||phi_bar||, whenever 2 - c*eps >= 0 we check the exact
            # dimension-dependent inequality 2*(1 - r) <= c*eps, which is equivalent to (2 - c*eps)^2 <= 4*r^2
            # (verified below without square roots; implied by 2*(1 - r) <= 2*(1 - r^2) <= c*eps).
            norm_psi0_ub_rhs = Fraction(2 * (d_c + 1), d_c) * eps_val
            lhs_sq = (Fraction(2, 1) - norm_psi0_ub_rhs) * (Fraction(2, 1) - norm_psi0_ub_rhs)
            norm_psi0_ok = (
                (Fraction(2, 1) - norm_psi0_ub_rhs >= F0)
                and qo_real_cmp(qo_scale_frac(phi_bar_norm2, Fraction(4, 1)), qo_from_frac(lhs_sq)) >= 0
            )
            # Asymptotic sharpness check (d_w >= 2): for eps > 0, exact op_norm^2 / eta_max == 4*(1 - 1/d_c)^2 -> 4 (matches UB 1+3(1-1/d_c)^2 -> 4!)
            tight_ok = True if eps_val == F0 else (fdiv(lam_exact, eta_max_want) == Fraction(4, 1) * one_m_inv * one_m_inv)

            # 5. Multi-input Gram defect identity I_W - V_bar^dagger V_bar == [(1/d_c) Tr_C(Delta_x^dagger Delta_y)]
            A_list_1 = _extract_kraus_A(U, 2, d_c, x_in=1)
            c_vec_1 = [qo_scale_frac(qo_trace(Aa), inv_dc) for Aa in A_list_1]
            deltas_1 = [
                [
                    [qo_sub(A_list_1[a][r][c], c_vec_1[a] if r == c else QO_ZERO) for c in range(d_c)]
                    for r in range(d_c)
                ]
                for a in range(2)
            ]
            V_bar = [[c_vec[0], c_vec_1[0]], [c_vec[1], c_vec_1[1]]]
            VtV = qo_mat_mul(qo_mat_dagger(V_bar), V_bar)
            gram_id_ok = True
            all_ds = (deltas, deltas_1)
            for ix in range(2):
                for iy in range(2):
                    tr_xy = QO_ZERO
                    for a in range(2):
                        tr_xy = qo_add(tr_xy, qo_trace(qo_mat_mul(qo_mat_dagger(all_ds[ix][a]), all_ds[iy][a])))
                    lhs_xy = qo_sub(QO_ONE if ix == iy else QO_ZERO, VtV[ix][iy])
                    rhs_xy = qo_scale_frac(tr_xy, inv_dc)
                    if lhs_xy != rhs_xy:
                        gram_id_ok = False
            # At eps == 0, recover exact exact universal-catalyst tensor factorization U == V_bar tensor I_C!
            if eps_val == F0:
                if frob_normed != QO_ZERO or lam_exact != F0 or not qo_is_unitary(V_bar):
                    gram_id_ok = False

            check(
                unit_ok and frob_id_ok and schur_exact and frob_ub_ok
                and dmax_exact and probe_ok and op_exact_ok and op_ub_ok
                and norm_psi0_ok and tight_ok and gram_id_ok,
                f"sec2_thm1_rigidity_1plus{m_cat}q_eps_{eps_lbl.replace('/', '_')}",
            )
            rigidity_table[f"1+{m_cat}q_e{eps_lbl}"] = (str(lam_exact), str(frob_normed[0]))

    # ------------------------------------------------------------------
    # 3. Non-Block-Diagonal Entangling Perturbation Control (off-diagonal catalyst leakage!)
    #    U_ent = exp-like real orthogonal 4x4 on 1+1 qubits mixing |0,0> <-> |1,1> by (15/17, 8/17)
    # ------------------------------------------------------------------
    c_p, s_p = qo_from_frac(Fraction(15, 17)), qo_from_frac(Fraction(8, 17))
    U_ent = [
        [c_p, QO_ZERO, QO_ZERO, qo_neg(s_p)],
        [QO_ZERO, QO_ONE, QO_ZERO, QO_ZERO],
        [QO_ZERO, QO_ZERO, QO_ONE, QO_ZERO],
        [s_p, QO_ZERO, QO_ZERO, c_p],
    ]
    check(qo_is_unitary(U_ent), "sec2_thm1_nonblock_entangling_1plus1q_unitary")
    A_ent = _extract_kraus_A(U_ent, 2, 2, x_in=0)
    # Here A_0 = diag(15/17, 1), A_1 = [[0,0],[8/17, 0]] (genuinely non-diagonal off-diag transition |0>->|1>!)
    c_ent = [qo_scale_frac(qo_trace(Aa), FHALF) for Aa in A_ent]
    G_ent = [[QO_ZERO, QO_ZERO], [QO_ZERO, QO_ZERO]]
    for a in range(2):
        Da = [[qo_sub(A_ent[a][r][c], c_ent[a] if r == c else QO_ZERO) for c in range(2)] for r in range(2)]
        DdD = qo_mat_mul(qo_mat_dagger(Da), Da)
        for r in range(2):
            for c in range(2):
                G_ent[r][c] = qo_add(G_ent[r][c], DdD[r][c])
    frob_ent = qo_scale_frac(qo_trace(G_ent), FHALF)
    fid_ent_sum = QO_ZERO
    eta_ent_max = QO_ZERO
    for tau in d2_1q:
        rho_t = _reduced_cat_dm_from_kraus(A_ent, tau)
        eta_t = qo_sub(QO_ONE, dm_pure_fidelity_qo(rho_t, tau))
        fid_ent_sum = qo_add(fid_ent_sum, dm_pure_fidelity_qo(rho_t, tau))
        if qo_real_cmp(eta_t, eta_ent_max) > 0:
            eta_ent_max = eta_t
    eta_ent_bar = qo_sub(QO_ONE, qo_scale_frac(fid_ent_sum, Fraction(1, 6)))
    # Analytically, for any unit |tau> = (tau_0, tau_1)^T with p = |tau_0|^2 in [0, 1],
    # eta(tau) = (4/289)*p + (60/289)*p^2 is strictly increasing on [0, 1] and globally maximized at p = 1 (64/289).
    # Sharp universal bound at d_c = 2: (1 + 3*(1/2)^2) * eta_max = (7/4) * eta_max = 112/289 >= 65/289 = lam_max(G_ent)!
    bound_ent = qo_scale_frac(eta_ent_max, Fraction(7, 4))
    M_ent_psd = [
        [qo_sub(bound_ent if r == c else QO_ZERO, G_ent[r][c]) for c in range(2)]
        for r in range(2)
    ]
    check(
        A_ent[1][1][0] == s_p
        and frob_ent == qo_scale_frac(eta_ent_bar, Fraction(3, 2))
        and eta_ent_max == qo_from_frac(Fraction(64, 289))
        and G_ent[0][0] == qo_from_frac(Fraction(65, 289))
        and G_ent[1][1] == qo_from_frac(Fraction(1, 289))
        and G_ent[0][1] == QO_ZERO
        and qo_is_hermitian_psd(M_ent_psd),
        "sec2_thm1_nonblock_offdiag_leakage_schur_and_sharp_7_4_opnorm_ub_exact",
    )

    # boundary controls:
    # (a) U = I on 1+1q under positive tolerance eps = 1/64 has eta_max == 0, Delta == 0:
    #     0 <= c_2 * eta_max == 0 <= c_2 * eps == 7/256 < 4 * eps == 1/16!
    # (b) U = I_W tensor Z_C on 1+1q under eps = 1 has phi_bar == 0 (undefined normalized |psi_0>)!
    U_id4 = [[QO_ONE if r == c else QO_ZERO for c in range(4)] for r in range(4)]
    A_id4 = _extract_kraus_A(U_id4, 2, 2, x_in=0)
    eta_id_max = QO_ZERO
    for tau in d2_1q:
        et_i = qo_sub(QO_ONE, _kraus_pure_fidelity(A_id4, tau))
        if qo_real_cmp(et_i, eta_id_max) > 0:
            eta_id_max = et_i
    eps_pos_id = Fraction(1, 64)
    c2_fac = Fraction(7, 4)
    U_iz = [
        [QO_ONE, QO_ZERO, QO_ZERO, QO_ZERO],
        [QO_ZERO, QO_MONE, QO_ZERO, QO_ZERO],
        [QO_ZERO, QO_ZERO, QO_ONE, QO_ZERO],
        [QO_ZERO, QO_ZERO, QO_ZERO, QO_MONE],
    ]
    A_iz = _extract_kraus_A(U_iz, 2, 2, x_in=0)
    phi_bar_iz = tuple(qo_scale_frac(qo_trace(Aa), FHALF) for Aa in A_iz)
    check(
        eta_id_max == QO_ZERO
        and F0 <= c2_fac * F0 <= c2_fac * eps_pos_id < Fraction(4, 1) * eps_pos_id
        and qo_is_unitary(U_iz)
        and phi_bar_iz == (QO_ZERO, QO_ZERO),
        "sec2_thm1_boundary_controls_zero_infidelity_pos_eps_and_zero_mean_IZ",
    )

    # (c) Multi-input hypothesis control: U_ctrlZ = |0><0|_W tensor I_C + |1><1|_W tensor Z_C
    #     restores EVERY pure catalyst with exact eta = 0 on clean input |0>_W, yet fails global
    #     unitary tensor factorization U != V_bar tensor I_C (Gram defect I_W - V_bar^dag V_bar = diag(0, 1))!
    U_ctrlz = [
        [QO_ONE, QO_ZERO, QO_ZERO, QO_ZERO],
        [QO_ZERO, QO_ONE, QO_ZERO, QO_ZERO],
        [QO_ZERO, QO_ZERO, QO_ONE, QO_ZERO],
        [QO_ZERO, QO_ZERO, QO_ZERO, QO_MONE],
    ]
    A_cz0 = _extract_kraus_A(U_ctrlz, 2, 2, x_in=0)
    A_cz1 = _extract_kraus_A(U_ctrlz, 2, 2, x_in=1)
    cz0_exact = all(_kraus_pure_fidelity(A_cz0, tau) == QO_ONE for tau in d2_1q)
    vbar_cz = [
        [qo_scale_frac(qo_trace(A_cz0[0]), FHALF), qo_scale_frac(qo_trace(A_cz1[0]), FHALF)],
        [qo_scale_frac(qo_trace(A_cz0[1]), FHALF), qo_scale_frac(qo_trace(A_cz1[1]), FHALF)],
    ]
    vbar_cz_vtv = qo_mat_mul(qo_mat_dagger(vbar_cz), vbar_cz)
    check(
        qo_is_unitary(U_ctrlz)
        and cz0_exact
        and vbar_cz_vtv == [[QO_ONE, QO_ZERO], [QO_ZERO, QO_ZERO]]
        and not qo_is_unitary(vbar_cz),
        "sec2_thm1_multi_input_hypothesis_control_ctrlZ_clean_exact_not_factorized",
    )

    # (d) Complex-amplitude Hermiticity regression for Theorem 1(5) block density matrix:
    #     At tau = (1, i) / sqrt(2), upper-right entry is alpha * tau_0 * tau_perp^dagger = (-i/2) * alpha,
    #     NOT the double-conjugated (+i/2) * alpha! Checked at both alpha = 1 (eps = 0) and complex eps = 1/64.
    tau_cplx = (QO_INV_SQRT2, qo_mul(QO_I, QO_INV_SQRT2))
    tau_cplx_proj = _outer_ket_bra(tau_cplx)
    cplx_herm_ok = True
    for eps_c, alp_c, bet_c in (
        (F0, QO_ONE, QO_ZERO),
        (
            Fraction(1, 64),
            qo_from_qsqrt2_i(Fraction(157, 160), F0, Fraction(4, 160), F0),
            qo_from_qsqrt2_i(Fraction(-6, 160), Fraction(9, 160), Fraction(27, 160), Fraction(2, 160)),
        ),
    ):
        U_c = _build_controlled_v_eps_unitary(2, alp_c, bet_c)
        A_c = _extract_kraus_A(U_c, 2, 2, x_in=0)
        rho_c = _reduced_cat_dm_from_kraus(A_c, tau_cplx)
        want_01 = qo_mul(alp_c, qo_mul(tau_cplx[0], qo_conj(tau_cplx[1])))
        wrong_01 = qo_mul(alp_c, qo_mul(tau_cplx[0], tau_cplx[1]))
        rk2_c, d2_c = dm_exact_rank2_trace_dist_sq(rho_c, tau_cplx_proj)
        if (
            rho_c[0][1] != want_01
            or rho_c[0][1] == wrong_01
            or rho_c[1][0] != qo_conj(rho_c[0][1])
            or not rk2_c
            or d2_c != qo_from_frac(eps_c * eps_c)
        ):
            cplx_herm_ok = False
    check(cplx_herm_ok, "sec2_thm1_complex_tau_1_i_hermiticity_and_dagger_regression")

    # (e) Corollary 1(2) exact 3-eigenvalue non-antipodal negative controls:
    #     Convex hull of eigenvalues contains 0 -> D_max = sqrt(eta_max) = 1, while max_{j,k} |lam_j - lam_k| < 2!
    #     Control 1 (Q(zeta_3), exact): D_C = diag(1, w_3, w_3^2), uniform p = (1/3, 1/3, 1/3) -> <tau|D|tau> = 0,
    #       eta_max = D_max = 1, (2*D_max)^2 = 4 > 3 = max |lam_j - lam_k|^2 strictly!
    #     Control 2 (Q(zeta_8), exact): D_C = diag(1, zeta_8^3, zeta_8^5), convex weights
    #       p_0 = sqrt(2) - 1, p_1 = p_2 = 1 - sqrt(2)/2 -> sum p_j lam_j = 0, while max |lam_j - lam_k|^2 = 2 + sqrt(2) < 4!
    z3_eigs = (qp_zeta_pow(0, 3), qp_zeta_pow(1, 3), qp_zeta_pow(2, 3))
    z3_mean = qp_scale_frac(qp_add(qp_add(z3_eigs[0], z3_eigs[1]), z3_eigs[2]), Fraction(1, 3))
    z3_chords_ok = True
    for i_e in range(3):
        for j_e in range(i_e + 1, 3):
            diff_e = qp_add(z3_eigs[i_e], qp_scale_frac(z3_eigs[j_e], FM1))
            abs2_e = qp_mul(diff_e, qp_conj(diff_e, 3), 3)
            if abs2_e != qp_scale_frac(qp_one(3), Fraction(3, 1)):
                z3_chords_ok = False
    z8_eigs = (QO_ONE, QO_OMEGA3, QO_OMEGA_POWS[5])
    p0_z8 = qo_from_qsqrt2_i(FM1, F1, F0, F0)            # sqrt(2) - 1 > 0
    p1_z8 = qo_from_qsqrt2_i(F1, Fraction(-1, 2), F0, F0)  # 1 - sqrt(2)/2 > 0
    z8_psum = qo_add(p0_z8, qo_add(p1_z8, p1_z8))
    z8_mean = qo_add(
        qo_mul(p0_z8, z8_eigs[0]),
        qo_add(qo_mul(p1_z8, z8_eigs[1]), qo_mul(p1_z8, z8_eigs[2])),
    )
    z8_max_chord2 = QO_ZERO
    for i_e in range(3):
        for j_e in range(i_e + 1, 3):
            c2 = qo_abs2(qo_sub(z8_eigs[i_e], z8_eigs[j_e]))
            if qo_real_cmp(c2, z8_max_chord2) > 0:
                z8_max_chord2 = c2
    want_z8_chord2 = qo_from_qsqrt2_i(Fraction(2, 1), F1, F0, F0)  # 2 + sqrt(2) < 4
    record_inner_witness(6)
    check(
        z3_mean == qp_zero(3) and z3_chords_ok
        and qo_real_cmp(p0_z8, QO_ZERO) > 0 and qo_real_cmp(p1_z8, QO_ZERO) > 0
        and z8_psum == QO_ONE and z8_mean == QO_ZERO
        and z8_max_chord2 == want_z8_chord2
        and qo_real_cmp(z8_max_chord2, qo_from_frac(Fraction(4, 1))) < 0,
        "sec2_cor1_3eig_convex_hull_origin_strict_chord_lt_2Dmax_controls",
    )

    # ------------------------------------------------------------------
    # 4. Theorem 2: Classical-Basis vs. Maximally-Mixed Marginal vs. Superposition Trichotomy
    #    on 1+2 and 1+3 qubit non-factorizable circuits in Q(zeta_8)!
    # ------------------------------------------------------------------
    # V_magic = H T H = (1/2) [[1+w, 1-w], [1-w, 1+w]]
    p_pw = qo_scale_frac(qo_add(QO_ONE, QO_OMEGA), FHALF)
    p_mw = qo_scale_frac(qo_sub(QO_ONE, QO_OMEGA), FHALF)
    V_I = [[QO_ONE, QO_ZERO], [QO_ZERO, QO_ONE]]
    V_HTH = [[p_pw, p_mw], [p_mw, p_pw]]
    V_X = [[QO_ZERO, QO_ONE], [QO_ONE, QO_ZERO]]
    V_MI = [[QO_MONE, QO_ZERO], [QO_ZERO, QO_MONE]]
    check(
        qo_is_unitary(V_HTH) and qo_is_unitary(V_X) and qo_is_unitary(V_MI),
        "sec2_thm2_1q_gate_templates_unitary",
    )

    # Verify exact stabilizer Renyi-2 magic of HTH|0>: 2^{-M_2} == 3/4 (vs 1 for |0>)!
    psi_hth = (p_pw, p_mw)
    pauli_mats = (
        V_I,
        V_X,
        [[QO_ZERO, QO_MI], [QO_I, QO_ZERO]],
        [[QO_ONE, QO_ZERO], [QO_ZERO, QO_MONE]],
    )
    m2_inv_sum = QO_ZERO
    for P in pauli_mats:
        ex = qo_inner(psi_hth, qo_mat_vec(P, psi_hth))
        ex2 = qo_abs2(ex)
        m2_inv_sum = qo_add(m2_inv_sum, qo_mul(ex2, ex2))
    m2_inv_hth = qo_scale_frac(m2_inv_sum, FHALF)
    check(m2_inv_hth == qo_from_frac(Fraction(3, 4)), "sec2_thm2_hth_state_exact_renyi2_magic_3_4")

    # 3 regimes x 2 widths (1+2 and 1+3 qubits)
    trichotomy_summary = {}
    regime_specs = (
        (
            "clifford_vs_T_magic",
            V_HTH,
            qo_from_qsqrt2_i(Fraction(6, 8), Fraction(1, 8), F0, F0),   # purity = (6 + sqrt(2))/8
            qo_from_qsqrt2_i(Fraction(3, 4), Fraction(1, 8), F0, F0),   # fid = 3/4 + sqrt(2)/8
            qo_from_qsqrt2_i(Fraction(2, 16), Fraction(-1, 16), F0, F0),  # D^2 = (2 - sqrt(2))/16
        ),
        (
            "bitflip_X",
            V_X,
            qo_from_frac(FHALF),
            qo_from_frac(FHALF),
            qo_from_frac(FQUART),  # D = 1/2
        ),
        (
            "pure_phase_kickback",
            V_MI,
            QO_ONE,
            QO_ZERO,
            QO_ONE,  # D = 1 (orthogonal destruction!)
        ),
    )

    for m_cat in (2, 3):
        d_c = 1 << m_cat
        # |+^m> over Q(zeta_8): amplitude (1/2) for m=2, (1/(2*sqrt(2))) for m=3
        amp_plus = qo_from_frac(FHALF) if m_cat == 2 else qo_scale_frac(QO_INV_SQRT2, FHALF)
        plus_sv = tuple([amp_plus] * d_c)
        plus_proj = _outer_ket_bra(plus_sv)
        inv_dc = Fraction(1, d_c)

        for r_name, V_alt, want_pur, want_fid, want_d2 in regime_specs:
            # f(tau) = popcount(tau) mod 2 (balanced on {0,1}^m)
            v_list = [V_alt if (t.bit_count() & 1) else V_I for t in range(d_c)]
            U_bd = _block_diag_unitary_from_vlist(v_list)
            A_bd = _extract_kraus_A(U_bd, 2, d_c, x_in=0)

            # (i) Computational-basis catalysts: EXACT D = 0 on ALL 2^m basis states!
            basis_exact = True
            for t in range(d_c):
                et = tuple(QO_ONE if j == t else QO_ZERO for j in range(d_c))
                rho_t = _reduced_cat_dm_from_kraus(A_bd, et)
                if rho_t != _outer_ket_bra(et):
                    basis_exact = False

            # (ii) Maximally mixed catalyst marginal rho_C = I / 2^m:
            #      E_C(I / d_c) = (1/d_c) sum_a A_a A_a^dagger == I / d_c (EXACT D = 0!)
            rho_mix_out = [[QO_ZERO] * d_c for _ in range(d_c)]
            for Aa in A_bd:
                AAd = qo_mat_mul(Aa, qo_mat_dagger(Aa))
                for r in range(d_c):
                    for c in range(d_c):
                        rho_mix_out[r][c] = qo_add(rho_mix_out[r][c], qo_scale_frac(AAd[r][c], inv_dc))
            mixed_marg_exact = all(
                rho_mix_out[r][c] == (qo_from_frac(inv_dc) if r == c else QO_ZERO)
                for r in range(d_c) for c in range(d_c)
            )
            # Also compute uncontrolled work-channel output rho_W = (1/d_c) sum_t V_t |0><0| V_t^dagger
            rho_w_mix = [[QO_ZERO, QO_ZERO], [QO_ZERO, QO_ZERO]]
            for t in range(d_c):
                wt = (v_list[t][0][0], v_list[t][1][0])
                for r in range(2):
                    for c in range(2):
                        rho_w_mix[r][c] = qo_add(
                            rho_w_mix[r][c],
                            qo_scale_frac(qo_mul(wt[r], qo_conj(wt[c])), inv_dc),
                        )
            w_pur_mix = dm_purity_qo(rho_w_mix)

            # (iii) Superposed catalyst |+^m>: exact trace-distance blowup!
            rho_plus = _reduced_cat_dm_from_kraus(A_bd, plus_sv)
            pur_plus = dm_purity_qo(rho_plus)
            fid_plus = dm_pure_fidelity_qo(rho_plus, plus_sv)
            rk2_p, d2_plus = dm_exact_rank2_trace_dist_sq(rho_plus, plus_proj)

            check(
                qo_is_unitary(U_bd) and basis_exact and mixed_marg_exact
                and rk2_p and pur_plus == want_pur and fid_plus == want_fid and d2_plus == want_d2
                and w_pur_mix == want_pur,
                f"sec2_thm2_trichotomy_1plus{m_cat}q_{r_name}",
            )
            trichotomy_summary[f"1+{m_cat}q_{r_name}"] = (
                str(d2_plus[0]), str(d2_plus[1]), str(pur_plus[0]), str(pur_plus[1])
            )
        record_inner_witness(3 * (d_c + 2))

    records.append(f"RIG:{rigidity_table}|TRICH:{trichotomy_summary}")
    return {
        "rigidity_1to3q_eps_table": rigidity_table,
        "nonblock_entangling_eta_max": "64/289",
        "hth_renyi2_magic_inv": "3/4",
        "trichotomy_summary": trichotomy_summary,
        "digest": sha256("|".join(records).encode("utf-8")).hexdigest()[:16],
    }


# ===========================================================================
# MODULE 2 (SECTION 3): COHERENT LIFTING AUDIT OF CATALYTIC DFT (arXiv:2610.24377)
#            4-POINT (F_5 & Z[i]/9) AND 8-POINT (F_17 & Z[zeta_8]/17)
# ===========================================================================

def _bit_reverse_perm(vec):
    n = len(vec)
    bits = n.bit_length() - 1
    out = [None] * n
    for i in range(n):
        rev = 0
        tmp = i
        for _ in range(bits):
            rev = (rev << 1) | (tmp & 1)
            tmp >>= 1
        out[rev] = vec[i]
    return out


def _fft_fp_inplace(vec, omega, p):
    """Exact in-place reversible radix-2 Cooley-Tukey FFT over F_p (N power of 2)."""
    n = len(vec)
    a = _bit_reverse_perm([x % p for x in vec])
    length = 2
    while length <= n:
        half = length // 2
        step_exp = n // length
        w_step = mod_pow(omega, step_exp, p)
        for base in range(0, n, length):
            w = 1
            for j in range(half):
                u = a[base + j]
                v = (a[base + j + half] * w) % p
                a[base + j] = (u + v) % p
                a[base + j + half] = (u - v) % p
                w = (w * w_step) % p
        length <<= 1
    return a


def _ifft_fp_inplace(vec, omega, p):
    """Exact inverse Cooley-Tukey FFT over F_p (bijective inverse of _fft_fp_inplace)."""
    n = len(vec)
    omega_inv = mod_inv_prime(omega, p)
    n_inv = mod_inv_prime(n, p)
    res = _fft_fp_inplace(vec, omega_inv, p)
    return [(x * n_inv) % p for x in res]


def _direct_dft_fp(vec, omega, p):
    n = len(vec)
    out = []
    for k in range(n):
        acc = 0
        for j in range(n):
            acc = (acc + vec[j] * mod_pow(omega, (k * j) % n, p)) % p
        out.append(acc)
    return out


# Exact modular cyclotomic ring Z[zeta_8] / M*Z[zeta_8] (4-tuples mod odd M)
def _z8m_add(a, b, M):
    return ((a[0] + b[0]) % M, (a[1] + b[1]) % M, (a[2] + b[2]) % M, (a[3] + b[3]) % M)


def _z8m_sub(a, b, M):
    return ((a[0] - b[0]) % M, (a[1] - b[1]) % M, (a[2] - b[2]) % M, (a[3] - b[3]) % M)


def _z8m_mul_omega_pow(a, k, M):
    """Multiply a in Z[zeta_8]/M by omega^k (k mod 8)."""
    k &= 7
    a0, a1, a2, a3 = a
    if k == 0:
        return a
    if k == 1:
        return ((-a3) % M, a0, a1, a2)
    if k == 2:
        return ((-a2) % M, (-a3) % M, a0, a1)
    if k == 3:
        return ((-a1) % M, (-a2) % M, (-a3) % M, a0)
    if k == 4:
        return ((-a0) % M, (-a1) % M, (-a2) % M, (-a3) % M)
    if k == 5:
        return (a3, (-a0) % M, (-a1) % M, (-a2) % M)
    if k == 6:
        return (a2, a3, (-a0) % M, (-a1) % M)
    return (a1, a2, a3, (-a0) % M)


def _fft_z8m_inplace(vec, M, omega_step_unit):
    """Exact in-place reversible radix-2 Cooley-Tukey FFT over Z[zeta_8] / M*Z[zeta_8]
    (M odd, so N = 4 or 8 is invertible mod M). omega_step_unit = 2 for N=4 (i=omega^2), 1 for N=8 (omega)."""
    n = len(vec)
    a = _bit_reverse_perm(list(vec))
    length = 2
    while length <= n:
        half = length // 2
        exp_step = (omega_step_unit * (n // length)) & 7
        for base in range(0, n, length):
            e_cur = 0
            for j in range(half):
                u = a[base + j]
                v = _z8m_mul_omega_pow(a[base + j + half], e_cur, M)
                a[base + j] = _z8m_add(u, v, M)
                a[base + j + half] = _z8m_sub(u, v, M)
                e_cur = (e_cur + exp_step) & 7
        length <<= 1
    return a


def _ifft_z8m_inplace(vec, M, omega_step_unit):
    n = len(vec)
    # Find modular inverse of n mod M (M odd, n power of 2 -> gcd(n, M) == 1)
    n_inv = 1
    for cand in range(1, M):
        if (cand * n) % M == 1:
            n_inv = cand
            break
    inv_step = (-omega_step_unit) & 7
    res = _fft_z8m_inplace(vec, M, inv_step)
    return [tuple((c * n_inv) % M for c in el) for el in res]


def _catalytic_dft_fp_circuit(x_vec, y_vec, tau_vec, omega, p, uncompute_mask=True):
    """Reversible masked-accumulator catalytic DFT over F_p:
      1. Y <- Y - T
      2. T <- F_N( F_N^{-1}(T) + X )   [= T + F_N(X), using ONLY in-place butterflies on T]
      3. Y <- Y + T                    [= Y_orig + F_N(X)]
      4. T <- F_N( F_N^{-1}(T) - X )   [= T_orig, if uncompute_mask is True]"""
    n = len(x_vec)
    Y = [(y_vec[i] - tau_vec[i]) % p for i in range(n)]
    T_inv = _ifft_fp_inplace(tau_vec, omega, p)
    T_add = [(T_inv[i] + x_vec[i]) % p for i in range(n)]
    T_mid = _fft_fp_inplace(T_add, omega, p)
    Y = [(Y[i] + T_mid[i]) % p for i in range(n)]
    if uncompute_mask:
        T_inv2 = _ifft_fp_inplace(T_mid, omega, p)
        T_sub = [(T_inv2[i] - x_vec[i]) % p for i in range(n)]
        T_fin = _fft_fp_inplace(T_sub, omega, p)
    else:
        T_fin = T_mid
    return tuple(Y), tuple(T_fin)


def _catalytic_dft_z8m_circuit(x_bits, y_vec, tau_vec, M, omega_step_unit):
    """Reversible masked-accumulator catalytic DFT over Z[zeta_8] / M*Z[zeta_8]."""
    n = len(x_bits)
    x_z8 = [(b % M, 0, 0, 0) for b in x_bits]
    Y = [_z8m_sub(y_vec[i], tau_vec[i], M) for i in range(n)]
    T_inv = _ifft_z8m_inplace(tau_vec, M, omega_step_unit)
    T_add = [_z8m_add(T_inv[i], x_z8[i], M) for i in range(n)]
    T_mid = _fft_z8m_inplace(T_add, M, omega_step_unit)
    Y = [_z8m_add(Y[i], T_mid[i], M) for i in range(n)]
    T_inv2 = _ifft_z8m_inplace(T_mid, M, omega_step_unit)
    T_sub = [_z8m_sub(T_inv2[i], x_z8[i], M) for i in range(n)]
    T_fin = _fft_z8m_inplace(T_sub, M, omega_step_unit)
    return tuple(Y), tuple(T_fin)


def _reduced_cat_dm_from_branch_dict(branch_map, cat_to_idx, n_cat):
    """Trace out non-catalyst keys in branch_map: key = (work_tuple, cat_tuple) -> amp."""
    by_work = {}
    for (wk, ck), amp in branch_map.items():
        if amp != QO_ZERO:
            by_work.setdefault(wk, {})[cat_to_idx[ck]] = amp
    rho = [[QO_ZERO] * n_cat for _ in range(n_cat)]
    for cmap in by_work.values():
        for c1, a1 in cmap.items():
            for c2, a2 in cmap.items():
                rho[c1][c2] = qo_add(rho[c1][c2], qo_mul(a1, qo_conj(a2)))
    return rho


def run_module_2_coherent_catalytic_dft():
    set_section("M2_SEC3_COHERENT_CATALYTIC_DFT")
    records = []

    # ------------------------------------------------------------------
    # 1. Principal Root Hypotheses, Counterexample (F_5 x F_5, w=(2,1)),
    #    & Full Exhaustive Butterfly Bijectivity on ALL 16 (N=4) & ALL 256 (N=8) Inputs
    # ------------------------------------------------------------------
    # Principal N-th root of unity check: omega^{N/2} == -1 guarantees sum_{j=0}^{N-1} omega^{r*j} == 0 for 1 <= r < N!
    princ_f5_ok = (mod_pow(2, 4, 5) == 1 and mod_pow(2, 2, 5) == 4 and all(sum(mod_pow(2, (r * j) % 4, 5) for j in range(4)) % 5 == 0 for r in range(1, 4)))
    princ_f17_ok = (mod_pow(2, 8, 17) == 1 and mod_pow(2, 4, 17) == 16 and all(sum(mod_pow(2, (r * j) % 8, 17) for j in range(8)) % 17 == 0 for r in range(1, 8)))
    # negative control: R = F_5 x F_5, w = (2, 1) has invertible 2=(2,2), order 4,
    # YET w^2 = (4, 1) != (4, 4) = -1 -> NOT principal, and 4-point DFT kills nonzero v = ((0,1),(0,4),(0,0),(0,0))!
    w_bad_pows = tuple((mod_pow(2, k, 5), 1) for k in range(4))
    v_ker = ((0, 1), (0, 4), (0, 0), (0, 0))
    dft_bad = tuple(
        (
            sum(v_ker[j][0] * w_bad_pows[(k * j) & 3][0] for j in range(4)) % 5,
            sum(v_ker[j][1] * w_bad_pows[(k * j) & 3][1] for j in range(4)) % 5,
        )
        for k in range(4)
    )
    check(
        princ_f5_ok and princ_f17_ok
        and w_bad_pows[2] == (4, 1) and w_bad_pows[2] != (4, 4)
        and dft_bad == ((0, 0), (0, 0), (0, 0), (0, 0)),
        "sec3_cdft_principal_roots_f5_f17_and_f5xf5_nonprincipal_singular_negctrl",
    )

    # Exhaustive check over ALL 16 binary vectors (N=4) and ALL 256 binary vectors (N=8) on BOTH field & cyclotomic rings!
    f5_bij_ok = True
    z8_4_ok = True
    n4_f5_tested = 0
    n4_z8m9_tested = 0
    for mask in range(16):
        xb = tuple((mask >> j) & 1 for j in range(4))
        fx = _fft_fp_inplace(xb, 2, 5)
        n4_f5_tested += 1
        if fx != _direct_dft_fp(xb, 2, 5) or tuple(_ifft_fp_inplace(fx, 2, 5)) != xb:
            f5_bij_ok = False
        xz = [(b, 0, 0, 0) for b in xb]
        fz = _fft_z8m_inplace(xz, 9, 2)
        n4_z8m9_tested += 1
        if _ifft_z8m_inplace(fz, 9, 2) != xz:
            z8_4_ok = False
        for k in range(4):
            exact_qo = QO_ZERO
            for j in range(4):
                if xb[j]:
                    exact_qo = qo_add(exact_qo, QO_OMEGA_POWS[(2 * k * j) & 7])
            want_z8 = tuple(int(c.numerator) % 9 for c in exact_qo)
            if fz[k] != want_z8:
                z8_4_ok = False
    record_inner_witness(n4_f5_tested + n4_z8m9_tested)
    check(
        f5_bij_ok and z8_4_ok and n4_f5_tested == 16 and n4_z8m9_tested == 16,
        "sec3_cdft_n4_butterfly_f5_and_z8mod9_match_exact_Qzeta8_dft_all16",
    )

    f17_bij_ok = True
    z8_8_ok = True
    n8_f17_tested = 0
    n8_z8m17_tested = 0
    for mask in range(256):
        xb = tuple((mask >> j) & 1 for j in range(8))
        fx = _fft_fp_inplace(xb, 2, 17)
        n8_f17_tested += 1
        if fx != _direct_dft_fp(xb, 2, 17) or tuple(_ifft_fp_inplace(fx, 2, 17)) != xb:
            f17_bij_ok = False
        xz = [(b, 0, 0, 0) for b in xb]
        fz = _fft_z8m_inplace(xz, 17, 1)
        n8_z8m17_tested += 1
        if _ifft_z8m_inplace(fz, 17, 1) != xz:
            z8_8_ok = False
        for k in range(8):
            exact_qo = QO_ZERO
            for j in range(8):
                if xb[j]:
                    exact_qo = qo_add(exact_qo, QO_OMEGA_POWS[(k * j) & 7])
            want_z8 = tuple(int(c.numerator) % 17 for c in exact_qo)
            if fz[k] != want_z8:
                z8_8_ok = False
    record_inner_witness(n8_f17_tested + n8_z8m17_tested)
    check(
        f17_bij_ok and z8_8_ok and n8_f17_tested == 256 and n8_z8m17_tested == 256,
        "sec3_cdft_n8_butterfly_f17_all256_and_z8mod17_all256_match_exact_Qzeta8_dft",
    )

    # ------------------------------------------------------------------
    # 2. Theorems 3 and 4: Live 16-Branch Coherent Lifting & 3-Tier
    #    Phase-Kickback / Entanglement Kill-Test on BOTH N=4 (F_5) and N=8 (F_17)
    # ------------------------------------------------------------------
    alpha_sv = (
        qo_scale_frac(QO_ONE, FHALF),
        qo_scale_frac(QO_OMEGA, FHALF),
        qo_scale_frac(QO_I, FHALF),
        qo_scale_frac(QO_OMEGA3, FHALF),
    )
    beta_sv = (
        qo_scale_frac(QO_ONE, FHALF),
        qo_scale_frac(QO_OMEGA, FHALF),
        qo_scale_frac(QO_MONE, FHALF),
        qo_scale_frac(QO_MI, FHALF),
    )

    dft_audit = {}
    for N_pt, p_mod, w_root, in_vecs, cat_vecs in (
        (
            4, 5, 2,
            ((0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0), (1, 2, 3, 4)),
            ((0, 0, 0, 0), (1, 2, 3, 4), (4, 1, 0, 3), (2, 4, 1, 1)),
        ),
        (
            8, 17, 2,
            (
                (0, 0, 0, 0, 0, 0, 0, 0),
                (1, 0, 0, 0, 0, 0, 0, 0),
                (1, 1, 0, 1, 0, 0, 1, 0),
                (3, 1, 4, 1, 5, 9, 2, 6),
            ),
            (
                (0, 0, 0, 0, 0, 0, 0, 0),
                (1, 3, 5, 7, 9, 11, 13, 15),
                (16, 2, 8, 4, 12, 6, 14, 10),
                (5, 0, 13, 2, 7, 16, 1, 8),
            ),
        ),
    ):
        y0 = (0,) * N_pt
        true_dfts = tuple(tuple(_direct_dft_fp(xv, w_root, p_mod)) for xv in in_vecs)

        # (A) Theorem 3: Clean-output unmasked readout + nonlinear phase oracle + uncompute
        st_mid = {}
        st_kick = {}
        stream_ok = True
        for ix, xv in enumerate(in_vecs):
            for ic, tv in enumerate(cat_vecs):
                amp = qo_mul(alpha_sv[ix], beta_sv[ic])
                Y_out, T_out = _catalytic_dft_fp_circuit(xv, y0, tv, w_root, p_mod, uncompute_mask=True)
                if Y_out != true_dfts[ix] or T_out != tv:
                    stream_ok = False
                st_mid[((ix, Y_out), T_out)] = qo_add(st_mid.get(((ix, Y_out), T_out), QO_ZERO), amp)

                # Single-coordinate O(log N)-clean streaming check on k = 0 and k = N-1
                for k_sel in (0, N_pt - 1):
                    yk = (-tv[k_sel]) % p_mod
                    t_m = _fft_fp_inplace([(_ifft_fp_inplace(tv, w_root, p_mod)[j] + xv[j]) % p_mod for j in range(N_pt)], w_root, p_mod)
                    yk = (yk + t_m[k_sel]) % p_mod
                    t_r = _fft_fp_inplace([(_ifft_fp_inplace(t_m, w_root, p_mod)[j] - xv[j]) % p_mod for j in range(N_pt)], w_root, p_mod)
                    if yk != true_dfts[ix][k_sel] or tuple(t_r) != tv:
                        stream_ok = False

                # Genuine nonlinear output-register phase oracle (-1)^{1[Y_out[0] == 0]} + uncompute
                ph = -1 if Y_out[0] == 0 else 1
                amp_p = qo_neg(amp) if ph < 0 else amp
                # Uncompute Y_out via -xv
                Y_un, T_un = _catalytic_dft_fp_circuit(
                    tuple((-v) % p_mod for v in xv), Y_out, T_out, w_root, p_mod, uncompute_mask=True
                )
                st_kick[((ix, Y_un), T_un)] = qo_add(st_kick.get(((ix, Y_un), T_un), QO_ZERO), amp_p)

        cat_idx = {tv: ic for ic, tv in enumerate(cat_vecs)}
        rho_c_mid = _reduced_cat_dm_from_branch_dict(st_mid, cat_idx, 4)
        fid_mid = dm_pure_fidelity_qo(rho_c_mid, beta_sv)
        pur_mid = dm_purity_qo(rho_c_mid)
        kick_ok = all(
            st_kick.get(((ix, y0), cat_vecs[ic]), QO_ZERO)
            == qo_mul(qo_neg(alpha_sv[ix]) if true_dfts[ix][0] == 0 else alpha_sv[ix], beta_sv[ic])
            for ix in range(4) for ic in range(4)
        ) and len(st_kick) == 16

        # (B) Failure Mode A: Omitted Mask Uncomputation -> T stays shifted by F_N(x)
        st_leak_a = {}
        all_cats_a = list(cat_vecs)
        cat_idx_a = dict(cat_idx)
        for ix, xv in enumerate(in_vecs):
            for ic, tv in enumerate(cat_vecs):
                amp = qo_mul(alpha_sv[ix], beta_sv[ic])
                Y_out, T_sh = _catalytic_dft_fp_circuit(xv, y0, tv, w_root, p_mod, uncompute_mask=False)
                if T_sh not in cat_idx_a:
                    cat_idx_a[T_sh] = len(all_cats_a)
                    all_cats_a.append(T_sh)
                st_leak_a[((ix, Y_out), T_sh)] = qo_add(st_leak_a.get(((ix, Y_out), T_sh), QO_ZERO), amp)
        rho_leak_a = _reduced_cat_dm_from_branch_dict(st_leak_a, cat_idx_a, len(all_cats_a))
        beta_ext = tuple(list(beta_sv) + [QO_ZERO] * (len(all_cats_a) - 4))
        fid_leak_a = dm_pure_fidelity_qo(rho_leak_a, beta_ext)
        pur_leak_a = dm_purity_qo(rho_leak_a)

        # (C) Tier-3 nonlinear indicator phase (-1)^{1[t_0 == 0]} on T + F_N(x) over the selected
        #     4 x 4 Cartesian support (0 in A), tested both uncompensated and single-difference compensated.
        #     Tier-2 exact additive-character conjugation over Z_8 is verified separately below.
        st_b2_uncomp = {}
        st_b2_presub = {}
        for ix, xv in enumerate(in_vecs):
            for ic, tv in enumerate(cat_vecs):
                amp = qo_mul(alpha_sv[ix], beta_sv[ic])
                # Step 2: T_mid = tv + F_N(xv)
                T_inv = _ifft_fp_inplace(tv, w_root, p_mod)
                T_mid = tuple(_fft_fp_inplace([(T_inv[j] + xv[j]) % p_mod for j in range(N_pt)], w_root, p_mod))
                # Nonlinear indicator phase theta(t) = pi * 1[t[0] == 0]
                ph_mid = -1 if T_mid[0] == 0 else 1
                ph_pre = -1 if tv[0] == 0 else 1
                # Step 4 uncomputes T_mid back to tv
                T_fin = tuple(_fft_fp_inplace([(_ifft_fp_inplace(T_mid, w_root, p_mod)[j] - xv[j]) % p_mod for j in range(N_pt)], w_root, p_mod))
                if T_fin != tv:
                    stream_ok = False
                a_un = qo_neg(amp) if ph_mid < 0 else amp
                a_ps = qo_neg(amp) if (ph_mid * ph_pre) < 0 else amp
                st_b2_uncomp[((ix,), T_fin)] = qo_add(st_b2_uncomp.get(((ix,), T_fin), QO_ZERO), a_un)
                st_b2_presub[((ix,), T_fin)] = qo_add(st_b2_presub.get(((ix,), T_fin), QO_ZERO), a_ps)

        rho_b2_un = _reduced_cat_dm_from_branch_dict(st_b2_uncomp, cat_idx, 4)
        rho_b2_ps = _reduced_cat_dm_from_branch_dict(st_b2_presub, cat_idx, 4)
        pur_b2_un = dm_purity_qo(rho_b2_un)
        fid_b2_un = dm_pure_fidelity_qo(rho_b2_un, beta_sv)
        pur_b2_ps = dm_purity_qo(rho_b2_ps)
        fid_b2_ps = dm_pure_fidelity_qo(rho_b2_ps, beta_sv)

        # Verify exact Tier-1 purity formula Tr(rho_T^2) = sum_{a,a'} p_a p_{a'} |<psi_T|S_{a'-a}|psi_T>|^2!
        # Since p_a = |alpha_a|^2 = 1/4 for all 4 inputs and beta_sv has 4 basis catalysts in cat_vecs:
        tier1_formula_pur = QO_ZERO
        for ix1 in range(4):
            p_a1 = qo_abs2(alpha_sv[ix1])
            for ix2 in range(4):
                p_a2 = qo_abs2(alpha_sv[ix2])
                da = tuple((true_dfts[ix2][j] - true_dfts[ix1][j]) % p_mod for j in range(N_pt))
                ov = QO_ZERO
                for ic1, tv1 in enumerate(cat_vecs):
                    tv1_sh = tuple((tv1[j] + da[j]) % p_mod for j in range(N_pt))
                    ic2 = cat_idx.get(tv1_sh)
                    if ic2 is not None:
                        ov = qo_add(ov, qo_mul(qo_conj(beta_sv[ic2]), beta_sv[ic1]))
                tier1_formula_pur = qo_add(
                    tier1_formula_pur,
                    qo_mul(qo_mul(p_a1, p_a2), qo_abs2(ov)),
                )

        record_inner_witness(16 * 4)
        # Golden exact fraction pins for Leak-A (Tier 1) and selected 4x4 Cartesian support Tier 3!
        if N_pt == 4:
            want_la_f, want_la_p = qo_from_frac(Fraction(1, 4)), qo_from_frac(Fraction(33, 128))
            want_b2_f, want_b2_p = qo_from_frac(Fraction(9, 16)), qo_from_frac(Fraction(15, 32))
        else:
            want_la_f, want_la_p = qo_from_frac(Fraction(1, 4)), qo_from_frac(Fraction(1, 4))
            want_b2_f, want_b2_p = qo_from_frac(Fraction(3, 8)), qo_from_frac(Fraction(1, 2))
        check(
            stream_ok and fid_mid == QO_ONE and pur_mid == QO_ONE and kick_ok
            and fid_leak_a == want_la_f and pur_leak_a == want_la_p
            and tier1_formula_pur == pur_leak_a
            and qo_real_cmp(pur_b2_un, QO_ONE) < 0 and qo_real_cmp(fid_b2_un, QO_ONE) < 0
            and fid_b2_ps == want_b2_f and pur_b2_ps == want_b2_p,
            f"sec3_cdft_coherent_cdft_n{N_pt}_f{p_mod}_clean_fid1_vs_pinned_leakA_and_tier3_4x4_support",
        )
        # ------------------------------------------------------------------
        # Mandatory Quadratic Second-Difference Positive Control!
        # U_quad2 = P_2^{-2} (S_{+x} P_2 S_{-x})(S_{-x} P_2 S_{+x}) with P_2|t> = zeta_p^{t_0^2}|t>
        # yields |x>|t> -> zeta_p^{2 * F_N(x)_0^2} |x>|t> with ZERO clean output register!
        # ------------------------------------------------------------------
        quad_id_ok = all(
            ((t + a) * (t + a) + (t - a) * (t - a) - 2 * t * t - 2 * a * a) % p_mod == 0
            for t in range(p_mod) for a in range(p_mod)
        )
        record_inner_witness(p_mod * p_mod)
        # Live 16-branch coherent execution in EXACT Q(zeta_p) using literal Cooley-Tukey shifts!
        zp_zero = qp_zero(p_mod)
        zp_one = qp_one(p_mod)
        alp_qp = tuple(qp_scale_frac(qp_zeta_pow(k, p_mod), FHALF) for k in range(4))
        bet_qp = tuple(qp_scale_frac(qp_zeta_pow((2 * k) % p_mod, p_mod), FHALF) for k in range(4))
        st_quad = {}
        quad_restore_ok = True
        for ix, xv in enumerate(in_vecs):
            for ic, tv in enumerate(cat_vecs):
                amp_q = qp_mul(alp_qp[ix], bet_qp[ic], p_mod)
                # Step 1-3: S_{+x}, P_2, S_{-x} -> phase (t_0 + a)^2, T restored to tv
                t_plus = tuple(_fft_fp_inplace([(_ifft_fp_inplace(tv, w_root, p_mod)[j] + xv[j]) % p_mod for j in range(N_pt)], w_root, p_mod))
                exp_1 = (t_plus[0] * t_plus[0]) % p_mod
                t_res1 = tuple(_fft_fp_inplace([(_ifft_fp_inplace(t_plus, w_root, p_mod)[j] - xv[j]) % p_mod for j in range(N_pt)], w_root, p_mod))
                # Step 4-6: S_{-x}, P_2, S_{+x} -> phase +(t_0 - a)^2, T restored to tv
                t_minus = tuple(_fft_fp_inplace([(_ifft_fp_inplace(t_res1, w_root, p_mod)[j] - xv[j]) % p_mod for j in range(N_pt)], w_root, p_mod))
                exp_2 = (t_minus[0] * t_minus[0]) % p_mod
                t_res2 = tuple(_fft_fp_inplace([(_ifft_fp_inplace(t_minus, w_root, p_mod)[j] + xv[j]) % p_mod for j in range(N_pt)], w_root, p_mod))
                # Step 7: P_2^{-2} on tv -> phase -2 * t_0^2
                exp_tot = (exp_1 + exp_2 - 2 * t_res2[0] * t_res2[0]) % p_mod
                if t_res1 != tv or t_res2 != tv or exp_tot != (2 * true_dfts[ix][0] * true_dfts[ix][0]) % p_mod:
                    quad_restore_ok = False
                amp_out = qp_mul(amp_q, qp_zeta_pow(exp_tot, p_mod), p_mod)
                st_quad[(ix, ic)] = amp_out
        # Trace out work ix to build exact 4x4 catalyst density matrix in Q(zeta_p)
        rho_quad = [[zp_zero] * 4 for _ in range(4)]
        for ix in range(4):
            for c1 in range(4):
                for c2 in range(4):
                    rho_quad[c1][c2] = qp_add(rho_quad[c1][c2], qp_mul(st_quad[(ix, c1)], qp_conj(st_quad[(ix, c2)], p_mod), p_mod))
        # Independently pin exact golden nonlinear phase tuples before checking coherent amplitudes!
        want_qph = (0, 2, 3, 0) if N_pt == 4 else (0, 2, 15, 1)
        quad_phases = tuple((2 * true_dfts[ix][0] * true_dfts[ix][0]) % p_mod for ix in range(4))
        quad_amp_exact = all(
            st_quad[(ix, ic)] == qp_mul(qp_mul(alp_qp[ix], qp_zeta_pow(want_qph[ix], p_mod), p_mod), bet_qp[ic], p_mod)
            for ix in range(4) for ic in range(4)
        )
        record_inner_witness(16)
        check(
            quad_id_ok and quad_restore_ok and quad_phases == want_qph and quad_amp_exact
            and qp_dm_purity(rho_quad, p_mod) == zp_one
            and qp_dm_pure_fidelity(rho_quad, bet_qp, p_mod) == zp_one,
            f"sec3_cdft_posctrl_quadratic_2nd_diff_n{N_pt}_f{p_mod}_zero_clean_fid1_pur1",
        )
        dft_audit[f"n{N_pt}_f{p_mod}"] = {
            "clean_fid": "1",
            "leakA_fid": str(fid_leak_a[0]),
            "leakA_pur": str(pur_leak_a[0]),
            "tier3_single_diff_fid": str(fid_b2_ps[0]),
            "tier3_single_diff_pur": str(pur_b2_ps[0]),
            "quad2_posctrl_phases": quad_phases,
            "quad2_fid_pur": ("1", "1"),
        }

    # Tier-1 Exact Negative Controls (Theorem 4(1)):
    # Omitting Step 4 on distinct Fourier outputs F_4(0,0,0,0) = (0,0,0,0) != (1,1,1,1) = F_4(1,0,0,0)
    # over F_5^4 leaves the catalyst UNENTANGLED (purity == 1, fidelity == 1) when |psi_T> is:
    #   (i) translation-invariant uniform state |u_H> over the shift subgroup H = {c*(1,1,1,1) mod 5}, or
    #   (ii) nontrivial translation eigenstate |chi_1> proportional to sum_c zeta_5^c |c*(1,1,1,1)>,
    #        where S_{(1,1,1,1)}|chi_1> = zeta_5^{-1}|chi_1> imparts a work phase while keeping purity == 1!
    t1_in = ((0, 0, 0, 0), (1, 0, 0, 0))
    t1_subgrp = tuple((c, c, c, c) for c in range(5))
    t1_sub_idx = {v: i for i, v in enumerate(t1_subgrp)}
    t1_y0 = (0, 0, 0, 0)
    z5_zero = qp_zero(5)
    z5_one = qp_one(5)
    t1_negctrl_ok = True
    for eig_k in (0, 1):
        # Unnormalized state amplitudes zeta_5^{eig_k * c} (squared norm 5), uniform work amplitudes 1 (sq norm 2),
        # so density matrix scale is 1 / (2 * 5) = 1/10 in exact Q(zeta_5) with zero square roots!
        st_t1 = {}
        for ix, xv in enumerate(t1_in):
            for ic, tv in enumerate(t1_subgrp):
                Y_o, T_sh = _catalytic_dft_fp_circuit(xv, t1_y0, tv, 2, 5, uncompute_mask=False)
                if T_sh not in t1_sub_idx:
                    t1_negctrl_ok = False
                amp = qp_zeta_pow((eig_k * ic) % 5, 5)
                key = ((ix, Y_o), t1_sub_idx[T_sh])
                st_t1[key] = qp_add(st_t1.get(key, z5_zero), amp)
        by_work = {}
        for (wk, c_i), amp in st_t1.items():
            by_work.setdefault(wk, {})[c_i] = amp
        rho_t1 = [[z5_zero] * 5 for _ in range(5)]
        for cmap in by_work.values():
            for c1, a1 in cmap.items():
                for c2, a2 in cmap.items():
                    rho_t1[c1][c2] = qp_add(
                        rho_t1[c1][c2],
                        qp_scale_frac(qp_mul(a1, qp_conj(a2, 5), 5), Fraction(1, 10)),
                    )
        # Pure normalized fidelity <psi|rho|psi> = (1/5) sum_{i,j} conj(v_i) rho_{i,j} v_j
        v_raw = tuple(qp_zeta_pow((eig_k * c) % 5, 5) for c in range(5))
        fid_t1 = qp_scale_frac(qp_dm_pure_fidelity(rho_t1, v_raw, 5), Fraction(1, 5))
        pur_t1 = qp_dm_purity(rho_t1, 5)
        if pur_t1 != z5_one or fid_t1 != z5_one:
            t1_negctrl_ok = False
    record_inner_witness(20)
    check(
        t1_negctrl_ok,
        "sec3_thm4_tier1_translation_invariant_and_eigenstate_zero_entanglement_negctrls",
    )

    # Tier-1 Exact Disjoint-Coset Regression (Theorem 4(1), separating purity=1 from fidelity=1):
    # On G = F_5^4 with H = {(c,c,c,c) : c in F_5} and uniform |u_H>, choose legitimate invertible F_4
    # outputs a = (1,0,0,0) = F_4(4,4,4,4) and a' = (2,1,1,1) = F_4(0,4,4,4).
    # Then a' - a = (1,1,1,1) in H => A - A <= H (purity == 1, zero entanglement),
    # yet a not in H => (a + H) cap H = empty => S_a|u_H> = S_{a'}|u_H> = |u_{a+H}> orthogonal to |u_H>,
    # giving exact fidelity == 0 (trace distance D = sqrt(1 - F) = 1)!
    dc_in = ((4, 4, 4, 4), (0, 4, 4, 4))
    dc_coset = tuple(((1 + c) % 5, c, c, c) for c in range(5))
    dc_basis = t1_subgrp + dc_coset
    dc_idx = {v: i for i, v in enumerate(dc_basis)}
    dc_ok = len(dc_idx) == 10
    st_dc = {}
    dc_outputs = []
    for ix, xv in enumerate(dc_in):
        y_seen = None
        for tv in t1_subgrp:
            Y_o, T_sh = _catalytic_dft_fp_circuit(xv, t1_y0, tv, 2, 5, uncompute_mask=False)
            if y_seen is None:
                y_seen = Y_o
            if T_sh not in dc_idx or dc_idx[T_sh] < 5:
                dc_ok = False
            key = ((ix, Y_o), dc_idx[T_sh])
            st_dc[key] = qp_add(st_dc.get(key, z5_zero), z5_one)
        dc_outputs.append(y_seen)
    if dc_outputs != [(1, 0, 0, 0), (2, 1, 1, 1)]:
        dc_ok = False
    by_work_dc = {}
    for (wk, c_i), amp in st_dc.items():
        by_work_dc.setdefault(wk, {})[c_i] = amp
    rho_dc = [[z5_zero] * 10 for _ in range(10)]
    for cmap in by_work_dc.values():
        for c1, a1 in cmap.items():
            for c2, a2 in cmap.items():
                rho_dc[c1][c2] = qp_add(
                    rho_dc[c1][c2],
                    qp_scale_frac(qp_mul(a1, qp_conj(a2, 5), 5), Fraction(1, 10)),
                )
    v_uH_10 = tuple(z5_one if i < 5 else z5_zero for i in range(10))
    pur_dc = qp_dm_purity(rho_dc, 5)
    fid_dc = qp_scale_frac(qp_dm_pure_fidelity(rho_dc, v_uH_10, 5), Fraction(1, 5))
    # Cross-check exact closed-form purity and restoration fidelity formulas over {a, a'}:
    # |<u_H|S_{b'-b}|u_H>|^2 = 1 for all b,b' in A (since b'-b in H), while |<u_H|S_b|u_H>|^2 = 0 (since b not in H).
    dc_formula_pur = Fraction(0)
    dc_formula_fid = Fraction(0)
    h_set = set(t1_subgrp)
    for b in dc_outputs:
        ov_b = sum(1 for h in t1_subgrp if tuple((h[j] + b[j]) % 5 for j in range(4)) in h_set)
        ov_b_sq = Fraction(ov_b * ov_b, 25)
        dc_formula_fid = dc_formula_fid + Fraction(1, 2) * ov_b_sq
        for bp in dc_outputs:
            diff_bb = tuple((bp[j] - b[j]) % 5 for j in range(4))
            ov_d = sum(1 for h in t1_subgrp if tuple((h[j] + diff_bb[j]) % 5 for j in range(4)) in h_set)
            dc_formula_pur = dc_formula_pur + Fraction(1, 4) * Fraction(ov_d * ov_d, 25)
    if (
        pur_dc != z5_one
        or fid_dc != z5_zero
        or dc_formula_pur != Fraction(1)
        or dc_formula_fid != Fraction(0)
    ):
        dc_ok = False
    record_inner_witness(10)
    check(
        dc_ok,
        "sec3_thm4_tier1_disjoint_coset_purity_one_fidelity_zero_regression",
    )

    # ------------------------------------------------------------------
    # 3. Exact Coherent Complex Z[zeta_8]/9 and Z[zeta_8]/17 Catalytic DFTs (with independent output checks)
    #    + Tier-2 Additive-Character Conjugation & Tier-3 Rank-1 Criterion
    # ------------------------------------------------------------------
    # Coherent complex Z[zeta_8]/9 N=4 catalytic DFT with independent exact Q(zeta_8) output verification
    z8_in = ((0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1))
    z8_expected_y = []
    for xb in z8_in:
        row_y = []
        for k in range(4):
            exact_qo = QO_ZERO
            for j in range(4):
                if xb[j]:
                    exact_qo = qo_add(exact_qo, QO_OMEGA_POWS[(2 * k * j) & 7])
            row_y.append(tuple(int(c.numerator) % 9 for c in exact_qo))
        z8_expected_y.append(tuple(row_y))
    z8_cats = (
        ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
        ((1, 2, 3, 4), (5, 6, 7, 8), (2, 0, 1, 3), (4, 4, 1, 0)),
        ((8, 7, 6, 5), (4, 3, 2, 1), (0, 5, 2, 7), (3, 1, 6, 2)),
        ((3, 0, 4, 1), (2, 8, 5, 0), (7, 1, 3, 6), (0, 2, 8, 4)),
    )
    z8_y0 = ((0, 0, 0, 0),) * 4
    z8_cat_idx = {c: i for i, c in enumerate(z8_cats)}
    st_z8 = {}
    z8_clean_ok = True
    for ix, xb in enumerate(z8_in):
        for ic, tc in enumerate(z8_cats):
            amp = qo_mul(alpha_sv[ix], beta_sv[ic])
            Y_z, T_z = _catalytic_dft_z8m_circuit(xb, z8_y0, tc, 9, 2)
            if T_z != tc or Y_z != z8_expected_y[ix]:
                z8_clean_ok = False
            st_z8[((ix, Y_z), T_z)] = qo_add(st_z8.get(((ix, Y_z), T_z), QO_ZERO), amp)
    rho_z8 = _reduced_cat_dm_from_branch_dict(st_z8, z8_cat_idx, 4)
    check(
        z8_clean_ok and dm_pure_fidelity_qo(rho_z8, beta_sv) == QO_ONE and dm_purity_qo(rho_z8) == QO_ONE,
        "sec3_thm3_coherent_complex_z8mod9_n4_cdft_output_exact_fid1_pur1",
    )

    # 4-branch coherent complex Z[zeta_8]/17 N=8 catalytic DFT with independent exact Q(zeta_8) output verification
    z8_8_in = ((0, 0, 0, 0, 0, 0, 0, 0), (1, 0, 1, 0, 1, 1, 0, 1))
    z8_8_expected_y = []
    for xb in z8_8_in:
        row_y = []
        for k in range(8):
            exact_qo = QO_ZERO
            for j in range(8):
                if xb[j]:
                    exact_qo = qo_add(exact_qo, QO_OMEGA_POWS[(k * j) & 7])
            row_y.append(tuple(int(c.numerator) % 17 for c in exact_qo))
        z8_8_expected_y.append(tuple(row_y))
    z8_8_cats = (
        tuple((0, 0, 0, 0) for _ in range(8)),
        tuple(((j * 3 + 1) % 17, (j * 5 + 2) % 17, (j * 7 + 3) % 17, (j * 2 + 4) % 17) for j in range(8)),
    )
    z8_8_y0 = tuple((0, 0, 0, 0) for _ in range(8))
    z8_8_beta = (QO_INV_SQRT2, qo_mul(QO_OMEGA, QO_INV_SQRT2))
    st_z8_8 = {}
    z8_8_clean_ok = True
    for ix, xb in enumerate(z8_8_in):
        for ic, tc in enumerate(z8_8_cats):
            amp = qo_mul(QO_INV_SQRT2, z8_8_beta[ic])
            Y_z8, T_z8 = _catalytic_dft_z8m_circuit(xb, z8_8_y0, tc, 17, 1)
            if T_z8 != tc or Y_z8 != z8_8_expected_y[ix]:
                z8_8_clean_ok = False
            st_z8_8[((ix, Y_z8), T_z8)] = qo_add(st_z8_8.get(((ix, Y_z8), T_z8), QO_ZERO), amp)
    rho_z8_8 = _reduced_cat_dm_from_branch_dict(st_z8_8, {z8_8_cats[0]: 0, z8_8_cats[1]: 1}, 2)
    check(
        z8_8_clean_ok and dm_pure_fidelity_qo(rho_z8_8, z8_8_beta) == QO_ONE and dm_purity_qo(rho_z8_8) == QO_ONE,
        "sec3_thm3_coherent_complex_z8mod17_n8_cdft_output_exact_fid1_pur1",
    )

    # Tier-2 additive-character conjugation: additive-character shift on Z_8 (note 2 is non-unit in Z_8, so this tests additive shifts directly):
    # Right-to-left compensated operator is S_{-a} P_theta S_a P_theta^{-1} |t> = chi(a) |t>
    # (explicitly verified at chi(t) = zeta_8^t, a = 1, t = 0 -> zeta_8^{+1}, while reversed P_theta^{-1} S_a P_theta S_{-a} gives zeta_8^{-1}!).
    # Explicit 4-step operator-order verification on (t = 0, a = 1):
    t_op = 0
    a_op = 1
    # S_{-a} P_theta S_a P_theta^{-1} applied right-to-left to |t_op>:
    ph_right_order = qo_mul(QO_OMEGA_POWS[(-t_op) & 7], QO_OMEGA_POWS[(t_op + a_op) & 7])
    t_after_right = ((t_op + a_op) - a_op) & 7
    # Reversed P_theta^{-1} S_a P_theta S_{-a} applied right-to-left to |t_op>:
    ph_wrong_order = qo_mul(QO_OMEGA_POWS[(t_op - a_op) & 7], QO_OMEGA_POWS[(-t_op) & 7])
    check(
        t_after_right == 0 and ph_right_order == QO_OMEGA and ph_wrong_order == QO_OMEGA_INV,
        "sec3_thm4_tier2_operator_order_Smina_P_Sa_Pinv_gives_plus_zeta8",
    )

    lin_cats = (0, 2, 4, 6)  # 4 catalyst values mod 8
    lin_xs = (0, 1, 2, 3)    # additive shift a in Z_8
    lin_idx = {c: i for i, c in enumerate(lin_cats)}
    st_lin_uncomp = {}
    st_lin_comp = {}
    for ix, fx0 in enumerate(lin_xs):
        for ic, t0 in enumerate(lin_cats):
            amp = qo_mul(alpha_sv[ix], beta_sv[ic])
            t_mid = (t0 + fx0) & 7
            # Uncompensated S_{-a} P_theta S_a: phase omega^{t0 + fx0} = omega^{t0} * omega^{fx0}
            a_un = qo_mul(amp, QO_OMEGA_POWS[t_mid])
            # Compensated S_{-a} P_theta S_a P_theta^{-1}: phase omega^{-t0} * omega^{t0 + fx0} = omega^{+fx0}
            a_co = qo_mul(amp, QO_OMEGA_POWS[(t_mid - t0) & 7])
            st_lin_uncomp[((ix,), t0)] = qo_add(st_lin_uncomp.get(((ix,), t0), QO_ZERO), a_un)
            st_lin_comp[((ix,), t0)] = qo_add(st_lin_comp.get(((ix,), t0), QO_ZERO), a_co)
    rho_lin_un = _reduced_cat_dm_from_branch_dict(st_lin_uncomp, lin_idx, 4)
    rho_lin_co = _reduced_cat_dm_from_branch_dict(st_lin_comp, lin_idx, 4)
    rk2_lin, d2_lin_un = dm_exact_rank2_trace_dist_sq(rho_lin_un, _outer_ket_bra(beta_sv))
    mixed_marg_lin_invis = all(qo_abs2(QO_OMEGA_POWS[t0]) == QO_ONE for t0 in lin_cats)
    comp_target_ok = all(
        st_lin_comp.get(((ix,), lin_cats[ic]), QO_ZERO)
        == qo_mul(qo_mul(alpha_sv[ix], QO_OMEGA_POWS[lin_xs[ix]]), beta_sv[ic])
        for ix in range(4) for ic in range(4)
    )
    check(
        rk2_lin and d2_lin_un == QO_ONE and mixed_marg_lin_invis
        and dm_purity_qo(rho_lin_un) == QO_ONE and dm_pure_fidelity_qo(rho_lin_un, beta_sv) == QO_ZERO
        and dm_purity_qo(rho_lin_co) == QO_ONE and dm_pure_fidelity_qo(rho_lin_co, beta_sv) == QO_ONE
        and comp_target_ok,
        "sec3_thm4_tier2_char_linear_shift_uncomp_pur1_fid0_D1_mixed_invis_vs_comp_fid1",
    )

    # Exact general uncompensated additive-character fidelity formula F = |sum_t |beta_t|^2 chi(t)|^2, D = sqrt(1 - F), pur = 1:
    # (a) Unbalanced 2-term superposition (|0> + |2>)/sqrt(2) under chi(t) = zeta_8^t -> F = |(1 + i)/2|^2 = 1/2, D^2 = 1/2, pur = 1;
    # (b) Unbalanced probabilities (1/2, 1/6, 1/6, 1/6) on {0, 2, 4, 6} -> F = |1/2 + i/6 - 1/6 - i/6|^2 = (1/3)^2 = 1/9, D^2 = 8/9!
    # (c) Balanced distribution (1/4, 1/4, 1/4, 1/4) on {0, 2, 4, 6} -> sum_t |beta_t|^2 chi(t) = 0 -> F = 0, D = 1!
    psi_unbal_2 = (QO_INV_SQRT2, QO_INV_SQRT2)
    psi_unbal_2_out = (qo_mul(QO_INV_SQRT2, QO_OMEGA_POWS[0]), qo_mul(QO_INV_SQRT2, QO_OMEGA_POWS[2]))
    rho_unbal_2_out = _outer_ket_bra(psi_unbal_2_out)
    rk2_u2, d2_u2 = dm_exact_rank2_trace_dist_sq(rho_unbal_2_out, _outer_ket_bra(psi_unbal_2))
    fid_u2 = dm_pure_fidelity_qo(rho_unbal_2_out, psi_unbal_2)
    pur_u2 = dm_purity_qo(rho_unbal_2_out)
    # General formula on probabilities (1/2, 1/6, 1/6, 1/6) over {0, 2, 4, 6} (chi values 1, i, -1, -i):
    probs_4_unbal = (Fraction(1, 2), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6))
    char_avg_unbal = QO_ZERO
    for pr_k, t_k in zip(probs_4_unbal, (0, 2, 4, 6)):
        char_avg_unbal = qo_add(char_avg_unbal, qo_scale_frac(QO_OMEGA_POWS[t_k], pr_k))
    fid_4_unbal = qo_abs2(char_avg_unbal)
    char_avg_bal = QO_ZERO
    for t_k in (0, 2, 4, 6):
        char_avg_bal = qo_add(char_avg_bal, qo_scale_frac(QO_OMEGA_POWS[t_k], Fraction(1, 4)))
    check(
        rk2_u2 and pur_u2 == QO_ONE and fid_u2 == qo_from_frac(FHALF) and d2_u2 == qo_from_frac(FHALF)
        and fid_4_unbal == qo_from_frac(Fraction(1, 9))
        and char_avg_bal == QO_ZERO,
        "sec3_thm4_uncomp_char_general_fidelity_formula_and_unbalanced_controls",
    )

    # Controls:
    # (a) Exact rank-1 multiplicative-minor separability counterexample over F_5 with indicator phase:
    #     theta(t) = pi * 1[t == 0], A = {1, 2}, T = {0, 1} -> M = [[-1, 1], [-1, 1]] is rank-1 (zero entanglement,
    #     purity == 1!) yet t-dependent (fidelity against |+> is 0, NOT 1); adding 0 in A breaks rank-1!
    # (b) weighted finite-difference zero indicator over F_5 (p = 5, k = 4): only 5 distinct shifts j = 0..4!
    def _ind_f5_phase(a_v, t_v):
        p_mid = -1 if ((t_v + a_v) % 5) == 0 else 1
        p_pre = -1 if (t_v % 5) == 0 else 1
        return p_mid * p_pre

    M_ce = tuple(tuple(_ind_f5_phase(a_v, t_v) for t_v in (0, 1)) for a_v in (1, 2))
    ce_rank1_ok = (M_ce == ((-1, 1), (-1, 1))) and (M_ce[0][0] * M_ce[1][1] == M_ce[0][1] * M_ce[1][0])
    # Exact 4-branch pure state on A={1,2} x T={0,1} -> catalyst purity == 1 (unentangled!) yet fidelity == 0!
    st_ce = {}
    for ia, a_v in enumerate((1, 2)):
        for it, t_v in enumerate((0, 1)):
            amp_ce = qo_from_frac(FHALF) if M_ce[ia][it] == 1 else qo_from_frac(-FHALF)
            st_ce[((ia,), t_v)] = amp_ce
    rho_ce = _reduced_cat_dm_from_branch_dict(st_ce, {0: 0, 1: 1}, 2)
    plus_1q = (QO_INV_SQRT2, QO_INV_SQRT2)
    # Including a = 0 recovers M(0, t) == 1 -> 2x2 minor (a=0, a'=1) is nonzero (entangled!)
    M_ce_with0 = tuple(tuple(_ind_f5_phase(a_v, t_v) for t_v in (0, 1)) for a_v in (0, 1, 2))
    with0_breaks_rank1 = (M_ce_with0[0][0] * M_ce_with0[1][1] != M_ce_with0[0][1] * M_ce_with0[1][0])
    # Weighted k = p - 1 = 4 finite-difference zero indicator over F_5 (5 distinct shifted evaluations j = 0..4):
    # 1 + sum_{j=0}^4 (-1)^j * C(4, j) * (t + j*a)^4 == 1 - a^4 == 1[a == 0] (mod 5) for all (t, a) in F_5^2!
    c4_weights = tuple(binom_int(4, j) if (j & 1) == 0 else -binom_int(4, j) for j in range(5))
    ind_5shift_ok = all(
        (1 + sum(c4_weights[j] * mod_pow((t + j * a) % 5, 4, 5) for j in range(5))) % 5
        == (1 if a == 0 else 0)
        for t in range(5) for a in range(5)
    )
    record_inner_witness(25)
    check(
        ce_rank1_ok
        and dm_purity_qo(rho_ce) == QO_ONE
        and dm_pure_fidelity_qo(rho_ce, plus_1q) == QO_ZERO
        and with0_breaks_rank1
        and ind_5shift_ok,
        "sec3_thm4_rank1_minor_separability_ce_and_f5_5shift_zero_indicator",
    )

    records.append(f"DFT:{dft_audit}|COV:{n4_f5_tested},{n4_z8m9_tested},{n8_f17_tested},{n8_z8m17_tested}|LIN_B1_OK")
    return {
        "fp_cdft_audit": dft_audit,
        "exhaustive_coverage": {
            "n4_f5": n4_f5_tested,
            "n4_z8mod9": n4_z8m9_tested,
            "n8_f17": n8_f17_tested,
            "n8_z8mod17": n8_z8m17_tested,
        },
        "complex_z8mod9_n4_16branch_fid1": True,
        "complex_z8mod17_n8_4branch_fid1": True,
        "tier2_char_linear_shift_uncomp_pur_fid": ("1", "0"),
        "tier2_char_linear_shift_comp_pur_fid": ("1", "1"),
        "digest": sha256("|".join(records).encode("utf-8")).hexdigest()[:16],
    }


# ===========================================================================
# MODULE 3 (SECTIONS 4-5): 2-PRIME m = 6 GROLMUSZ MV, SPARSE F_7 DECODER,
#                          VALID-DOMAIN SL_2(F_7) CORE & V_48 BINARY TAPES
# ===========================================================================
GAMMA7_POW = (1, 3, 2, 6, 4, 5)
INV7 = (0, 1, 4, 5, 2, 3, 6)
DEC7_C = (1, 1, 3, 3)
POW7_TAB = tuple(tuple(mod_pow(b, e, 7) for e in range(6)) for b in range(7))


def psi_v48(x, y):
    if x != 0:
        return x
    if y == 0:
        raise RuntimeError("V48_ZERO_PAIR_VIOLATION")
    return INV7[y]


def phi_v48_dec(v):
    if v < 0 or v >= 48:
        raise RuntimeError("V48_DECODE_OUT_OF_RANGE")
    return (v + 1) // 7, (v + 1) % 7


def phi_v48_enc(x, y):
    if x == 0 and y == 0:
        raise RuntimeError("V48_ENCODE_ZERO_PAIR")
    return 7 * x + y - 1


V48_PSI_TAB = tuple(psi_v48(*phi_v48_dec(v)) for v in range(48))
V48_X_TAB = tuple(phi_v48_dec(v)[0] for v in range(48))


def _f7_eval_exp_slots(mv, tape_blocks, sigma, slots, raw_core_mode=False):
    tab = V48_X_TAB if raw_core_mode else V48_PSI_TAB
    ptab = POW7_TAB
    prows = [ptab[tab[tape_blocks[t] ^ sigma]] for t in slots]
    out = []
    for row in mv["U_nz"]:
        acc = 1
        for l, e in row:
            acc *= prows[l][e]
        out.append(acc % 7)
    return out


def find_xor_mask_v48(tape_blocks, r_needed):
    for top2 in range(4):
        sigma = top2 << 4
        cnt = 0
        for b in tape_blocks:
            if (b ^ sigma) < 48:
                cnt += 1
        if cnt >= r_needed:
            return sigma
    raise RuntimeError("V48_PIGEONHOLE_FAILED")


def active_indices_v48(tape_blocks, sigma):
    return tuple(t for t, b in enumerate(tape_blocks) if (b ^ sigma) < 48)


def build_grolmusz_z6_mv(n_ground):
    """Build explicit degree-2 Grolmusz S-MV family over Z_6 (a=1, b=1, w=6, |A|=5):
      F(k) = 1 + 3*k + 2*C(k, 2) mod 6, with S = {1, 3, 4},
      N = C(n_ground, 5), d = 1 + n_ground + C(n_ground, 2)."""
    subsets = tuple(combinations(range(n_ground), 5))
    pairs = tuple(combinations(range(n_ground), 2))
    N = len(subsets)
    d = 1 + n_ground + len(pairs)
    U_nz = []
    V_mat = []
    V_ones = [[] for _ in range(d)]
    for idx, S in enumerate(subsets):
        s_set = frozenset(S)
        nz = [(0, 1)]
        vrow = [1]
        V_ones[0].append(idx)
        for k in range(n_ground):
            if k in s_set:
                nz.append((1 + k, 3))
                vrow.append(1)
                V_ones[1 + k].append(idx)
            else:
                vrow.append(0)
        for pi, (a, b) in enumerate(pairs):
            if a in s_set and b in s_set:
                nz.append((1 + n_ground + pi, 2))
                vrow.append(1)
                V_ones[1 + n_ground + pi].append(idx)
            else:
                vrow.append(0)
        U_nz.append(tuple(nz))
        V_mat.append(tuple(vrow))
    return {
        "n": n_ground,
        "N": N,
        "d": d,
        "U_nz": tuple(U_nz),
        "V_mat": tuple(V_mat),
        "V_ones": tuple(tuple(lst) for lst in V_ones),
    }


def _mv_f_node(tag, i, j, N):
    """Explicit nonlinear TreeEval transition function [N] x [N] -> [N]."""
    return (i * i + 3 * i * j + 5 * j + tag * 7 + (i ^ j)) % N


def _mv_true_eval(node, N):
    if node[0] == "leaf":
        return node[1]
    _, tag, L, R = node
    return _mv_f_node(tag, _mv_true_eval(L, N), _mv_true_eval(R, N), N)


def _mv_eval_exp_vec(mv, X_reg, u_override=None):
    """Compute e[i] = prod_l X_reg[l]^{u_i[l]} mod 7 on raw X_reg in (F_7^*)^d."""
    N = mv["N"]
    U_nz = mv["U_nz"] if u_override is None else u_override
    out = [0] * N
    for i in range(N):
        acc = 1
        for l, e in U_nz[i]:
            x = X_reg[l]
            if e == 1:
                acc = (acc * x) % 7
            elif e == 2:
                acc = (acc * x * x) % 7
            elif e == 3:
                acc = (acc * x * x * x) % 7
            elif e == 4:
                x2 = (x * x) % 7
                acc = (acc * x2 * x2) % 7
            elif e == 5:
                x2 = (x * x) % 7
                acc = (acc * x2 * x2 * x) % 7
        out[i] = acc
    return out


def _mv_build_ftab(tag, N):
    return tuple(tuple(_mv_f_node(tag, i, j, N) for j in range(N)) for i in range(N))


def _base7_digits_needed(N):
    """Exact max(1, ceil(log_7(N))) for zero-based alphabet {0..N-1}:
    returns 1 for N = 1 and exact ceil(log_7(N)) for all N >= 2."""
    if N < 1:
        raise ValueError("_base7_digits_needed requires N >= 1")
    n_dig = 1
    cap = 7
    while cap < N:
        n_dig += 1
        cap *= 7
    return n_dig


def _mv_mul_node(
    mv, f_tabs, node, alpha, X_out, Y_out, cat_pool, depth,
    dec_c=DEC7_C, u_override=None, stats=None, record_lam=None, skip_uncompute_lam=False,
):
    """Core SL_2(F_7) 3-shear MV Catalytic TreeEval primitive on the valid domain
    D_valid = ((F_7^*)^d x F_7^d x (F_7^*)^d x F_7^d)^h.
    NOTE: Materialized eL/eR/W arrays make this an algebraic semantic witness for
    the O(h + log N + log d)-free-space streaming algorithm, NOT a RAM-space proof."""
    if stats is not None:
        stats["calls"] += 1
    alpha = alpha % 6
    if alpha == 0:
        return 0
    d = mv["d"]
    N = mv["N"]
    V_mat = mv["V_mat"]
    V_ones = mv["V_ones"]

    if node[0] == "leaf":
        vx = V_mat[node[1]]
        gp = GAMMA7_POW[alpha]
        gm = GAMMA7_POW[(-alpha) % 6]
        for l in range(d):
            if vx[l]:
                X_out[l] = (X_out[l] * gp) % 7
                Y_out[l] = (Y_out[l] * gm) % 7
        return 0

    _, tag, L, R = node
    XL, YL, XR, YR = cat_pool[depth]
    ftab = f_tabs[tag]

    def _snake_pass(action_fn):
        for r in range(4):
            s_seq = (0, 1, 2, 3) if (r & 1) == 0 else (3, 2, 1, 0)
            s_step = 1 if (r & 1) == 0 else 5
            for idx_s, s in enumerate(s_seq):
                action_fn(r, s)
                if idx_s < 3:
                    st_r = _mv_mul_node(
                        mv, f_tabs, R, s_step, XR, YR, cat_pool, depth + 1,
                        dec_c=dec_c, u_override=u_override, stats=stats,
                    )
                    if st_r < 0:
                        return -1
            if r < 3:
                st_l = _mv_mul_node(
                    mv, f_tabs, L, 1, XL, YL, cat_pool, depth + 1,
                    dec_c=dec_c, u_override=u_override, stats=stats,
                )
                if st_l < 0:
                    return -1
        return _mv_mul_node(
            mv, f_tabs, L, 3, XL, YL, cat_pool, depth + 1,
            dec_c=dec_c, u_override=u_override, stats=stats,
        )

    lam_reg = [0]

    def _act_lam_add(r, s):
        phi1 = (sum(_mv_eval_exp_vec(mv, XL, u_override)) % 7) * (
            sum(_mv_eval_exp_vec(mv, XR, u_override)) % 7
        ) % 7
        lam_reg[0] = (lam_reg[0] + dec_c[r] * dec_c[s] * phi1) % 7

    if _snake_pass(_act_lam_add) < 0:
        return -1
    lam_val = lam_reg[0]
    if record_lam is not None:
        record_lam.append(lam_val)
    if lam_val == 0:
        return -1
    lam_inv = INV7[lam_val]

    def _apply_shear(target, scale, sign_mod7, exp_sign):
        g_val = GAMMA7_POW[(exp_sign * alpha) % 6]
        g_diff = (g_val - 1) % 7

        def _act_shear(r, s):
            eL = _mv_eval_exp_vec(mv, XL, u_override)
            eR = _mv_eval_exp_vec(mv, XR, u_override)
            W = [0] * N
            for i in range(N):
                ei = eL[i]
                row = ftab[i]
                for j in range(N):
                    z = row[j]
                    W[z] = (W[z] + ei * eR[j]) % 7
            w_tot = sum(W) % 7
            coef = (sign_mod7 * lam_inv * dec_c[r] * dec_c[s]) % 7
            for l in range(d):
                w1 = 0
                for z in V_ones[l]:
                    w1 += W[z]
                phi_l = (w_tot + g_diff * (w1 % 7)) % 7
                target[l] = (target[l] + coef * scale[l] * phi_l) % 7

        return _snake_pass(_act_shear)

    if _apply_shear(Y_out, X_out, 1, 1) < 0:
        return -1
    if _apply_shear(X_out, Y_out, 6, 5) < 0:
        return -1
    if _apply_shear(Y_out, X_out, 1, 1) < 0:
        return -1
    for l in range(d):
        X_out[l], Y_out[l] = Y_out[l], (-X_out[l]) % 7

    if not skip_uncompute_lam:
        def _act_lam_sub(r, s):
            phi1 = (sum(_mv_eval_exp_vec(mv, XL, u_override)) % 7) * (
                sum(_mv_eval_exp_vec(mv, XR, u_override)) % 7
            ) % 7
            lam_reg[0] = (lam_reg[0] - dec_c[r] * dec_c[s] * phi1) % 7

        if _snake_pass(_act_lam_sub) < 0:
            return -1

    return lam_reg[0]


def _mv_eval_root_single_pass(mv, f_tabs, node, cat_pool, dec_c=DEC7_C, u_override=None):
    """Generalized single-pass root extraction recovering x_root in {0..N-1} via
    max(1, ceil(log_7 N)) base-7 digits (zero-based indexing), explicitly handling
    trivial boundary cases h = 0 (leaf root) and N = 1."""
    if node[0] == "leaf":
        return node[1]
    N = mv["N"]
    if N == 1:
        return 0
    _, tag, L, R = node
    n_dig = _base7_digits_needed(N)
    XL, YL, XR, YR = cat_pool[0]
    ftab = f_tabs[tag]
    # Precompute base-7 digit table for z in 0..N-1
    dig_tab = []
    for z in range(N):
        tmp = z
        row_d = []
        for _ in range(n_dig):
            row_d.append(tmp % 7)
            tmp //= 7
        dig_tab.append(tuple(row_d))

    acc_1 = 0
    acc_digs = [0] * n_dig
    for r in range(4):
        s_seq = (0, 1, 2, 3) if (r & 1) == 0 else (3, 2, 1, 0)
        s_step = 1 if (r & 1) == 0 else 5
        for idx_s, s in enumerate(s_seq):
            eL = _mv_eval_exp_vec(mv, XL, u_override)
            eR = _mv_eval_exp_vec(mv, XR, u_override)
            c = (dec_c[r] * dec_c[s]) % 7
            a1 = 0
            ad = [0] * n_dig
            for i in range(N):
                ei = eL[i]
                row = ftab[i]
                for j in range(N):
                    prod = (ei * eR[j]) % 7
                    z = row[j]
                    a1 += prod
                    dz = dig_tab[z]
                    for k_d in range(n_dig):
                        ad[k_d] += prod * dz[k_d]
            acc_1 = (acc_1 + c * (a1 % 7)) % 7
            for k_d in range(n_dig):
                acc_digs[k_d] = (acc_digs[k_d] + c * (ad[k_d] % 7)) % 7
            if idx_s < 3:
                if _mv_mul_node(mv, f_tabs, R, s_step, XR, YR, cat_pool, 1, dec_c=dec_c, u_override=u_override) < 0:
                    return -1
        if r < 3:
            if _mv_mul_node(mv, f_tabs, L, 1, XL, YL, cat_pool, 1, dec_c=dec_c, u_override=u_override) < 0:
                return -1
    if _mv_mul_node(mv, f_tabs, L, 3, XL, YL, cat_pool, 1, dec_c=dec_c, u_override=u_override) < 0:
        return -1
    if acc_1 == 0:
        return -1
    lam_inv = INV7[acc_1]
    out_val = 0
    place = 1
    for k_d in range(n_dig):
        out_val += ((acc_digs[k_d] * lam_inv) % 7) * place
        place *= 7
    return out_val


def _bintape_read_pair(tape_blocks, sigma, slot_t):
    return phi_v48_dec(tape_blocks[slot_t] ^ sigma)


def _bintape_write_pair(tape_blocks, sigma, slot_t, x, y):
    tape_blocks[slot_t] = phi_v48_enc(x, y) ^ sigma


def _bintape_eval_exp(mv, tape_blocks, sigma, slots):
    psis = [psi_v48(*_bintape_read_pair(tape_blocks, sigma, t)) for t in slots]
    N = mv["N"]
    U_nz = mv["U_nz"]
    out = [0] * N
    for i in range(N):
        acc = 1
        for l, e in U_nz[i]:
            p = psis[l]
            if e == 1:
                acc = (acc * p) % 7
            elif e == 2:
                acc = (acc * p * p) % 7
            else:
                acc = (acc * p * p * p) % 7
        out[i] = acc
    return out


def _mv_mul_node_bintape(
    mv, f_tabs, node, alpha, out_X, out_Y, tape_blocks, sigma, level_slots, depth,
    check_active_ref=None, out_in_tape_slots=None,
):
    """Exact SL_2(F_7) MV Catalytic TreeEval acting IN-PLACE on an UNRESTRICTED
    arbitrary binary catalytic tape W in {0,1}^{6K} encoded via 6-bit XOR mask sigma
    and V_48 = F_7^2 minus {(0,0)}.
    - Child registers live directly in tape_blocks[slot] (encoded with mask sigma).
    - Top-level target (out_X, out_Y) may live in separate clean output registers
      (when out_in_tape_slots is None) or directly in tape_blocks (recursive calls).
    - Every micro-step applies an invertible matrix in SL_2(F_7), preserving V_48 and
      keeping active_indices_v48(tape_blocks, sigma) 100% INVARIANT!"""
    alpha %= 6
    if alpha == 0:
        return 0
    d = mv["d"]
    N = mv["N"]
    V_mat = mv["V_mat"]
    V_ones = mv["V_ones"]

    def _get_out(l):
        if out_in_tape_slots is not None:
            return _bintape_read_pair(tape_blocks, sigma, out_in_tape_slots[l])
        return out_X[l], out_Y[l]

    def _set_out(l, x, y):
        if out_in_tape_slots is not None:
            _bintape_write_pair(tape_blocks, sigma, out_in_tape_slots[l], x, y)
        else:
            out_X[l] = x
            out_Y[l] = y

    if node[0] == "leaf":
        vx = V_mat[node[1]]
        gp = GAMMA7_POW[alpha]
        gm = GAMMA7_POW[(-alpha) % 6]
        for l in range(d):
            if vx[l]:
                x, y = _get_out(l)
                _set_out(l, (x * gp) % 7, (y * gm) % 7)
        return 0

    _, tag, L, R = node
    L_slots, R_slots = level_slots[depth]
    ftab = f_tabs[tag]

    def _snake_pass(action_fn):
        for r in range(4):
            s_seq = (0, 1, 2, 3) if (r & 1) == 0 else (3, 2, 1, 0)
            s_step = 1 if (r & 1) == 0 else 5
            for idx_s, s in enumerate(s_seq):
                action_fn(r, s)
                if idx_s < 3:
                    _mv_mul_node_bintape(
                        mv, f_tabs, R, s_step, None, None, tape_blocks, sigma,
                        level_slots, depth + 1, check_active_ref=check_active_ref,
                        out_in_tape_slots=R_slots,
                    )
            if r < 3:
                _mv_mul_node_bintape(
                    mv, f_tabs, L, 1, None, None, tape_blocks, sigma,
                    level_slots, depth + 1, check_active_ref=check_active_ref,
                    out_in_tape_slots=L_slots,
                )
        _mv_mul_node_bintape(
            mv, f_tabs, L, 3, None, None, tape_blocks, sigma,
            level_slots, depth + 1, check_active_ref=check_active_ref,
            out_in_tape_slots=L_slots,
        )

    lam_reg = [0]

    def _act_lam(r, s):
        phi1 = (sum(_bintape_eval_exp(mv, tape_blocks, sigma, L_slots)) % 7) * (
            sum(_bintape_eval_exp(mv, tape_blocks, sigma, R_slots)) % 7
        ) % 7
        lam_reg[0] = (lam_reg[0] + DEC7_C[r] * DEC7_C[s] * phi1) % 7

    _snake_pass(_act_lam)
    if lam_reg[0] == 0:
        raise RuntimeError("BINTAPE_V48_LAMBDA_ZERO_IMPOSSIBLE")
    lam_inv = INV7[lam_reg[0]]

    def _apply_shear(is_update_y, sign_mod7, exp_sign):
        g_val = GAMMA7_POW[(exp_sign * alpha) % 6]
        g_diff = (g_val - 1) % 7

        def _act_sh(r, s):
            eL = _bintape_eval_exp(mv, tape_blocks, sigma, L_slots)
            eR = _bintape_eval_exp(mv, tape_blocks, sigma, R_slots)
            W = [0] * N
            for i in range(N):
                ei = eL[i]
                row = ftab[i]
                for j in range(N):
                    z = row[j]
                    W[z] = (W[z] + ei * eR[j]) % 7
            w_tot = sum(W) % 7
            coef = (sign_mod7 * lam_inv * DEC7_C[r] * DEC7_C[s]) % 7
            for l in range(d):
                w1 = 0
                for z in V_ones[l]:
                    w1 += W[z]
                phi_l = (w_tot + g_diff * (w1 % 7)) % 7
                x, y = _get_out(l)
                if is_update_y:
                    y = (y + coef * x * phi_l) % 7
                else:
                    x = (x + coef * y * phi_l) % 7
                _set_out(l, x, y)
            if check_active_ref is not None:
                if active_indices_v48(tape_blocks, sigma) != check_active_ref:
                    raise RuntimeError("BINTAPE_ACTIVE_SET_INVARIANCE_BROKEN")

        _snake_pass(_act_sh)

    _apply_shear(True, 1, 1)
    _apply_shear(False, 6, 5)
    _apply_shear(True, 1, 1)
    for l in range(d):
        x, y = _get_out(l)
        _set_out(l, y, (-x) % 7)

    def _act_unlam(r, s):
        phi1 = (sum(_bintape_eval_exp(mv, tape_blocks, sigma, L_slots)) % 7) * (
            sum(_bintape_eval_exp(mv, tape_blocks, sigma, R_slots)) % 7
        ) % 7
        lam_reg[0] = (lam_reg[0] - DEC7_C[r] * DEC7_C[s] * phi1) % 7

    _snake_pass(_act_unlam)
    return lam_reg[0]


def _mv_eval_root_bintape(mv, f_tabs, node, raw_tape_blocks, height):
    """Single-pass generalized base-7 root extraction on an UNRESTRICTED arbitrary
    binary catalytic tape W in {0,1}^{6K}, computing sigma*(W) into 6 clean bits
    (always in {0, 16, 32, 48}), restoring W bit-for-bit, and uncomputing the mask
    back to 0. Explicitly handles trivial boundary cases h = 0 (leaf) and N = 1."""
    if node[0] == "leaf" or height == 0:
        return node[1], 0, 0, len(raw_tape_blocks)
    N = mv["N"]
    if N == 1:
        return 0, 0, 0, len(raw_tape_blocks)
    d = mv["d"]
    r_needed = 2 * height * d
    sigma = find_xor_mask_v48(raw_tape_blocks, r_needed)
    act = active_indices_v48(raw_tape_blocks, sigma)
    level_slots = []
    for lv in range(height):
        base = 2 * lv * d
        level_slots.append((act[base : base + d], act[base + d : base + 2 * d]))

    _, tag, L, R = node
    L_slots, R_slots = level_slots[0]
    ftab = f_tabs[tag]
    n_dig = _base7_digits_needed(N)
    dig_tab = []
    for z in range(N):
        tmp = z
        row_d = []
        for _ in range(n_dig):
            row_d.append(tmp % 7)
            tmp //= 7
        dig_tab.append(tuple(row_d))

    acc_1 = 0
    acc_digs = [0] * n_dig
    for r in range(4):
        s_seq = (0, 1, 2, 3) if (r & 1) == 0 else (3, 2, 1, 0)
        s_step = 1 if (r & 1) == 0 else 5
        for idx_s, s in enumerate(s_seq):
            eL = _bintape_eval_exp(mv, raw_tape_blocks, sigma, L_slots)
            eR = _bintape_eval_exp(mv, raw_tape_blocks, sigma, R_slots)
            c = (DEC7_C[r] * DEC7_C[s]) % 7
            a1 = 0
            ad = [0] * n_dig
            for i in range(N):
                ei = eL[i]
                row = ftab[i]
                for j in range(N):
                    prod = (ei * eR[j]) % 7
                    z = row[j]
                    a1 += prod
                    dz = dig_tab[z]
                    for k_d in range(n_dig):
                        ad[k_d] += prod * dz[k_d]
            acc_1 = (acc_1 + c * (a1 % 7)) % 7
            for k_d in range(n_dig):
                acc_digs[k_d] = (acc_digs[k_d] + c * (ad[k_d] % 7)) % 7
            if idx_s < 3:
                _mv_mul_node_bintape(
                    mv, f_tabs, R, s_step, None, None, raw_tape_blocks, sigma,
                    level_slots, 1, out_in_tape_slots=R_slots,
                )
        if r < 3:
            _mv_mul_node_bintape(
                mv, f_tabs, L, 1, None, None, raw_tape_blocks, sigma,
                level_slots, 1, out_in_tape_slots=L_slots,
            )
    _mv_mul_node_bintape(
        mv, f_tabs, L, 3, None, None, raw_tape_blocks, sigma,
        level_slots, 1, out_in_tape_slots=L_slots,
    )
    lam_inv = INV7[acc_1]
    out_val = 0
    place = 1
    for k_d in range(n_dig):
        out_val += ((acc_digs[k_d] * lam_inv) % 7) * place
        place *= 7
    # Reversible mask uncomputation: sigma_check XOR sigma -> 0
    sigma_after = find_xor_mask_v48(raw_tape_blocks, r_needed)
    mask_uncomputed = sigma ^ sigma_after
    return out_val, sigma, mask_uncomputed, len(act)


def _make_cat_pool(d, n_levels, seed_offset=0):
    pool = []
    for lv in range(n_levels):
        s = seed_offset + lv * 17
        xl = [((l * 3 + 1 + s) % 6) + 1 for l in range(d)]
        yl = [(l * 5 + 2 + s) % 7 for l in range(d)]
        xr = [((l * 5 + 2 + s) % 6) + 1 for l in range(d)]
        yr = [(l * 2 + 4 + s) % 7 for l in range(d)]
        pool.append((xl, yl, xr, yr))
    return pool


def _snap_cat_pool(pool):
    return [(list(a), list(b), list(c), list(e)) for (a, b, c, e) in pool]


def run_module_3_twoprime_m6_v48_treeeval():
    """Sections 4--5: Grolmusz Z_6 MV Family + Sparse F_7 Decoder + Raw & Binary-Tape MV TreeEval."""
    set_section("M3_SEC4_5_TWOPRIME_M6_V48_TREEEVAL")
    records = []

    # ------------------------------------------------------------------
    # Proposition 2: Prime-Field Rank & Polynomial-Method Negative Controls
    # ------------------------------------------------------------------
    prime_ctrl_ok = True
    for p in (2, 3, 5, 7):
        d_p = 5
        n_p = 8
        U_p = [[(i * 3 + l * 2 + 1) % p for l in range(d_p)] for i in range(n_p)]
        V_p = [[(j * 5 + l + 2) % p for l in range(d_p)] for j in range(n_p)]
        M_p = [
            [sum(U_p[i][l] * V_p[j][l] for l in range(d_p)) % p for j in range(n_p)]
            for i in range(n_p)
        ]
        rk = fp_rank(M_p, p)
        if not (rk <= d_p and rk < n_p):
            prime_ctrl_ok = False
        J_minus_I = [[(0 if i == j else 1) for j in range(n_p)] for i in range(n_p)]
        rk_jmi = fp_rank(J_minus_I, p)
        want_rk = (n_p - 1) if ((n_p - 1) % p == 0) else n_p
        if rk_jmi != want_rk or rk_jmi <= d_p:
            prime_ctrl_ok = False
    check(prime_ctrl_ok, "sec4_prop2_prime_field_rank_barrier_f2_f3_f5_f7")

    # ------------------------------------------------------------------
    # Theorem 5(a): Self-Contained Lucas+CRT Grolmusz S-MV Family over Z_6
    # ------------------------------------------------------------------
    lucas_ok = True
    for a_e, b_e in ((1, 1), (2, 1), (2, 2)):
        w = (1 << a_e) * int_pow(3, b_e)
        d2 = (1 << a_e) - 1
        d3 = int_pow(3, b_e) - 1
        off_s = set()
        for k in range(w):
            val = (1 + 3 * binom_int(k, d2) + 2 * binom_int(k, d3)) % 6
            if k == w - 1:
                if val != 0:
                    lucas_ok = False
            else:
                off_s.add(val)
        if off_s != {1, 3, 4}:
            lucas_ok = False
    check(lucas_ok, "sec4_m6_lucas_crt_z6_identity_w6_w12_w36")

    mv8 = build_grolmusz_z6_mv(8)
    mv9 = build_grolmusz_z6_mv(9)
    for mv_obj, want_N, want_d in ((mv8, 56, 37), (mv9, 126, 46)):
        N_cur = mv_obj["N"]
        d_cur = mv_obj["d"]
        U_nz = mv_obj["U_nz"]
        V_mat = mv_obj["V_mat"]
        diag_ok = True
        off_vals = set()
        for i in range(N_cur):
            ui = U_nz[i]
            for j in range(N_cur):
                vj = V_mat[j]
                ip = sum(coeff for l, coeff in ui if vj[l]) % 6
                if i == j:
                    if ip != 0:
                        diag_ok = False
                else:
                    off_vals.add(ip)
        record_inner_witness(N_cur * N_cur)
        check(
            N_cur == want_N and d_cur == want_d and N_cur > d_cur
            and diag_ok and off_vals == {1, 3, 4},
            f"sec4_m6_grolmusz_z6_exhaustive_n{mv_obj['n']}_N{want_N}_gt_d{want_d}",
        )

    d_a2b1 = 1 + binom_int(250, 2) + binom_int(250, 3)
    N_a2b1 = binom_int(250, 11)
    bf_cubic = binom_int(d_a2b1 + 3, 3)
    check(
        d_a2b1 == 2604126 and N_a2b1 > bf_cubic,
        "sec4_m6_grolmusz_a2b1_n250_beats_prime_cubic_bound_exact",
    )

    # ------------------------------------------------------------------
    # Theorem 7(a): Sparse 4-Term F_7 Decoder & Raw Valid-Domain SL_2(F_7) Core
    # ------------------------------------------------------------------
    dec_vals = [
        (DEC7_C[0] + DEC7_C[1] * GAMMA7_POW[k] + DEC7_C[2] * GAMMA7_POW[k] * GAMMA7_POW[k]
         + DEC7_C[3] * GAMMA7_POW[k] * GAMMA7_POW[k] * GAMMA7_POW[k]) % 7
        for k in range(6)
    ]
    check(dec_vals == [1, 0, 4, 0, 0, 1], "sec5_v48_sparse_4term_f7_decoder_exact_on_S_and_nonS_leak")

    sl2_ok = True
    for g in range(1, 7):
        g_inv = INV7[g]
        for mu in range(7):
            for zeta in range(7):
                X, Y = mu, zeta
                Y = (Y + g * X) % 7
                X = (X - g_inv * Y) % 7
                Y = (Y + g * X) % 7
                X, Y = Y, (-X) % 7
                if X != (g * mu) % 7 or Y != (g_inv * zeta) % 7:
                    sl2_ok = False
    record_inner_witness(294)
    check(sl2_ok, "sec5_v48_sl2_f7_3shear_identity_exhaustive_294")

    # Multi-coordinate & multi-exponent streaming vs grouped Phi cross-check
    N8 = mv8["N"]
    d8 = mv8["d"]
    f_tabs = {tag: _mv_build_ftab(tag, N8) for tag in (1, 2, 3)}
    XL_chk = [((l * 2 + 1) % 6) + 1 for l in range(d8)]
    XR_chk = [((l * 4 + 3) % 6) + 1 for l in range(d8)]
    eL_chk = _mv_eval_exp_vec(mv8, XL_chk)
    eR_chk = _mv_eval_exp_vec(mv8, XR_chk)
    ft1 = f_tabs[1]
    W_chk = [0] * N8
    for i in range(N8):
        for j in range(N8):
            z = ft1[i][j]
            W_chk[z] = (W_chk[z] + eL_chk[i] * eR_chk[j]) % 7
    w_tot_chk = sum(W_chk) % 7
    stream_ok = True
    for l_t, alp_t in ((0, 1), (5, 2), (11, 2), (24, 3), (36, 5)):
        g_t = GAMMA7_POW[alp_t]
        phi_grp = (w_tot_chk + (g_t - 1) * (sum(W_chk[z] for z in mv8["V_ones"][l_t]) % 7)) % 7
        phi_str = 0
        for i in range(N8):
            for j in range(N8):
                z = ft1[i][j]
                h_v = GAMMA7_POW[(alp_t * mv8["V_mat"][z][l_t]) % 6]
                phi_str = (phi_str + h_v * eL_chk[i] * eR_chk[j]) % 7
        if phi_grp != phi_str:
            stream_ok = False
    record_inner_witness(5 * N8 * N8)
    check(stream_ok, "sec5_v48_streaming_vs_grouped_phi_5_coord_exp_pairs_exact")

    # Live Height-1 sweep (12 cases + uncompute)
    h1_cases = (
        (0, 0, 1, 0), (13, 41, 1, 1), (55, 54, 2, 2), (7, 52, 3, 3),
        (29, 18, 4, 4), (48, 5, 5, 5), (1, 55, 1, 6), (33, 22, 2, 7),
        (44, 11, 3, 8), (19, 37, 4, 9), (51, 49, 5, 10), (2, 3, 1, 11),
    )
    h1_all_ok = True
    for lx, rx, alp, seed in h1_cases:
        nd = ("int", 1, ("leaf", lx), ("leaf", rx))
        want = _mv_true_eval(nd, N8)
        pool = _make_cat_pool(d8, 1, seed_offset=seed * 5)
        snap = _snap_cat_pool(pool)
        X_o = [((l + seed) % 6) + 1 for l in range(d8)]
        Y_o = [0] * d8 if seed == 0 else [(l * 3 + seed) % 7 for l in range(d8)]
        X_orig, Y_orig = list(X_o), list(Y_o)
        lam_rem = _mv_mul_node(mv8, f_tabs, nd, alp, X_o, Y_o, pool, 0)
        X_exp = [(X_orig[l] * GAMMA7_POW[(alp * mv8["V_mat"][want][l]) % 6]) % 7 for l in range(d8)]
        Y_exp = [(Y_orig[l] * GAMMA7_POW[((-alp) * mv8["V_mat"][want][l]) % 6]) % 7 for l in range(d8)]
        if lam_rem != 0 or X_o != X_exp or Y_o != Y_exp or pool != snap:
            h1_all_ok = False
        lam_rem2 = _mv_mul_node(mv8, f_tabs, nd, (-alp) % 6, X_o, Y_o, pool, 0)
        if lam_rem2 != 0 or X_o != X_orig or Y_o != Y_orig or pool != snap:
            h1_all_ok = False
    record_inner_witness(len(h1_cases) * 2)
    check(h1_all_ok, "sec5_v48_height1_mv_treeeval_12_cases_and_uncompute_exact")

    # Live Height-2 single-pass generalized ceil(log_7 N)-digit root extraction (4 cases incl >= 49)
    hi_leaves = None
    for a0 in range(N8):
        t_cand = ("int", 1, ("int", 2, ("leaf", a0), ("leaf", 19)), ("int", 3, ("leaf", 7), ("leaf", 52)))
        if _mv_true_eval(t_cand, N8) >= 49:
            hi_leaves = (a0, 19, 7, 52)
            break
    check(hi_leaves is not None and _base7_digits_needed(N8) == 3, "sec5_v48_found_height2_high_output_ge49")

    h2_leaf_sets = ((13, 41, 7, 52), hi_leaves, (0, 55, 28, 14), (31, 9, 44, 2))
    h2_roots = []
    h2_1pass_ok = True
    for idx_t, (l0, l1, l2, l3) in enumerate(h2_leaf_sets):
        t_h2 = ("int", 1, ("int", 2, ("leaf", l0), ("leaf", l1)), ("int", 3, ("leaf", l2), ("leaf", l3)))
        want = _mv_true_eval(t_h2, N8)
        pool = _make_cat_pool(d8, 2, seed_offset=idx_t * 11)
        snap = _snap_cat_pool(pool)
        got = _mv_eval_root_single_pass(mv8, f_tabs, t_h2, pool)
        if got != want or pool != snap:
            h2_1pass_ok = False
        h2_roots.append(got)
    record_inner_witness(len(h2_leaf_sets))
    check(h2_1pass_ok and any(val >= 49 for val in h2_roots), "sec5_v48_height2_single_pass_root_4_instances_exact")

    # Full reversible Height-2 mul_node forward + uncompute
    t_h2_rev = ("int", 1, ("int", 2, ("leaf", 13), ("leaf", 41)), ("int", 3, ("leaf", 7), ("leaf", 52)))
    want_rev = _mv_true_eval(t_h2_rev, N8)
    pool_rev = _make_cat_pool(d8, 2, seed_offset=7)
    snap_rev = _snap_cat_pool(pool_rev)
    Xr = [((l * 2 + 3) % 6) + 1 for l in range(d8)]
    Yr = [(l * 4 + 1) % 7 for l in range(d8)]
    Xr_orig, Yr_orig = list(Xr), list(Yr)
    st_fwd = {"calls": 0}
    lam_fwd = _mv_mul_node(mv8, f_tabs, t_h2_rev, 1, Xr, Yr, pool_rev, 0, stats=st_fwd)
    Xr_exp = [(Xr_orig[l] * GAMMA7_POW[mv8["V_mat"][want_rev][l]]) % 7 for l in range(d8)]
    Yr_exp = [(Yr_orig[l] * GAMMA7_POW[(-mv8["V_mat"][want_rev][l]) % 6]) % 7 for l in range(d8)]
    check(
        lam_fwd == 0 and st_fwd["calls"] == 6481
        and Xr == Xr_exp and Yr == Yr_exp and pool_rev == snap_rev,
        "sec5_v48_height2_full_reversible_mul_node_forward_exact",
    )
    lam_un = _mv_mul_node(mv8, f_tabs, t_h2_rev, 5, Xr, Yr, pool_rev, 0)
    check(
        lam_un == 0 and Xr == Xr_orig and Yr == Yr_orig and pool_rev == snap_rev,
        "sec5_v48_height2_full_reversible_mul_node_uncompute_exact",
    )

    # Live Negative Controls on Raw Core: (A) non-S inner product, (B) omitted c_3, (C) invalid zero-X controls
    xL_nc, xR_nc = 13, 41
    i_bad = next(c for c in range(N8) if c != xL_nc and (sum(co for l, co in mv8["U_nz"][c] if mv8["V_mat"][xL_nc][l]) % 6) == 1)
    U_corrupt = tuple(
        tuple((0, 2) if l == 0 else (l, c) for (l, c) in row) if idx == i_bad else row
        for idx, row in enumerate(mv8["U_nz"])
    )
    nd_nc = ("int", 1, ("leaf", xL_nc), ("leaf", xR_nc))
    want_nc = _mv_true_eval(nd_nc, N8)
    X_nc = [((l + 2) % 6) + 1 for l in range(d8)]
    Y_nc = [(l * 3 + 1) % 7 for l in range(d8)]
    X_nc_exp = [(X_nc[l] * GAMMA7_POW[mv8["V_mat"][want_nc][l]]) % 7 for l in range(d8)]
    _mv_mul_node(mv8, f_tabs, nd_nc, 1, X_nc, Y_nc, _make_cat_pool(d8, 1, 3), 0, u_override=U_corrupt)
    check(X_nc != X_nc_exp, "sec5_v48_negctrl_non_S_inner_product_corrupts_output")

    X_nc2 = [((l + 2) % 6) + 1 for l in range(d8)]
    Y_nc2 = [(l * 3 + 1) % 7 for l in range(d8)]
    _mv_mul_node(mv8, f_tabs, nd_nc, 1, X_nc2, Y_nc2, _make_cat_pool(d8, 1, 3), 0, dec_c=(1, 1, 3, 0))
    check(X_nc2 != X_nc_exp, "sec5_v48_negctrl_omitted_decoder_term_corrupts_output")

    # raw-register controls (label-dependent zero-X behavior on raw core)
    nd_01 = ("int", 1, ("leaf", 0), ("leaf", 1))
    nd_55 = ("int", 1, ("leaf", 55), ("leaf", 1))
    raw_ctrl_ok = True
    # (1) All catalyst registers zero -> returns -1, restored
    p_zero = [([0] * d8, [0] * d8, [0] * d8, [0] * d8)]
    p_zero_s = _snap_cat_pool(p_zero)
    if _mv_mul_node(mv8, f_tabs, nd_01, 1, [1] * d8, [0] * d8, p_zero, 0) != -1 or p_zero != p_zero_s:
        raw_ctrl_ok = False
    # (2) Only XL[0] == 0 -> returns -1, restored
    p_xl0 = [([0] + [1] * (d8 - 1), [0] * d8, [1] * d8, [0] * d8)]
    p_xl0_s = _snap_cat_pool(p_xl0)
    if _mv_mul_node(mv8, f_tabs, nd_01, 1, [1] * d8, [0] * d8, p_xl0, 0) != -1 or p_xl0 != p_xl0_s:
        raw_ctrl_ok = False
    # (3) Only XL[1] == 0 -> fails (-1) on label 0 (u_0[1]=3!=0) YET succeeds (0) on label 55 (u_55[1]=0) [!]
    p_xl1 = [([1, 0] + [1] * (d8 - 2), [0] * d8, [1] * d8, [0] * d8)]
    p_xl1_s = _snap_cat_pool(p_xl1)
    if _mv_mul_node(mv8, f_tabs, nd_01, 1, [1] * d8, [0] * d8, p_xl1, 0) != -1 or p_xl1 != p_xl1_s:
        raw_ctrl_ok = False
    p_xl1_55 = [([1, 0] + [1] * (d8 - 2), [0] * d8, [1] * d8, [0] * d8)]
    X_55, Y_55 = [1] * d8, [0] * d8
    want_55 = _mv_true_eval(nd_55, N8)
    if (
        _mv_mul_node(mv8, f_tabs, nd_55, 1, X_55, Y_55, p_xl1_55, 0) != 0
        or X_55 != [GAMMA7_POW[mv8["V_mat"][want_55][l]] for l in range(d8)]
    ):
        raw_ctrl_ok = False
    # (4) Valid boundary: all X = 1, all Y = 0 -> succeeds (ret 0, X_out[0] == 3, root == 13)
    p_val = [([1] * d8, [0] * d8, [1] * d8, [0] * d8)]
    X_v, Y_v = [1] * d8, [0] * d8
    if _mv_mul_node(mv8, f_tabs, nd_01, 1, X_v, Y_v, p_val, 0) != 0 or X_v[0] != 3:
        raw_ctrl_ok = False
    if _mv_eval_root_single_pass(mv8, f_tabs, nd_01, p_val) != 13:
        raw_ctrl_ok = False
    # (5) Nested height-2 invalid deeper XL[0] == 0 -> returns -1
    p_h2_bad = _make_cat_pool(d8, 2, seed_offset=1)
    p_h2_bad[1][0][0] = 0
    if _mv_eval_root_single_pass(mv8, f_tabs, t_h2_rev, p_h2_bad) != -1:
        raw_ctrl_ok = False
    check(raw_ctrl_ok, "sec5_v48_raw_core_invalid_zero_x_and_label_dependent_controls")

    # Boundary checks (h=0 leaf, N-digit boundaries) and exact asymmetric snake
    # recurrence C(w) = 1 + 20*C(L) + 60*C(R) (5 passes x 4 outer L calls & 12 inner R calls)
    b7_table_ok = all(
        _base7_digits_needed(n_v) == want_d
        for n_v, want_d in ((1, 1), (7, 1), (8, 2), (49, 2), (50, 3), (343, 3), (344, 4))
    )
    leaf_nd = ("leaf", 27)
    leaf_raw_ok = (_mv_eval_root_single_pass(mv8, f_tabs, leaf_nd, []) == 27)
    leaf_tape_buf = [48, 32, 16]
    leaf_bin_res = _mv_eval_root_bintape(mv8, f_tabs, leaf_nd, leaf_tape_buf, 0)
    leaf_bin_ok = (leaf_bin_res == (27, 0, 0, 3) and leaf_tape_buf == [48, 32, 16])
    # Unbalanced height-2 orientation A: L = leaf (C=1), R = height-1 (C=81) -> 1 + 20*1 + 60*81 = 4,881
    t_unbal_r = ("int", 1, ("leaf", 13), ("int", 3, ("leaf", 7), ("leaf", 52)))
    want_ur = _mv_true_eval(t_unbal_r, N8)
    pool_ur = _make_cat_pool(d8, 2, seed_offset=19)
    snap_ur = _snap_cat_pool(pool_ur)
    Xur, Yur = [1] * d8, [0] * d8
    st_ur = {"calls": 0}
    lam_ur = _mv_mul_node(mv8, f_tabs, t_unbal_r, 1, Xur, Yur, pool_ur, 0, stats=st_ur)
    # Unbalanced height-2 orientation B: L = height-1 (C=81), R = leaf (C=1) -> 1 + 20*81 + 60*1 = 1,681
    t_unbal_l = ("int", 1, ("int", 2, ("leaf", 13), ("leaf", 41)), ("leaf", 52))
    want_ul = _mv_true_eval(t_unbal_l, N8)
    pool_ul = _make_cat_pool(d8, 2, seed_offset=23)
    snap_ul = _snap_cat_pool(pool_ul)
    Xul, Yul = [1] * d8, [0] * d8
    st_ul = {"calls": 0}
    lam_ul = _mv_mul_node(mv8, f_tabs, t_unbal_l, 1, Xul, Yul, pool_ul, 0, stats=st_ul)
    st_zero = {"calls": 0}
    _mv_mul_node(mv8, f_tabs, t_unbal_r, 0, Xur, Yur, pool_ur, 0, stats=st_zero)
    check(
        b7_table_ok and leaf_raw_ok and leaf_bin_ok
        and lam_ur == 0 and st_ur["calls"] == 4881
        and lam_ul == 0 and st_ul["calls"] == 1681
        and st_zero["calls"] == 1
        and Xur == [GAMMA7_POW[mv8["V_mat"][want_ur][l]] for l in range(d8)]
        and Yur == [0] * d8 and pool_ur == snap_ur
        and Xul == [GAMMA7_POW[mv8["V_mat"][want_ul][l]] for l in range(d8)]
        and Yul == [0] * d8 and pool_ul == snap_ul,
        "sec5_v48_boundary_h0_digits_and_asymmetric_recurrence_4881_1681",
    )

    # ------------------------------------------------------------------
    # Theorem 7(b): Unrestricted Arbitrary Binary Catalytic
    # Tape via V_48 = F_7^2 minus {(0,0)} + 6-Bit XOR Pigeonhole Invariant-Set Encoding
    # ------------------------------------------------------------------
    # 1. Exhaustive 288-triple V_48 equivariance psi(g*x, g^{-1}*y) == g*psi(x, y) & 48-state bijection
    v48_ok = True
    for v in range(48):
        x, y = phi_v48_dec(v)
        if (x == 0 and y == 0) or phi_v48_enc(x, y) != v:
            v48_ok = False
        for g in range(1, 7):
            gx, gy = (g * x) % 7, (INV7[g] * y) % 7
            if (gx == 0 and gy == 0) or psi_v48(gx, gy) != (g * psi_v48(x, y)) % 7:
                v48_ok = False
    record_inner_witness(48 * 6)
    check(v48_ok, "sec5_v48_v48_equivariance_288_and_bijection_48_exact")

    # 2. Live Height-1 execution on 6 UNRESTRICTED adversarial binary catalytic tapes (K=99, 594 bits)
    #    covering ALL 4 canonical top-2-bit masks {0, 16, 32, 48} & checking MICRO-STEP invariance!
    R_h1 = 2 * d8  # 74 virtual pairs
    K_h1 = ceil_div_int(4 * R_h1, 3)  # 99 raw 6-bit blocks = 594 arbitrary bits
    adv_tapes_h1 = (
        ("all_zeros", [0] * K_h1),
        ("all_ones", [63] * K_h1),
        ("adv_48_to_63", [48 + (t % 16) for t in range(K_h1)]),
        ("mixed_0_to_63", [t % 64 for t in range(K_h1)]),
        ("adv_force_sig32", [32] * 35 + [48] * 40 + [16] * (K_h1 - 75)),
        ("adv_force_sig48", [16, 32, 48] * (K_h1 // 3)),
    )
    bintape_h1_summary = {}
    bintape_h1_ok = True
    for t_name, raw_cat in adv_tapes_h1:
        cat_buf = list(raw_cat)
        cat_snap = list(raw_cat)
        sig = find_xor_mask_v48(cat_buf, R_h1)
        act_ref = active_indices_v48(cat_buf, sig)
        if len(act_ref) < R_h1:
            bintape_h1_ok = False
        lvl_sl = [(act_ref[:d8], act_ref[d8 : 2 * d8])]
        X_out_b = [1] * d8
        Y_out_b = [0] * d8
        lam_b = _mv_mul_node_bintape(
            mv8, f_tabs, nd_nc, 1, X_out_b, Y_out_b, cat_buf, sig, lvl_sl, 0,
            check_active_ref=act_ref,
        )
        X_want_b = [GAMMA7_POW[mv8["V_mat"][want_nc][l]] for l in range(d8)]
        sig_after = find_xor_mask_v48(cat_buf, R_h1)
        if (
            lam_b != 0 or X_out_b != X_want_b or Y_out_b != [0] * d8
            or cat_buf != cat_snap or (sig ^ sig_after) != 0
        ):
            bintape_h1_ok = False
        bintape_h1_summary[t_name] = {"sigma": sig, "active": len(act_ref), "K": K_h1}
    record_inner_witness(len(adv_tapes_h1))
    check(
        bintape_h1_ok
        and {v["sigma"] for v in bintape_h1_summary.values()} == {0, 16, 32, 48}
        and bintape_h1_summary["adv_force_sig32"]["active"] == 75
        and bintape_h1_summary["adv_force_sig48"]["active"] == 99
        and bintape_h1_summary["mixed_0_to_63"]["active"] == 83,
        "sec5_v48_bintape_h1_6_tapes_all_4_masks_micro_invariant_exact",
    )

    # 3. Live Height-2 execution on 5 UNRESTRICTED binary catalytic tapes (K=198, 1,188 arbitrary bits!)
    #    covering ALL 4 canonical masks {0, 16, 32, 48} incl. the (16, 32, 48)^66 witness!
    R_h2 = 4 * d8  # 148 virtual pairs
    K_h2 = ceil_div_int(4 * R_h2, 3)  # 198 raw 6-bit blocks = 1,188 bits
    bintape_h2_ok = True
    bintape_h2_sigmas = {}
    for t_name, raw_cat in (
        ("all_zeros", [0] * K_h2),
        ("all_ones", [63] * K_h2),
        ("alt_48_32", [48, 32] * (K_h2 // 2)),
        ("rep_16_32_48", [16, 32, 48] * (K_h2 // 3)),
        ("mixed_0_to_63", [t % 64 for t in range(K_h2)]),
    ):
        cat_buf = list(raw_cat)
        cat_snap = list(raw_cat)
        got_root, sig2, mask_rem, n_act = _mv_eval_root_bintape(mv8, f_tabs, t_h2_rev, cat_buf, 2)
        if got_root != want_rev or cat_buf != cat_snap or mask_rem != 0 or n_act < R_h2:
            bintape_h2_ok = False
        bintape_h2_sigmas[t_name] = (sig2, n_act)
    record_inner_witness(5)
    check(
        bintape_h2_ok and {v[0] for v in bintape_h2_sigmas.values()} == {0, 16, 32, 48},
        "sec5_v48_bintape_h2_5_tapes_all_4_masks_1188bit_exact",
    )

    records.append(
        f"GROLMUSZ_N8:56gt37_N9:126gt46|A2B1_N250_GT_BF3|H2_ROOTS:{h2_roots}|H2_CALLS:{st_fwd['calls']}|UNBAL:4881_1681"
        f"|BINTAPE_H1:{bintape_h1_summary}|BINTAPE_H2:{bintape_h2_sigmas}"
    )
    return {
        "grolmusz_n8": {"N": mv8["N"], "d": mv8["d"]},
        "grolmusz_n9": {"N": mv9["N"], "d": mv9["d"]},
        "grolmusz_a2b1_n250_bits": {
            "d_bits": d_a2b1.bit_length(),
            "N_bits": N_a2b1.bit_length(),
            "bf_cubic_bits": bf_cubic.bit_length(),
        },
        "decoder_f7_vals": dec_vals,
        "h1_12cases_and_uncompute_exact": True,
        "h2_single_pass_roots": h2_roots,
        "h2_reversible_calls": st_fwd["calls"],
        "unbalanced_h2_calls_R_L": (st_ur["calls"], st_ul["calls"]),
        "raw_core_invalid_controls_exact": True,
        "bintape_h1_6_tapes": bintape_h1_summary,
        "bintape_h2_sigmas": bintape_h2_sigmas,
        "digest": sha256("|".join(records).encode("utf-8")).hexdigest()[:16],
    }


# ===========================================================================
# MODULE 4 (SECTIONS 4-5): 3-PRIME m = 30 GROLMUSZ MV FAMILY (Z_30 / F_31),
#            EXACT CROSSOVER PROOF, 8-TERM F_31 DECODER, & V_960 BINARY TAPE
# ===========================================================================

S30_SET = frozenset((1, 6, 10, 15, 16, 21, 25))
GAMMA31 = 3
GAMMA31_POW = tuple(mod_pow(GAMMA31, k, 31) for k in range(30))
INV31 = tuple(0 if a == 0 else mod_inv_prime(a, 31) for a in range(31))
POW31_TAB = tuple(tuple(mod_pow(b, e, 31) for e in range(30)) for b in range(31))


def _poly_mul_mod_p(p1, p2, p):
    out = [0] * (len(p1) + len(p2) - 1)
    for i, a in enumerate(p1):
        for j, b in enumerate(p2):
            out[i + j] = (out[i + j] + a * b) % p
    return out


def _poly_eval_mod_p(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def build_sparse_f31_decoder():
    """Exact 8-term sparse decoder P_30(X) = sum_{r=0}^7 c_r X^r in F_31[X]:
    P_30(1) = 1, P_30(3^s) = 0 for all 7 s in S_30 = {1, 6, 10, 15, 16, 21, 25}."""
    poly = [1]
    for s in sorted(S30_SET):
        root = GAMMA31_POW[s]
        poly = _poly_mul_mod_p(poly, [(-root) % 31, 1], 31)
    val_at_1 = _poly_eval_mod_p(poly, 1, 31)
    inv_v1 = INV31[val_at_1]
    return tuple((c * inv_v1) % 31 for c in poly)


DEC31_C = build_sparse_f31_decoder()


def grolmusz_m30_poly(k, a, b, c):
    """Exact Lucas+CRT 3-prime Grolmusz polynomial mod 30:
    F_{a,b,c}(k) = 1 + 15*C(k, 2^a-1) + 20*C(k, 3^b-1) + 24*C(k, 5^c-1) mod 30."""
    t2 = binom_int(k, (1 << a) - 1) & 1
    t3 = binom_int(k, int_pow(3, b) - 1) % 3
    t5 = binom_int(k, int_pow(5, c) - 1) % 5
    return (1 + 15 * t2 + 20 * t3 + 24 * t5) % 30


def grolmusz_m30_dim_and_N(n, a, b, c):
    w_m1 = (1 << a) * int_pow(3, b) * int_pow(5, c) - 1
    d_set = {0, (1 << a) - 1, int_pow(3, b) - 1, int_pow(5, c) - 1}
    d_val = sum(binom_int(n, r) for r in d_set)
    N_val = binom_int(n, w_m1)
    return N_val, d_val


def grolmusz_m6_dim_and_N(n, a, b):
    w_m1 = (1 << a) * int_pow(3, b) - 1
    d_set = {0, (1 << a) - 1, int_pow(3, b) - 1}
    d_val = sum(binom_int(n, r) for r in d_set)
    N_val = binom_int(n, w_m1)
    return N_val, d_val


def _min_n_for_binom_ge(k, target_N):
    """Exact least integer n >= 2*k (or >= k) with C(n, k) >= target_N via binary search."""
    if target_N <= 1:
        return k
    lo = k
    hi = max(2 * k, 2)
    while binom_int(hi, k) < target_N:
        lo = hi + 1
        hi = hi * 2
    while lo < hi:
        mid = (lo + hi) // 2
        if binom_int(mid, k) >= target_N:
            hi = mid
        else:
            lo = mid + 1
    return lo


def prove_exact_m6_global_min_dim_for_N(target_N):
    """Exact global minimum dimension d_6* = min_{(a',b',n'): N_6(a',b',n') >= target_N} d_6(a',b',n')
    with proven tail stopping bound!
    Since N_6 = C(n', w'-1) <= 2^{n'}, any valid n' satisfies n' >= n_min = ilog2_ceil(target_N).
    Also D = max(2^{a'}-1, 3^{b'}-1) satisfies d_6 >= C(n_min, D).
    Once C(n_min, D) >= best_d (with D <= n_min // 2), every larger D (up to n_min // 2) has
    C(n_min, D) >= best_d; and if D > n_min // 2 then w'-1 >= 2*D > n_min so n' >= w' >= 2*D + 1
    implies C(n', D) >= C(2*D + 1, D) which is strictly increasing in D and already >= best_d."""
    n_lb = ilog2_ceil(target_N)
    best_d = None
    best_params = None

    # First find a sharp upper bound from small balanced (a', b') with w'-1 <= 2000
    for a_e in range(1, 6):
        for b_e in range(1, 4):
            w_m1 = (1 << a_e) * int_pow(3, b_e) - 1
            n_req = _min_n_for_binom_ge(w_m1, target_N)
            _, d_cur = grolmusz_m6_dim_and_N(n_req, a_e, b_e)
            if best_d is None or d_cur < best_d:
                best_d = d_cur
                best_params = (a_e, b_e, n_req)

    # Now determine exact rigorous cutoff D_stop:
    # For any (a', b') with D = max(2^{a'}-1, 3^{b'}-1) >= D_stop,
    # if n' >= max(n_lb, 2*D + 1) then C(n', D) >= C(max(n_lb, 2*D+1), D) > best_d.
    d_stop = 1
    while binom_int(max(n_lb, 2 * d_stop + 1), d_stop) <= best_d:
        d_stop += 1

    # Exhaustively check EVERY (a', b') with a' >= 1, b' >= 1 and D < d_stop,
    # explicitly counting ties to certify strict uniqueness of the global minimizer!
    a_max = 1
    while (1 << a_max) - 1 < d_stop:
        a_max += 1
    b_max = 1
    while int_pow(3, b_max) - 1 < d_stop:
        b_max += 1

    checked_pairs = 0
    exh_best_d = None
    exh_best_params = None
    tie_count = 0
    for a_e in range(1, a_max):
        for b_e in range(1, b_max):
            d_deg = max((1 << a_e) - 1, int_pow(3, b_e) - 1)
            if d_deg >= d_stop:
                continue
            checked_pairs += 1
            w_m1 = (1 << a_e) * int_pow(3, b_e) - 1
            n_req = _min_n_for_binom_ge(w_m1, target_N)
            _, d_cur = grolmusz_m6_dim_and_N(n_req, a_e, b_e)
            if exh_best_d is None or d_cur < exh_best_d:
                exh_best_d = d_cur
                exh_best_params = (a_e, b_e, n_req)
                tie_count = 1
            elif d_cur == exh_best_d:
                tie_count += 1
    best_d = exh_best_d
    best_params = exh_best_params

    # Verify BOTH branches of tail condition:
    # Case 1 (d_stop <= D <= n_lb // 2): C(n_lb, D) >= C(n_lb, d_stop) > best_d
    # Case 2 (D > n_lb // 2): n' >= w' >= 2*D + 2 => C(n', D) >= C(2*D + 1, D) >= C(2*D_mid + 1, D_mid) > best_d
    tail_lb_c1 = binom_int(n_lb, d_stop)
    d_mid = (n_lb // 2) + 1
    tail_lb_c2 = binom_int(2 * d_mid + 1, d_mid)
    return best_d, best_params, d_stop, min(tail_lb_c1, tail_lb_c2), checked_pairs, tie_count


def build_crt_sum_m30_mv(use_full_72=True):
    """Exact compact 3-prime m = 30 S_30-MV family in dimension d = 10:
      - use_full_72=True : N = 3 * 4 * 6 = 72 > C(10+2, 2) = 66 > d = 10 (Proposition 2(3) s = 2 benchmark; note |S_30| = 7)
      - use_full_72=False: N = 2 * 3 * 5 = 30 > d = 10 (strictly binary V in {0,1}^10!)
    Uses CRT idempotents (15, 10, 6) mod 30 on F_2^2 x F_3^3 x F_5^5."""
    if use_full_72:
        u2 = ((0, 1), (1, 0), (1, 1))
        v2 = ((1, 0), (0, 1), (1, 1))
        u3 = ((0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1))
        v3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 2, 2))
        u5 = (
            (0, 1, 1, 1, 1), (1, 0, 1, 1, 1), (1, 1, 0, 1, 1),
            (1, 1, 1, 0, 1), (1, 1, 1, 1, 0), (1, 1, 1, 1, 1),
        )
        v5 = (
            (1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0),
            (0, 0, 0, 1, 0), (0, 0, 0, 0, 1), (4, 4, 4, 4, 4),
        )
    else:
        u2 = ((0, 1), (1, 0))
        v2 = ((1, 0), (0, 1))
        u3 = ((0, 1, 1), (1, 0, 1), (1, 1, 0))
        v3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        u5 = (
            (0, 1, 1, 1, 1), (1, 0, 1, 1, 1), (1, 1, 0, 1, 1),
            (1, 1, 1, 0, 1), (1, 1, 1, 1, 0),
        )
        v5 = (
            (1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0),
            (0, 0, 0, 1, 0), (0, 0, 0, 0, 1),
        )

    U_nz = []
    V_mat = []
    for i2 in range(len(u2)):
        for i3 in range(len(u3)):
            for i5 in range(len(u5)):
                u_full = (
                    [(15 * c) % 30 for c in u2[i2]]
                    + [(10 * c) % 30 for c in u3[i3]]
                    + [(6 * c) % 30 for c in u5[i5]]
                )
                v_full = list(v2[i2]) + list(v3[i3]) + list(v5[i5])
                U_nz.append(tuple((l, c) for l, c in enumerate(u_full) if c != 0))
                V_mat.append(tuple(v_full))
    return {
        "m": 30,
        "p": 31,
        "N": len(V_mat),
        "d": 10,
        "U_nz": tuple(U_nz),
        "V_mat": tuple(V_mat),
    }


# ---------------------------------------------------------------------------
# V_960 = F_31^2 minus {(0,0)} 10-bit XOR Pigeonhole Binary-Tape Encoding
# ---------------------------------------------------------------------------

def psi_v960(x, y):
    if x != 0:
        return x
    if y == 0:
        raise RuntimeError("V960_ZERO_PAIR_VIOLATION")
    return INV31[y]


def phi_v960_dec(v):
    if v < 0 or v >= 960:
        raise RuntimeError("V960_DECODE_OUT_OF_RANGE")
    return (v + 1) // 31, (v + 1) % 31


def phi_v960_enc(x, y):
    if x == 0 and y == 0:
        raise RuntimeError("V960_ENCODE_ZERO_PAIR")
    return 31 * x + y - 1


V960_PSI_TAB = tuple(psi_v960(*phi_v960_dec(v)) for v in range(960))


def _f31_eval_exp_from_slots(mv, tape_blocks, sigma, slots, u_override=None):
    psi_tab = V960_PSI_TAB
    ptab = POW31_TAB
    prows = [ptab[psi_tab[tape_blocks[t] ^ sigma]] for t in slots]
    U_nz = mv["U_nz"] if u_override is None else u_override
    out = []
    for row in U_nz:
        acc = 1
        for l, e in row:
            acc *= prows[l][e]
        out.append(acc % 31)
    return out


def find_xor_mask_v960(tape_blocks, r_needed):
    """Lexicographically first 4-bit-top canonical 10-bit mask sigma in {0, 64, ..., 960}
    with >= r_needed active slots (b_t XOR sigma) < 960.
    Guaranteed to exist for EVERY arbitrary 10-bit tape whenever K >= ceil(16*R/15)."""
    for top4 in range(16):
        sigma = top4 << 6
        cnt = 0
        for b in tape_blocks:
            if (b ^ sigma) < 960:
                cnt += 1
        if cnt >= r_needed:
            return sigma
    raise RuntimeError("V960_PIGEONHOLE_FAILED")


def active_indices_v960(tape_blocks, sigma):
    return tuple(t for t, b in enumerate(tape_blocks) if (b ^ sigma) < 960)


def _v960_read(tape_blocks, sigma, slot_t):
    return phi_v960_dec(tape_blocks[slot_t] ^ sigma)


def _v960_write(tape_blocks, sigma, slot_t, x, y):
    tape_blocks[slot_t] = phi_v960_enc(x, y) ^ sigma


def _f31_eval_exp_from_pairs(mv, pairs, u_override=None):
    psis = [psi_v960(x, y) for (x, y) in pairs]
    N = mv["N"]
    U_nz = mv["U_nz"] if u_override is None else u_override
    ptab = POW31_TAB
    out = [0] * N
    for i in range(N):
        acc = 1
        for l, e in U_nz[i]:
            acc = (acc * ptab[psis[l]][e]) % 31
        out[i] = acc
    return out


def _mv30_f_node(tag, i, j, N):
    return (i * i + 5 * i * j + 7 * j + tag * 11 + (i ^ j)) % N


def _mv30_true_eval(node, N):
    if node[0] == "leaf":
        return node[1]
    _, tag, L, R = node
    return _mv30_f_node(tag, _mv30_true_eval(L, N), _mv30_true_eval(R, N), N)


def _mv30_build_ftab(tag, N):
    return tuple(tuple(_mv30_f_node(tag, i, j, N) for j in range(N)) for i in range(N))


def _mv30_mul_node_bintape(
    mv, f_tabs, node, alpha, out_pairs, tape_blocks, sigma,
    level_slots, depth, dec_c=DEC31_C, u_override=None,
    stats=None, check_active_ref=None, out_in_tape_slots=None,
):
    """Exact SL_2(F_31) 3-shear MV Catalytic TreeEval on UNRESTRICTED 10-bit binary tape (V_960)."""
    if stats is not None:
        stats["calls"] += 1
    alpha %= 30
    if alpha == 0:
        return 0
    d = mv["d"]
    N = mv["N"]
    V_mat = mv["V_mat"]

    def _get_out(l):
        if out_in_tape_slots is not None:
            return _v960_read(tape_blocks, sigma, out_in_tape_slots[l])
        return out_pairs[l]

    def _set_out(l, x, y):
        if out_in_tape_slots is not None:
            _v960_write(tape_blocks, sigma, out_in_tape_slots[l], x, y)
        else:
            out_pairs[l] = (x, y)

    if node[0] == "leaf":
        vx = V_mat[node[1]]
        for l in range(d):
            vl = vx[l]
            if vl:
                gp = GAMMA31_POW[(alpha * vl) % 30]
                gm = GAMMA31_POW[((-alpha) * vl) % 30]
                x, y = _get_out(l)
                _set_out(l, (x * gp) % 31, (y * gm) % 31)
        return 0

    _, tag, L, R = node
    L_slots, R_slots = level_slots[depth]
    ftab = f_tabs[tag]

    def _snake_pass(action_fn):
        for r in range(8):
            s_seq = (0, 1, 2, 3, 4, 5, 6, 7) if (r & 1) == 0 else (7, 6, 5, 4, 3, 2, 1, 0)
            s_step = 1 if (r & 1) == 0 else 29
            for idx_s, s in enumerate(s_seq):
                action_fn(r, s)
                if idx_s < 7:
                    _mv30_mul_node_bintape(
                        mv, f_tabs, R, s_step, None, tape_blocks, sigma,
                        level_slots, depth + 1, dec_c=dec_c, u_override=u_override,
                        stats=stats, check_active_ref=check_active_ref,
                        out_in_tape_slots=R_slots,
                    )
            if r < 7:
                _mv30_mul_node_bintape(
                    mv, f_tabs, L, 1, None, tape_blocks, sigma,
                    level_slots, depth + 1, dec_c=dec_c, u_override=u_override,
                    stats=stats, check_active_ref=check_active_ref,
                    out_in_tape_slots=L_slots,
                )
        # Wraparound L by -7 == 23 mod 30 (R is already at s = 0 because r=7 is odd!)
        _mv30_mul_node_bintape(
            mv, f_tabs, L, 23, None, tape_blocks, sigma,
            level_slots, depth + 1, dec_c=dec_c, u_override=u_override,
            stats=stats, check_active_ref=check_active_ref,
            out_in_tape_slots=L_slots,
        )

    lam_reg = [0]

    def _act_lam(r, s):
        eL = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, L_slots, u_override)
        eR = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, R_slots, u_override)
        phi1 = ((sum(eL) % 31) * (sum(eR) % 31)) % 31
        lam_reg[0] = (lam_reg[0] + dec_c[r] * dec_c[s] * phi1) % 31

    _snake_pass(_act_lam)
    if lam_reg[0] == 0:
        raise RuntimeError("V960_LAMBDA_ZERO_IMPOSSIBLE")
    lam_inv = INV31[lam_reg[0]]

    def _apply_shear(is_update_y, sign_mod31, exp_sign):
        # Precompute h_tab[l][z] = gamma^{exp_sign * alpha * V_mat[z][l]} mod 31
        h_tab = [
            tuple(GAMMA31_POW[(exp_sign * alpha * V_mat[z][l]) % 30] for z in range(N))
            for l in range(d)
        ]

        def _act_sh(r, s):
            eL = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, L_slots, u_override)
            eR = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, R_slots, u_override)
            W = [0] * N
            for ei, row in zip(eL, ftab):
                for z, er in zip(row, eR):
                    W[z] += ei * er
            W = [w % 31 for w in W]
            coef = (sign_mod31 * lam_inv * dec_c[r] * dec_c[s]) % 31
            for l in range(d):
                hl = h_tab[l]
                phi_l = 0
                for z in range(N):
                    if W[z]:
                        phi_l += hl[z] * W[z]
                phi_l %= 31
                x, y = _get_out(l)
                if is_update_y:
                    y = (y + coef * x * phi_l) % 31
                else:
                    x = (x + coef * y * phi_l) % 31
                _set_out(l, x, y)
            if check_active_ref is not None:
                if active_indices_v960(tape_blocks, sigma) != check_active_ref:
                    raise RuntimeError("V960_ACTIVE_SET_INVARIANCE_BROKEN")

        _snake_pass(_act_sh)

    _apply_shear(True, 1, 1)
    _apply_shear(False, 30, 29)
    _apply_shear(True, 1, 1)
    for l in range(d):
        x, y = _get_out(l)
        _set_out(l, y, (-x) % 31)

    def _act_unlam(r, s):
        eL = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, L_slots, u_override)
        eR = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, R_slots, u_override)
        phi1 = ((sum(eL) % 31) * (sum(eR) % 31)) % 31
        lam_reg[0] = (lam_reg[0] - dec_c[r] * dec_c[s] * phi1) % 31

    _snake_pass(_act_unlam)
    return lam_reg[0]


def _mv30_eval_root_bintape_h1(mv, f_tabs, node, raw_tape_blocks):
    """Single-pass base-31 root extraction on UNRESTRICTED 10-bit binary tape (height 1)."""
    N = mv["N"]
    d = mv["d"]
    r_needed = 2 * d
    sigma = find_xor_mask_v960(raw_tape_blocks, r_needed)
    act = active_indices_v960(raw_tape_blocks, sigma)
    L_slots = act[:d]
    R_slots = act[d : 2 * d]
    level_slots = [(L_slots, R_slots)]
    _, tag, L, R = node
    ftab = f_tabs[tag]

    # Base-31 digits needed for N (e.g. N=72 -> 2 digits since 31^2 = 961 >= 72)
    n_dig = 1
    cap = 31
    while cap < N:
        n_dig += 1
        cap *= 31
    dig_tab = []
    for z in range(N):
        tmp = z
        ds = []
        for _ in range(n_dig):
            ds.append(tmp % 31)
            tmp //= 31
        dig_tab.append(tuple(ds))

    acc_1 = 0
    acc_digs = [0] * n_dig
    for r in range(8):
        s_seq = (0, 1, 2, 3, 4, 5, 6, 7) if (r & 1) == 0 else (7, 6, 5, 4, 3, 2, 1, 0)
        s_step = 1 if (r & 1) == 0 else 29
        for idx_s, s in enumerate(s_seq):
            eL = _f31_eval_exp_from_slots(mv, raw_tape_blocks, sigma, L_slots)
            eR = _f31_eval_exp_from_slots(mv, raw_tape_blocks, sigma, R_slots)
            c = (DEC31_C[r] * DEC31_C[s]) % 31
            a1 = 0
            ad = [0] * n_dig
            for i in range(N):
                ei = eL[i]
                row = ftab[i]
                for j in range(N):
                    prod = ei * eR[j]
                    z = row[j]
                    a1 += prod
                    dz = dig_tab[z]
                    for kd in range(n_dig):
                        ad[kd] += prod * dz[kd]
            acc_1 = (acc_1 + c * (a1 % 31)) % 31
            for kd in range(n_dig):
                acc_digs[kd] = (acc_digs[kd] + c * (ad[kd] % 31)) % 31
            if idx_s < 7:
                _mv30_mul_node_bintape(
                    mv, f_tabs, R, s_step, None, raw_tape_blocks, sigma,
                    level_slots, 1, out_in_tape_slots=R_slots,
                )
        if r < 7:
            _mv30_mul_node_bintape(
                mv, f_tabs, L, 1, None, raw_tape_blocks, sigma,
                level_slots, 1, out_in_tape_slots=L_slots,
            )
    _mv30_mul_node_bintape(
        mv, f_tabs, L, 23, None, raw_tape_blocks, sigma,
        level_slots, 1, out_in_tape_slots=L_slots,
    )
    lam_inv = INV31[acc_1]
    out_val = 0
    place = 1
    for kd in range(n_dig):
        out_val += ((acc_digs[kd] * lam_inv) % 31) * place
        place *= 31
    sigma_after = find_xor_mask_v960(raw_tape_blocks, r_needed)
    return out_val, sigma, sigma ^ sigma_after, len(act)


def run_module_4_threeprime_m30_v960_treeeval():
    set_section("M4_SEC4_5_THREEPRIME_M30_V960_TREEEVAL")
    records = []

    # ------------------------------------------------------------------
    # 1. Theorem 5: 3-Prime m = 30 CRT + Lucas Grolmusz Polynomial & S_30
    # ------------------------------------------------------------------
    check(
        (15 % 2, 15 % 3, 15 % 5) == (1, 0, 0)
        and (10 % 2, 10 % 3, 10 % 5) == (0, 1, 0)
        and (6 % 2, 6 % 3, 6 % 5) == (0, 0, 1)
        and (15 + 10 + 6) % 30 == 1,
        "sec4_m30_crt_idempotents_15_10_6_mod30",
    )
    s30_calc = frozenset(
        s for s in range(1, 30)
        if (s % 2 in (0, 1)) and (s % 3 in (0, 1)) and (s % 5 in (0, 1))
    )
    check(s30_calc == S30_SET and len(S30_SET) == 7, "sec4_m30_S30_exact_7_residues")

    lucas30_ok = True
    for a_e, b_e, c_e in ((1, 1, 1), (2, 1, 1), (2, 2, 1), (3, 2, 1)):
        w = (1 << a_e) * int_pow(3, b_e) * int_pow(5, c_e)
        off_vals = set()
        for k in range(w):
            v = grolmusz_m30_poly(k, a_e, b_e, c_e)
            if k == w - 1:
                if v != 0:
                    lucas30_ok = False
            else:
                off_vals.add(v)
        if off_vals != S30_SET:
            lucas30_ok = False
        record_inner_witness(w)
    check(lucas30_ok, "sec4_m30_lucas_crt_m30_identity_w30_60_180_360")

    # Literal Grolmusz (a=1,b=1,c=1) at n=34: N = 278,256 > d = 46,972; plus literal subset inner-product witness on n=44 hitting all 7 of S_30!
    N_34, d_34 = grolmusz_m30_dim_and_N(34, 1, 1, 1)
    check(N_34 == 278256 and d_34 == 46972 and N_34 > d_34, "sec4_m30_grolmusz_m30_a1b1c1_n34_N278256_gt_d46972")

    # Construct 16 explicit 29-subsets of [44] whose pairwise intersections span {14..29}
    # (note k=14 gives 15=(1,0,0), k=19 gives 10=(0,1,0), k=23 gives 6=(0,0,1), hitting ALL 7 of S_30!)
    base_29 = tuple(range(29))
    sub_list = [base_29]
    for drop in range(1, 16):
        # Replace 'drop' elements of base_29 with elements from {29..43} -> |A_0 cap A_drop| = 29 - drop
        sub_list.append(tuple(range(drop, 29)) + tuple(range(29, 29 + drop)))
    lit_off = set()
    lit_diag_ok = True
    for i, Ai in enumerate(sub_list):
        sA = frozenset(Ai)
        for j, Bj in enumerate(sub_list):
            k_int = len(sA.intersection(Bj))
            # Exact evaluation of Grolmusz inner product via monomial expansion:
            # 1 + 15*sum_{|I|=1} 1[I<=A cap B] + 20*sum_{|I|=2} 1[I<=A cap B] + 24*sum_{|I|=4} 1[I<=A cap B] mod 30
            ip = (1 + 15 * binom_int(k_int, 1) + 20 * binom_int(k_int, 2) + 24 * binom_int(k_int, 4)) % 30
            if i == j:
                if ip != 0:
                    lit_diag_ok = False
            else:
                lit_off.add(ip)
    check(lit_diag_ok and lit_off == S30_SET, "sec4_m30_literal_grolmusz_n44_subsets_hit_all7_S30")

    # Exact Global Crossover Proof (Theorem 6): at (a=3, b=2, c=1), n=720:
    # (i) Cardinality comparison: N_30 (715 bits) beats degree-7 Babai-Frankl C(d_30+7, 7) (412 bits) by 303 bits;
    # (ii) Dimension comparison: d_30 (61 bits) strictly beats the unique global minimum (tie_count == 1) over the
    #      specified positive-exponent binomial 2-prime m=6 Grolmusz family (104 bits) by 43 bits (ratio 7,794,015,631,783).
    N_x, d_x = grolmusz_m30_dim_and_N(720, 3, 2, 1)
    bf7_x = binom_int(d_x + 7, 7)
    d6_opt, d6_params, d6_stop, d6_tail_lb, d6_checked, d6_ties = prove_exact_m6_global_min_dim_for_N(N_x)
    check(
        N_x > bf7_x
        and N_x.bit_length() == 715
        and d_x == 1741955300791568011 and d_x.bit_length() == 61
        and bf7_x.bit_length() == 412
        and (N_x.bit_length() - bf7_x.bit_length()) == 303
        and d6_tail_lb > d6_opt
        and d6_opt == 13576826844238082181137388943651 and d6_opt.bit_length() == 104
        and (d6_opt.bit_length() - d_x.bit_length()) == 43
        and (d6_opt // d_x) == 7794015631783
        and d6_params == (3, 2, 29331)
        and d6_stop == 16
        and d6_checked == 8
        and d6_ties == 1,
        "sec4_m30_exact_global_crossover_m30_pinned_vs_bf7_and_specified_m6_family_unique",
    )

    # Exact floor-based balanced 3-prime Grolmusz family matching Theorem 5(b)!
    # M = min{ M >= 5 : (M^3 - 1) * floor(log2 M) >= L }, a = ceil(log2 M), b = ceil(log3 M), c = ceil(log5 M),
    # w = 2^a 3^b 5^c, n = M * w -> binom(Mw, w-1) > M^{w-1} >= 2^{(w-1)*floor(log2 M)} >= 2^L!
    # Pin ALL THREE corrected rows AND verify strict minimality (M - 1 fails)!
    want_bal_rows = {
        500: (7, 3, 2, 2, 12600, 248, 3598),
        1000: (8, 3, 2, 2, 14400, 253, 5397),
        2000: (9, 4, 2, 2, 32400, 281, 10797),
    }
    bal_ok = True
    bal_table = {}
    for L_targ in (500, 1000, 2000):
        M_val = 5
        while (M_val * M_val * M_val - 1) * ilog2_floor(M_val) < L_targ:
            M_val += 1
        # Verify strict minimality of M_val (M_val - 1 strictly fails the floor condition!)
        prev_m = M_val - 1
        if prev_m >= 5 and (prev_m * prev_m * prev_m - 1) * ilog2_floor(prev_m) >= L_targ:
            bal_ok = False
        a_b = 1
        while (1 << a_b) < M_val:
            a_b += 1
        b_b = 1
        while int_pow(3, b_b) < M_val:
            b_b += 1
        c_b = 1
        while int_pow(5, c_b) < M_val:
            c_b += 1
        w_b = (1 << a_b) * int_pow(3, b_b) * int_pow(5, c_b)
        n_b = M_val * w_b
        n_raw_bits_lb = (w_b - 1) * ilog2_floor(M_val)
        d_set_b = {0, (1 << a_b) - 1, int_pow(3, b_b) - 1, int_pow(5, c_b) - 1}
        d_b = sum(binom_int(n_b, r) for r in d_set_b)
        d_bits_b = d_b.bit_length()
        got_row = (M_val, a_b, b_b, c_b, n_b, d_bits_b, n_raw_bits_lb)
        if got_row != want_bal_rows[L_targ] or n_raw_bits_lb < L_targ or d_bits_b >= L_targ:
            bal_ok = False
        bal_table[L_targ] = got_row
    # Fixed-(1,1,1) growing-n negative control: log2(d) / log2(N) approaches 4/29 (linear, NOT sublinear!)
    N_f1, d_f1 = grolmusz_m30_dim_and_N(120, 1, 1, 1)
    N_f2, d_f2 = grolmusz_m30_dim_and_N(240, 1, 1, 1)
    fixed_lin_ok = (
        N_f1.bit_length() == 93 and d_f1.bit_length() == 23
        and N_f2.bit_length() == 124 and d_f2.bit_length() == 28
    )
    check(bal_ok and fixed_lin_ok, "sec4_m30_balanced_existential_floor_pinned_vs_fixed_111_linear_control")

    # Live executable streaming colexicographic unranking & prefix-truncation witness
    # on literal 3-prime Grolmusz (a=1, b=1, c=1, n=34, w=30, k=29; N_raw = 278,256, d = 46,972):
    # (i) Stream-unrank the truncated 32-vector prefix (ranks 0..31) without materializing 278,256 subsets,
    #     verify exact colex rank round-trip & strict distinctness, and verify all 32x32=1,024 prefix pairs;
    # (ii) Stream-unrank ALL d = 46,972 monomial coordinates ell on the fly to compute exact coordinate-level
    #      inner products <u_0, v_0> and <u_0, v_31> mod 30, matching F_{1,1,1}(|A_i cap A_j|) identically!
    pref_subs = tuple(colex_unrank_subset(rk, 29, 34) for rk in range(32))
    colex_rt_ok = (
        len(set(pref_subs)) == 32
        and all(
            len(s) == 29 and s == tuple(sorted(s)) and s[0] >= 0 and s[-1] < 34 and colex_rank_subset(s) == rk
            for rk, s in enumerate(pref_subs)
        )
    )
    pref_sets = tuple(frozenset(s) for s in pref_subs)
    pref_mv_ok = True
    for i_p in range(32):
        for j_p in range(32):
            ip_p = grolmusz_m30_poly(len(pref_sets[i_p].intersection(pref_sets[j_p])), 1, 1, 1)
            if i_p == j_p:
                if ip_p != 0:
                    pref_mv_ok = False
            else:
                if ip_p not in S30_SET:
                    pref_mv_ok = False
    # Exact coordinate-by-coordinate streaming unranking over ALL d_34 = 46,972 monomial coordinates!
    sA0, sA31 = pref_sets[0], pref_sets[31]
    stream_ip_00 = 0
    stream_ip_031 = 0
    stream_coords_checked = 0
    for deg_r, coeff_r in ((0, 1), (1, 15), (2, 20), (4, 24)):
        cnt_r = binom_int(34, deg_r)
        for rk_l in range(cnt_r):
            I_sub = colex_unrank_subset(rk_l, deg_r, 34)
            in_0 = all(el in sA0 for el in I_sub)
            if in_0:
                stream_ip_00 += coeff_r
                if all(el in sA31 for el in I_sub):
                    stream_ip_031 += coeff_r
            stream_coords_checked += 1
    want_ip_031 = grolmusz_m30_poly(len(sA0.intersection(sA31)), 1, 1, 1)
    record_inner_witness(32 * 32)
    check(
        colex_rt_ok and pref_mv_ok
        and stream_coords_checked == 46972
        and (stream_ip_00 % 30) == 0
        and (stream_ip_031 % 30) == want_ip_031
        and want_ip_031 in S30_SET,
        "sec4_m30_live_streaming_colex_unranking_and_prefix_truncation_n34",
    )

    # Compact exact m=30 CRT-Sum MV families (N=72, d=10 and strictly binary-V N=30, d=10)
    mv72 = build_crt_sum_m30_mv(use_full_72=True)
    mv30 = build_crt_sum_m30_mv(use_full_72=False)
    mv30["V_ones"] = tuple(
        tuple(z for z in range(mv30["N"]) if mv30["V_mat"][z][l] == 1)
        for l in range(mv30["d"])
    )
    mv30_binary_ok = all(v in (0, 1) for row in mv30["V_mat"] for v in row)
    for mv_obj, want_N in ((mv72, 72), (mv30, 30)):
        N_c, d_c = mv_obj["N"], mv_obj["d"]
        diag_ok = True
        off_s = set()
        for i in range(N_c):
            ui = mv_obj["U_nz"][i]
            for j in range(N_c):
                vj = mv_obj["V_mat"][j]
                ip = sum(coeff * vj[l] for l, coeff in ui) % 30
                if i == j:
                    if ip != 0:
                        diag_ok = False
                else:
                    off_s.add(ip)
        record_inner_witness(N_c * N_c)
        check(
            N_c == want_N and d_c == 10 and diag_ok and off_s == S30_SET
            and (want_N != 72 or N_c > binom_int(d_c + 2, 2))
            and (want_N != 30 or mv30_binary_ok),
            f"sec4_m30_crt_sum_m30_exhaustive_N{want_N}_d10_all7_S30",
        )

    # ------------------------------------------------------------------
    # 2. Theorem 7: Exact 8-Term Sparse F_31 Decoder & V_960 Binary Tape
    # ------------------------------------------------------------------
    check(
        mod_pow(3, 30, 31) == 1
        and mod_pow(3, 15, 31) == 30
        and mod_pow(3, 10, 31) == 25
        and mod_pow(3, 6, 31) == 16
        and DEC31_C == (8, 8, 22, 22, 6, 6, 11, 11)
        and tuple(_poly_mul_mod_p([1, 1], [8, 0, 22, 0, 6, 0, 11], 31)) == DEC31_C,
        "sec4_v960_ord31_of_3_is_30_and_antipodal_8term_decoder_exact",
    )
    dec_evals = [_poly_eval_mod_p(DEC31_C, GAMMA31_POW[k], 31) for k in range(30)]
    dec_exact_ok = (
        dec_evals[0] == 1
        and all(dec_evals[s] == 0 for s in S30_SET)
        and all(dec_evals[t] != 0 for t in range(1, 30) if t not in S30_SET)
    )
    check(dec_exact_ok, "sec4_v960_f31_decoder_exact_1_at_0_zero_on_all7_S30_nonzero_on_all22_nonS")

    # Exhaustive 28,800-triple V_960 equivariance + bijection + 28,830-triple SL_2(F_31) 3-shear
    v960_ok = True
    for v in range(960):
        x, y = phi_v960_dec(v)
        if (x == 0 and y == 0) or phi_v960_enc(x, y) != v:
            v960_ok = False
            break
        pv = psi_v960(x, y)
        for g in range(1, 31):
            gx, gy = (g * x) % 31, (INV31[g] * y) % 31
            if (gx == 0 and gy == 0) or psi_v960(gx, gy) != (g * pv) % 31:
                v960_ok = False
                break
        if not v960_ok:
            break
    record_inner_witness(960 * 30)
    check(v960_ok, "sec4_v960_v960_equivariance_28800_and_bijection_960_exact")

    sl2_31_ok = True
    for g in range(1, 31):
        gi = INV31[g]
        for mu in range(31):
            for ze in range(31):
                x, y = mu, ze
                y = (y + g * x) % 31
                x = (x - gi * y) % 31
                y = (y + g * x) % 31
                x, y = y, (-x) % 31
                if x != (g * mu) % 31 or y != (gi * ze) % 31:
                    sl2_31_ok = False
                    break
            if not sl2_31_ok:
                break
        if not sl2_31_ok:
            break
    record_inner_witness(30 * 31 * 31)
    check(sl2_31_ok, "sec4_v960_sl2_f31_3shear_identity_exhaustive_28830")

    # Selector-only test: realize ALL 16 canonical 4-bit top masks {0, 64, ..., 960} using K = 48, R = 46
    # (forcing 3 blocks into each earlier forbidden bucket rejects top4 = 0..target_m-1 since 48 - 3 = 45 < 46,
    #  while leaving 0 blocks in forbidden bucket (target_m ^ 15) selects target_m; filler uses a later bucket).
    R_h1 = 2 * mv72["d"]  # 20 virtual pairs for the separate height-1 execution below
    K_h1 = ceil_div_int(16 * R_h1, 15)  # 22 raw 10-bit blocks = 220 bits (10% finite overhead; 6.7% asymp)
    seen_masks = set()
    for target_m in range(16):
        K_test = 48
        R_test = 46
        tape_m = []
        for prev_m in range(target_m):
            forb_q = prev_m ^ 15
            tape_m.extend([(forb_q << 6) | 7] * 3)
        fill_q = 15 if target_m == 15 else ((target_m + 1) ^ 15)
        while len(tape_m) < K_test:
            tape_m.append((fill_q << 6) | 3)
        sig_m = find_xor_mask_v960(tape_m, R_test)
        seen_masks.add(sig_m)
    check(seen_masks == {m << 6 for m in range(16)}, "sec4_v960_selector_K48_R46_all_16_canonical_4bit_masks_realized")

    # Live Height-1 SL_2(F_31) V_960 arbitrary-binary-tape execution on N=72, d=10 (K=22 blocks = 220 bits!)
    f_tabs72 = {1: _mv30_build_ftab(1, 72)}
    nd72 = ("int", 1, ("leaf", 19), ("leaf", 57))
    want72 = _mv30_true_eval(nd72, 72)

    adv_tapes_v960 = (
        ("all_zeros", [0] * K_h1),
        ("all_ones", [1023] * K_h1),
        ("adv_960_to_1023", [960 + (t % 64) for t in range(K_h1)]),
        ("mixed_0_to_1023", [(t * 47) & 1023 for t in range(K_h1)]),
        ("force_sig128", [15 << 6] * 3 + [14 << 6] * 3 + [0] * (K_h1 - 6)),
    )
    v960_h1_summary = {}
    v960_h1_ok = True
    for t_name, raw_tape in adv_tapes_v960:
        buf = list(raw_tape)
        snap = list(raw_tape)
        sig = find_xor_mask_v960(buf, R_h1)
        act_ref = active_indices_v960(buf, sig)
        lvl_sl = [(act_ref[:10], act_ref[10:20])]
        out_p = [(1, 0)] * 10
        st = {"calls": 0}
        lam_r = _mv30_mul_node_bintape(
            mv72, f_tabs72, nd72, 1, out_p, buf, sig, lvl_sl, 0,
            stats=st, check_active_ref=act_ref,
        )
        want_out = [(GAMMA31_POW[mv72["V_mat"][want72][l]], 0) for l in range(10)]
        fwd_ok = (lam_r == 0 and st["calls"] == 321 and out_p == want_out and buf == snap)
        # Uncompute with alpha = 29 (-1 mod 30)
        lam_u = _mv30_mul_node_bintape(
            mv72, f_tabs72, nd72, 29, out_p, buf, sig, lvl_sl, 0,
            check_active_ref=act_ref,
        )
        sig_after = find_xor_mask_v960(buf, R_h1)
        if (
            not fwd_ok or lam_u != 0
            or out_p != [(1, 0)] * 10 or buf != snap or (sig ^ sig_after) != 0
        ):
            v960_h1_ok = False
        # Also verify single-pass base-31 root extraction on the same adversarial tape!
        got_root, sig_r, mask_rem, n_act = _mv30_eval_root_bintape_h1(mv72, f_tabs72, nd72, buf)
        if got_root != want72 or buf != snap or mask_rem != 0 or n_act < R_h1:
            v960_h1_ok = False
        v960_h1_summary[t_name] = {"sigma": sig, "active": len(act_ref), "root": got_root}
    record_inner_witness(len(adv_tapes_v960) * 3)
    h1_mask_seq = tuple(v960_h1_summary[nm]["sigma"] for nm, _ in adv_tapes_v960)
    check(
        v960_h1_ok and h1_mask_seq == (0, 64, 64, 0, 128),
        "sec4_v960_h1_5_adversarial_tapes_masks_0_64_128_forward_uncompute_root_calls_321",
    )

    # Negative Controls on m=30 / F_31: (A) corrupted non-S_30 inner product, (B) omitted c_7 term!
    buf_nc = [0] * K_h1
    sig_nc = find_xor_mask_v960(buf_nc, R_h1)
    act_nc = active_indices_v960(buf_nc, sig_nc)
    lvl_nc = [(act_nc[:10], act_nc[10:20])]
    want_out_nc = [(GAMMA31_POW[mv72["V_mat"][want72][l]], 0) for l in range(10)]

    # (A) Corrupt U_nz[0] by shifting coord 0 by +2 mod 30 (moves inner product off S_30!)
    U_bad30 = list(mv72["U_nz"])
    U_bad30[0] = ((0, 2),) + tuple((l, c) for (l, c) in U_bad30[0] if l != 0)
    out_nc1 = [(1, 0)] * 10
    _mv30_mul_node_bintape(mv72, f_tabs72, nd72, 1, out_nc1, list(buf_nc), sig_nc, lvl_nc, 0, u_override=tuple(U_bad30))
    # (B) Omit c_7 term from DEC31_C
    bad_dec31 = DEC31_C[:7] + (0,)
    out_nc2 = [(1, 0)] * 10
    _mv30_mul_node_bintape(mv72, f_tabs72, nd72, 1, out_nc2, list(buf_nc), sig_nc, lvl_nc, 0, dec_c=bad_dec31)
    check(
        out_nc1 != want_out_nc and out_nc2 != want_out_nc,
        "sec4_v960_negctrls_nonS30_corrupt_and_omitted_c7_corrupt_output",
    )

    records.append(
        f"DEC31:{DEC31_C}|XOVER:N{N_x.bit_length()}b_d30_{d_x.bit_length()}b_bf7_{bf7_x.bit_length()}b_d6opt_{d6_opt.bit_length()}b"
        f"|V960_H1:{v960_h1_summary}"
    )
    return {
        "dec31_coeffs": DEC31_C,
        "grolmusz_n34_a1b1c1": {"N": N_34, "d": d_34},
        "crossover_n720_a3b2c1": {
            "N30_bits": N_x.bit_length(),
            "d30_exact": d_x,
            "d30_bits": d_x.bit_length(),
            "bf7_bits": bf7_x.bit_length(),
            "bf7_diff_bits": N_x.bit_length() - bf7_x.bit_length(),
            "d6_global_min_exact": d6_opt,
            "d6_global_min_bits": d6_opt.bit_length(),
            "dim_diff_bits": d6_opt.bit_length() - d_x.bit_length(),
            "dim_ratio_floor": d6_opt // d_x,
            "d6_opt_params": d6_params,
            "d6_tail_stop": d6_stop,
            "d6_pairs_checked": d6_checked,
        },
        "balanced_existential_m30": bal_table,
        "v960_h1_summary": v960_h1_summary,
        "digest": sha256("|".join(records).encode("utf-8")).hexdigest()[:16],
    }


# ===========================================================================
# MODULE 5 (SECTION 5): HPR-STYLE 3-REGISTER REUSE, ZERO-CLEAN-TARGET U_ROOT_REV,
#                       COHERENT V_48/V_960 QCSPACE LIFTING & CONDITIONAL LEDGER
# ===========================================================================
def build_crt_sum_m6_mv():
    """Exact compact 2-prime m = 6 S_6-MV family in dimension d = 5:
    N = 3 * 4 = 12 > d = 5, S_6 = {1, 3, 4} (CRT idempotents 3, 4 mod 6)."""
    u2 = ((0, 1), (1, 0), (1, 1))
    v2 = ((1, 0), (0, 1), (1, 1))
    u3 = ((0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1))
    v3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 2, 2))
    U_nz = []
    V_mat = []
    for i2 in range(3):
        for i3 in range(4):
            u_full = [(3 * c) % 6 for c in u2[i2]] + [(4 * c) % 6 for c in u3[i3]]
            v_full = list(v2[i2]) + list(v3[i3])
            U_nz.append(tuple((l, c) for l, c in enumerate(u_full) if c != 0))
            V_mat.append(tuple(v_full))
    return {"m": 6, "p": 7, "N": 12, "d": 5, "U_nz": tuple(U_nz), "V_mat": tuple(V_mat)}


def _f7_eval_exp_pairs(mv, pairs, require_x_nonzero=False):
    """Evaluate e[i] = prod_l chi(pairs[l])^{u_i[l]} mod 7.
    When require_x_nonzero=True (raw-core negative control), uses X directly -> returns 0 if X==0!"""
    if require_x_nonzero:
        psis = [x for (x, _) in pairs]
    else:
        psis = [psi_v48(x, y) for (x, y) in pairs]
    N = mv["N"]
    U_nz = mv["U_nz"]
    out = [0] * N
    for i in range(N):
        acc = 1
        for l, e in U_nz[i]:
            b = psis[l]
            if e == 1:
                acc = (acc * b) % 7
            elif e == 3:
                acc = (acc * b * b * b) % 7
            else:
                b2 = (b * b) % 7
                acc = (acc * b2 * b2) % 7
        out[i] = acc
    return out


def _mv_f_small(tag, i, j, N):
    return (i * i + 3 * i * j + 5 * j + tag * 7 + (i ^ j)) % N


def _mv_eval_small(node, N):
    if node[0] == "leaf":
        return node[1]
    _, tag, L, R = node
    return _mv_f_small(tag, _mv_eval_small(L, N), _mv_eval_small(R, N), N)


def _mv6_mul_node_reused_3reg(
    mv, f_tabs, node, alpha, reg_slots, idx_out, idx_a, idx_b,
    tape_blocks, sigma, stats=None, check_active_ref=None, raw_core_mode=False,
):
    """HEIGHT-INDEPENDENT O(d) 3-REGISTER CATALYTIC LEVEL-REUSE ALGORITHM on V_48!
    Uses ONLY 3 physical d-pair registers (reg_slots[0], reg_slots[1], reg_slots[2])
    TOTAL for ARBITRARY tree height h!
    - Recursive calls to R (target=idx_b) borrow (idx_out, idx_a) as catalytic scratchpad!
    - Recursive calls to L (target=idx_a) borrow (idx_out, idx_b) as catalytic scratchpad!
    - Succeeds for ALL heights h on V_48 because every SL_2(F_7) shear preserves V_48!
    - Under raw_core_mode=True, loses guaranteed nonvanishing when partial shears hit X_l == 0
      and fails on the tested balanced h=2 instance (after 501 zero-X events)."""
    if stats is not None:
        stats["calls"] += 1
    alpha %= 6
    if alpha == 0:
        return 0
    d = mv["d"]
    N = mv["N"]
    V_mat = mv["V_mat"]

    def _read_reg(idx):
        slots = reg_slots[idx]
        return [phi_v48_dec(tape_blocks[t] ^ sigma) for t in slots]

    def _get_pair(idx, l):
        return phi_v48_dec(tape_blocks[reg_slots[idx][l]] ^ sigma)

    def _set_pair(idx, l, x, y):
        tape_blocks[reg_slots[idx][l]] = phi_v48_enc(x, y) ^ sigma

    if node[0] == "leaf":
        vx = V_mat[node[1]]
        for l in range(d):
            vl = vx[l]
            if vl:
                gp = GAMMA7_POW[(alpha * vl) % 6]
                gm = GAMMA7_POW[((-alpha) * vl) % 6]
                x, y = _get_pair(idx_out, l)
                _set_pair(idx_out, l, (x * gp) % 7, (y * gm) % 7)
        return 0

    _, tag, L, R = node
    ftab = f_tabs[tag]

    def _snake_pass(action_fn):
        for r in range(4):
            s_seq = (0, 1, 2, 3) if (r & 1) == 0 else (3, 2, 1, 0)
            s_step = 1 if (r & 1) == 0 else 5
            for idx_s, s in enumerate(s_seq):
                action_fn(r, s)
                if idx_s < 3:
                    st = _mv6_mul_node_reused_3reg(
                        mv, f_tabs, R, s_step, reg_slots, idx_b, idx_out, idx_a,
                        tape_blocks, sigma, stats=stats,
                        check_active_ref=check_active_ref, raw_core_mode=raw_core_mode,
                    )
                    if st < 0:
                        return -1
            if r < 3:
                st = _mv6_mul_node_reused_3reg(
                    mv, f_tabs, L, 1, reg_slots, idx_a, idx_out, idx_b,
                    tape_blocks, sigma, stats=stats,
                    check_active_ref=check_active_ref, raw_core_mode=raw_core_mode,
                )
                if st < 0:
                    return -1
        return _mv6_mul_node_reused_3reg(
            mv, f_tabs, L, 3, reg_slots, idx_a, idx_out, idx_b,
            tape_blocks, sigma, stats=stats,
            check_active_ref=check_active_ref, raw_core_mode=raw_core_mode,
        )

    lam_reg = [0]

    def _act_lam(r, s):
        eL = _f7_eval_exp_slots(mv, tape_blocks, sigma, reg_slots[idx_a], raw_core_mode)
        eR = _f7_eval_exp_slots(mv, tape_blocks, sigma, reg_slots[idx_b], raw_core_mode)
        phi1 = ((sum(eL) % 7) * (sum(eR) % 7)) % 7
        lam_reg[0] = (lam_reg[0] + DEC7_C[r] * DEC7_C[s] * phi1) % 7

    if _snake_pass(_act_lam) < 0:
        return -1
    if lam_reg[0] == 0:
        if stats is not None:
            stats["lam_zero_hits"] = stats.get("lam_zero_hits", 0) + 1
        return -1
    lam_inv = INV7[lam_reg[0]]

    def _apply_shear(is_update_y, sign_mod7, exp_sign):
        h_tab = [
            tuple(GAMMA7_POW[(exp_sign * alpha * V_mat[z][l]) % 6] for z in range(N))
            for l in range(d)
        ]

        def _act_sh(r, s):
            eL = _f7_eval_exp_slots(mv, tape_blocks, sigma, reg_slots[idx_a], raw_core_mode)
            eR = _f7_eval_exp_slots(mv, tape_blocks, sigma, reg_slots[idx_b], raw_core_mode)
            W = [0] * N
            for ei, row in zip(eL, ftab):
                for z, er in zip(row, eR):
                    W[z] += ei * er
            W = [w % 7 for w in W]
            coef = (sign_mod7 * lam_inv * DEC7_C[r] * DEC7_C[s]) % 7
            for l in range(d):
                hl = h_tab[l]
                phi_l = 0
                for z in range(N):
                    if W[z]:
                        phi_l += hl[z] * W[z]
                phi_l %= 7
                x, y = _get_pair(idx_out, l)
                if is_update_y:
                    y = (y + coef * x * phi_l) % 7
                else:
                    x = (x + coef * y * phi_l) % 7
                    if x == 0 and stats is not None:
                        stats["mid_shear_x_zero_events"] = stats.get("mid_shear_x_zero_events", 0) + 1
                _set_pair(idx_out, l, x, y)
            if check_active_ref is not None:
                if active_indices_v48(tape_blocks, sigma) != check_active_ref:
                    raise RuntimeError("V48_REUSED_ACTIVE_SET_BROKEN")

        return _snake_pass(_act_sh)

    if _apply_shear(True, 1, 1) < 0:
        return -1
    if _apply_shear(False, 6, 5) < 0:
        return -1
    if _apply_shear(True, 1, 1) < 0:
        return -1
    for l in range(d):
        x, y = _get_pair(idx_out, l)
        _set_pair(idx_out, l, y, (-x) % 7)

    def _act_unlam(r, s):
        eL = _f7_eval_exp_slots(mv, tape_blocks, sigma, reg_slots[idx_a], raw_core_mode)
        eR = _f7_eval_exp_slots(mv, tape_blocks, sigma, reg_slots[idx_b], raw_core_mode)
        phi1 = ((sum(eL) % 7) * (sum(eR) % 7)) % 7
        lam_reg[0] = (lam_reg[0] - DEC7_C[r] * DEC7_C[s] * phi1) % 7

    if _snake_pass(_act_unlam) < 0:
        return -1
    return lam_reg[0]


def _mv30_mul_node_reused_3reg(
    mv, f_tabs, node, alpha, reg_slots, idx_out, idx_a, idx_b,
    tape_blocks, sigma, stats=None, check_active_ref=None,
):
    """HEIGHT-INDEPENDENT O(d) 3-REGISTER CATALYTIC LEVEL-REUSE on 3-Prime V_960 (SL_2(F_31))!
    Uses ONLY 3d = 30 virtual pairs (32 raw 10-bit blocks = 320 bits) for ARBITRARY height h!"""
    if stats is not None:
        stats["calls"] += 1
    alpha %= 30
    if alpha == 0:
        return 0
    d = mv["d"]
    N = mv["N"]
    V_mat = mv["V_mat"]

    def _read_reg(idx):
        return [_v960_read(tape_blocks, sigma, t) for t in reg_slots[idx]]

    def _get_pair(idx, l):
        return _v960_read(tape_blocks, sigma, reg_slots[idx][l])

    def _set_pair(idx, l, x, y):
        _v960_write(tape_blocks, sigma, reg_slots[idx][l], x, y)

    if node[0] == "leaf":
        vx = V_mat[node[1]]
        for l in range(d):
            vl = vx[l]
            if vl:
                gp = GAMMA31_POW[(alpha * vl) % 30]
                gm = GAMMA31_POW[((-alpha) * vl) % 30]
                x, y = _get_pair(idx_out, l)
                _set_pair(idx_out, l, (x * gp) % 31, (y * gm) % 31)
        return 0

    _, tag, L, R = node
    ftab = f_tabs[tag]

    def _snake_pass(action_fn):
        for r in range(8):
            s_seq = (0, 1, 2, 3, 4, 5, 6, 7) if (r & 1) == 0 else (7, 6, 5, 4, 3, 2, 1, 0)
            s_step = 1 if (r & 1) == 0 else 29
            for idx_s, s in enumerate(s_seq):
                action_fn(r, s)
                if idx_s < 7:
                    _mv30_mul_node_reused_3reg(
                        mv, f_tabs, R, s_step, reg_slots, idx_b, idx_out, idx_a,
                        tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                    )
            if r < 7:
                _mv30_mul_node_reused_3reg(
                    mv, f_tabs, L, 1, reg_slots, idx_a, idx_out, idx_b,
                    tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                )
        _mv30_mul_node_reused_3reg(
            mv, f_tabs, L, 23, reg_slots, idx_a, idx_out, idx_b,
            tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
        )

    lam_reg = [0]

    def _act_lam(r, s):
        eL = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, reg_slots[idx_a])
        eR = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, reg_slots[idx_b])
        phi1 = ((sum(eL) % 31) * (sum(eR) % 31)) % 31
        lam_reg[0] = (lam_reg[0] + DEC31_C[r] * DEC31_C[s] * phi1) % 31

    _snake_pass(_act_lam)
    if lam_reg[0] == 0:
        raise RuntimeError("V960_REUSED_LAMBDA_ZERO")
    lam_inv = INV31[lam_reg[0]]

    def _apply_shear(is_update_y, sign_mod31, exp_sign):
        v_is_bin = mv.get("V_ones") is not None
        if v_is_bin:
            g_diff = (GAMMA31_POW[(exp_sign * alpha) % 30] - 1) % 31
            v_ones = mv["V_ones"]
        else:
            h_tab = [
                tuple(GAMMA31_POW[(exp_sign * alpha * V_mat[z][l]) % 30] for z in range(N))
                for l in range(d)
            ]

        def _act_sh(r, s):
            eL = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, reg_slots[idx_a])
            eR = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, reg_slots[idx_b])
            W = [0] * N
            for ei, row in zip(eL, ftab):
                for z, er in zip(row, eR):
                    W[z] += ei * er
            W = [w % 31 for w in W]
            coef = (sign_mod31 * lam_inv * DEC31_C[r] * DEC31_C[s]) % 31
            if v_is_bin:
                w_tot = sum(W) % 31
                for l in range(d):
                    w1 = 0
                    for z in v_ones[l]:
                        w1 += W[z]
                    phi_l = (w_tot + g_diff * (w1 % 31)) % 31
                    x, y = _get_pair(idx_out, l)
                    if is_update_y:
                        y = (y + coef * x * phi_l) % 31
                    else:
                        x = (x + coef * y * phi_l) % 31
                    _set_pair(idx_out, l, x, y)
            else:
                for l in range(d):
                    hl = h_tab[l]
                    phi_l = 0
                    for z in range(N):
                        if W[z]:
                            phi_l += hl[z] * W[z]
                    phi_l %= 31
                    x, y = _get_pair(idx_out, l)
                    if is_update_y:
                        y = (y + coef * x * phi_l) % 31
                    else:
                        x = (x + coef * y * phi_l) % 31
                    _set_pair(idx_out, l, x, y)
            if check_active_ref is not None:
                if active_indices_v960(tape_blocks, sigma) != check_active_ref:
                    raise RuntimeError("V960_REUSED_ACTIVE_SET_BROKEN")

        _snake_pass(_act_sh)

    _apply_shear(True, 1, 1)
    _apply_shear(False, 30, 29)
    _apply_shear(True, 1, 1)
    for l in range(d):
        x, y = _get_pair(idx_out, l)
        _set_pair(idx_out, l, y, (-x) % 31)

    def _act_unlam(r, s):
        eL = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, reg_slots[idx_a])
        eR = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, reg_slots[idx_b])
        phi1 = ((sum(eL) % 31) * (sum(eR) % 31)) % 31
        lam_reg[0] = (lam_reg[0] - DEC31_C[r] * DEC31_C[s] * phi1) % 31

    _snake_pass(_act_unlam)
    return lam_reg[0]


def _decode_mv6_output_parity(mv, out_pairs):
    """Genuine output-register Boolean oracle reading ONLY out_pairs == [(gamma^{v_z[l]}, 0)]."""
    if any(y != 0 or x == 0 for (x, y) in out_pairs):
        return 0
    e_vec = _f7_eval_exp_pairs(mv, out_pairs, require_x_nonzero=True)
    hits = []
    for i, ei in enumerate(e_vec):
        pv = (DEC7_C[0] + DEC7_C[1] * ei + DEC7_C[2] * ei * ei + DEC7_C[3] * ei * ei * ei) % 7
        if pv == 1:
            hits.append(i)
    if len(hits) != 1:
        return 0
    z = hits[0]
    for l in range(mv["d"]):
        if out_pairs[l][0] != GAMMA7_POW[mv["V_mat"][z][l]]:
            return 0
    return z & 1


def _decode_mv30_output_parity(mv, out_pairs):
    if any(y != 0 or x == 0 for (x, y) in out_pairs):
        return 0
    e_vec = _f31_eval_exp_from_pairs(mv, out_pairs)
    hits = []
    for i, ei in enumerate(e_vec):
        if _poly_eval_mod_p(DEC31_C, ei, 31) == 1:
            hits.append(i)
    if len(hits) != 1:
        return 0
    z = hits[0]
    for l in range(mv["d"]):
        if out_pairs[l][0] != GAMMA31_POW[mv["V_mat"][z][l]]:
            return 0
    return z & 1


def _base_q_digits_needed(N, q):
    if N < 1:
        raise ValueError("N must be >= 1")
    n_dig = 1
    cap = q
    while cap < N:
        n_dig += 1
        cap *= q
    return n_dig


def _mv6_root_extract_rev_3reg(
    mv, f_tabs, node, out_reg_box, reg_slots, tape_blocks, sigma,
    stats=None, check_active_ref=None,
):
    """General-height 3-register FULLY REVERSIBLE root extraction on V_48:
    - Operates on THREE arbitrary dirty d-pair registers (reg_slots[0], [1], [2]) on tape_blocks
      (ZERO clean d-pair target register!).
    - Uses ONLY O(log N + log q) clean scalar accumulators (acc_1, acc_digs) plus O(h log q)
      recursion stack for child lam_reg.
    - Stage 1: Forward root snake pass accumulates Lambda and Lambda * dig_k(x_root) mod 7.
    - Stage 2: Decodes x_root from (acc_1, acc_digs) and reversibly updates out_reg_box[0] ^= x_root.
    - Stage 3: Reverse root snake pass uncomputes acc_1 -> 0 and acc_digs -> 0^k, restoring all
      3 arbitrary dirty registers bit-for-bit.
    Returns (acc_1_rem, acc_digs_rem) so caller explicitly asserts zero residual auxiliary state."""
    N = mv["N"]
    n_dig = _base_q_digits_needed(N, 7)
    if node[0] == "leaf":
        out_reg_box[0] ^= node[1]
        return 0, (0,) * n_dig
    _, tag, L, R = node
    ftab = f_tabs[tag]
    dig_tab = []
    for z in range(N):
        tmp = z
        ds = []
        for _ in range(n_dig):
            ds.append(tmp % 7)
            tmp //= 7
        dig_tab.append(tuple(ds))

    acc_1 = [0]
    acc_digs = [0] * n_dig

    def _root_snake_pass(sign_mod7):
        for r in range(4):
            s_seq = (0, 1, 2, 3) if (r & 1) == 0 else (3, 2, 1, 0)
            s_step = 1 if (r & 1) == 0 else 5
            for idx_s, s in enumerate(s_seq):
                eL = _f7_eval_exp_slots(mv, tape_blocks, sigma, reg_slots[1], False)
                eR = _f7_eval_exp_slots(mv, tape_blocks, sigma, reg_slots[2], False)
                c = (sign_mod7 * DEC7_C[r] * DEC7_C[s]) % 7
                a1 = 0
                ad = [0] * n_dig
                for ei, row in zip(eL, ftab):
                    for z, er in zip(row, eR):
                        prod = ei * er
                        a1 += prod
                        dz = dig_tab[z]
                        for kd in range(n_dig):
                            ad[kd] += prod * dz[kd]
                acc_1[0] = (acc_1[0] + c * (a1 % 7)) % 7
                for kd in range(n_dig):
                    acc_digs[kd] = (acc_digs[kd] + c * (ad[kd] % 7)) % 7
                if check_active_ref is not None:
                    if active_indices_v48(tape_blocks, sigma) != check_active_ref:
                        raise RuntimeError("V48_ROOT_REV_ACTIVE_SET_BROKEN")
                if idx_s < 3:
                    st = _mv6_mul_node_reused_3reg(
                        mv, f_tabs, R, s_step, reg_slots, 2, 0, 1,
                        tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                    )
                    if st != 0:
                        raise RuntimeError("V48_ROOT_REV_CHILD_R_FAILED")
            if r < 3:
                st = _mv6_mul_node_reused_3reg(
                    mv, f_tabs, L, 1, reg_slots, 1, 0, 2,
                    tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                )
                if st != 0:
                    raise RuntimeError("V48_ROOT_REV_CHILD_L_FAILED")
        st = _mv6_mul_node_reused_3reg(
            mv, f_tabs, L, 3, reg_slots, 1, 0, 2,
            tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
        )
        if st != 0:
            raise RuntimeError("V48_ROOT_REV_CHILD_L_WRAP_FAILED")

    # Stage 1: Forward accumulation
    _root_snake_pass(1)
    if acc_1[0] == 0:
        raise RuntimeError("V48_ROOT_REV_LAMBDA_ZERO")
    # Stage 2: Reversible readout into designated clean output register
    lam_inv = INV7[acc_1[0]]
    x_root = 0
    place = 1
    for kd in range(n_dig):
        x_root += ((acc_digs[kd] * lam_inv) % 7) * place
        place *= 7
    out_reg_box[0] ^= x_root
    # Stage 3: Exact reverse accumulation to clean acc_1 -> 0 and acc_digs -> 0^k
    _root_snake_pass(6)
    return acc_1[0], tuple(acc_digs)


def _mv30_root_extract_rev_3reg(
    mv, f_tabs, node, out_reg_box, reg_slots, tape_blocks, sigma,
    stats=None, check_active_ref=None,
):
    """General-height 3-register FULLY REVERSIBLE root extraction on 3-prime V_960:
    - Operates on THREE arbitrary dirty d-pair registers (reg_slots[0], [1], [2]) on tape_blocks
      (ZERO clean d-pair target register!).
    - Uses ONLY O(log N + log 31) clean scalar accumulators, completely uncomputed back to 0!"""
    N = mv["N"]
    n_dig = _base_q_digits_needed(N, 31)
    if node[0] == "leaf":
        out_reg_box[0] ^= node[1]
        return 0, (0,) * n_dig
    _, tag, L, R = node
    ftab = f_tabs[tag]
    dig_tab = []
    for z in range(N):
        tmp = z
        ds = []
        for _ in range(n_dig):
            ds.append(tmp % 31)
            tmp //= 31
        dig_tab.append(tuple(ds))

    acc_1 = [0]
    acc_digs = [0] * n_dig

    def _root_snake_pass(sign_mod31):
        for r in range(8):
            s_seq = (0, 1, 2, 3, 4, 5, 6, 7) if (r & 1) == 0 else (7, 6, 5, 4, 3, 2, 1, 0)
            s_step = 1 if (r & 1) == 0 else 29
            for idx_s, s in enumerate(s_seq):
                eL = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, reg_slots[1])
                eR = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, reg_slots[2])
                c = (sign_mod31 * DEC31_C[r] * DEC31_C[s]) % 31
                a1 = 0
                ad = [0] * n_dig
                for ei, row in zip(eL, ftab):
                    for z, er in zip(row, eR):
                        prod = ei * er
                        a1 += prod
                        dz = dig_tab[z]
                        for kd in range(n_dig):
                            ad[kd] += prod * dz[kd]
                acc_1[0] = (acc_1[0] + c * (a1 % 31)) % 31
                for kd in range(n_dig):
                    acc_digs[kd] = (acc_digs[kd] + c * (ad[kd] % 31)) % 31
                if check_active_ref is not None:
                    if active_indices_v960(tape_blocks, sigma) != check_active_ref:
                        raise RuntimeError("V960_ROOT_REV_ACTIVE_SET_BROKEN")
                if idx_s < 7:
                    st = _mv30_mul_node_reused_3reg(
                        mv, f_tabs, R, s_step, reg_slots, 2, 0, 1,
                        tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                    )
                    if st != 0:
                        raise RuntimeError("V960_ROOT_REV_CHILD_R_FAILED")
            if r < 7:
                st = _mv30_mul_node_reused_3reg(
                    mv, f_tabs, L, 1, reg_slots, 1, 0, 2,
                    tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                )
                if st != 0:
                    raise RuntimeError("V960_ROOT_REV_CHILD_L_FAILED")
        st = _mv30_mul_node_reused_3reg(
            mv, f_tabs, L, 23, reg_slots, 1, 0, 2,
            tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
        )
        if st != 0:
            raise RuntimeError("V960_ROOT_REV_CHILD_L_WRAP_FAILED")

    _root_snake_pass(1)
    if acc_1[0] == 0:
        raise RuntimeError("V960_ROOT_REV_LAMBDA_ZERO")
    lam_inv = INV31[acc_1[0]]
    x_root = 0
    place = 1
    for kd in range(n_dig):
        x_root += ((acc_digs[kd] * lam_inv) % 31) * place
        place *= 31
    out_reg_box[0] ^= x_root
    _root_snake_pass(30)
    return acc_1[0], tuple(acc_digs)


def _mv_decode_parity_from_output_reg(mv, X_reg, Y_reg):
    """Genuine output-register Boolean oracle O_h(X_reg, Y_reg):
    Reads ONLY the computed output registers (X_reg, Y_reg) (initialized to (1^d, 0^d)),
    decodes the unique z in [N] satisfying (X_reg, Y_reg) == (gamma^{v_z}, 0^d) via the
    MV inner-product check, and returns h(z) = z & 1. Returns 0 if not a valid codeword."""
    if any(y != 0 for y in Y_reg) or any(x == 0 for x in X_reg):
        return 0
    e_vec = _mv_eval_exp_vec(mv, X_reg)
    hits = []
    for i, ei in enumerate(e_vec):
        # P(ei) == 1 iff ei == 1 (i.e. <u_i, v_z> == 0 mod 6)
        p_val = (DEC7_C[0] + DEC7_C[1] * ei + DEC7_C[2] * ei * ei + DEC7_C[3] * ei * ei * ei) % 7
        if p_val == 1:
            hits.append(i)
    if len(hits) != 1:
        return 0
    z = hits[0]
    # Verify full codeword match X_reg == gamma^{v_z}
    for l in range(mv["d"]):
        if X_reg[l] != GAMMA7_POW[mv["V_mat"][z][l]]:
            return 0
    return z & 1


def _run_v48_coherent_qcspace_subsuite():
    """Execute the 11 coherent unitary V_48 QCSPACE checks (Theorem 9)."""
    # 1. Exhaustive elementary bijection check on F_7^2
    bij_ok = True
    for g in range(1, 7):
        g_inv = INV7[g]
        seen_leaf, seen_sh1, seen_sh2, seen_swap = set(), set(), set(), set()
        for x in range(7):
            for y in range(7):
                seen_leaf.add(((g * x) % 7, (g_inv * y) % 7))
                seen_sh1.add((x, (y + g * x) % 7))
                seen_sh2.add(((x - g_inv * y) % 7, y))
                seen_swap.add((y, (-x) % 7))
        if len(seen_leaf) != 49 or len(seen_sh1) != 49 or len(seen_sh2) != 49 or len(seen_swap) != 49:
            bij_ok = False
    record_inner_witness(6 * 49)
    check(bij_ok, "sec5_thm9_elementary_sl2_f7_gates_exact_bijections_294")

    mv8 = build_grolmusz_z6_mv(8)
    N8 = mv8["N"]
    d8 = mv8["d"]
    f_tabs = {tag: _mv_build_ftab(tag, N8) for tag in (1, 2, 3)}

    # 2. Verify strict injectivity of clean output encoding z -> (gamma^{v_z}, 0^d) & decoder
    inj_ok = True
    seen_cw = set()
    for z in range(N8):
        cw = tuple(GAMMA7_POW[mv8["V_mat"][z][l]] for l in range(d8))
        if cw in seen_cw:
            inj_ok = False
        seen_cw.add(cw)
        if _mv_decode_parity_from_output_reg(mv8, cw, (0,) * d8) != (z & 1):
            inj_ok = False
    # Also verify uncomputed (1^d, 0^d) is NOT a valid codeword (decodes to 0)
    if _mv_decode_parity_from_output_reg(mv8, (1,) * d8, (0,) * d8) != 0:
        inj_ok = False
    record_inner_witness(N8)
    check(inj_ok, "sec5_thm9_injective_output_encoding_and_register_decoder_56")

    # 3. Live 16-branch coherent Q(zeta_8) execution on valid-domain raw core WITH GENUINE
    #    output-register phase oracle O_h(X_r, Y_r) + broken-identity negative control
    in_pairs = ((13, 41), (7, 52), (2, 19), (44, 5))
    # Independent classical expected targets
    indep_f_vals = tuple(_mv_true_eval(("int", 1, ("leaf", lx), ("leaf", rx)), N8) for lx, rx in in_pairs)
    indep_parities = tuple(v & 1 for v in indep_f_vals)
    check(sum(indep_parities) in (1, 2, 3), "sec5_thm9_superposed_inputs_nontrivial_phase_oracle")

    alpha_sv = (
        qo_scale_frac(QO_ONE, FHALF),
        qo_scale_frac(QO_OMEGA, FHALF),
        qo_scale_frac(QO_I, FHALF),
        qo_scale_frac(QO_OMEGA3, FHALF),
    )
    beta_sv = (
        QO_INV_SQRT2,
        qo_scale_frac(QO_ONE, FHALF),
        qo_scale_frac(qo_mul(QO_OMEGA, QO_INV_SQRT2), FHALF),
        qo_scale_frac(qo_mul(QO_OMEGA3, QO_INV_SQRT2), FHALF),
    )

    cat_branches = tuple(_make_cat_pool(d8, 1, seed_offset=c * 13 + 1) for c in range(4))
    X0_clean = (1,) * d8
    Y0_clean = (0,) * d8

    lam_observed = [[0] * 4 for _ in range(4)]
    mid_states = {}
    after_kickback_states = {}
    bad_identity_states = {}
    for ix, (lx, rx) in enumerate(in_pairs):
        nd = ("int", 1, ("leaf", lx), ("leaf", rx))
        for ic in range(4):
            amp = qo_mul(alpha_sv[ix], beta_sv[ic])
            pool = _snap_cat_pool(cat_branches[ic])
            X_r, Y_r = list(X0_clean), list(Y0_clean)
            lam_log = []
            lam_rem = _mv_mul_node(mv8, f_tabs, nd, 1, X_r, Y_r, pool, 0, record_lam=lam_log)
            lam_observed[ix][ic] = lam_log[0]
            key_mid = (ix, tuple(X_r), tuple(Y_r), ic if pool == cat_branches[ic] else -1, lam_rem)
            mid_states[key_mid] = qo_add(mid_states.get(key_mid, QO_ZERO), amp)

            # GENUINE output-register Boolean oracle reading ONLY (X_r, Y_r)
            ph_bit = _mv_decode_parity_from_output_reg(mv8, X_r, Y_r)
            amp_ph = qo_neg(amp) if ph_bit else amp
            lam_rem2 = _mv_mul_node(mv8, f_tabs, nd, 5, X_r, Y_r, pool, 0)
            key_fin = (
                ix,
                1 if (tuple(X_r) == X0_clean and tuple(Y_r) == Y0_clean) else 0,
                ic if pool == cat_branches[ic] else -1,
                lam_rem2,
            )
            after_kickback_states[key_fin] = qo_add(after_kickback_states.get(key_fin, QO_ZERO), amp_ph)

            # Broken identity negative control: U_bad = I leaves (X0_clean, Y0_clean) unchanged!
            bad_ph_bit = _mv_decode_parity_from_output_reg(mv8, X0_clean, Y0_clean)
            amp_bad = qo_neg(amp) if bad_ph_bit else amp
            bad_identity_states[(ix, 1, ic, 0)] = qo_add(bad_identity_states.get((ix, 1, ic, 0), QO_ZERO), amp_bad)
    record_inner_witness(16 * 2)

    distinct_lams = len({lam_observed[ix][ic] for ix in range(4) for ic in range(4)})
    check(distinct_lams == 6, "sec5_thm9_exact_all_6_distinct_lambdas_exercised")

    # Catalyst reduced density matrix after U_MV
    rho_cat_mid = [[QO_ZERO] * 4 for _ in range(4)]
    mid_norm2 = QO_ZERO
    all_anc_zero_mid = True
    by_comp_mid = {}
    for (ix, X_t, Y_t, ic_out, lam_rem), amp in mid_states.items():
        mid_norm2 = qo_add(mid_norm2, qo_abs2(amp))
        if lam_rem != 0 or ic_out < 0:
            all_anc_zero_mid = False
        ck = (ix, X_t, Y_t, lam_rem)
        by_comp_mid.setdefault(ck, {})[ic_out] = amp
    for comp_map in by_comp_mid.values():
        for c1, a1 in comp_map.items():
            for c2, a2 in comp_map.items():
                rho_cat_mid[c1][c2] = qo_add(rho_cat_mid[c1][c2], qo_mul(a1, qo_conj(a2)))
    check(
        all_anc_zero_mid and mid_norm2 == QO_ONE
        and dm_pure_fidelity_qo(rho_cat_mid, beta_sv) == QO_ONE
        and dm_purity_qo(rho_cat_mid) == QO_ONE,
        "sec5_thm9_16branch_coherent_umv_exact_unitarity_and_catalyst_fidelity_1",
    )

    # Compare genuine output-register kickback against INDEPENDENT classical target + verify broken identity fails!
    target_alpha = tuple(qo_neg(alpha_sv[ix]) if indep_parities[ix] else alpha_sv[ix] for ix in range(4))
    kickback_exact = all(
        after_kickback_states.get((ix, 1, ic, 0), QO_ZERO) == qo_mul(target_alpha[ix], beta_sv[ic])
        for ix in range(4) for ic in range(4)
    ) and len(after_kickback_states) == 16
    bad_id_caught = any(
        bad_identity_states.get((ix, 1, ic, 0), QO_ZERO) != qo_mul(target_alpha[ix], beta_sv[ic])
        for ix in range(4) for ic in range(4)
    )
    check(
        kickback_exact and bad_id_caught,
        "sec5_thm9_genuine_output_reg_kickback_exact_and_broken_identity_caught",
    )

    # 4. Live Omitted-Pass-0^{-1} Negative Control: exact F == 1/2, purity == 55/128
    #    PLUS live fixed-catalyst control proving variation across x alone preserves purity == 1
    by_comp_leak = {}
    for ix, (lx, rx) in enumerate(in_pairs):
        nd = ("int", 1, ("leaf", lx), ("leaf", rx))
        for ic in range(4):
            amp = qo_mul(alpha_sv[ix], beta_sv[ic])
            pool = _snap_cat_pool(cat_branches[ic])
            X_r, Y_r = list(X0_clean), list(Y0_clean)
            lam_leaked = _mv_mul_node(mv8, f_tabs, nd, 1, X_r, Y_r, pool, 0, skip_uncompute_lam=True)
            ck = (ix, tuple(X_r), tuple(Y_r), lam_leaked)
            by_comp_leak.setdefault(ck, {})[ic] = amp
    record_inner_witness(16)
    rho_cat_leak = [[QO_ZERO] * 4 for _ in range(4)]
    for comp_map in by_comp_leak.values():
        for c1, a1 in comp_map.items():
            for c2, a2 in comp_map.items():
                rho_cat_leak[c1][c2] = qo_add(rho_cat_leak[c1][c2], qo_mul(a1, qo_conj(a2)))
    fid_cat_leak = dm_pure_fidelity_qo(rho_cat_leak, beta_sv)
    pur_cat_leak = dm_purity_qo(rho_cat_leak)
    check(
        fid_cat_leak == (FHALF, F0, F0, F0) and pur_cat_leak == (Fraction(55, 128), F0, F0, F0),
        "sec5_thm9_negctrl_leaked_lambda_exact_fid_half_purity_55_128",
    )

    # fixed-catalyst control: beta = (1, 0, 0, 0), lambda varies across inputs ({2, 6, 1}),
    # yet catalyst remains pure with fidelity == 1 and purity == 1!
    fixed_c0_lams = {lam_observed[ix][0] for ix in range(4)}
    rho_fixed_c0 = QO_ZERO
    for ix in range(4):
        rho_fixed_c0 = qo_add(rho_fixed_c0, qo_abs2(alpha_sv[ix]))
    # 1x1 reduced catalyst matrix is [[sum_x |alpha_x|^2]] = [[1]]
    check(
        len(fixed_c0_lams) == 3 and rho_fixed_c0 == QO_ONE
        and dm_purity_qo([[rho_fixed_c0]]) == QO_ONE
        and dm_pure_fidelity_qo([[rho_fixed_c0]], (QO_ONE,)) == QO_ONE,
        "sec5_thm9_fixed_catalyst_control_input_lambda_variation_keeps_purity_1",
    )

    # 5. Live 16-branch Coherent Superposition on UNRESTRICTED Binary Catalytic Tapes
    #    4 inputs x 4 unrestricted binary tapes exercising ALL 4 DISTINCT canonical masks
    #    sigma* = (0, 16, 32, 48), uncomputing BOTH |M> -> |0^6> and |Lambda> -> |0>!
    R_h1 = 2 * d8
    K_h1 = ceil_div_int(4 * R_h1, 3)
    bin_cat_branches = (
        tuple([0] * K_h1),
        tuple([63] * K_h1),
        tuple([32] * 35 + [48] * 40 + [16] * (K_h1 - 75)),
        tuple([16, 32, 48] * (K_h1 // 3)),
    )
    bin_sigmas = tuple(find_xor_mask_v48(b_t, R_h1) for b_t in bin_cat_branches)
    bin_by_comp = {}
    bin_kickback = {}
    bin_anc_all_zero = True
    for ix, (lx, rx) in enumerate(in_pairs):
        nd = ("int", 1, ("leaf", lx), ("leaf", rx))
        for ic in range(4):
            amp = qo_mul(alpha_sv[ix], beta_sv[ic])
            buf = list(bin_cat_branches[ic])
            sig = find_xor_mask_v48(buf, R_h1)
            act = active_indices_v48(buf, sig)
            lvl = [(act[:d8], act[d8 : 2 * d8])]
            X_r, Y_r = list(X0_clean), list(Y0_clean)
            lam_r = _mv_mul_node_bintape(mv8, f_tabs, nd, 1, X_r, Y_r, buf, sig, lvl, 0)
            sig_uncomp = sig ^ find_xor_mask_v48(buf, R_h1)
            if lam_r != 0 or sig_uncomp != 0 or tuple(buf) != bin_cat_branches[ic]:
                bin_anc_all_zero = False
            ck = (ix, tuple(X_r), tuple(Y_r), lam_r, sig_uncomp)
            bin_by_comp.setdefault(ck, {})[ic] = amp

            # Genuine output-register phase oracle + reverse uncompute on unrestricted binary tape!
            ph_b = _mv_decode_parity_from_output_reg(mv8, X_r, Y_r)
            amp_p = qo_neg(amp) if ph_b else amp
            sig2 = find_xor_mask_v48(buf, R_h1)
            act2 = active_indices_v48(buf, sig2)
            lvl2 = [(act2[:d8], act2[d8 : 2 * d8])]
            lam_r2 = _mv_mul_node_bintape(mv8, f_tabs, nd, 5, X_r, Y_r, buf, sig2, lvl2, 0)
            sig_uncomp2 = sig2 ^ find_xor_mask_v48(buf, R_h1)
            k_fin = (
                ix,
                1 if (tuple(X_r) == X0_clean and tuple(Y_r) == Y0_clean) else 0,
                ic if tuple(buf) == bin_cat_branches[ic] else -1,
                lam_r2,
                sig_uncomp2,
            )
            bin_kickback[k_fin] = qo_add(bin_kickback.get(k_fin, QO_ZERO), amp_p)
    record_inner_witness(16 * 2)
    rho_bin_cat = [[QO_ZERO] * 4 for _ in range(4)]
    for comp_map in bin_by_comp.values():
        for c1, a1 in comp_map.items():
            for c2, a2 in comp_map.items():
                rho_bin_cat[c1][c2] = qo_add(rho_bin_cat[c1][c2], qo_mul(a1, qo_conj(a2)))
    bin_kb_exact = all(
        bin_kickback.get((ix, 1, ic, 0, 0), QO_ZERO) == qo_mul(target_alpha[ix], beta_sv[ic])
        for ix in range(4) for ic in range(4)
    ) and len(bin_kickback) == 16
    check(
        bin_anc_all_zero and bin_sigmas == (0, 16, 32, 48)
        and dm_pure_fidelity_qo(rho_bin_cat, beta_sv) == QO_ONE
        and dm_purity_qo(rho_bin_cat) == QO_ONE
        and bin_kb_exact,
        "sec5_thm9_16branch_unrestricted_binary_tape_all_4_masks_coherent_fid1",
    )

    # 6. Live 4-Branch Height-2 Coherent QCSPACE Lifts:
    #    (a) Raw field-register core (_mv_mul_node) on mv8 (N=56, d=37) with branchwise target verification;
    #    (b) Level-allocated unrestricted binary-tape (_mv_mul_node_bintape) on mv8 (N=56, d=37, 1,188-bit V_48 tapes).
    h2_in = (
        ("int", 1, ("int", 2, ("leaf", 13), ("leaf", 41)), ("int", 3, ("leaf", 7), ("leaf", 52))),
        ("int", 1, ("int", 2, ("leaf", 0), ("leaf", 55)), ("int", 3, ("leaf", 28), ("leaf", 14))),
    )
    h2_wants = tuple(_mv_true_eval(nd2, N8) for nd2 in h2_in)
    h2_cats = (_make_cat_pool(d8, 2, seed_offset=2), _make_cat_pool(d8, 2, seed_offset=29))
    h2_beta = (QO_INV_SQRT2, qo_mul(QO_OMEGA, QO_INV_SQRT2))
    h2_by_comp = {}
    h2_branch_targets_ok = True
    for ix, nd2 in enumerate(h2_in):
        want_z = h2_wants[ix]
        X_want = tuple(GAMMA7_POW[mv8["V_mat"][want_z][l]] for l in range(d8))
        for ic in range(2):
            amp = qo_mul(QO_INV_SQRT2, h2_beta[ic])
            pool = _snap_cat_pool(h2_cats[ic])
            X_r, Y_r = list(X0_clean), list(Y0_clean)
            lam_r = _mv_mul_node(mv8, f_tabs, nd2, 1, X_r, Y_r, pool, 0)
            if (
                lam_r != 0 or pool != h2_cats[ic]
                or tuple(X_r) != X_want or tuple(Y_r) != Y0_clean
                or _mv_decode_parity_from_output_reg(mv8, X_r, Y_r) != (want_z & 1)
            ):
                h2_branch_targets_ok = False
            ck = (ix, tuple(X_r), tuple(Y_r), lam_r)
            h2_by_comp.setdefault(ck, {})[ic] = amp
    record_inner_witness(4)
    rho_h2_cat = [[QO_ZERO] * 2 for _ in range(2)]
    for comp_map in h2_by_comp.values():
        for c1, a1 in comp_map.items():
            for c2, a2 in comp_map.items():
                rho_h2_cat[c1][c2] = qo_add(rho_h2_cat[c1][c2], qo_mul(a1, qo_conj(a2)))
    check(
        h2_branch_targets_ok
        and dm_pure_fidelity_qo(rho_h2_cat, h2_beta) == QO_ONE
        and dm_purity_qo(rho_h2_cat) == QO_ONE,
        "sec5_thm9_height2_4branch_raw_core_nested_coherent_and_branchwise_targets_exact",
    )

    # (b) Genuine 4-branch level-allocated unrestricted binary-tape coherent H2 lift on V_48 (1,188-bit tapes)!
    R_h2_bin = 4 * d8  # 148 virtual pairs across 2 tree levels
    K_h2_bin = ceil_div_int(4 * R_h2_bin, 3)  # 198 raw 6-bit blocks = 1,188 bits
    h2_bin_tapes = (tuple([0] * K_h2_bin), tuple([63] * K_h2_bin))
    h2_bin_sigs = tuple(find_xor_mask_v48(tp, R_h2_bin) for tp in h2_bin_tapes)
    h2_bin_comp = {}
    h2_bin_ok = True
    for ix, tr in enumerate(h2_in):
        want_z = h2_wants[ix]
        X_want = tuple(GAMMA7_POW[mv8["V_mat"][want_z][l]] for l in range(d8))
        for ic in range(2):
            amp = qo_mul(QO_INV_SQRT2, h2_beta[ic])
            buf = list(h2_bin_tapes[ic])
            sig = find_xor_mask_v48(buf, R_h2_bin)
            act = active_indices_v48(buf, sig)
            lvl_sl = [(act[:d8], act[d8 : 2 * d8]), (act[2 * d8 : 3 * d8], act[3 * d8 : 4 * d8])]
            X_r, Y_r = list(X0_clean), list(Y0_clean)
            lam_r = _mv_mul_node_bintape(mv8, f_tabs, tr, 1, X_r, Y_r, buf, sig, lvl_sl, 0)
            sig_un = sig ^ find_xor_mask_v48(buf, R_h2_bin)
            if (
                lam_r != 0 or sig_un != 0 or tuple(buf) != h2_bin_tapes[ic]
                or tuple(X_r) != X_want or tuple(Y_r) != Y0_clean
                or _mv_decode_parity_from_output_reg(mv8, X_r, Y_r) != (want_z & 1)
            ):
                h2_bin_ok = False
            ck = (ix, tuple(X_r), tuple(Y_r), lam_r, sig_un)
            h2_bin_comp.setdefault(ck, {})[ic] = amp
    record_inner_witness(4)
    rho_h2_bin = [[QO_ZERO] * 2 for _ in range(2)]
    for comp_map in h2_bin_comp.values():
        for c1, a1 in comp_map.items():
            for c2, a2 in comp_map.items():
                rho_h2_bin[c1][c2] = qo_add(rho_h2_bin[c1][c2], qo_mul(a1, qo_conj(a2)))
    check(
        h2_bin_ok and h2_bin_sigs == (0, 16)
        and dm_pure_fidelity_qo(rho_h2_bin, h2_beta) == QO_ONE
        and dm_purity_qo(rho_h2_bin) == QO_ONE,
        "sec5_thm9_height2_4branch_bintape_v48_level_allocated_coherent_fid1",
    )

    return {
        "v48_raw_16branch_coherent": {
            "distinct_lambdas": distinct_lams,
            "catalyst_fidelity": 1,
            "catalyst_purity": 1,
            "output_reg_kickback_exact": True,
            "broken_identity_caught": True,
        },
        "v48_negctrl_leaked_lambda": {
            "catalyst_fidelity": str(fid_cat_leak[0]),
            "catalyst_purity": str(pur_cat_leak[0]),
            "fixed_catalyst_control_purity": 1,
            "fixed_catalyst_distinct_lams": len(fixed_c0_lams),
        },
        "v48_16branch_unrestricted_bintape": {
            "masks_exercised": bin_sigmas,
            "catalyst_fidelity": 1,
            "catalyst_purity": 1,
            "mask_and_lam_uncomputed": True,
            "output_reg_kickback_exact": True,
        },
        "v48_height2_4branch_targets_and_fidelity_1": list(h2_wants),
        "sub_record": (
            f"SEC5_V48_16B_OUTREG_FID1|LEAK_1_2_55_128|BIN_16B_SIG:{bin_sigmas}|H2_4B_WANTS:{h2_wants}"
        ),
    }


def run_module_5_3reg_reuse_and_coherent_qcspace():
    set_section("M5_SEC5_3REG_REUSE_COHERENT_QCSPACE_AND_LEDGER")
    records = []
    # ------------------------------------------------------------------
    # 1. Theorem 8: HPR-Style 3-Register Reuse on Equivariant V_48 (h = 1, 2, 3)
    #    with post-shear & root-step active-set checkpoints across all advertised positive Module 5 branches
    # ------------------------------------------------------------------
    mv12 = build_crt_sum_m6_mv()
    f_tabs12 = {tag: tuple(tuple(_mv_f_small(tag, i, j, 12) for j in range(12)) for i in range(12)) for tag in (1, 2, 3)}
    mv12_ok = True
    mv12_off = set()
    for i in range(12):
        for j in range(12):
            ip = sum(c * mv12["V_mat"][j][l] for l, c in mv12["U_nz"][i]) % 6
            if i == j:
                if ip != 0:
                    mv12_ok = False
            else:
                mv12_off.add(ip)
    check(mv12_ok and mv12_off == {1, 3, 4}, "sec5_3reg_mv12_d5_exhaustive_exact")

    d12 = 5
    R_3reg = 3 * d12  # 15 pairs (reg0, reg1, reg2 -- all 3 dirty!)
    K_3reg = ceil_div_int(4 * R_3reg, 3)  # 20 raw 6-bit blocks = 120 bits

    t_h1 = ("int", 1, ("leaf", 3), ("leaf", 10))
    t_h2_bal = ("int", 1, ("int", 2, ("leaf", 2), ("leaf", 9)), ("int", 3, ("leaf", 5), ("leaf", 11)))
    t_h3_spine = (
        "int", 1,
        ("int", 2, ("int", 3, ("leaf", 1), ("leaf", 8)), ("leaf", 6)),
        ("leaf", 11),
    )

    # golden pins for exact mid-shear zero-X event totals + full active-set check!
    reuse_h_summary = {}
    for t_lbl, tree_nd, want_calls, want_x0_tot in (
        ("h1", t_h1, 81, 45),
        ("h2_bal", t_h2_bal, 6481, 3250),
        ("h3_spine", t_h3_spine, 33681, 8455),
    ):
        want_val = _mv_eval_small(tree_nd, 12)
        h_ok = True
        mid_x0_seen = 0
        all_adv_tapes = (
            [0] * K_3reg,
            [63] * K_3reg,
            [32] * 7 + [48] * 8 + [16] * (K_3reg - 15),
            [16, 32, 48] * (K_3reg // 3) + [16, 32],
        )
        adv_tapes = all_adv_tapes[:2] if t_lbl == "h3_spine" else all_adv_tapes
        want_masks = {0, 16} if t_lbl == "h3_spine" else {0, 16, 32, 48}
        sigs_seen = set()
        for raw_t in adv_tapes:
            buf = list(raw_t)
            snap = list(raw_t)
            sig = find_xor_mask_v48(buf, R_3reg)
            sigs_seen.add(sig)
            act = active_indices_v48(buf, sig)
            reg_slots = (act[:5], act[5:10], act[10:15])
            orig_reg0 = [phi_v48_dec(buf[t] ^ sig) for t in reg_slots[0]]
            orig_cat1 = [buf[t] for t in reg_slots[1]]
            orig_cat2 = [buf[t] for t in reg_slots[2]]
            st = {"calls": 0}
            # Post-shear active-set checkpoints enabled on EVERY advertised positive Module 5 branch!
            lam_r = _mv6_mul_node_reused_3reg(
                mv12, f_tabs12, tree_nd, 1, reg_slots, 0, 1, 2,
                buf, sig, stats=st, check_active_ref=act,
            )
            mid_x0_seen += st.get("mid_shear_x_zero_events", 0)
            after_reg0 = [phi_v48_dec(buf[t] ^ sig) for t in reg_slots[0]]
            want_reg0 = [
                (
                    (orig_reg0[l][0] * GAMMA7_POW[mv12["V_mat"][want_val][l]]) % 7,
                    (orig_reg0[l][1] * GAMMA7_POW[(-mv12["V_mat"][want_val][l]) % 6]) % 7,
                )
                for l in range(d12)
            ]
            if (
                lam_r != 0 or st["calls"] != want_calls or after_reg0 != want_reg0
                or [buf[t] for t in reg_slots[1]] != orig_cat1
                or [buf[t] for t in reg_slots[2]] != orig_cat2
            ):
                h_ok = False
            lam_u = _mv6_mul_node_reused_3reg(
                mv12, f_tabs12, tree_nd, 5, reg_slots, 0, 1, 2,
                buf, sig, check_active_ref=act,
            )
            if lam_u != 0 or buf != snap or (sig ^ find_xor_mask_v48(buf, R_3reg)) != 0:
                h_ok = False
        record_inner_witness(len(adv_tapes) * 2)
        check(
            h_ok and sigs_seen == want_masks and mid_x0_seen == want_x0_tot,
            f"sec5_3reg_v48_3reg_reused_{t_lbl}_calls{want_calls}_x0_{want_x0_tot}_all_monitored",
        )
        reuse_h_summary[t_lbl] = {"calls": want_calls, "mid_x0_events": mid_x0_seen, "pairs": R_3reg}

    # Demonstrated failure of naive raw-core evaluation rule on tested instance
    # (pinned exact counts: raw returns -1 after 2,610 calls, 501 zero-X, 1 zero-lam; V_48 returns 0 after 6,481 calls, 1,281 zero-X, 0 zero-lam)
    buf_raw = [phi_v48_enc(1, 0)] * 15 + [0] * (K_3reg - 15)
    sig_raw = 0
    act_raw = active_indices_v48(buf_raw, sig_raw)
    reg_raw = (act_raw[:5], act_raw[5:10], act_raw[10:15])
    st_raw = {"calls": 0}
    res_raw = _mv6_mul_node_reused_3reg(
        mv12, f_tabs12, t_h2_bal, 1, reg_raw, 0, 1, 2,
        list(buf_raw), sig_raw, stats=st_raw, raw_core_mode=True,
    )
    buf_v48_same = list(buf_raw)
    st_v48_same = {"calls": 0}
    res_v48_same = _mv6_mul_node_reused_3reg(
        mv12, f_tabs12, t_h2_bal, 1, reg_raw, 0, 1, 2,
        buf_v48_same, sig_raw, stats=st_v48_same, check_active_ref=act_raw, raw_core_mode=False,
    )
    check(
        res_raw == -1 and st_raw["calls"] == 2610
        and st_raw.get("mid_shear_x_zero_events", 0) == 501
        and st_raw.get("lam_zero_hits", 0) == 1
        and res_v48_same == 0 and st_v48_same["calls"] == 6481
        and st_v48_same.get("mid_shear_x_zero_events", 0) == 1281
        and st_v48_same.get("lam_zero_hits", 0) == 0,
        "sec5_3reg_negctrl_naive_raw_core_2610_501_1_vs_v48_6481_1281_0",
    )

    # Mandatory Regression: Fixed-stored-mask active-set invariance vs. canonical mask shift!
    # 20-block V_48 tape [50]*6 + [0]*14 has initial canonical mask sigma* = 16; after leaf(0) exp=1 on reg0,
    # tape becomes [22, 50, 22, 50, 50, 50] + [0]*14 where A_16 is identically preserved, yet canonical
    # find_xor_mask_v48(tape, 15) jumps to 0 != 16 (and returns to 16 only after full tape restoration)!
    tape_maskshift = [50] * 6 + [0] * 14
    snap_maskshift = list(tape_maskshift)
    sig0_maskshift = find_xor_mask_v48(tape_maskshift, R_3reg)
    act0_maskshift = active_indices_v48(tape_maskshift, sig0_maskshift)
    reg_maskshift = (act0_maskshift[:5], act0_maskshift[5:10], act0_maskshift[10:15])
    rc_fwd_maskshift = _mv6_mul_node_reused_3reg(
        mv12, f_tabs12, ("leaf", 0), 1, reg_maskshift, 0, 1, 2, tape_maskshift, sig0_maskshift,
    )
    mid_tape_maskshift = list(tape_maskshift)
    want_mid_maskshift = [22, 50, 22, 50, 50, 50] + [0] * 14
    act_mid_maskshift = active_indices_v48(tape_maskshift, sig0_maskshift)
    sig_mid_canon = find_xor_mask_v48(tape_maskshift, R_3reg)
    rc_inv_maskshift = _mv6_mul_node_reused_3reg(
        mv12, f_tabs12, ("leaf", 0), 5, reg_maskshift, 0, 1, 2, tape_maskshift, sig0_maskshift,
    )
    sig_fin_canon = find_xor_mask_v48(tape_maskshift, R_3reg)
    check(
        sig0_maskshift == 16 and rc_fwd_maskshift == 0
        and mid_tape_maskshift == want_mid_maskshift
        and act_mid_maskshift == act0_maskshift
        and sig_mid_canon == 0 and sig_mid_canon != sig0_maskshift
        and rc_inv_maskshift == 0 and tape_maskshift == snap_maskshift
        and sig_fin_canon == 16,
        "sec5_3reg_regression_fixed_stored_mask_invariant_vs_canonical_mask_shift",
    )

    # Regression for Procedure 1 multiplicative factors X, Y in the 3 shears (over F_7, g = 1):
    # Omitting the current multiplicative coordinates turns shears into translations:
    #   (i) On (0, -1) = (0, 6) in V_48: first translation hits (0, 0) outside V_48!
    #   (ii) On (1, 0): translation sequence gives (1,0)->(1,1)->(0,1)->(0,2)->(2,0) != (1,0)!
    # By contrast, the true multiplicative SL_2(F_7) 3-shear maps (1,0)->(1,0) and (0,6)->(0,6) strictly inside V_48.
    def _apply_defective_translation_3shear(x0, y0, g_val, p_mod):
        gi = mod_inv_prime(g_val, p_mod)
        x1, y1 = x0, (y0 + g_val) % p_mod
        s1 = (x1, y1)
        x2, y2 = (x1 - gi) % p_mod, y1
        x3, y3 = x2, (y2 + g_val) % p_mod
        return s1, (y3, (-x3) % p_mod)

    def _apply_true_mult_3shear(x0, y0, g_val, p_mod):
        gi = mod_inv_prime(g_val, p_mod)
        x1, y1 = x0, (y0 + g_val * x0) % p_mod
        x2, y2 = (x1 - gi * y1) % p_mod, y1
        x3, y3 = x2, (y2 + g_val * x2) % p_mod
        return (x1, y1), (y3, (-x3) % p_mod)

    bad_s1_06, _ = _apply_defective_translation_3shear(0, 6, 1, 7)
    _, bad_fin_10 = _apply_defective_translation_3shear(1, 0, 1, 7)
    ok_s1_06, ok_fin_06 = _apply_true_mult_3shear(0, 6, 1, 7)
    _, ok_fin_10 = _apply_true_mult_3shear(1, 0, 1, 7)
    check(
        bad_s1_06 == (0, 0) and bad_fin_10 == (2, 0) and bad_fin_10 != (1, 0)
        and ok_s1_06 == (0, 6) and ok_fin_06 == (0, 6) and ok_fin_10 == (1, 0),
        "sec5_3reg_regression_procedure1_requires_multiplicative_xy_shear_factors",
    )

    # ------------------------------------------------------------------
    # 2. General-Height ZERO-CLEAN-TARGET
    #    3-Register Reversible Root Extraction on V_48 (h=0,1,2 + 16-Branch Coherent!)
    # ------------------------------------------------------------------
    # (a) Classical arbitrary-dirty-tape reversible root extraction at h=0, h=1, h=2 (balanced)
    #     across ALL 4 canonical masks {0, 16, 32, 48}, checking forward + inverse + zero residual accumulators!
    v48_rev_root_ok = True
    v48_rev_masks = set()
    rev_tapes_v48 = (
        [0] * K_3reg,
        [63] * K_3reg,
        [32] * 7 + [48] * 8 + [16] * (K_3reg - 15),
        [16, 32, 48] * (K_3reg // 3) + [16, 32],
    )
    for tree_rt in (("leaf", 7), t_h1, t_h2_bal):
        want_rt = _mv_eval_small(tree_rt, 12)
        for raw_t in rev_tapes_v48:
            buf = list(raw_t)
            snap = list(raw_t)
            sig = find_xor_mask_v48(buf, R_3reg)
            v48_rev_masks.add(sig)
            act = active_indices_v48(buf, sig)
            reg_sl = (act[:5], act[5:10], act[10:15])
            out_box = [0]
            a1_f, ad_f = _mv6_root_extract_rev_3reg(
                mv12, f_tabs12, tree_rt, out_box, reg_sl, buf, sig, check_active_ref=act,
            )
            if out_box[0] != want_rt or a1_f != 0 or ad_f != (0, 0) or buf != snap:
                v48_rev_root_ok = False
            # Inverse call (self-inverse XOR) must return out_box back to 0 and restore all dirty registers!
            a1_i, ad_i = _mv6_root_extract_rev_3reg(
                mv12, f_tabs12, tree_rt, out_box, reg_sl, buf, sig, check_active_ref=act,
            )
            if out_box[0] != 0 or a1_i != 0 or ad_i != (0, 0) or buf != snap or (sig ^ find_xor_mask_v48(buf, R_3reg)) != 0:
                v48_rev_root_ok = False
    record_inner_witness(3 * 4 * 2)
    check(
        v48_rev_root_ok and v48_rev_masks == {0, 16, 32, 48},
        "sec5_3reg_v48_zero_clean_target_3reg_rev_root_h0_h1_h2bal_all4masks_exact",
    )

    # (b) 16-Branch Coherent Q(zeta_8) Height-2 Superposition on V_48 with ZERO Clean d-Pair Target!
    #     ALL 3d = 15 pairs live on the arbitrary dirty binary tape (K = 20 blocks = 120 dirty bits)!
    #     Clean output is ONLY a single 4-bit scalar register out_reg in {0..11} (+ 3 F_7 scalar accumulators)!
    alpha_sv = (
        qo_scale_frac(QO_ONE, FHALF),
        qo_scale_frac(QO_OMEGA, FHALF),
        qo_scale_frac(QO_I, FHALF),
        qo_scale_frac(QO_OMEGA3, FHALF),
    )
    beta_sv = (
        QO_INV_SQRT2,
        qo_scale_frac(QO_ONE, FHALF),
        qo_scale_frac(qo_mul(QO_OMEGA, QO_INV_SQRT2), FHALF),
        qo_scale_frac(qo_mul(QO_OMEGA3, QO_INV_SQRT2), FHALF),
    )
    h2_trees = (
        ("int", 1, ("int", 2, ("leaf", 2), ("leaf", 9)), ("leaf", 5)),
        ("int", 1, ("int", 2, ("leaf", 3), ("leaf", 9)), ("leaf", 7)),
        ("int", 1, ("int", 2, ("leaf", 5), ("leaf", 11)), ("leaf", 1)),
        ("int", 1, ("int", 2, ("leaf", 10), ("leaf", 6)), ("leaf", 8)),
    )
    h2_wants = tuple(_mv_eval_small(tr, 12) for tr in h2_trees)
    h2_parities = tuple(v & 1 for v in h2_wants)
    # Independently pin BOTH literal root tuple (1, 10, 8, 7) AND parities (1, 0, 0, 1) before expected state!
    check(
        h2_wants == (1, 10, 8, 7) and h2_parities == (1, 0, 0, 1),
        "sec5_3reg_h2_coherent_roots_1_10_8_7_and_parities_1_0_0_1_pinned",
    )

    cat_tapes_h2 = tuple(tuple(t) for t in rev_tapes_v48)
    cat_sigs_h2 = tuple(find_xor_mask_v48(ct, R_3reg) for ct in cat_tapes_h2)
    st_h2_mid = {}
    st_h2_kick = {}
    h2_coh_ok = True
    for ix, tr in enumerate(h2_trees):
        for ic, ct in enumerate(cat_tapes_h2):
            amp = qo_mul(alpha_sv[ix], beta_sv[ic])
            buf = list(ct)
            sig = find_xor_mask_v48(buf, R_3reg)
            act = active_indices_v48(buf, sig)
            reg_sl = (act[:5], act[5:10], act[10:15])
            out_box = [0]
            a1_1, ad_1 = _mv6_root_extract_rev_3reg(
                mv12, f_tabs12, tr, out_box, reg_sl, buf, sig, check_active_ref=act,
            )
            cat_mid = tuple(buf)
            sig_un1 = sig ^ find_xor_mask_v48(cat_mid, R_3reg)
            if out_box[0] != h2_wants[ix] or a1_1 != 0 or ad_1 != (0, 0) or sig_un1 != 0 or cat_mid != ct:
                h2_coh_ok = False
            st_h2_mid[((ix, out_box[0], a1_1, ad_1, sig_un1), cat_mid)] = qo_add(
                st_h2_mid.get(((ix, out_box[0], a1_1, ad_1, sig_un1), cat_mid), QO_ZERO), amp
            )
            # Genuine output-register phase oracle (-1)^{out_reg & 1} + full self-inverse uncompute!
            ph_b = out_box[0] & 1
            amp_p = qo_neg(amp) if ph_b else amp
            a1_2, ad_2 = _mv6_root_extract_rev_3reg(
                mv12, f_tabs12, tr, out_box, reg_sl, buf, sig, check_active_ref=act,
            )
            cat_fin = tuple(buf)
            sig_un2 = sig ^ find_xor_mask_v48(cat_fin, R_3reg)
            st_h2_kick[((ix, out_box[0], a1_2, ad_2, sig_un2), cat_fin)] = qo_add(
                st_h2_kick.get(((ix, out_box[0], a1_2, ad_2, sig_un2), cat_fin), QO_ZERO), amp_p
            )
    record_inner_witness(16 * 2)
    cat_idx_h2 = {ct: ic for ic, ct in enumerate(cat_tapes_h2)}
    rho_h2_coh = _reduced_cat_dm_from_branch_dict(st_h2_mid, cat_idx_h2, 4)
    h2_kb_ok = all(
        st_h2_kick.get(((ix, 0, 0, (0, 0), 0), cat_tapes_h2[ic]), QO_ZERO)
        == qo_mul(qo_neg(alpha_sv[ix]) if h2_parities[ix] else alpha_sv[ix], beta_sv[ic])
        for ix in range(4) for ic in range(4)
    ) and len(st_h2_kick) == 16
    check(
        h2_coh_ok and cat_sigs_h2 == (0, 16, 32, 48)
        and dm_pure_fidelity_qo(rho_h2_coh, beta_sv) == QO_ONE
        and dm_purity_qo(rho_h2_coh) == QO_ONE and h2_kb_ok,
        "sec5_3reg_v48_16branch_coherent_h2_zero_clean_target_all4masks_all_monitored_fid1",
    )

    # ------------------------------------------------------------------
    # 3. 3-Prime m = 30 (V_960)
    #    (a) Standalone unbalanced h=2 3-register multiplication forward+inverse (13,121 calls, monitored!)
    #    (b) ZERO-CLEAN-TARGET 3-register reversible root extraction on h=1 (N=72 & N=30)
    #        AND 4-branch coherent Q(zeta_8) unbalanced h=2 (forward + kickback + FULL inverse, ALL monitored!)
    # ------------------------------------------------------------------
    mv30 = build_crt_sum_m30_mv(use_full_72=False)
    mv30["V_ones"] = tuple(
        tuple(z for z in range(mv30["N"]) if mv30["V_mat"][z][l] == 1)
        for l in range(mv30["d"])
    )
    f_tabs30 = {tag: _mv30_build_ftab(tag, 30) for tag in (1, 2)}
    t30_h1 = ("int", 1, ("leaf", 5), ("leaf", 23))
    t30_h2_a = ("int", 1, ("int", 2, ("leaf", 5), ("leaf", 23)), ("leaf", 17))
    t30_h2_b = ("int", 1, ("int", 2, ("leaf", 1), ("leaf", 28)), ("leaf", 14))
    want30_h1 = _mv30_true_eval(t30_h1, 30)
    want30_a = _mv30_true_eval(t30_h2_a, 30)
    want30_b = _mv30_true_eval(t30_h2_b, 30)

    # 3d = 30 arbitrary dirty pairs -> K = ceil(16*30/15) = 32 raw 10-bit blocks = 320 arbitrary dirty bits!
    # ZERO clean d-pair target!
    R30_3reg = 30
    K30_3reg = ceil_div_int(16 * R30_3reg, 15)  # 32 blocks = 320 bits

    # (a) Standalone unbalanced h=2 3-register mul_node forward + inverse (13,121 calls, fully monitored!)
    buf30_mul = [960 + (t % 64) for t in range(K30_3reg)]
    snap30_mul = list(buf30_mul)
    sig30_mul = find_xor_mask_v960(buf30_mul, R30_3reg)
    act30_mul = active_indices_v960(buf30_mul, sig30_mul)
    reg30_mul = (act30_mul[:10], act30_mul[10:20], act30_mul[20:30])
    orig30_r0 = [_v960_read(buf30_mul, sig30_mul, t) for t in reg30_mul[0]]
    st30_m = {"calls": 0}
    lam30_f = _mv30_mul_node_reused_3reg(
        mv30, f_tabs30, t30_h2_a, 1, reg30_mul, 0, 1, 2, buf30_mul, sig30_mul,
        stats=st30_m, check_active_ref=act30_mul,
    )
    after30_r0 = [_v960_read(buf30_mul, sig30_mul, t) for t in reg30_mul[0]]
    want30_r0 = [
        (
            (orig30_r0[l][0] * GAMMA31_POW[mv30["V_mat"][want30_a][l]]) % 31,
            (orig30_r0[l][1] * GAMMA31_POW[(-mv30["V_mat"][want30_a][l]) % 30]) % 31,
        )
        for l in range(10)
    ]
    lam30_u = _mv30_mul_node_reused_3reg(
        mv30, f_tabs30, t30_h2_a, 29, reg30_mul, 0, 1, 2, buf30_mul, sig30_mul,
        check_active_ref=act30_mul,
    )
    record_inner_witness(2)
    check(
        sig30_mul == 64 and lam30_f == 0 and lam30_u == 0 and st30_m["calls"] == 13121
        and after30_r0 == want30_r0 and buf30_mul == snap30_mul
        and (sig30_mul ^ find_xor_mask_v960(buf30_mul, R30_3reg)) == 0,
        "sec5_3reg_v960_h2_3reg_mul_forward_and_inverse_calls13121_all_monitored",
    )

    # (b) V_960 ZERO-CLEAN-TARGET reversible root extraction at h=1 across 4 adversarial dirty tapes
    #     on BOTH N = 30 (1 base-31 digit, zero_digs=(0,)) AND N = 72 (2 base-31 digits, zero_digs=(0, 0))!
    v960_h1_rev_ok = True
    mv72_m5 = build_crt_sum_m30_mv(use_full_72=True)
    f_tabs72_m5 = {1: _mv30_build_ftab(1, 72)}
    t72_h1 = ("int", 1, ("leaf", 19), ("leaf", 57))
    want72_h1 = _mv30_true_eval(t72_h1, 72)
    for mv_cur, ft_cur, nd_cur, want_cur in (
        (mv30, f_tabs30, t30_h1, want30_h1),
        (mv72_m5, f_tabs72_m5, t72_h1, want72_h1),
    ):
        z_digs = (0,) * _base_q_digits_needed(mv_cur["N"], 31)
        tapes_cur = (
            [0] * K30_3reg,
            [1023] * K30_3reg,
            [960 + (t % 64) for t in range(K30_3reg)],
            [15 << 6] * 3 + [14 << 6] * 3 + [0] * (K30_3reg - 6),
        ) if mv_cur["N"] == 30 else (
            [0] * K30_3reg,
            [960 + (t % 64) for t in range(K30_3reg)],
        )
        for raw_t30 in tapes_cur:
            buf = list(raw_t30)
            snap = list(raw_t30)
            sig = find_xor_mask_v960(buf, R30_3reg)
            act = active_indices_v960(buf, sig)
            reg_sl = (act[:10], act[10:20], act[20:30])
            out_b = [0]
            a1_f, ad_f = _mv30_root_extract_rev_3reg(
                mv_cur, ft_cur, nd_cur, out_b, reg_sl, buf, sig, check_active_ref=act,
            )
            if out_b[0] != want_cur or a1_f != 0 or ad_f != z_digs or buf != snap:
                v960_h1_rev_ok = False
            a1_i, ad_i = _mv30_root_extract_rev_3reg(
                mv_cur, ft_cur, nd_cur, out_b, reg_sl, buf, sig, check_active_ref=act,
            )
            if out_b[0] != 0 or a1_i != 0 or ad_i != z_digs or buf != snap or (sig ^ find_xor_mask_v960(buf, R30_3reg)) != 0:
                v960_h1_rev_ok = False
    record_inner_witness(12)
    check(v960_h1_rev_ok, "sec5_3reg_v960_zero_clean_target_3reg_rev_root_h1_N30_and_N72_fwd_inv_monitored")

    # (c) V_960 4-Branch Coherent Q(zeta_8) Unbalanced Height-2 Superposition with ZERO Clean d-Pair Target!
    #     FULL forward U_root_rev + genuine output-register phase kickback + FULL inverse U_root_rev,
    #     with post-shear & root-step active-set checkpoints on ALL 4 branches (both forward & inverse)!
    t30_cats = (
        tuple([0] * K30_3reg),
        tuple([960 + (t % 64) for t in range(K30_3reg)]),
    )
    t30_beta = (QO_INV_SQRT2, qo_mul(QO_OMEGA, QO_INV_SQRT2))
    t30_parities = (want30_a & 1, want30_b & 1)
    # Independently pin literal V_960 roots (20, 21) and nontrivial parities (0, 1) BEFORE expected states!
    check(
        (want30_a, want30_b) == (20, 21) and t30_parities == (0, 1),
        "sec5_3reg_v960_h2_coherent_roots_20_21_and_parities_0_1_pinned",
    )
    z30_digs = (0,) * _base_q_digits_needed(mv30["N"], 31)  # (0,) since N=30 < 31 -> 1 base-31 digit
    st_30_mid = {}
    st_30_kick = {}
    h2_30_ok = True
    root_h2_30_calls = 0
    for ix, (tr30, want30) in enumerate(((t30_h2_a, want30_a), (t30_h2_b, want30_b))):
        for ic, ct30 in enumerate(t30_cats):
            amp = qo_mul(QO_INV_SQRT2, t30_beta[ic])
            buf = list(ct30)
            sig = find_xor_mask_v960(buf, R30_3reg)
            act = active_indices_v960(buf, sig)
            reg_sl = (act[:10], act[10:20], act[20:30])
            out_b = [0]
            st_r = {"calls": 0}
            a1_1, ad_1 = _mv30_root_extract_rev_3reg(
                mv30, f_tabs30, tr30, out_b, reg_sl, buf, sig,
                stats=st_r, check_active_ref=act,
            )
            # Stage 1 + Stage 3 = 2 * (8 * 321 + 56 * 1) = 5,248 recursive child calls!
            root_h2_30_calls = st_r["calls"]
            cat_mid = tuple(buf)
            sig_un1 = sig ^ find_xor_mask_v960(cat_mid, R30_3reg)
            if (
                out_b[0] != want30 or a1_1 != 0 or ad_1 != z30_digs
                or st_r["calls"] != 5248 or cat_mid != ct30 or sig_un1 != 0
            ):
                h2_30_ok = False
            st_30_mid[((ix, out_b[0], a1_1, ad_1, sig_un1), cat_mid)] = qo_add(
                st_30_mid.get(((ix, out_b[0], a1_1, ad_1, sig_un1), cat_mid), QO_ZERO), amp
            )
            # Genuine output-register phase oracle (-1)^{out_reg & 1} + FULL self-inverse uncompute!
            ph30 = out_b[0] & 1
            amp_p = qo_neg(amp) if ph30 else amp
            a1_2, ad_2 = _mv30_root_extract_rev_3reg(
                mv30, f_tabs30, tr30, out_b, reg_sl, buf, sig, check_active_ref=act,
            )
            cat_fin = tuple(buf)
            sig_un2 = sig ^ find_xor_mask_v960(cat_fin, R30_3reg)
            st_30_kick[((ix, out_b[0], a1_2, ad_2, sig_un2), cat_fin)] = qo_add(
                st_30_kick.get(((ix, out_b[0], a1_2, ad_2, sig_un2), cat_fin), QO_ZERO), amp_p
            )
    record_inner_witness(4 * 2)
    rho_30_h2 = _reduced_cat_dm_from_branch_dict(st_30_mid, {t30_cats[0]: 0, t30_cats[1]: 1}, 2)
    h2_30_kb_ok = all(
        st_30_kick.get(((ix, 0, 0, z30_digs, 0), t30_cats[ic]), QO_ZERO)
        == qo_mul(qo_neg(QO_INV_SQRT2) if t30_parities[ix] else QO_INV_SQRT2, t30_beta[ic])
        for ix in range(2) for ic in range(2)
    ) and len(st_30_kick) == 4
    check(
        h2_30_ok and root_h2_30_calls == 5248
        and dm_pure_fidelity_qo(rho_30_h2, t30_beta) == QO_ONE
        and dm_purity_qo(rho_30_h2) == QO_ONE and h2_30_kb_ok,
        "sec5_3reg_v960_4branch_coherent_h2_zero_clean_target_fwd_kickback_inv_all_monitored_fid1",
    )

    # ------------------------------------------------------------------
    # 4. Illustrative Resource-Scaling Verifications for Conditional Resource-Accounting Ledger
    #    NOTE: These integer formulas are illustrative asymptotic scaling checks, NOT a circuit generator.
    #    Model-B compilation qualifications and the conditional Model-A ledger live in Section 5.4.
    # ------------------------------------------------------------------
    qcspace_scaling = {}
    audit_ok = True
    for log_t in (32, 64, 128, 1024, 4096):
        t_val = 1 << log_t
        b_val = isqrt(t_val)
        h_val = ceil_div_int(t_val, b_val)
        log_b = ilog2_ceil(b_val)
        s_williams_cm = isqrt(t_val * log_t)
        s_clean = h_val + b_val
        log2_d2 = isqrt(b_val * log_b)
        log2_d3 = icbrt_floor(b_val * log_b * log_b)
        log2_tgate = 9 * h_val + 2 * b_val
        if not (s_clean < s_williams_cm and log2_d3 < log2_d2 < log2_tgate):
            audit_ok = False
        if log_t >= 64 and not (log2_d3 > ilog2_ceil(s_clean)):
            audit_ok = False
        qcspace_scaling[f"logt_{log_t}"] = {
            "s_clean_bits": s_clean.bit_length(),
            "s_williams_cm_bits": s_williams_cm.bit_length(),
            "log2_d2_bits": log2_d2.bit_length(),
            "log2_d3_bits": log2_d3.bit_length(),
            "reuse_h_savings_bits": h_val.bit_length(),
            "log2_tgate_bits": log2_tgate.bit_length(),
        }

    # Explicit prime-count thresholds:
    # - Time-t Williams regime: r > 1/(2*eps) absorbs logarithmic factor into 2^{O(t^eps)}
    # - Log-height TreeEval regime: r > 1/eps absorbs logarithmic factor into 2^{O(log^eps n)}
    prime_thresh_ok = True
    for eps_den in (4, 6, 10):
        # eps = 1 / eps_den -> need r_time > eps_den / 2 and r_log > eps_den
        r_time = (eps_den // 2) + 1
        r_log = eps_den + 1
        if not (2 * r_time > eps_den and r_log > eps_den):
            prime_thresh_ok = False
    treeeval_subpoly_ok = all(
        icbrt_floor(log_n * ilog2_ceil(log_n) * ilog2_ceil(log_n)) < log_n
        for log_n in (256, 1024, 4096)
    )
    check(
        audit_ok and prime_thresh_ok and treeeval_subpoly_ok,
        "sec5_ledger_illustrative_resource_scaling_and_prime_count_thresholds",
        category="tradeoff_probe",
    )

    # Exact finite witness contrasting broken parity-XOR aggregation (fails on A == 2!)
    # against our reversible nonzero-success counter (cnt += 1 fwd, ans ^= (cnt > 0), cnt -= 1 rev -> cnt == 0)!
    rev_cnt_ok = True
    xor_fails_on_2 = False
    for valid_set in (frozenset(), frozenset((3,)), frozenset((2, 6)), frozenset((1, 4, 7))):
        want_ans = 1 if len(valid_set) > 0 else 0
        # Naive parity XOR aggregation: computes |valid_set| mod 2
        ans_xor = 0
        for pi in range(8):
            if pi in valid_set:
                ans_xor ^= 1
        if len(valid_set) == 2 and ans_xor == 0 and want_ans == 1:
            xor_fails_on_2 = True
        # Reversible nonzero-success counter: forward increment, nonzero test, reverse decrement
        cnt = 0
        for pi in range(8):
            if pi in valid_set:
                cnt += 1
        ans_cnt = 0
        if cnt > 0:
            ans_cnt ^= 1
        for pi in range(7, -1, -1):
            if pi in valid_set:
                cnt -= 1
        if ans_cnt != want_ans or cnt != 0:
            rev_cnt_ok = False
    check(
        xor_fails_on_2 and rev_cnt_ok,
        "sec5_ledger_reversible_nonzero_counter_beats_xor_on_multiplicity_2",
    )

    v48_coh = _run_v48_coherent_qcspace_subsuite()
    records.append(
        f"REUSE_V48:{reuse_h_summary}|V48_ZCT_COH_FID1|V960_MUL_13121|V960_ZCT_COH_5248|SCAL:{qcspace_scaling}|{v48_coh['sub_record']}"
    )
    return {
        "v48_3reg_reused_summary": reuse_h_summary,
        "raw_core_crash_pinned": {"calls": 2610, "zero_x": 501, "lam_zero": 1},
        "v48_same_buf_pinned": {"calls": 6481, "zero_x": 1281, "lam_zero": 0},
        "v48_zero_clean_target_rev_root_h0_h1_h2bal": True,
        "v48_16branch_coherent_h2_zero_clean_target_fid1": True,
        "v960_h2_3reg_mul_calls": 13121,
        "v960_zero_clean_target_rev_root_h1_N30_and_N72": True,
        "v960_4branch_coherent_h2_zero_clean_target_calls": root_h2_30_calls,
        "v960_4branch_coherent_h2_fwd_kickback_inv_fid1": True,
        "illustrative_qcspace_scaling": qcspace_scaling,
        "v48_raw_16branch_coherent": v48_coh["v48_raw_16branch_coherent"],
        "v48_negctrl_leaked_lambda": v48_coh["v48_negctrl_leaked_lambda"],
        "v48_16branch_unrestricted_bintape": v48_coh["v48_16branch_unrestricted_bintape"],
        "v48_height2_4branch_targets_and_fidelity_1": v48_coh["v48_height2_4branch_targets_and_fidelity_1"],
        "digest": sha256("|".join(records).encode("utf-8")).hexdigest()[:16],
    }


# ===========================================================================
# MODULE 6 (SECTION 6): RANDOMIZED-VS-QUANTUM WILLIAMS-BEN DANIEL WEDGE,
#                       NISAN G_3 PRG, HADAMARD SEPARATION, & CONDITIONAL PROXIES
# ===========================================================================
def _parity_bits(x):
    return x.bit_count() & 1


def _eval_and_tree_shared_vs_indep(height, b_bits, mode):
    """Exact rational acceptance probabilities for a height-h (h in {2,3,4})
    balanced binary AND-tree over k = 2^{h-2} shared coin blocks R^(j) in {0,1}^b,
    where each block R^(j) has fan-out 2 into sibling subtrees computing:
      - mode == 'parity':  q = k   => p_ind = 2^{-k}
      - mode == 'full_eq': q = b*k => p_ind = 2^{-b*k}"""
    k_gadgets = 1 << (height - 2)
    dom = 1 << b_bits

    shared_hits = 0
    for r in range(dom):
        y_l = _parity_bits(r) if mode == "parity" else r
        y_r = _parity_bits(r) if mode == "parity" else r
        if y_l == y_r:
            shared_hits += 1
    p_g_shared = Fraction(shared_hits, dom)

    indep_hits = 0
    for r1 in range(dom):
        for r2 in range(dom):
            y_l = _parity_bits(r1) if mode == "parity" else r1
            y_r = _parity_bits(r2) if mode == "parity" else r2
            if y_l == y_r:
                indep_hits += 1
    p_g_indep = Fraction(indep_hits, dom * dom)
    record_inner_witness(dom + dom * dom)

    return fpow(p_g_shared, k_gadgets), fpow(p_g_indep, k_gadgets)


def _eval_bpp_signflip_dag(height, b_bits, mode, x_bit):
    """Promised-BPP decision DAG Y_x = (1 - x) XOR (m AND (c != 00)).
    Independent averaging gives (1 - (3/4)*2^{-q}, (3/4)*2^{-q}) where
    q = k for parity and q = b*k for full equality."""
    p_m_shared, p_m_indep = _eval_and_tree_shared_vs_indep(height, b_bits, mode)

    def _wrap(p_m):
        acc = F0
        for c in range(4):
            c_nz = 1 if c != 0 else 0
            y_m1 = (1 - x_bit) ^ (1 & c_nz)
            y_m0 = (1 - x_bit) ^ (0 & c_nz)
            acc += FQUART * (p_m * Fraction(y_m1, 1) + (F1 - p_m) * Fraction(y_m0, 1))
        return acc

    return _wrap(p_m_shared), _wrap(p_m_indep)


def _walsh_fourier_mu(mu_dict, b_bits):
    """Exact Walsh-Fourier spectrum mu_hat(a) = E_{R~mu}[(-1)^{<a, R>}] for all a in F_2^b."""
    dom = 1 << b_bits
    spec = []
    for a in range(dom):
        acc = F0
        for r, prob in mu_dict.items():
            if ((a & r).bit_count() & 1) == 0:
                acc += prob
            else:
                acc -= prob
        spec.append(acc)
    return spec


def _ro_node_transition(tag, x_l, x_r, coin_ternary):
    """Nonlinear read-once stochastic node transition: Sigma x Sigma x {0,1,2} -> Sigma (|Sigma|=4)."""
    return (x_l * x_l + 3 * x_l * x_r + x_r + tag * 3 + coin_ternary + (x_l ^ x_r ^ coin_ternary)) & 3


def _ro_leaf_transition(tag, coin_ternary):
    return (tag * 3 + coin_ternary * 5 + (coin_ternary ^ tag)) & 3


def _ro_propagate_exact(node):
    """Exact read-once blockwise marginal expectation propagation (returns 4-tuple of Fractions)."""
    fthird = Fraction(1, 3)
    if node[0] == "leaf":
        tag = node[1]
        dist = [F0, F0, F0, F0]
        for c in range(3):
            dist[_ro_leaf_transition(tag, c)] += fthird
        return tuple(dist)
    _, tag, left, right = node
    p_l = _ro_propagate_exact(left)
    p_r = _ro_propagate_exact(right)
    out = [F0, F0, F0, F0]
    for xl in range(4):
        if p_l[xl] == F0:
            continue
        for xr in range(4):
            if p_r[xr] == F0:
                continue
            w = p_l[xl] * p_r[xr] * fthird
            for c in range(3):
                out[_ro_node_transition(tag, xl, xr, c)] += w
    return tuple(out)


def _ro_exhaustive_global(node):
    """Exhaustive global coin-product averaging over ALL fresh ternary node coins (3^N worlds)."""
    nodes = []

    def _collect(nd):
        idx = len(nodes)
        nodes.append(nd)
        if nd[0] == "leaf":
            return idx
        li = _collect(nd[2])
        ri = _collect(nd[3])
        return (idx, nd[1], li, ri)

    skel = _collect(node)
    n_nodes = len(nodes)
    total_worlds = int_pow(3, n_nodes)
    counts = [0, 0, 0, 0]

    def _eval_world(sk, digits):
        if type(sk) is int:
            return _ro_leaf_transition(nodes[sk][1], digits[sk])
        idx, tag, li, ri = sk
        return _ro_node_transition(tag, _eval_world(li, digits), _eval_world(ri, digits), digits[idx])

    for w in range(total_worlds):
        tmp = w
        digs = [0] * n_nodes
        for k in range(n_nodes):
            digs[k] = tmp % 3
            tmp //= 3
        counts[_eval_world(skel, digs)] += 1
    record_inner_witness(total_worlds)
    return tuple(Fraction(cnt, total_worlds) for cnt in counts)


def _round_dist_dyadic(dist, prec_bits):
    """Largest-remainder dyadic 2^{-prec_bits} simplex rounding returning (rounded, exact_l1_err)."""
    scale = 1 << prec_bits
    scaled = [p * scale for p in dist]
    floors = [s.numerator // s.denominator for s in scaled]
    rems = [scaled[i] - Fraction(floors[i], 1) for i in range(len(dist))]
    rem_units = scale - sum(floors)
    order = sorted(range(len(dist)), key=lambda i: (-rems[i], i))
    for k in range(rem_units):
        floors[order[k]] += 1
    rdist = tuple(Fraction(f, scale) for f in floors)
    l1_err = sum(abs(rdist[i] - dist[i]) for i in range(len(dist)))
    return rdist, l1_err


def _ro_propagate_rounded(node, prec_bits):
    """Rounded read-once propagation tracking sum of local l1 rounding errors."""
    fthird = Fraction(1, 3)
    if node[0] == "leaf":
        exact = _ro_propagate_exact(node)
        return _round_dist_dyadic(exact, prec_bits)
    _, tag, left, right = node
    p_l, err_l = _ro_propagate_rounded(left, prec_bits)
    p_r, err_r = _ro_propagate_rounded(right, prec_bits)
    raw = [F0, F0, F0, F0]
    for xl in range(4):
        if p_l[xl] == F0:
            continue
        for xr in range(4):
            if p_r[xr] == F0:
                continue
            w = p_l[xl] * p_r[xr] * fthird
            for c in range(3):
                raw[_ro_node_transition(tag, xl, xr, c)] += w
    rdist, eta = _round_dist_dyadic(tuple(raw), prec_bits)
    return rdist, err_l + err_r + eta


def _build_ro_tree(height, seed=1):
    if height == 0:
        return ("leaf", seed)
    return (
        "int",
        seed,
        _build_ro_tree(height - 1, seed * 2 + 1),
        _build_ro_tree(height - 1, seed * 2 + 2),
    )


def _nisan_g3_gf4(x, a1, c1, a2, c2, a3, c3):
    """Exact Nisan (1992) recursive PRG G_3 over GF(4): 14-bit seed -> 8 x 2-bit blocks (16 bits)."""
    x0 = x
    x1 = gf4_mul(a3, x) ^ c3
    y00 = x0
    y01 = gf4_mul(a2, x0) ^ c2
    y10 = x1
    y11 = gf4_mul(a2, x1) ^ c2
    return (
        y00, gf4_mul(a1, y00) ^ c1,
        y01, gf4_mul(a1, y01) ^ c1,
        y10, gf4_mul(a1, y10) ^ c1,
        y11, gf4_mul(a1, y11) ^ c1,
    )


def _apply_hadamard_all_qo(sv, k_qubits):
    """Exact H^{tensor k} over Q(zeta_8) via butterfly transform."""
    dim = 1 << k_qubits
    vec = list(sv)
    step = 1
    for _ in range(k_qubits):
        span = step << 1
        for base in range(0, dim, span):
            for off in range(step):
                i0 = base + off
                i1 = i0 + step
                u0 = vec[i0]
                u1 = vec[i1]
                vec[i0] = qo_mul(QO_INV_SQRT2, qo_add(u0, u1))
                vec[i1] = qo_mul(QO_INV_SQRT2, qo_sub(u0, u1))
        step = span
    return vec


def _exact_min_F2(t_val):
    """Exact global integer minimizer of F_2(t, b) = b + ceil(t/b) + 2^{isqrt(b)}
    over ALL integers 1 <= b <= t.
    Proof: On each constant-exponent interval I_u = [u^2, min(t, (u+1)^2 - 1)],
    b + ceil(t/b) is non-increasing for b(b+1) <= t and non-decreasing for b(b+1) >= t,
    so its minimum on I_u lies in {lo, hi, isqrt(t), isqrt(t)+1} cap I_u.
    Once 2^u >= best_val, every u' >= u has F_2(t, b) > 2^u >= best_val."""
    s_t = isqrt(t_val)
    best_val = None
    best_b = None
    u = 1
    u_stop = None
    while True:
        exp_term = 1 << u
        if best_val is not None and exp_term >= best_val:
            u_stop = u
            break
        lo = u * u
        if lo > t_val:
            u_stop = u
            break
        hi = (u + 1) * (u + 1) - 1
        if hi > t_val:
            hi = t_val
        cands = [lo, hi]
        if lo <= s_t <= hi:
            cands.append(s_t)
        if lo <= s_t + 1 <= hi:
            cands.append(s_t + 1)
        for b in cands:
            val = b + ceil_div_int(t_val, b) + exp_term
            if best_val is None or val < best_val or (val == best_val and b < best_b):
                best_val = val
                best_b = b
        u += 1
    return best_b, best_val, u_stop


def _exact_min_G2(t_val):
    """Exact global integer minimizer of G_2(t, b) = 2^b + ceil(t/b) + 2^{isqrt(2^b)}
    over ALL integers 1 <= b <= t with proven tail stopping bound."""
    best_val = None
    best_b = None
    b = 1
    b_stop = None
    while b <= t_val:
        u = isqrt(1 << b)
        if best_val is not None and u >= best_val.bit_length():
            b_stop = b
            break
        exp_term = 1 << u
        if best_val is not None and exp_term >= best_val:
            b_stop = b
            break
        val = (1 << b) + ceil_div_int(t_val, b) + exp_term
        if best_val is None or val < best_val:
            best_val = val
            best_b = b
        b += 1
    return best_b, best_val, b_stop


def _run_3q_circuit_dense_and_pathpair():
    """Live 3-qubit 8-gate non-Clifford circuit over Q(zeta_8) comparing dense Born
    probability Pr[q0 == 1] with exact 16-pair Ben Daniel path-pair summation."""
    sv = [QO_ZERO] * 8
    sv[0] = QO_ONE
    sv = _apply_hadamard_all_qo(sv, 3)
    for idx in range(8):
        q0 = (idx >> 2) & 1
        q1 = (idx >> 1) & 1
        q2 = idx & 1
        sv[idx] = qo_mul(sv[idx], QO_OMEGA_POWS[(q0 + q1 + q2) & 7])
    sv_cn = [QO_ZERO] * 8
    for idx in range(8):
        q1 = (idx >> 1) & 1
        sv_cn[idx ^ (4 if q1 else 0)] = sv[idx]
    sv_fin = [QO_ZERO] * 8
    for lo in range(4):
        a0, a1 = sv_cn[lo], sv_cn[lo | 4]
        sv_fin[lo] = qo_mul(QO_INV_SQRT2, qo_add(a0, a1))
        sv_fin[lo | 4] = qo_mul(QO_INV_SQRT2, qo_sub(a0, a1))
    p_dense = QO_ZERO
    for idx in range(4, 8):
        p_dense = qo_add(p_dense, qo_abs2(sv_fin[idx]))

    inv4 = FQUART
    p_pair = QO_ZERO
    n_pairs = 0
    for x in range(8):
        q0 = (x >> 2) & 1
        q1 = (x >> 1) & 1
        q2 = x & 1
        ph_x = (q0 + q1 + q2 + 4 * ((q0 ^ q1) & 1)) & 7
        amp_x = qo_scale_frac(QO_OMEGA_POWS[ph_x], inv4)
        for xp in range(8):
            if (xp & 3) != (x & 3):
                continue
            qp0 = (xp >> 2) & 1
            qp1 = (xp >> 1) & 1
            qp2 = xp & 1
            ph_xp = (qp0 + qp1 + qp2 + 4 * ((qp0 ^ qp1) & 1)) & 7
            amp_xp = qo_scale_frac(QO_OMEGA_POWS[ph_xp], inv4)
            p_pair = qo_add(p_pair, qo_mul(amp_x, qo_conj(amp_xp)))
            n_pairs += 1
    record_inner_witness(n_pairs)
    return p_dense, p_pair, n_pairs


def _run_sec6_shared_coin_subsuite():
    records = []
    # ------------------------------------------------------------------
    # Theorem 10(a): Catastrophic Bias of Independent Blockwise Averaging
    # ------------------------------------------------------------------
    and_summary = {}
    for h in (2, 3, 4):
        k_g = 1 << (h - 2)
        ps_par, pi_par = _eval_and_tree_shared_vs_indep(h, 1, "parity")
        want_pi_par = Fraction(1, 1 << k_g)
        check(ps_par == F1 and pi_par == want_pi_par, f"sec6_thm10a_and_parity_h{h}_exact")
        and_summary[f"h{h}_par"] = (str(ps_par), str(pi_par))

        if h in (2, 3):
            ps_eq, pi_eq = _eval_and_tree_shared_vs_indep(h, 2, "full_eq")
            want_pi_eq = Fraction(1, 1 << (2 * k_g))
            check(ps_eq == F1 and pi_eq == want_pi_eq, f"sec6_thm10a_and_fulleq_h{h}_b2_exact")
            and_summary[f"h{h}_eq_b2"] = (str(ps_eq), str(pi_eq))

    # Exact Promised-BPP Decision Inversion across q = k (parity) vs q = b*k (full_eq)
    # Including (h=2, b=2, parity) where b*k = 2 yet q = k = 1 -> (5/8, 3/8) [!]
    flip_cases = (
        (2, 1, "parity", 1, Fraction(5, 8), Fraction(3, 8)),
        (2, 2, "parity", 1, Fraction(5, 8), Fraction(3, 8)),
        (2, 2, "full_eq", 2, Fraction(13, 16), Fraction(3, 16)),
        (3, 1, "parity", 2, Fraction(13, 16), Fraction(3, 16)),
        (4, 1, "parity", 4, Fraction(61, 64), Fraction(3, 64)),
    )
    flip_summary = {}
    for h, b_bits, mode, q_exp, want_ind0, want_ind1 in flip_cases:
        s0, i0 = _eval_bpp_signflip_dag(h, b_bits, mode, 0)
        s1, i1 = _eval_bpp_signflip_dag(h, b_bits, mode, 1)
        formula_i1 = Fraction(3, 4) * Fraction(1, 1 << q_exp)
        formula_i0 = F1 - formula_i1
        strong_ok = (i1 <= Fraction(3, 16) and i0 >= Fraction(13, 16)) if q_exp >= 2 else (i1 == Fraction(3, 8))
        check(
            s0 == Fraction(1, 4) and s1 == Fraction(3, 4)
            and i0 == want_ind0 == formula_i0 and i1 == want_ind1 == formula_i1
            and i0 > FHALF and i1 < FHALF and strong_ok
            and (s1 - i1) > Fraction(1, 6) and (i0 - s0) > Fraction(1, 6),
            f"sec6_thm10a_bpp_signflip_h{h}_b{b_bits}_{mode}_q{q_exp}",
        )
        flip_summary[f"h{h}_b{b_bits}_{mode}"] = (str(s0), str(s1), str(i0), str(i1))

    # ------------------------------------------------------------------
    # Theorem 10(b)(i): Black-Box Block-Transition Support-Size Obstruction
    # ------------------------------------------------------------------
    supp_bounds_ok = True
    supp_table = {}
    for b in (2, 3, 4, 5):
        dom = 1 << b
        m_thresh = ceil_div_int(5 * dom, 6)
        m_below = m_thresh - 1
        supp_set = frozenset(range(m_below))
        u_acc = 0
        for r in range(dom):
            if (r & 1) == ((r & 1) ^ (1 if r in supp_set else 0)):
                u_acc += 1
        mu_acc = 0
        for r in supp_set:
            if (r & 1) == ((r & 1) ^ (1 if r in supp_set else 0)):
                mu_acc += 1
        record_inner_witness(dom + m_below)
        p_u = Fraction(u_acc, dom)
        p_mu = Fraction(mu_acc, m_below)
        err_below = p_u - p_mu
        if p_mu != F0 or p_u != Fraction(dom - m_below, dom) or not (err_below > Fraction(1, 6)):
            supp_bounds_ok = False
        if Fraction(dom - m_thresh, dom) > Fraction(1, 6):
            supp_bounds_ok = False
        supp_table[b] = (m_below, m_thresh, str(err_below))
    check(supp_bounds_ok, "sec6_thm10bi_blackbox_support_threshold_b2_to_5")

    # ------------------------------------------------------------------
    # Theorem 10(b)(ii): Existential Sharp k-Wise Independence Threshold k = b
    # + Mixture Scope Control (1-delta)*U_b + delta*mu_even
    # + Rao / Alon-Babai-Itai Gram Bound
    # ------------------------------------------------------------------
    kwise_ok = True
    for b in (2, 3, 4, 5, 6):
        dom = 1 << b
        even_supp = [r for r in range(dom) if (r.bit_count() & 1) == 0]
        m_even = len(even_supp)
        mu_even = {r: Fraction(1, m_even) for r in even_supp}
        spec = _walsh_fourier_mu(mu_even, b)
        record_inner_witness(dom)
        all_mask = dom - 1
        for a in range(1, dom):
            if a == all_mask:
                if spec[a] != F1:
                    kwise_ok = False
            else:
                if spec[a] != F0:
                    kwise_ok = False
        lo_mask = (1 << (b // 2)) - 1
        hi_mask = all_mask ^ lo_mask
        u_hits = sum(1 for r in range(dom) if _parity_bits(r & lo_mask) == _parity_bits(r & hi_mask))
        ev_hits = sum(1 for r in even_supp if _parity_bits(r & lo_mask) == _parity_bits(r & hi_mask))
        record_inner_witness(dom + m_even)
        p_u_sp = Fraction(u_hits, dom)
        p_ev_sp = Fraction(ev_hits, m_even)
        if p_u_sp != FHALF or p_ev_sp != F1 or (p_ev_sp - p_u_sp) != FHALF:
            kwise_ok = False
    check(kwise_ok, "sec6_thm10bii_existential_kwise_threshold_k_eq_b_for_b2_to_6")

    # scope control: mu_delta = (1 - delta)*U_4 + delta*mu_even (delta = 1/2)
    # is strictly 3-wise independent (fails 4-wise), yet has split-parity error delta/2 = 1/4 < 1/2!
    mu_mix_b4 = {}
    for r in range(16):
        mu_mix_b4[r] = Fraction(3, 32) if (r.bit_count() & 1) == 0 else Fraction(1, 32)
    spec_mix = _walsh_fourier_mu(mu_mix_b4, 4)
    mix_3wise = all(spec_mix[a] == F0 for a in range(1, 15)) and spec_mix[15] == FHALF
    p_mix_sp = sum(pr for r, pr in mu_mix_b4.items() if _parity_bits(r & 3) == _parity_bits(r & 12))
    check(
        mix_3wise and p_mix_sp == Fraction(3, 4) and (p_mix_sp - FHALF) == FQUART,
        "sec6_thm10bii_mixture_scope_control_not_all_kwise_hit_half",
    )

    # Exact Rao / Alon-Babai-Itai Gram-matrix orthonormality witness (tight at b=3, k=2: M=4)
    mu_b3_k2 = {r: FQUART for r in (0b000, 0b011, 0b101, 0b110)}
    monos_b3 = (0b000, 0b001, 0b010, 0b100)
    gram_b3_ok = True
    for s_m in monos_b3:
        for t_m in monos_b3:
            val = F0
            for r, pr in mu_b3_k2.items():
                sgn = 1 if (((s_m ^ t_m) & r).bit_count() & 1) == 0 else -1
                val += pr * Fraction(sgn, 1)
            if val != (F1 if s_m == t_m else F0):
                gram_b3_ok = False
    rao_b3_k2 = binom_int(3, 0) + binom_int(3, 1)
    rao_b6_k4 = binom_int(6, 0) + binom_int(6, 1) + binom_int(6, 2)
    check(
        gram_b3_ok and len(mu_b3_k2) == rao_b3_k2 == 4 and rao_b6_k4 == 22,
        "sec6_thm10bii_rao_abi_orthonormality_and_tight_b3_k2",
    )

    # ------------------------------------------------------------------
    # Theorem 10(b)(iii): Honest Parseval & Bent Small-Bias Control (b = 6, M = 28)
    # ------------------------------------------------------------------
    bent_supp = [
        x for x in range(64)
        if (((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)) ^ (((x >> 4) & 1) & ((x >> 5) & 1))) == 1
    ]
    m_bent = len(bent_supp)
    mu_bent = {r: Fraction(1, m_bent) for r in bent_supp}
    spec_bent = _walsh_fourier_mu(mu_bent, 6)
    record_inner_witness(64)
    max_bias_bent = max(abs(spec_bent[a]) for a in range(1, 64))
    parseval_lhs = sum(spec_bent[a] * spec_bent[a] for a in range(1, 64))
    parseval_rhs = Fraction(64, 1) * sum(pr * pr for pr in mu_bent.values()) - F1
    parseval_cs_lb = fdiv(Fraction(64 - m_bent, 1), Fraction(m_bent * 63, 1))
    parity_max_err = fdiv(max_bias_bent, 2)
    avoid_err = F1 - Fraction(m_bent, 64)
    check(
        m_bent == 28 and max_bias_bent == Fraction(1, 7)
        and parity_max_err == Fraction(1, 14) and parity_max_err < Fraction(1, 6)
        and parseval_lhs == parseval_rhs
        and max_bias_bent * max_bias_bent == parseval_cs_lb
        and avoid_err == Fraction(9, 16) and avoid_err > FHALF,
        "sec6_thm10biii_honest_scope_bent_small_bias_parseval_exact",
        category="tradeoff_probe",
    )

    records.append(
        f"AND:{and_summary}|FLIP:{flip_summary}|SUPP:{supp_table}|BENT_M28_BIAS1_7_AVOID9_16"
    )
    return {
        "and_collapse": and_summary,
        "bpp_signflip": flip_summary,
        "blackbox_support_thresholds": supp_table,
        "kwise_existential_threshold_b2_to_6": True,
        "kwise_mixture_control_err": "1/4",
        "rao_abi_b3_k2_tight": rao_b3_k2,
        "bent_b6_scope_control": {
            "M": m_bent,
            "max_parity_err": str(parity_max_err),
            "avoid_dag_err": str(avoid_err),
            "parseval_exact_match": parseval_lhs == parseval_rhs,
        },
        "digest": sha256("|".join(records).encode("utf-8")).hexdigest()[:16],
    }


def _run_sec6_read_once_and_quantum_subsuite():
    records = []
    # ------------------------------------------------------------------
    # Theorem 11(a): Exact Read-Once Marginal Propagation & Linear l1-Contraction
    # ------------------------------------------------------------------
    t_h2 = _build_ro_tree(2, seed=1)
    p_prop_h2 = _ro_propagate_exact(t_h2)
    p_glob_h2 = _ro_exhaustive_global(t_h2)
    check(p_prop_h2 == p_glob_h2 and sum(p_prop_h2) == F1, "sec6_thm11a_ro_tree_h2_exact_vs_exhaustive_2187")

    ro_err_table = {}
    for h in (2, 3, 4):
        tr = _build_ro_tree(h, seed=3)
        p_ex = _ro_propagate_exact(tr)
        check(sum(p_ex) == F1 and all(q >= F0 for q in p_ex), f"sec6_thm11a_ro_tree_h{h}_valid_simplex")
        for prec in (4, 6, 8):
            p_rd, eta_sum = _ro_propagate_rounded(tr, prec)
            l1_actual = sum(abs(p_ex[i] - p_rd[i]) for i in range(4))
            check(
                sum(p_rd) == F1 and eta_sum > F0 and l1_actual > F0 and l1_actual <= eta_sum,
                f"sec6_thm11a_ro_tree_h{h}_prec{prec}_nonvacuous_linear_l1_bound",
            )
            if prec == 6:
                ro_err_table[f"h{h}_p6"] = (str(l1_actual), str(eta_sum))

    fthird = Fraction(1, 3)
    markov_cols = []
    for xr in range(4):
        col = [F0, F0, F0, F0]
        for c in range(3):
            col[_ro_node_transition(1, 1, xr, c)] += fthird
        markov_cols.append(col)
    test_vecs = (
        (F1, FM1, F0, F0),
        (Fraction(1, 3), Fraction(-1, 2), Fraction(1, 6), F0),
        (F1, Fraction(-2, 3), Fraction(1, 5), Fraction(-1, 7)),
    )
    mk_ok = True
    for v in test_vecs:
        l1_in = sum(abs(x) for x in v)
        pv = [sum(markov_cols[j][i] * v[j] for j in range(4)) for i in range(4)]
        if sum(abs(x) for x in pv) > l1_in:
            mk_ok = False
    check(mk_ok, "sec6_thm11a_markov_l1_contraction_witness")

    # ------------------------------------------------------------------
    # Theorem 11(b): Live Nisan G_3 PRG over GF(4) (exact 3,280 tapes)
    # ------------------------------------------------------------------
    two_univ_ok = True
    for z1 in range(4):
        for z2 in range(4):
            if z1 == z2:
                continue
            pair_cnt = {}
            for a in range(4):
                for c in range(4):
                    out_p = (gf4_mul(a, z1) ^ c, gf4_mul(a, z2) ^ c)
                    pair_cnt[out_p] = pair_cnt.get(out_p, 0) + 1
            if len(pair_cnt) != 16 or any(v != 1 for v in pair_cnt.values()):
                two_univ_ok = False
    record_inner_witness(12 * 16)
    check(two_univ_ok, "sec6_thm11b_gf4_affine_hash_exact_2_universal")

    dp_exact = [F1, F0, F0, F0]
    for _ in range(8):
        ndp = [F0, F0, F0, F0]
        for s in range(4):
            ndp[s] += dp_exact[s] * Fraction(3, 4)
            ndp[s + 1 if s < 3 else 3] += dp_exact[s] * FQUART
        dp_exact = ndp

    nisan_cnts = [0, 0, 0, 0]
    distinct_tapes = set()
    for x in range(4):
        for a1 in range(4):
            for c1 in range(4):
                for a2 in range(4):
                    for c2 in range(4):
                        for a3 in range(4):
                            for c3 in range(4):
                                seq = _nisan_g3_gf4(x, a1, c1, a2, c2, a3, c3)
                                distinct_tapes.add(seq)
                                st = 0
                                for r in seq:
                                    if r == 0 and st < 3:
                                        st += 1
                                nisan_cnts[st] += 1
    record_inner_witness(16384)
    n_distinct_tapes = len(distinct_tapes)
    dp_nisan = [Fraction(cnt, 16384) for cnt in nisan_cnts]
    p_yes_ex = F1 - dp_exact[0]
    p_yes_ni = F1 - dp_nisan[0]
    p_no_ex = dp_exact[0]
    p_no_ni = dp_nisan[0]
    nisan_err = abs(p_yes_ex - p_yes_ni)
    nisan_tv = fdiv(sum(abs(dp_exact[s] - dp_nisan[s]) for s in range(4)), 2)

    check(
        n_distinct_tapes == 3280
        and p_yes_ex == Fraction(58975, 65536) and p_yes_ni == Fraction(835, 1024)
        and p_no_ex == Fraction(6561, 65536) and p_no_ni == Fraction(189, 1024)
        and p_yes_ex > Fraction(2, 3) and p_yes_ni > Fraction(2, 3)
        and p_no_ex < Fraction(1, 3) and p_no_ni < Fraction(1, 3)
        and nisan_err == Fraction(5535, 65536) and nisan_err < Fraction(1, 10)
        and nisan_tv == Fraction(8739, 65536) and nisan_tv < Fraction(1, 6),
        "sec6_thm11b_nisan_g3_live_16384_seeds_3280_tapes_exact",
    )

    bro_probes = {}
    bro_ok = True
    for log_t in (20, 32, 64):
        t_val = 1 << log_t
        b_val = isqrt(t_val)
        w_val = log_t
        s_bro = (b_val + w_val + log_t) * log_t
        lhs = s_bro * s_bro * log_t
        rhs = t_val * t_val
        if not (lhs < rhs):
            bro_ok = False
        speedup_floor = isqrt(rhs // lhs)
        bro_probes[f"logt_{log_t}"] = {
            "s_bro_bits": s_bro.bit_length(),
            "bd_over_sbro_floor_bits": speedup_floor.bit_length(),
        }
    check(bro_ok, "sec6_thm11b_block_read_once_beats_bendaniel_exact_sq", category="tradeoff_probe")

    # ------------------------------------------------------------------
    # Theorem 12: Exact Zero-Shared-Randomness Separation across ALL k = 1..8
    # ------------------------------------------------------------------
    q_sep_ok = True
    amp_table = {}
    for k in range(1, 9):
        dim = 1 << k
        e0 = [QO_ONE] + [QO_ZERO] * (dim - 1)
        psi_plus = _apply_hadamard_all_qo(e0, k)
        l1_qo = QO_ZERO
        for amp in psi_plus:
            l1_qo = qo_add(l1_qo, qo_real_abs(amp))
        if qo_mul(l1_qo, l1_qo) != (Fraction(dim, 1), F0, F0, F0):
            q_sep_ok = False

        l2_sq = QO_ZERO
        for amp in psi_plus:
            l2_sq = qo_add(l2_sq, qo_abs2(amp))
        if l2_sq != QO_ONE:
            q_sep_ok = False

        eta = Fraction(1, 16)
        all1 = dim - 1
        delta = [
            (eta, F0, F0, F0) if ((x & all1).bit_count() & 1) == 0 else (-eta, F0, F0, F0)
            for x in range(dim)
        ]
        h_delta = _apply_hadamard_all_qo(delta, k)
        if qo_abs2(h_delta[all1]) != (Fraction(dim, 1) * eta * eta, F0, F0, F0):
            q_sep_ok = False

        psi_f0 = psi_plus
        psi_f1 = [
            amp if ((x & all1).bit_count() & 1) == 0 else qo_neg(amp)
            for x, amp in enumerate(psi_plus)
        ]
        p_unif = (Fraction(1, dim), F0, F0, F0)
        for x in range(dim):
            if qo_abs2(psi_f0[x]) != p_unif or qo_abs2(psi_f1[x]) != p_unif:
                q_sep_ok = False
        fin_f0 = _apply_hadamard_all_qo(psi_f0, k)
        fin_f1 = _apply_hadamard_all_qo(psi_f1, k)
        if qo_abs2(fin_f0[0]) != QO_ONE or qo_abs2(fin_f0[all1]) != QO_ZERO:
            q_sep_ok = False
        if qo_abs2(fin_f1[0]) != QO_ZERO or qo_abs2(fin_f1[all1]) != QO_ONE:
            q_sep_ok = False
        record_inner_witness(dim)
        amp_table[f"k{k}"] = {"l1_sq": dim, "mid_tv": 0, "final_tv": 1}

    check(q_sep_ok, "sec6_thm12_read_once_hadamard_l1_linf_and_zero_mid_tv_flip_all_k1_to_8")

    layer_ok = True
    for h in (1, 2, 3, 4):
        dim = 1 << h
        sv_s = _apply_hadamard_all_qo([QO_ONE] + [QO_ZERO] * (dim - 1), h)
        l1_s = QO_ZERO
        for a in sv_s:
            l1_s = qo_add(l1_s, qo_real_abs(a))
        l1_p = sum(abs(x) for x in [Fraction(1, dim)] * dim)
        if qo_mul(l1_s, l1_s) != (Fraction(dim, 1), F0, F0, F0) or l1_p != F1:
            layer_ok = False
    check(layer_ok, "sec6_thm12_multilayer_read_once_signed_l1sq_2powh_vs_stochastic_1")

    records.append(
        f"RO_H2_EXACT|RO_ERR:{ro_err_table}|NISAN_G3_T3280_ERR:{nisan_err}|TV:{nisan_tv}|SEC6_THM12_K1_8:{amp_table}"
    )
    return {
        "ro_tree_h2_exact_match": True,
        "ro_rounded_l1_p6": ro_err_table,
        "nisan_g3_gf4": {
            "seed_bits": 14,
            "full_coin_bits": 16,
            "seed_enum_reduction": 4,
            "distinct_output_tapes": n_distinct_tapes,
            "exact_yes": str(p_yes_ex),
            "nisan_yes": str(p_yes_ni),
            "err": str(nisan_err),
            "tv": str(nisan_tv),
        },
        "block_read_once_crossover": bro_probes,
        "sec6_thm12_signed_vs_stochastic_k1_to_8": amp_table,
        "digest": sha256("|".join(records).encode("utf-8")).hexdigest()[:16],
    }


def _run_sec6_proxy_and_pathpair_subsuite():
    # ------------------------------------------------------------------
    # Proposition 6: Exact Conditional Cost-Proxy Minimization
    # ------------------------------------------------------------------
    want_f2_b = {32: 440, 64: 2499, 128: 12099, 1024: 994008, 4096: 16507968}
    want_g2_b = {32: 9, 64: 11, 128: 13, 1024: 19, 4096: 23}
    cost_probes = {}
    cost_ok = True
    for log_t in (32, 64, 128, 1024, 4096):
        t_val = 1 << log_t
        b_cm = isqrt(t_val * log_t)
        s_cm = b_cm + ceil_div_int(t_val, b_cm) * ilog2_ceil(b_cm)
        b_fr = isqrt(t_val)
        s_hpr_free = b_fr + ceil_div_int(t_val, b_fr)

        bf, vf, uf_stop = _exact_min_F2(t_val)
        bg, vg, bg_stop = _exact_min_G2(t_val)
        s_bd = ceil_div_int(t_val, isqrt(log_t))

        if not (s_hpr_free < s_cm < vf < t_val):
            cost_ok = False
        if bf != want_f2_b[log_t] or bg != want_g2_b[log_t]:
            cost_ok = False
        if log_t == 32 and vf != 10810306:
            cost_ok = False
        if log_t == 64 and vf != 7944600243023472:
            cost_ok = False
        if not (vg < t_val):
            cost_ok = False
        if log_t >= 1024 and not (vg > s_bd):
            cost_ok = False

        entry = {
            "F2_b_star": bf,
            "F2_bits": vf.bit_length(),
            "F2_u_stop": uf_stop,
            "G2_b_star": bg,
            "G2_bits": vg.bit_length(),
            "G2_b_stop": bg_stop,
            "s_hpr_free_bits": s_hpr_free.bit_length(),
            "s_cm_bits": s_cm.bit_length(),
            "s_bd_bits": s_bd.bit_length(),
            "G2_gt_bd": vg > s_bd,
        }
        if log_t in (32, 64):
            entry["F2_exact"] = vf
        cost_probes[f"logt_{log_t}"] = entry
    check(cost_ok, "sec6_prop6_exact_interval_min_F2_G2_and_hierarchy_verified", category="tradeoff_probe")

    # Live 3-qubit 8-gate Q(zeta_8) Ben Daniel path-pair summation witness
    p_dense, p_pair, n_pairs = _run_3q_circuit_dense_and_pathpair()
    check(
        p_dense == p_pair and n_pairs == 16
        and p_dense == (FHALF, Fraction(-1, 4), F0, Fraction(1, 4)),
        "sec6_prop6_live_3q_8gate_bendaniel_pathpair_equals_dense_born",
    )

    return {
        "proxy_cost_probes": cost_probes,
        "bendaniel_3q_pathpair_prob_qsqrt2": (str(p_dense[0]), str(p_dense[1])),
        "sub_record": f"SEC6_PROXY_COST:{cost_probes}|PP_EQ_DENSE:{p_dense[0]},{p_dense[1]}",
    }


def run_module_6_williams_bendaniel_wedge():
    set_section("M6_SEC6_WILLIAMS_BENDANIEL_WEDGE_AND_PROXIES")
    r_sc = _run_sec6_shared_coin_subsuite()
    r_rq = _run_sec6_read_once_and_quantum_subsuite()
    r_pp = _run_sec6_proxy_and_pathpair_subsuite()
    comb = f"{r_sc['digest']}|{r_rq['digest']}|{r_pp['sub_record']}"
    return {
        "shared_coin_obstruction": r_sc,
        "read_once_and_quantum_sep": r_rq,
        "proxy_cost_probes": r_pp["proxy_cost_probes"],
        "bendaniel_3q_pathpair_prob_qsqrt2": r_pp["bendaniel_3q_pathpair_prob_qsqrt2"],
        "digest": sha256(comb.encode("utf-8")).hexdigest()[:16],
    }


# ===========================================================================
# Main Entrypoint
# ===========================================================================

def main():
    t0 = monotonic_ns()
    r0 = run_module_0_self_audit()
    r1 = run_module_1_catalyst_rigidity()
    r2 = run_module_2_coherent_catalytic_dft()
    r3 = run_module_3_twoprime_m6_v48_treeeval()
    r4 = run_module_4_threeprime_m30_v960_treeeval()
    r5 = run_module_5_3reg_reuse_and_coherent_qcspace()
    r6 = run_module_6_williams_bendaniel_wedge()
    elapsed_ns = monotonic_ns() - t0

    canonical_payload = (
        f"SRC={r0['source_sha256']}|M1={r1}|M2={r2}|M3={r3}|M4={r4}|M5={r5}|M6={r6}"
        f"|CHECKS={_CHECK_COUNT}|SECTIONS={sorted(_SECTION_COUNTS.items())}"
        f"|CATS={sorted(_CATEGORY_COUNTS.items())}|INNER={_INNER_WITNESS_EVALS}"
        f"|SEC_INNER={sorted(_SECTION_INNER_EVALS.items())}"
    )
    payload_digest = sha256(canonical_payload.encode("utf-8")).hexdigest()

    print("=== QUANTITATIVE UNITARY CATALYST RIGIDITY & EQUIVARIANT MV CATALYTIC TREEEVAL VERIFIER (v1.0.0) ===")
    print(f"python_version          : {sys.version.split()[0]}")
    print(f"source_sha256           : {r0['source_sha256']}")
    print(f"formal_coverage         : {PREPRINT_METADATA['formal_coverage']}")
    print(f"ordinary_bpp_vs_bqp     : {PREPRINT_METADATA['ordinary_bpp_vs_bqp']}")
    print(f"general_sub_bd          : {PREPRINT_METADATA['general_sub_bendaniel_status']}")
    print(f"m0_diag_counts          : ast={r0['ast_nodes_diag']}, bc_objs={r0['bc_code_objs_diag']}, bc_instrs={r0['bc_instrs_diag']}")
    print(f"m1_sec2_rigidity_digest : {r1['digest']}")
    print(f"m2_sec3_cdft_digest     : {r2['digest']}")
    print(f"m3_sec4_5_m6_v48_digest : {r3['digest']}")
    print(f"m4_sec4_5_m30_v960_dig  : {r4['digest']}")
    print(f"m5_sec5_3reg_qcsp_dig   : {r5['digest']}")
    print(f"m6_sec6_wedge_digest    : {r6['digest']}")
    print(f"section_checks          : {sorted(_SECTION_COUNTS.items())}")
    print(f"section_inner_evals     : {sorted(_SECTION_INNER_EVALS.items())}")
    print(f"category_checks         : {sorted(_CATEGORY_COUNTS.items())}")
    print(f"inner_witness_evals     : {_INNER_WITNESS_EVALS}")
    print(f"total_checks_passed     : {_CHECK_COUNT}")
    print(f"canonical_digest        : {payload_digest}")
    print(f"elapsed                 : {fmt_ms(elapsed_ns)}")
    print("STATUS                  : PASS")


if __name__ == "__main__":
    main()
