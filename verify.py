#!/usr/bin/env python3
"""Exact Zero-Float Pure-Stdlib Verifier for:
Quantitative Unitary Catalyst Rigidity and Arbitrary-Binary-Tape Equivariant
Matching-Vector Catalytic Tree Evaluation (v2.0.0, December 22, 2026).

Author: Daniel Fredriksen (Quantyra Inc., ORCID 0009-0002-9123-7435)
License: CC BY 4.0

Arithmetic & Reproducibility Contract:
  * 100% pure Python 3 standard library (zero third-party dependencies).
  * 100% exact integer, rational (Fraction), modular (F_5, F_7, F_17, F_31,
    F_211, F_2311, Z_6, Z_30, Z_210, Z_2310, Z[zeta_8]/9, Z[zeta_8]/17), and
    cyclotomic (Q(zeta_8), Q(zeta_3), Q(zeta_5), Q(zeta_17)) arithmetic.
  * Zero float or complex literals or calls, zero ast.Div (/), zero ast.Pow (**)
    or pow(), zero bare assert statements.
  * Self-audited in Module 0 via AST traversal and recursive dis bytecode
    inspection across optimize=0 and optimize=1, together with representative
    synthetic positive controls covering every reported AST and bytecode
    violation category.

Epistemic Scope:
  * formal_coverage = 0 (analytical proofs plus exact finite algebraic witnesses;
    no Lean, Coq, or Isabelle kernel certification is claimed).
  * Ordinary total-language BPP versus BQP remains STRICTLY_OPEN.
  * Breaking Ben Daniel's O(t / sqrt(log t)) deterministic space bound on general
    unrestricted multitape BPTIME[t] or BQTIME[t] remains STRICTLY_OPEN.
  * Fixed-tree log-height Model B is algebraically established for every fixed
    prime count r >= 2 pending five uniform QCL circuit-compilation items
    (B1)-(B5). General-time space-bounded Model-A reversible compilation remains
    explicitly OPEN under four isolated compiler obligations (O1)-(O4),
    documented in Section 5.4 of the manuscript alongside our certified finite
    Toy TM, gather-gadget, bijective Bennett, and macroscopic schedule-descriptor
    witnesses.
"""

import ast
import dis
import sys
import types
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import isqrt
from os.path import abspath
from time import monotonic_ns


PREPRINT_METADATA = {
    "title": (
        "Quantitative Unitary Catalyst Rigidity and Arbitrary-Binary-Tape "
        "Equivariant Matching-Vector Catalytic Tree Evaluation"
    ),
    "author": "Daniel Fredriksen (Quantyra Inc., ORCID 0009-0002-9123-7435)",
    "version": "2.0.0",
    "prior_version": "1.0.0 (DOI 10.5281/zenodo.25489901, Concept DOI 10.5281/zenodo.25489900)",
    "date": "2026-12-22",
    "license": "CC-BY-4.0",
    "formal_coverage": 0,
    "ordinary_bpp_vs_bqp": "STRICTLY_OPEN",
    "general_sub_bendaniel_status": "STRICTLY_OPEN",
    "primary_references": (
        "Buhrman et al. TQC 2025 (arXiv:2506.16324, Thms 2-4); "
        "Morrison Orozco-Sheffield-Williams Oct 2026 (arXiv:2610.24377, Cor 4.6, Sec 5.1 / Lemma 5.1); "
        "Henzinger-Pyne-Ragavan Feb 2026 (arXiv:2602.14320, Rem 3.3, Lemmas 3.6 & 4.6, Thms 4.1 & 5.1, Cors 4.2 & 5.2); "
        "Williams STOC 2025 (arXiv:2502.17779, Thms 1.1 & 2.2, Lemma 2.1, Secs 3-4); "
        "Ben Daniel Nov 2026 (arXiv:2611.01884, Thms 1-2, Lemmas 8-11); "
        "S. Cook et al. TOCT 2012; Buhrman et al. STOC 2014; Cook-Mertz STOC 2020/2024; "
        "Dankert-Cleve-Emerson-Livine PRA 2009; Gross-Audenaert-Eisert JMP 2007; "
        "Bravyi-Browne-Calpin-Campbell-Gosset-Howard Quantum 2019 (arXiv:1808.00128, Sec 6); "
        "Knill-Laflamme PRL 1998; Watrous Comput. Complexity 2003; Fefferman-Remscrim STOC 2021; "
        "Grolmusz Combinatorica 2000; Babai-Frankl 1992; Nisan Combinatorica 1992; Naor-Naor 1993; "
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

ALLOWED_MATH_NAMES = frozenset(("isqrt",))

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


class _ChildResidualError(RuntimeError):
    """Raised fail-closed when a recursive catalytic child returns a nonzero residual."""


class _ZeroDenominatorError(RuntimeError):
    """Raised fail-closed when a scalar normalization denominator vanishes."""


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


def mod_inv_coprime(a, m):
    """Exact modular inverse of a mod m via extended Euclidean algorithm (raises if non-unit)."""
    a %= m
    if a == 0:
        raise ZeroDivisionError("non-unit mod m")
    old_r, r = a, m
    old_s, s = 1, 0
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
    if old_r != 1:
        raise ZeroDivisionError("non-unit mod m")
    return old_s % m


def is_prime_exact(n):
    """Deterministic exact trial-division primality test for moderate integers."""
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if (n & 1) == 0 or (n % 3) == 0:
        return False
    lim = isqrt(n)
    d = 5
    while d <= lim:
        if (n % d) == 0 or (n % (d + 2)) == 0:
            return False
        d += 6
    return True


def mult_order_mod_p(g, p):
    """Exact multiplicative order of g in F_p^* (prime p)."""
    g %= p
    if g == 0:
        raise ValueError("zero has no multiplicative order")
    ord_val = p - 1
    rem = ord_val
    pf = []
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            pf.append(d)
            while rem % d == 0:
                rem //= d
        d += 1
    if rem > 1:
        pf.append(rem)
    for pr in pf:
        while ord_val % pr == 0 and mod_pow(g, ord_val // pr, p) == 1:
            ord_val //= pr
    return ord_val


def ctz_int(n):
    """Exact 2-adic valuation v_2(n) for positive integer n."""
    if n <= 0:
        raise ValueError("ctz_int requires n > 0")
    c = 0
    while (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def ceil_div_int(a, b):
    if b <= 0:
        raise ValueError("ceil_div_int requires b > 0")
    return (a + b - 1) // b


def ceil_isqrt(n):
    """Exact integer ceil(sqrt(n)) for n >= 0."""
    if n < 0:
        raise ValueError("ceil_isqrt requires n >= 0")
    r = isqrt(n)
    return r if r * r == n else (r + 1)


def ilog2_ceil(n):
    if n < 1:
        raise ValueError("ilog2_ceil requires n >= 1")
    return (n - 1).bit_length()


def ilog2_floor(n):
    if n < 1:
        raise ValueError("ilog2_floor requires n >= 1")
    return n.bit_length() - 1


def iroot_floor(n, r):
    """Exact integer floor(n^{1/r}) for n >= 0, r >= 1."""
    if n < 0 or r < 1:
        raise ValueError("iroot_floor requires n >= 0 and r >= 1")
    if n < 2 or r == 1:
        return n
    lo = 1
    hi = 1 << ((n.bit_length() + r - 1) // r)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if int_pow(mid, r) <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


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


def stream_colex_member(elem, rank, k, n):
    """Low-subset-storage classical streaming colexicographic membership predicate:
    tests whether elem belongs to the rank-th k-subset of {0..n-1} without materializing
    the k-element subset tuple internally (classical binary search, not a demonstrated
    reversible circuit subroutine)."""
    if n < 0 or k < 0 or k > n:
        raise ValueError("COLEX_INVALID_SUBSET_SIZE")
    max_rank = binom_int(n, k)
    if rank < 0 or rank >= max_rank:
        raise ValueError("COLEX_INVALID_RANK")
    if elem < 0 or elem >= n:
        return False
    rem = rank
    hi = n - 1
    found = False
    for j in range(k, 0, -1):
        lo_x = j - 1
        hi_x = hi
        while lo_x < hi_x:
            mid = (lo_x + hi_x + 1) // 2
            if binom_int(mid, j) <= rem:
                lo_x = mid
            else:
                hi_x = mid - 1
        if lo_x == elem:
            found = True
        rem -= binom_int(lo_x, j)
        hi = lo_x - 1
    return found


def stream_colex_intersection_size(rk1, rk2, k, n):
    """Compute |A_{rk1} cap A_{rk2}| by streaming element-by-element membership
    without materializing k-element subset arrays."""
    cnt = 0
    for elem in range(n):
        if stream_colex_member(elem, rk1, k, n) and stream_colex_member(elem, rk2, k, n):
            cnt += 1
    return cnt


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
    fa = a if type(a) is Fraction else Fraction(a, 1)
    fb = b if type(b) is Fraction else Fraction(b, 1)
    fc = c if type(c) is Fraction else Fraction(c, 1)
    fd = d if type(d) is Fraction else Fraction(d, 1)
    return (fa, fb + fd, fc, fd - fb)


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
        for i in range(k + 1, n):
            A[i][k] = QO_ZERO
            A[k][i] = QO_ZERO
    return True


def _qo_det(M):
    """Exact recursive cofactor determinant over Q(zeta_8) for small matrices (n <= 4)."""
    n = len(M)
    if n == 0:
        return QO_ONE
    if n == 1:
        return M[0][0]
    if n == 2:
        return qo_sub(qo_mul(M[0][0], M[1][1]), qo_mul(M[0][1], M[1][0]))
    acc = QO_ZERO
    row0 = M[0]
    for c in range(n):
        el = row0[c]
        if el == QO_ZERO:
            continue
        sub = [[M[r][j] for j in range(n) if j != c] for r in range(1, n)]
        term = qo_mul(el, _qo_det(sub))
        acc = qo_add(acc, term) if (c & 1) == 0 else qo_sub(acc, term)
    return acc


def _qo_is_hermitian_psd_by_principal_minors(M):
    """Independent exact Hermitian PSD test for small matrices (n <= 4):
    a Hermitian matrix is PSD iff every nonempty principal minor is real and >= 0."""
    n = len(M)
    for i in range(n):
        for j in range(n):
            if M[i][j] != qo_conj(M[j][i]):
                return False
    for mask in range(1, 1 << n):
        idxs = [i for i in range(n) if (mask >> i) & 1]
        sub = [[M[r][c] for c in idxs] for r in idxs]
        det_val = _qo_det(sub)
        if (not qo_is_real(det_val)) or qo_real_cmp(det_val, QO_ZERO) < 0:
            return False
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
    for i in range(n):
        for j in range(i, n):
            if delta[i][j] != qo_conj(delta[j][i]):
                return False, QO_ZERO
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
        ("y = float(1)", "bad_call"),
        ("y = complex(1, 0)", "bad_call"),
        ("y = eval('1')", "bad_call"),
        ("exec('y = 1')", "bad_call"),
        ("m = __import__('os')", "bad_call"),
        ("y = x.pow(2)", "bad_call"),
        ("y = x.float()", "bad_call"),
        ("y = x.complex()", "bad_call"),
        ("import random", "bad_import"),
        ("from os import path", "bad_import"),
        ("from math import sqrt", "bad_import"),
    )
    all_ast_hit = all(
        _audit_ast_tree(ast.parse(snip, filename="<ast_ctrl>"))[key] >= 1
        for snip, key in ast_controls
    )
    check(all_ast_hit, "ast_positive_controls_all_19_trigger", cat0)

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
        and icbrt_floor(1000) == 10 and icbrt_floor(999) == 9
        and iroot_floor(10000, 4) == 10 and iroot_floor(9999, 4) == 9
        and iroot_floor(243, 5) == 3 and iroot_floor(242, 5) == 2
        and ceil_isqrt(16) == 4 and ceil_isqrt(17) == 5
        and ctz_int(48) == 4 and ctz_int(960) == 6 and ctz_int(44520) == 3,
        "prim_int_pow_fpow_iroot_ceil_isqrt_ctz_exact",
        cat0,
    )
    check(
        is_prime_exact(7) and is_prime_exact(31) and is_prime_exact(211)
        and is_prime_exact(2311) and not is_prime_exact(210) and not is_prime_exact(30031)
        and mult_order_mod_p(3, 7) == 6 and mult_order_mod_p(3, 31) == 30
        and mult_order_mod_p(2, 211) == 210 and mult_order_mod_p(41, 211) == 210
        and mult_order_mod_p(3, 2311) == 2310,
        "prim_exact_primality_and_mult_order_7_31_211_2311",
        cat0,
    )
    check(qo_mul(QO_SQRT2, QO_INV_SQRT2) == QO_ONE, "prim_qo_sqrt2_exact", cat0)
    check(qo_mul(QO_OMEGA, qo_inv(QO_OMEGA)) == QO_ONE, "prim_qo_inv_omega_exact", cat0)
    check(
        qo_mul(qo_add(QO_ONE, QO_OMEGA), qo_inv(qo_add(QO_ONE, QO_OMEGA))) == QO_ONE,
        "prim_qo_inv_nontrivial_exact",
        cat0,
    )
    coprime_neg_ok = False
    try:
        mod_inv_coprime(6, 15)
    except ZeroDivisionError:
        coprime_neg_ok = True
    check(
        all((mod_inv_prime(a, p) * a) % p == 1 for p in (5, 7, 17, 31, 211) for a in range(1, p))
        and (mod_inv_prime(1234, 2311) * 1234) % 2311 == 1
        and (mod_inv_coprime(7, 30) * 7) % 30 == 1
        and coprime_neg_ok,
        "prim_mod_inv_prime_and_coprime_exact",
        cat0,
    )
    # Independent PSD regression suite: 2x2 PSD/indefinite, 3x3 indefinite Schur-pivot falsifier
    # [[1,1,1],[1,2,0],[1,0,1]] (x^T M x = -4 at x = (-3,1,3)), non-diagonal singular PSD matrices,
    # pivot-permutation matrices (zero top-left diagonal), and full principal-minor cross-checks!
    q2 = qo_from_frac(2)
    q1pi = qo_add(QO_ONE, QO_I)
    q1mi = qo_sub(QO_ONE, QO_I)
    M_indef3 = [
        [QO_ONE, QO_ONE, QO_ONE],
        [QO_ONE, q2, QO_ZERO],
        [QO_ONE, QO_ZERO, QO_ONE],
    ]
    x_fals = (qo_from_frac(-3), QO_ONE, qo_from_frac(3))
    quad_fals = qo_inner(x_fals, qo_mat_vec(M_indef3, x_fals))
    v_rk1 = (QO_ONE, QO_I, QO_OMEGA)
    M_sing_rk1 = [[qo_mul(v_rk1[r], qo_conj(v_rk1[c])) for c in range(3)] for r in range(3)]
    v_rk2a = (QO_ONE, QO_ONE, QO_ZERO)
    v_rk2b = (QO_ZERO, QO_ONE, QO_I)
    M_sing_rk2 = [
        [
            qo_add(qo_mul(v_rk2a[r], qo_conj(v_rk2a[c])), qo_mul(v_rk2b[r], qo_conj(v_rk2b[c])))
            for c in range(3)
        ]
        for r in range(3)
    ]
    v_null = (QO_ONE, QO_MONE, QO_I)
    M_sing_pert_bad = [
        [
            qo_sub(M_sing_rk2[r][c], qo_scale_frac(qo_mul(v_null[r], qo_conj(v_null[c])), Fraction(1, 100)))
            for c in range(3)
        ]
        for r in range(3)
    ]
    M_piv_psd = [
        [QO_ZERO, QO_ZERO, QO_ZERO],
        [QO_ZERO, q2, q1pi],
        [QO_ZERO, q1mi, q2],
    ]
    M_piv_bad1 = [
        [QO_ZERO, QO_ZERO, QO_ZERO],
        [QO_ZERO, QO_ONE, q2],
        [QO_ZERO, q2, QO_ONE],
    ]
    M_piv_bad2 = [
        [QO_ZERO, QO_ONE, QO_ZERO],
        [QO_ONE, QO_ONE, QO_ZERO],
        [QO_ZERO, QO_ZERO, QO_ONE],
    ]
    psd_cases = (
        ([[QO_ONE, QO_I], [QO_MI, QO_ONE]], True),
        ([[QO_ONE, q2], [q2, QO_ONE]], False),
        (M_indef3, False),
        (M_sing_rk1, True),
        (M_sing_rk2, True),
        (M_sing_pert_bad, False),
        (M_piv_psd, True),
        (M_piv_bad1, False),
        (M_piv_bad2, False),
    )
    psd_all_ok = (quad_fals == qo_from_frac(-4)) and all(
        qo_is_hermitian_psd(mat) == want
        and _qo_is_hermitian_psd_by_principal_minors(mat) == want
        for mat, want in psd_cases
    )
    check(psd_all_ok, "prim_hermitian_psd_certificate_and_principal_minor_crosscheck_exact", cat0)
    nilp_ok, nilp_s = dm_exact_rank2_trace_dist_sq(
        [[QO_ZERO, QO_ONE], [QO_ZERO, QO_ZERO]],
        [[QO_ZERO, QO_ZERO], [QO_ZERO, QO_ZERO]],
    )
    valid_rk2_ok, valid_rk2_s = dm_exact_rank2_trace_dist_sq(
        [[QO_ONE, QO_ZERO], [QO_ZERO, QO_ZERO]],
        [[QO_ZERO, QO_ZERO], [QO_ZERO, QO_ONE]],
    )
    check(
        (not nilp_ok) and nilp_s == QO_ZERO and valid_rk2_ok and valid_rk2_s == QO_ONE,
        "prim_rank2_trace_dist_hermiticity_guard_rejects_nilpotent_exact",
        cat0,
    )
    check(
        all(qp_mul(qp_zeta_pow(k, p), qp_conj(qp_zeta_pow(k, p), p), p) == qp_one(p) for p in (5, 17) for k in range(p)),
        "prim_qzetap_unitarity_f5_f17_exact",
        cat0,
    )
    colex_neg_hit = True
    for bad_args in ((3, 2, 3), (-1, 2, 3), (0, 0, -1), (0, -1, 2), (0, 3, 2)):
        raised = False
        try:
            colex_unrank_subset(*bad_args)
        except ValueError:
            raised = True
        if not raised:
            colex_neg_hit = False
    colex_pos_ok = (
        colex_unrank_subset(0, 2, 3) == (0, 1)
        and colex_unrank_subset(1, 2, 3) == (0, 2)
        and colex_unrank_subset(2, 2, 3) == (1, 2)
        and colex_rank_subset((1, 2)) == 2
    )
    check(colex_neg_hit and colex_pos_ok, "prim_colex_unrank_domain_and_roundtrip_exact", cat0)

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


def _kraus_pure_fidelity_unnorm(A_list, v_unnorm):
    """Exact fidelity <u| E_C(|u><u|) |u> for unnormalized vector v_unnorm (dividing by ||v||^4)."""
    n2 = qo_norm2(v_unnorm)
    n4_inv = qo_inv(qo_mul(n2, n2))
    acc = QO_ZERO
    for Aa in A_list:
        val = qo_inner(v_unnorm, qo_mat_vec(Aa, v_unnorm))
        if val != QO_ZERO:
            acc = qo_add(acc, qo_abs2(val))
    return qo_mul(acc, n4_inv)


def _kraus_apply_dm(A_list, rho):
    """Exact channel E_C(rho) = sum_a A_a rho A_a^dagger over Q(zeta_8)."""
    d_c = len(rho)
    out = [[QO_ZERO] * d_c for _ in range(d_c)]
    for Aa in A_list:
        tmp = qo_mat_mul(qo_mat_mul(Aa, rho), qo_mat_dagger(Aa))
        for i in range(d_c):
            for j in range(d_c):
                out[i][j] = qo_add(out[i][j], tmp[i][j])
    return out


def _gram_delta_from_kraus(A_list):
    """Return (c_vec, deltas, G = sum_a Delta_a^dagger Delta_a, frob_normed = (1/d_c) Tr(G))."""
    d_c = len(A_list[0])
    inv_dc = Fraction(1, d_c)
    c_vec = [qo_scale_frac(qo_trace(Aa), inv_dc) for Aa in A_list]
    deltas = []
    G = [[QO_ZERO] * d_c for _ in range(d_c)]
    for a, Aa in enumerate(A_list):
        Da = [
            [qo_sub(Aa[r][c], c_vec[a] if r == c else QO_ZERO) for c in range(d_c)]
            for r in range(d_c)
        ]
        deltas.append(Da)
        DdD = qo_mat_mul(qo_mat_dagger(Da), Da)
        for r in range(d_c):
            for c in range(d_c):
                G[r][c] = qo_add(G[r][c], DdD[r][c])
    frob_normed = qo_scale_frac(qo_trace(G), inv_dc)
    return c_vec, deltas, G, frob_normed


def _verify_4angle_pperp_identity(A_list, u_vec, v_vec, eta_max_val):
    """Exact 4-angle orthogonal-pair cancellation identity retaining perpendicular leakage P_perp
    on arbitrary orthonormal pair (u_vec, v_vec) over Q(zeta_8):
      sum_{w in {1,i,-1,-i}} eta((u + w v)/sqrt(2))
        == ||phi_u - phi_v||^2 + eta(u) + eta(v) + L_perp(u) + L_perp(v) <= 4 * eta_max.
    Returns (ok, beta_sum, gamma_sum, lperp_u, lperp_v)."""
    d_c = len(u_vec)
    if qo_norm2(u_vec) != QO_ONE or qo_norm2(v_vec) != QO_ONE or qo_inner(u_vec, v_vec) != QO_ZERO:
        return False, QO_ZERO, QO_ZERO, QO_ZERO, QO_ZERO
    lhs = QO_ZERO
    for w_ph in (QO_ONE, QO_I, QO_MONE, QO_MI):
        up = tuple(
            qo_mul(QO_INV_SQRT2, qo_add(u_vec[i], qo_mul(w_ph, v_vec[i])))
            for i in range(d_c)
        )
        lhs = qo_add(lhs, qo_sub(QO_ONE, _kraus_pure_fidelity(A_list, up)))
    eta_u = qo_sub(QO_ONE, _kraus_pure_fidelity(A_list, u_vec))
    eta_v = qo_sub(QO_ONE, _kraus_pure_fidelity(A_list, v_vec))
    phi_diff2 = QO_ZERO
    beta_sum = QO_ZERO
    gamma_sum = QO_ZERO
    lperp_u = QO_ZERO
    lperp_v = QO_ZERO
    for Aa in A_list:
        Au = qo_mat_vec(Aa, u_vec)
        Av = qo_mat_vec(Aa, v_vec)
        uu = qo_inner(u_vec, Au)
        vv = qo_inner(v_vec, Av)
        uv = qo_inner(u_vec, Av)
        vu = qo_inner(v_vec, Au)
        phi_diff2 = qo_add(phi_diff2, qo_abs2(qo_sub(uu, vv)))
        beta_sum = qo_add(beta_sum, qo_abs2(uv))
        gamma_sum = qo_add(gamma_sum, qo_abs2(vu))
        # P_perp w = w - <u|w> u - <v|w> v
        pu = tuple(
            qo_sub(qo_sub(Au[i], qo_mul(uu, u_vec[i])), qo_mul(vu, v_vec[i]))
            for i in range(d_c)
        )
        pv = tuple(
            qo_sub(qo_sub(Av[i], qo_mul(uv, u_vec[i])), qo_mul(vv, v_vec[i]))
            for i in range(d_c)
        )
        lperp_u = qo_add(lperp_u, qo_norm2(pu))
        lperp_v = qo_add(lperp_v, qo_norm2(pv))
    rhs = qo_add(phi_diff2, qo_add(qo_add(eta_u, eta_v), qo_add(lperp_u, lperp_v)))
    ok = (
        lhs == rhs
        and qo_real_cmp(lhs, qo_scale_frac(eta_max_val, Fraction(4, 1))) <= 0
    )
    return ok, beta_sum, gamma_sum, lperp_u, lperp_v


def _verify_weighted_4angle_pperp_identity(A_list, u_vec, v_vec, a_w, b_w):
    """Exact weighted 4-angle identity retaining P_perp at rational weight p = a_w^2/(a_w^2+b_w^2):
      (1/4) sum_{w in {1,i,-1,-i}} eta(a_w u + b_w w v)
        == p(1-p)||phi_u - phi_v||^2 + p^2 eta(u) + (1-p)^2 eta(v) + p(1-p)(L_perp(u) + L_perp(v))."""
    d_c = len(u_vec)
    if qo_norm2(u_vec) != QO_ONE or qo_norm2(v_vec) != QO_ONE or qo_inner(u_vec, v_vec) != QO_ZERO:
        return False, QO_ZERO, QO_ZERO
    p_w = Fraction(a_w * a_w, a_w * a_w + b_w * b_w)
    q_w = F1 - p_w
    avg_eta = QO_ZERO
    for w_ph in (QO_ONE, QO_I, QO_MONE, QO_MI):
        vec = tuple(
            qo_add(qo_scale_frac(u_vec[i], a_w), qo_mul(qo_scale_frac(w_ph, b_w), v_vec[i]))
            for i in range(d_c)
        )
        avg_eta = qo_add(avg_eta, qo_sub(QO_ONE, _kraus_pure_fidelity_unnorm(A_list, vec)))
    avg_eta = qo_scale_frac(avg_eta, FQUART)
    eta_u = qo_sub(QO_ONE, _kraus_pure_fidelity(A_list, u_vec))
    eta_v = qo_sub(QO_ONE, _kraus_pure_fidelity(A_list, v_vec))
    phi_diff2 = QO_ZERO
    lperp_u = QO_ZERO
    lperp_v = QO_ZERO
    for Aa in A_list:
        Au = qo_mat_vec(Aa, u_vec)
        Av = qo_mat_vec(Aa, v_vec)
        uu = qo_inner(u_vec, Au)
        vv = qo_inner(v_vec, Av)
        uv = qo_inner(u_vec, Av)
        vu = qo_inner(v_vec, Au)
        phi_diff2 = qo_add(phi_diff2, qo_abs2(qo_sub(uu, vv)))
        pu = tuple(
            qo_sub(qo_sub(Au[i], qo_mul(uu, u_vec[i])), qo_mul(vu, v_vec[i]))
            for i in range(d_c)
        )
        pv = tuple(
            qo_sub(qo_sub(Av[i], qo_mul(uv, u_vec[i])), qo_mul(vv, v_vec[i]))
            for i in range(d_c)
        )
        lperp_u = qo_add(lperp_u, qo_norm2(pu))
        lperp_v = qo_add(lperp_v, qo_norm2(pv))
    rhs = qo_add(
        qo_scale_frac(qo_add(phi_diff2, qo_add(lperp_u, lperp_v)), p_w * q_w),
        qo_add(qo_scale_frac(eta_u, p_w * p_w), qo_scale_frac(eta_v, q_w * q_w)),
    )
    return (avg_eta == rhs), lperp_u, lperp_v


def _exact_c_star_eta(d_c):
    """Exact unrestricted-work-dimension infidelity rigidity constant C*_eta(d_C):
    a_d = (1 - 1/d_C)^2, kappa_d = (d_C - 2)/(d_C - 1), t_0 = 1/a_d - kappa_d,
    t_* = max(1, t_0), C*_eta(d_C) = a_d * (1 + t_*)^2 / t_*."""
    a_d = Fraction((d_c - 1) * (d_c - 1), d_c * d_c)
    kappa_d = Fraction(d_c - 2, d_c - 1)
    t_0 = fdiv(F1, a_d) - kappa_d
    t_star = t_0 if t_0 > F1 else F1
    return fdiv(a_d * (F1 + t_star) * (F1 + t_star), t_star), t_star, fdiv(t_star, F1 + t_star)


def _leakage_covariance_0(A_list):
    """Compute exact leakage covariance matrix sum_{a >= 1} A_a |0><0| A_a^dagger."""
    d_c = len(A_list[0])
    cov = [[QO_ZERO] * d_c for _ in range(d_c)]
    for Aa in A_list[1:]:
        col0 = [Aa[r][0] for r in range(d_c)]
        for r in range(d_c):
            for c in range(d_c):
                cov[r][c] = qo_add(cov[r][c], qo_mul(col0[r], qo_conj(col0[c])))
    return cov


def _build_householder_u_25_16():
    """Exact 8x8 rational symmetric orthogonal unitary U_{25/16} in O(8) on 2+1 qubits (d_W=4, d_C=2):
    H = I_4 - (1/11) u u^T with u = (4, -2, -1, -1) on span{|0,0>, |1,1>, |2,1>, |3,1>};
    attains exact ||Delta||_op^2 / eta_max == (160/121) / (512/605) == 25/16 == C*_eta(2)."""
    u = (4, -2, -1, -1)
    H = [
        [qo_from_frac((F1 if i == j else F0) - Fraction(u[i] * u[j], 11)) for j in range(4)]
        for i in range(4)
    ]
    sub = (0, 3, 5, 7)
    U = [[QO_ONE if i == j else QO_ZERO for j in range(8)] for i in range(8)]
    for a in range(4):
        for b in range(4):
            U[sub[a]][sub[b]] = H[a][b]
    return U


def _build_householder_u_121_63():
    """Exact 21x21 rational symmetric orthogonal unitary U_{121/63} in O(21) (d_W=7, d_C=3):
    H = I_7 - (2/31) u u^T with u = (5, -1, -1, -1, -1, -1, -1) (||u||^2 = 31)
    on span{|0,0>, |1..3,1>, |4..6,2>} (alpha = -19/31, cov = (300/961) I_2);
    attains exact ||Delta||_op^2 / eta_max == (15400/8649) / (9800/10571) == 121/63 == C*_eta(3)."""
    u = (5, -1, -1, -1, -1, -1, -1)
    H = [
        [qo_from_frac((F1 if i == j else F0) - Fraction(2 * u[i] * u[j], 31)) for j in range(7)]
        for i in range(7)
    ]
    sub = (0, 4, 7, 10, 14, 17, 20)
    U = [[QO_ONE if i == j else QO_ZERO for j in range(21)] for i in range(21)]
    for a in range(7):
        for b in range(7):
            U[sub[a]][sub[b]] = H[a][b]
    return U


def _build_householder_u_361_160():
    """Exact 28x28 rational symmetric orthogonal unitary U_{361/160} in O(28) (d_W=7, d_C=4):
    H = I_7 - (1/1769) u u^T with u = (58, -7, -3, -7, -3, -7, -3) (||u||^2 = 3538 = 58*61)
    on span{|0,0>, |1..2,1>, |3..4,2>, |5..6,3>} (alpha = -55/61, cov = (232/3721) I_3);
    attains exact ||Delta||_op^2 / eta_max == (8265/3721) / (69600/70699) == 361/160 == C*_eta(4)."""
    u = (58, -7, -3, -7, -3, -7, -3)
    H = [
        [qo_from_frac((F1 if i == j else F0) - Fraction(u[i] * u[j], 1769)) for j in range(7)]
        for i in range(7)
    ]
    sub = (0, 5, 9, 14, 18, 23, 27)
    U = [[QO_ONE if i == j else QO_ZERO for j in range(28)] for i in range(28)]
    for a in range(7):
        for b in range(7):
            U[sub[a]][sub[b]] = H[a][b]
    return U


def _build_work_flag_dilation_unitary(U_base, c_f, s_f):
    """Explicit finite-dimensional unitary U_lambda = (|0><0|_F tensor I + |1><1|_F tensor U)(R_F tensor I)
    in O(2 * dim(U_base)), where R_F = [[c_f, -s_f], [s_f, c_f]] in SO(2) (lambda = s_f^2)."""
    n = len(U_base)
    dim = 2 * n
    cf_q = qo_from_frac(c_f)
    sf_q = qo_from_frac(s_f)
    msf_q = qo_from_frac(-s_f)
    U_dil = [[QO_ZERO] * dim for _ in range(dim)]
    for i in range(n):
        U_dil[i][i] = cf_q
        U_dil[i][n + i] = msf_q
        for j in range(n):
            u_ij = U_base[i][j]
            if u_ij != QO_ZERO:
                U_dil[n + i][j] = qo_mul(sf_q, u_ij)
                U_dil[n + i][n + j] = qo_mul(cf_q, u_ij)
    return U_dil


def _build_u_ent_2q(c_frac, s_frac):
    """Exact 4x4 rational orthogonal entangling unitary on 1+1 qubits mixing |0,0> <-> |1,1>."""
    cf = qo_from_frac(c_frac)
    sf = qo_from_frac(s_frac)
    return [
        [cf, QO_ZERO, QO_ZERO, qo_neg(sf)],
        [QO_ZERO, QO_ONE, QO_ZERO, QO_ZERO],
        [QO_ZERO, QO_ZERO, QO_ONE, QO_ZERO],
        [sf, QO_ZERO, QO_ZERO, cf],
    ]


def _build_small_eps_qi_witness(t_frac, u_frac):
    """Exact 4x4 unitary in U(4) over Q(i) <= Q(zeta_8) on 1+1 qubits:
      e^{i*phi} = ((1-t^2) + 2it)/(1+t^2), cos(th) = (1-u^2)/(1+u^2), sin(th) = 2u/(1+u^2).
    As t -> 0+ with u/t -> sqrt(3/2), eta_max -> 0+ while ||Delta||_op^2 / eta_max -> 25/16."""
    cp = fdiv(F1 - t_frac * t_frac, F1 + t_frac * t_frac)
    sp = fdiv(Fraction(2, 1) * t_frac, F1 + t_frac * t_frac)
    ct = fdiv(F1 - u_frac * u_frac, F1 + u_frac * u_frac)
    st = fdiv(Fraction(2, 1) * u_frac, F1 + u_frac * u_frac)
    eip = qo_from_qsqrt2_i(cp, F0, sp, F0)
    emip = qo_from_qsqrt2_i(cp, F0, -sp, F0)
    a00 = qo_scale_frac(eip, ct)
    s_qo = qo_from_frac(st)
    c_qo = qo_from_frac(ct)
    return [
        [a00, QO_ZERO, QO_ZERO, qo_neg(qo_scale_frac(eip, st))],
        [QO_ZERO, emip, QO_ZERO, QO_ZERO],
        [QO_ZERO, QO_ZERO, QO_ONE, QO_ZERO],
        [s_qo, QO_ZERO, QO_ZERO, c_qo],
    ], cp, sp, ct, st


def _build_exact_dc3_unitary(t_frac, u_frac):
    """Exact 9x9 unitary U^{(3)} in U(9) over Q(zeta_8) on d_W=3, d_C=3:
    acts on span{|0,0>, |1,1>, |2,2>} (indices 0, 4, 8) and Identity on complement;
    Kraus A_0 = diag(e^{i*phi}*cos(th), 1, 1), A_1 = (sin(th)/sqrt(2))|1><0|, A_2 = (sin(th)/sqrt(2))|2><0|."""
    cp = fdiv(F1 - t_frac * t_frac, F1 + t_frac * t_frac)
    sp = fdiv(Fraction(2, 1) * t_frac, F1 + t_frac * t_frac)
    ct = fdiv(F1 - u_frac * u_frac, F1 + u_frac * u_frac)
    st = fdiv(Fraction(2, 1) * u_frac, F1 + u_frac * u_frac)
    eip = qo_from_qsqrt2_i(cp, F0, sp, F0)
    inv_s2 = QO_INV_SQRT2
    V3 = [
        [qo_scale_frac(eip, ct), qo_neg(qo_scale_frac(eip, st)), QO_ZERO],
        [qo_scale_frac(inv_s2, st), qo_scale_frac(inv_s2, ct), inv_s2],
        [qo_scale_frac(inv_s2, st), qo_scale_frac(inv_s2, ct), qo_neg(inv_s2)],
    ]
    sub = (0, 4, 8)
    U = [[QO_ONE if i == j else QO_ZERO for j in range(9)] for i in range(9)]
    for a in range(3):
        for b in range(3):
            U[sub[a]][sub[b]] = V3[a][b]
    return U, cp, sp, ct, st


def _build_exact_dc4_unitary(t_frac, u_frac):
    """Exact 40x40 unitary U^{(4)} in U(40) over Q(i) on d_W=10, d_C=4:
    exact rational Householder reflection in O(10) with row-0 phase e^{i*phi}, embedded on
    {|0,0>, |1..3, 1>, |4..6, 2>, |7..9, 3>}."""
    cp = fdiv(F1 - t_frac * t_frac, F1 + t_frac * t_frac)
    sp = fdiv(Fraction(2, 1) * t_frac, F1 + t_frac * t_frac)
    ct = fdiv(F1 - u_frac * u_frac, F1 + u_frac * u_frac)
    st = fdiv(Fraction(2, 1) * u_frac, F1 + u_frac * u_frac)
    eip = qo_from_qsqrt2_i(cp, F0, sp, F0)
    st3 = fdiv(st, Fraction(3, 1))
    v_vec = [F1 - ct] + [-st3 for _ in range(9)]
    inv_denom = fdiv(F1, F1 - ct)
    V10 = [[QO_ZERO] * 10 for _ in range(10)]
    for i in range(10):
        for j in range(10):
            h_ij = (F1 if i == j else F0) - v_vec[i] * v_vec[j] * inv_denom
            V10[i][j] = qo_scale_frac(eip, h_ij) if i == 0 else qo_from_frac(h_ij)
    sub = (0, 5, 9, 13, 18, 22, 26, 31, 35, 39)
    U = [[QO_ONE if i == j else QO_ZERO for j in range(40)] for i in range(40)]
    for a in range(10):
        for b in range(10):
            U[sub[a]][sub[b]] = V10[a][b]
    return U, cp, sp, ct, st


def _build_ry_ctrl_unitary(cos_f, sin_f):
    """Exact 4x4 rational orthogonal controlled-R_y(theta) on 1+1 qubits:
    U = R_y(theta) tensor |0><0|_C + I_W tensor |1><1|_C."""
    c = qo_from_frac(cos_f)
    s = qo_from_frac(sin_f)
    return [
        [c, QO_ZERO, qo_neg(s), QO_ZERO],
        [QO_ZERO, QO_ONE, QO_ZERO, QO_ZERO],
        [s, QO_ZERO, c, QO_ZERO],
        [QO_ZERO, QO_ZERO, QO_ZERO, QO_ONE],
    ]


def _build_magic_projector_unitary(n_cat):
    """Exact unitary U_magic^(n_cat) = X_W tensor |T^{tensor n}><T^{tensor n}| + I_W tensor (I - P_T)
    over Q(zeta_8) on 1 + n_cat qubits, where |T> = (|0> + omega |1>)/sqrt(2)."""
    d_c = 1 << n_cat
    t1 = (QO_INV_SQRT2, qo_mul(QO_OMEGA, QO_INV_SQRT2))
    tv = [QO_ONE]
    for _ in range(n_cat):
        nxt = []
        for a in tv:
            nxt.append(qo_mul(a, t1[0]))
            nxt.append(qo_mul(a, t1[1]))
        tv = nxt
    tv = tuple(tv)
    P = _outer_ket_bra(tv)
    dim = 2 * d_c
    U = [[QO_ZERO] * dim for _ in range(dim)]
    for r in range(d_c):
        for c in range(d_c):
            imP = qo_sub(QO_ONE if r == c else QO_ZERO, P[r][c])
            U[r][c] = imP
            U[d_c + r][d_c + c] = imP
            U[r][d_c + c] = P[r][c]
            U[d_c + r][c] = P[r][c]
    return U, tv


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

            # Exact averaged-complement universal constant C*_d <= c_tilde_d = (1 + a_d)^2 < c_d = 1 + 3*a_d < 4:
            # ||Delta||_op^2 <= C*_d * eta_max <= C*_d * eps <= c_tilde_d * eps < c_d * eps < 4 * eps for all eps > 0!
            a_d_sq = one_m_inv * one_m_inv
            c_star_fac, _, _ = _exact_c_star_eta(d_c)
            ub_factor = F1 + Fraction(3, 1) * a_d_sq
            ub_tilde_fac = (F1 + a_d_sq) * (F1 + a_d_sq)
            sharp_ub_val = c_star_fac * eta_max_want
            sharp_eps_ub = c_star_fac * eps_val
            M_ub_psd = [
                [qo_sub(qo_from_frac(sharp_ub_val) if r == c else QO_ZERO, G[r][c]) for c in range(d_c)]
                for r in range(d_c)
            ]
            op_ub_ok = (
                qo_is_hermitian_psd(M_ub_psd)
                and Fraction(4, 1) * a_d_sq <= c_star_fac <= ub_tilde_fac < ub_factor < Fraction(4, 1)
                and (d_c == 2 or c_star_fac < ub_tilde_fac)
                and (d_c < 5 or c_star_fac == Fraction(4, 1) * a_d_sq)
                and lam_exact <= sharp_ub_val
                and sharp_ub_val <= sharp_eps_ub
                and (
                    (eps_val == F0 and lam_exact == F0 and sharp_ub_val == F0)
                    or (
                        eps_val > F0
                        and sharp_eps_ub <= ub_tilde_fac * eps_val < ub_factor * eps_val < Fraction(4, 1) * eps_val
                        and (
                            eta_max_want == F0
                            or sharp_ub_val <= ub_tilde_fac * eta_max_want < ub_factor * eta_max_want < Fraction(4, 1) * eta_max_want
                        )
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
    #    U_ent = real orthogonal 4x4 on 1+1 qubits mixing |0,0> <-> |1,1> by (15/17, 8/17)
    #    Includes explicit 4-angle P_perp-retaining identity on basis AND non-basis orthogonal pairs!
    # ------------------------------------------------------------------
    s_p = qo_from_frac(Fraction(8, 17))
    U_ent = _build_u_ent_2q(Fraction(15, 17), Fraction(8, 17))
    check(qo_is_unitary(U_ent), "sec2_thm1_nonblock_entangling_1plus1q_unitary")
    A_ent = _extract_kraus_A(U_ent, 2, 2, x_in=0)
    _, _, G_ent, frob_ent = _gram_delta_from_kraus(A_ent)
    fid_ent_sum = QO_ZERO
    eta_ent_max = QO_ZERO
    for tau in d2_1q:
        rho_t = _reduced_cat_dm_from_kraus(A_ent, tau)
        fid_t = dm_pure_fidelity_qo(rho_t, tau)
        eta_t = qo_sub(QO_ONE, fid_t)
        fid_ent_sum = qo_add(fid_ent_sum, fid_t)
        if qo_real_cmp(eta_t, eta_ent_max) > 0:
            eta_ent_max = eta_t
    eta_ent_bar = qo_sub(QO_ONE, qo_scale_frac(fid_ent_sum, Fraction(1, 6)))
    # Tighter weighted bound c_tilde_2 = 25/16 gives (25/16)*(64/289) = 100/289 > 65/289 (and < old 112/289)!
    bound_ent_tilde = qo_scale_frac(eta_ent_max, Fraction(25, 16))
    M_ent_psd = [
        [qo_sub(bound_ent_tilde if r == c else QO_ZERO, G_ent[r][c]) for c in range(2)]
        for r in range(2)
    ]
    # Execute exact 4-angle identity on U_ent for basis (|0>, |1>) AND non-basis (|+>, |->), (|+i>, |-i>)!
    e0_2 = (QO_ONE, QO_ZERO)
    e1_2 = (QO_ZERO, QO_ONE)
    plus_2 = (QO_INV_SQRT2, QO_INV_SQRT2)
    minus_2 = (QO_INV_SQRT2, qo_neg(QO_INV_SQRT2))
    plusi_2 = (QO_INV_SQRT2, qo_mul(QO_I, QO_INV_SQRT2))
    minusi_2 = (QO_INV_SQRT2, qo_mul(QO_MI, QO_INV_SQRT2))
    ok_ent_z, _, gam_ent_z, _, _ = _verify_4angle_pperp_identity(A_ent, e0_2, e1_2, eta_ent_max)
    ok_ent_x, bet_ent_x, gam_ent_x, _, _ = _verify_4angle_pperp_identity(A_ent, plus_2, minus_2, eta_ent_max)
    ok_ent_y, bet_ent_y, gam_ent_y, _, _ = _verify_4angle_pperp_identity(A_ent, plusi_2, minusi_2, eta_ent_max)
    record_inner_witness(12)
    check(
        A_ent[1][1][0] == s_p
        and frob_ent == qo_scale_frac(eta_ent_bar, Fraction(3, 2))
        and eta_ent_max == qo_from_frac(Fraction(64, 289))
        and G_ent[0][0] == qo_from_frac(Fraction(65, 289))
        and G_ent[1][1] == qo_from_frac(Fraction(1, 289))
        and G_ent[0][1] == QO_ZERO
        and bound_ent_tilde == qo_from_frac(Fraction(100, 289))
        and qo_is_hermitian_psd(M_ent_psd)
        and ok_ent_z and gam_ent_z == qo_from_frac(Fraction(64, 289))
        and ok_ent_x and qo_real_cmp(bet_ent_x, QO_ZERO) > 0 and qo_real_cmp(gam_ent_x, QO_ZERO) > 0
        and ok_ent_y and qo_real_cmp(bet_ent_y, QO_ZERO) > 0 and qo_real_cmp(gam_ent_y, QO_ZERO) > 0,
        "sec2_thm1_nonblock_offdiag_leakage_4angle_schur_and_25_16_opnorm_ub_exact",
    )

    # Boundary controls (explicitly computing G, design infidelities, Frobenius norms, and PSD bounds!):
    # (a) U = I on 1+1q under positive tolerance eps = 1/64: computed G = 0, eta_max = 0, frob = 0.
    # (b) U = I_W tensor Z_C on 1+1q under eps = 1: computed phi_bar = 0, G = I_2 (op2 = 1),
    #     frob = 1 == (3/2)*eta_bar (eta_bar = 2/3, eta_max = 1), PSD 25/16 * I - G >= 0.
    U_id4 = [[QO_ONE if r == c else QO_ZERO for c in range(4)] for r in range(4)]
    A_id4 = _extract_kraus_A(U_id4, 2, 2, x_in=0)
    c_id4, _, G_id4, frob_id4 = _gram_delta_from_kraus(A_id4)
    eta_id_max = QO_ZERO
    eta_id_sum = QO_ZERO
    for tau in d2_1q:
        et_i = qo_sub(QO_ONE, _kraus_pure_fidelity(A_id4, tau))
        eta_id_sum = qo_add(eta_id_sum, et_i)
        if qo_real_cmp(et_i, eta_id_max) > 0:
            eta_id_max = et_i
    eta_id_bar = qo_scale_frac(eta_id_sum, Fraction(1, 6))
    eps_pos_id = Fraction(1, 64)
    c2_tilde = Fraction(25, 16)
    c2_old = Fraction(7, 4)
    op2_id = G_id4[0][0][0]
    M_id_psd = [
        [qo_sub(qo_from_frac(c2_tilde * eps_pos_id) if r == c else QO_ZERO, G_id4[r][c]) for c in range(2)]
        for r in range(2)
    ]

    U_iz = [
        [QO_ONE, QO_ZERO, QO_ZERO, QO_ZERO],
        [QO_ZERO, QO_MONE, QO_ZERO, QO_ZERO],
        [QO_ZERO, QO_ZERO, QO_ONE, QO_ZERO],
        [QO_ZERO, QO_ZERO, QO_ZERO, QO_MONE],
    ]
    A_iz = _extract_kraus_A(U_iz, 2, 2, x_in=0)
    c_iz, _, G_iz, frob_iz = _gram_delta_from_kraus(A_iz)
    eta_iz_max = QO_ZERO
    eta_iz_sum = QO_ZERO
    for tau in d2_1q:
        et_z = qo_sub(QO_ONE, _kraus_pure_fidelity(A_iz, tau))
        eta_iz_sum = qo_add(eta_iz_sum, et_z)
        if qo_real_cmp(et_z, eta_iz_max) > 0:
            eta_iz_max = et_z
    eta_iz_bar = qo_scale_frac(eta_iz_sum, Fraction(1, 6))
    op2_iz = G_iz[0][0][0]
    M_iz_psd = [
        [qo_sub(qo_from_frac(c2_tilde * eta_iz_max[0]) if r == c else QO_ZERO, G_iz[r][c]) for c in range(2)]
        for r in range(2)
    ]
    record_inner_witness(12)
    check(
        qo_is_unitary(U_id4)
        and tuple(c_id4) == (QO_ONE, QO_ZERO)
        and G_id4 == [[QO_ZERO, QO_ZERO], [QO_ZERO, QO_ZERO]]
        and frob_id4 == QO_ZERO and eta_id_max == QO_ZERO and eta_id_bar == QO_ZERO
        and op2_id <= c2_tilde * eta_id_max[0] < c2_tilde * eps_pos_id < c2_old * eps_pos_id < Fraction(4, 1) * eps_pos_id
        and qo_is_hermitian_psd(M_id_psd)
        and qo_is_unitary(U_iz)
        and tuple(c_iz) == (QO_ZERO, QO_ZERO)
        and G_iz == [[QO_ONE, QO_ZERO], [QO_ZERO, QO_ONE]]
        and frob_iz == QO_ONE and eta_iz_bar == qo_from_frac(Fraction(2, 3))
        and frob_iz == qo_scale_frac(eta_iz_bar, Fraction(3, 2))
        and eta_iz_max == QO_ONE
        and op2_iz == F1 and op2_iz <= c2_tilde * eta_iz_max[0] < c2_old * eta_iz_max[0]
        and qo_is_hermitian_psd(M_iz_psd),
        "sec2_thm1_boundary_controls_computed_G_eta_frob_id_and_zero_mean_IZ",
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
    # 5. Theorem 2: Exact Complete All-d_C >= 2 Infidelity Rigidity Closure
    #    C*_eta(d_C) in {25/16, 121/63, 361/160} (d_C = 2, 3, 4) & 4(1-1/d_C)^2 (d_C >= 5),
    #    All-d_C >= 5 Exact Trace-Distance Closure C*_D(d_C) = 4(1-1/d_C)^2,
    #    3-Line Work-Flag Dilation (eta_max -> 0+), 7-Term Pell Sequence (d_W = 2),
    #    & Compact Low-d_W Unitaries U^{(3)} in U(9) and U^{(4)} in U(40)
    # ------------------------------------------------------------------
    U_25 = _build_householder_u_25_16()
    check(qo_is_unitary(U_25), "sec2_thm2_u_25_16_exact_8x8_rational_orthogonal_unitary")
    A_25 = _extract_kraus_A(U_25, 4, 2, x_in=0)
    _, _, G_25, frob_25 = _gram_delta_from_kraus(A_25)
    cov_25 = _leakage_covariance_0(A_25)

    w4_ok = True
    for a_w, b_w in ((2, 1), (1, 1), (3, 4)):
        ok_w, _, _ = _verify_weighted_4angle_pperp_identity(A_25, e0_2, e1_2, a_w, b_w)
        if not ok_w:
            w4_ok = False
    record_inner_witness(12)

    eta_max_25 = Fraction(512, 605)
    op2_25 = Fraction(160, 121)
    u_opt_25 = (qo_from_frac(2), QO_ONE)  # p^* = 4/5
    eta_at_opt = qo_sub(QO_ONE, _kraus_pure_fidelity_unnorm(A_25, u_opt_25))
    quad_cert_ok = True
    for a_w, b_w in ((0, 1), (1, 1), (1, 0), (2, 1)):
        p_f = Fraction(a_w * a_w, a_w * a_w + b_w * b_w)
        got_e = qo_sub(QO_ONE, _kraus_pure_fidelity_unnorm(A_25, (qo_from_frac(a_w), qo_from_frac(b_w))))
        want_e = qo_from_frac(eta_max_25 - Fraction(160, 121) * (p_f - Fraction(4, 5)) * (p_f - Fraction(4, 5)))
        if got_e != want_e:
            quad_cert_ok = False
    phase_inv_25 = all(
        qo_sub(QO_ONE, _kraus_pure_fidelity_unnorm(A_25, (qo_from_frac(2), w_ph))) == qo_from_frac(eta_max_25)
        for w_ph in (QO_ONE, QO_OMEGA, QO_I, QO_MONE)
    )
    n2_u = Fraction(5, 1)
    u_proj = [[qo_scale_frac(qo_mul(u_opt_25[i], qo_conj(u_opt_25[j])), fdiv(F1, n2_u)) for j in range(2)] for i in range(2)]
    rho_opt_25 = _kraus_apply_dm(A_25, u_proj)
    rk2_25, d2_opt_25 = dm_exact_rank2_trace_dist_sq(rho_opt_25, u_proj)

    # Finding #13: Directly derive D^2(p) = B_D * p - A_D * p^2, global vertex p_D* = 121/170,
    # and evaluate exact trace distance at the pure-rational optimal ket (11, 7) (11^2 + 7^2 = 170)!
    d2_samples = {}
    d2_global_ok = True
    for a_w, b_w in ((0, 1), (1, 1), (2, 1), (3, 4), (11, 7)):
        p_f = Fraction(a_w * a_w, a_w * a_w + b_w * b_w)
        n2_ab = Fraction(a_w * a_w + b_w * b_w, 1)
        v_ab = (qo_from_frac(a_w), qo_from_frac(b_w))
        pr_ab = [[qo_scale_frac(qo_mul(v_ab[i], qo_conj(v_ab[j])), fdiv(F1, n2_ab)) for j in range(2)] for i in range(2)]
        rk_ab, d2_ab = dm_exact_rank2_trace_dist_sq(_kraus_apply_dm(A_25, pr_ab), pr_ab)
        if not rk_ab or not qo_is_real(d2_ab):
            d2_global_ok = False
        d2_samples[(a_w, b_w)] = (p_f, d2_ab[0])
    p_s1, y_s1 = d2_samples[(1, 1)]  # p = 1/2
    p_s2, y_s2 = d2_samples[(2, 1)]  # p = 4/5
    # Solve y(p) = B_D * p - A_D * p^2 from p_s1, p_s2 (with y(0) == 0 verified)
    A_D_25 = fdiv(fdiv(y_s1, p_s1) - fdiv(y_s2, p_s2), p_s2 - p_s1)
    B_D_25 = fdiv(y_s1, p_s1) + A_D_25 * p_s1
    p_D_star_25 = fdiv(B_D_25, Fraction(2, 1) * A_D_25)
    dmax2_25 = fdiv(B_D_25 * B_D_25, Fraction(4, 1) * A_D_25)
    for (a_w, b_w), (p_f, y_f) in d2_samples.items():
        if y_f != B_D_25 * p_f - A_D_25 * p_f * p_f:
            d2_global_ok = False
    if not (
        d2_samples[(0, 1)][1] == F0
        and A_D_25 == Fraction(21760, 14641) and A_D_25 > F0
        and B_D_25 == Fraction(256, 121)
        and p_D_star_25 == Fraction(121, 170)
        and d2_samples[(11, 7)][0] == p_D_star_25
        and d2_samples[(11, 7)][1] == dmax2_25 == Fraction(64, 85)
    ):
        d2_global_ok = False
    M_psd_25 = [[qo_sub(qo_from_frac(op2_25) if r == c else QO_ZERO, G_25[r][c]) for c in range(2)] for r in range(2)]
    cov_25_ok = cov_25 == [[QO_ZERO, QO_ZERO], [QO_ZERO, qo_from_frac(Fraction(96, 121))]]
    check(
        w4_ok and quad_cert_ok and phase_inv_25 and rk2_25 and d2_global_ok and cov_25_ok
        and eta_at_opt == qo_from_frac(eta_max_25)
        and d2_opt_25 == qo_from_frac(Fraction(54272, 73205))
        and fdiv(op2_25 * op2_25, dmax2_25) == Fraction(34000, 14641)
        and Fraction(34000, 14641) > Fraction(9, 4)
        and G_25[0][0] == qo_from_frac(op2_25)
        and G_25[0][1] == QO_ZERO
        and qo_is_hermitian_psd(M_psd_25)
        and fdiv(op2_25, eta_max_25) == Fraction(25, 16)
        and qo_real_cmp(d2_opt_25, qo_from_frac(eta_max_25 * eta_max_25)) > 0,
        "sec2_thm2_u_25_16_exact_ratio_25_16_vertex_121_170_Dmax2_64_85_cov_and_psd",
    )

    # Exact pure-Q orthogonal Householder closure witnesses U_{121/63} in O(21) (d_C = 3)
    # and U_{361/160} in O(28) (d_C = 4), PLUS exact averaged-complement L_perp identity
    # sum_{j=1}^{d-1} L_perp^{(j)}(|0>) == (d-2)*eta(|0>), leakage covariance, PSD,
    # 3-line work-flag dilation (exact attainment as eta_max -> 0+ for all d_C = 2, 3, 4),
    # and d_C = 5 exact simultaneous infidelity & trace-distance closure at 4*(4/5)^2 = 64/25!
    U_121 = _build_householder_u_121_63()
    U_361 = _build_householder_u_361_160()
    A_121 = _extract_kraus_A(U_121, 7, 3, x_in=0)
    A_361 = _extract_kraus_A(U_361, 7, 4, x_in=0)
    hh_dc34_ok = qo_is_unitary(U_121) and qo_is_unitary(U_361)
    for d_c_h, A_h, alpha_h, want_cov_h, want_p_h, want_eta_h, want_op2_h, want_rat_h, tvecs_h in (
        (
            3, A_121, Fraction(-19, 31), Fraction(300, 961), Fraction(7, 11),
            Fraction(9800, 10571), Fraction(15400, 8649), Fraction(121, 63),
            (
                (QO_ZERO, QO_ONE, QO_ZERO),
                (QO_ONE, QO_ZERO, QO_ZERO),
                (QO_ONE, QO_ONE, QO_ZERO),
                (QO_ONE, QO_I, QO_OMEGA),
                (qo_from_frac(2), QO_OMEGA, qo_scale_frac(QO_I, Fraction(3, 1))),
            ),
        ),
        (
            4, A_361, Fraction(-55, 61), Fraction(232, 3721), Fraction(10, 19),
            Fraction(69600, 70699), Fraction(8265, 3721), Fraction(361, 160),
            (
                (QO_ZERO, QO_ONE, QO_ZERO, QO_ZERO),
                (QO_ONE, QO_ZERO, QO_ZERO, QO_ZERO),
                (QO_ONE, QO_ONE, QO_ZERO, QO_ZERO),
                (QO_ONE, QO_I, QO_MONE, qo_from_frac(2)),
                (qo_from_frac(3), QO_OMEGA, qo_scale_frac(QO_I, Fraction(2, 1)), QO_ONE),
            ),
        ),
    ):
        cov_h = _leakage_covariance_0(A_h)
        for rr in range(d_c_h):
            for cc in range(d_c_h):
                want_cv = qo_from_frac(want_cov_h) if (rr == cc and rr >= 1) else QO_ZERO
                if cov_h[rr][cc] != want_cv:
                    hh_dc34_ok = False
        _, _, G_h, _ = _gram_delta_from_kraus(A_h)
        # Verify averaged-complement perpendicular leakage sum_{j=1}^{d-1} L_perp^{(j)}(e_0) == (d-2)*eta(e_0)
        e0_h = tuple(QO_ONE if idx == 0 else QO_ZERO for idx in range(d_c_h))
        eta0_h = qo_sub(QO_ONE, _kraus_pure_fidelity(A_h, e0_h))
        sum_lp_h = QO_ZERO
        for j_h in range(1, d_c_h):
            ej_h = tuple(QO_ONE if idx == j_h else QO_ZERO for idx in range(d_c_h))
            ok_wh, lp_u_h, _ = _verify_weighted_4angle_pperp_identity(A_h, e0_h, ej_h, 2, 1)
            if not ok_wh or qo_real_cmp(lp_u_h, QO_ZERO) <= 0:
                hh_dc34_ok = False
            sum_lp_h = qo_add(sum_lp_h, lp_u_h)
        if sum_lp_h != qo_scale_frac(eta0_h, Fraction(d_c_h - 2, 1)):
            hh_dc34_ok = False
        # Verify exact quadratic eta(p) = B_h * p - A_h * p^2 across all 5 test vectors & derive vertex
        z_h = fdiv(F1 + alpha_h, F1 - alpha_h)
        om_a_sq = (F1 - alpha_h) * (F1 - alpha_h)
        B_h = om_a_sq * (F1 + Fraction(d_c_h - 2, d_c_h - 1) * z_h)
        A_h_q = om_a_sq * (F1 - fdiv(z_h, Fraction(d_c_h - 1, 1)))
        p_opt_h = fdiv(B_h, Fraction(2, 1) * A_h_q)
        eta_max_h = fdiv(B_h * B_h, Fraction(4, 1) * A_h_q)
        for tv_h in tvecs_h:
            p_tv_h = fdiv(qo_abs2(tv_h[0])[0], qo_norm2(tv_h)[0])
            got_eh = qo_sub(QO_ONE, _kraus_pure_fidelity_unnorm(A_h, tv_h))
            if got_eh != qo_from_frac(B_h * p_tv_h - A_h_q * p_tv_h * p_tv_h):
                hh_dc34_ok = False
        c_star_h, _, p_star_h = _exact_c_star_eta(d_c_h)
        M_psd_h = [
            [qo_sub(qo_from_frac(c_star_h * eta_max_h) if rr == cc else QO_ZERO, G_h[rr][cc]) for cc in range(d_c_h)]
            for rr in range(d_c_h)
        ]
        if not (
            A_h[0][0][0] == qo_from_frac(alpha_h)
            and p_opt_h == want_p_h == p_star_h
            and eta_max_h == want_eta_h
            and G_h[0][0] == qo_from_frac(want_op2_h)
            and fdiv(G_h[0][0][0], eta_max_h) == want_rat_h == c_star_h
            and qo_is_hermitian_psd(M_psd_h)
        ):
            hh_dc34_ok = False
    record_inner_witness(10 + 5 * 4)

    # 3-line work-flag dilation U_lambda = (|0><0|_F tensor I + |1><1|_F tensor U)(R_F(lambda) tensor I)
    # Pythagorean k = 100 => c_f = 9999/10001, s_f = 200/10001, lambda = 40000/100020001 < 4e-4:
    c_fl = Fraction(9999, 10001)
    s_fl = Fraction(200, 10001)
    lam_fl = s_fl * s_fl
    U_25_dil = _build_work_flag_dilation_unitary(U_25, c_fl, s_fl)
    dil_ok = (c_fl * c_fl + s_fl * s_fl == F1) and qo_is_unitary(U_25_dil)
    A_25_dil = _extract_kraus_A(U_25_dil, 8, 2, x_in=0)
    _, _, G_25_dil, _ = _gram_delta_from_kraus(A_25_dil)
    eta_opt_25_dil = qo_sub(QO_ONE, _kraus_pure_fidelity_unnorm(A_25_dil, u_opt_25))
    rk_dil_d, d2_dil_v = dm_exact_rank2_trace_dist_sq(
        _kraus_apply_dm(
            A_25_dil,
            [
                [qo_scale_frac(qo_mul(v_i, qo_conj(v_j)), Fraction(1, 170)) for v_j in (qo_from_frac(11), qo_from_frac(7))]
                for v_i in (qo_from_frac(11), qo_from_frac(7))
            ],
        ),
        [
            [qo_scale_frac(qo_mul(v_i, qo_conj(v_j)), Fraction(1, 170)) for v_j in (qo_from_frac(11), qo_from_frac(7))]
            for v_i in (qo_from_frac(11), qo_from_frac(7))
        ],
    )
    if not (
        G_25_dil[0][0] == qo_from_frac(lam_fl * op2_25)
        and eta_opt_25_dil == qo_from_frac(lam_fl * eta_max_25)
        and fdiv(G_25_dil[0][0][0], eta_opt_25_dil[0]) == Fraction(25, 16)
        and eta_opt_25_dil[0] < Fraction(4, 10000)
        and rk_dil_d and d2_dil_v == qo_from_frac(lam_fl * lam_fl * Fraction(64, 85))
    ):
        dil_ok = False
    # Exact Kraus-level dilation K_lambda = c_f |0>_F |0>_W tensor I + s_f |1>_F tensor K for d_C = 3, 4
    for d_c_d, A_base_d, op2_base_d, eta_base_d, want_rat_d, probe_d in (
        (3, A_121, Fraction(15400, 8649), Fraction(9800, 10571), Fraction(121, 63), (QO_ONE, QO_I, QO_OMEGA)),
        (4, A_361, Fraction(8265, 3721), Fraction(69600, 70699), Fraction(361, 160), (QO_ONE, QO_I, QO_MONE, qo_from_frac(2))),
    ):
        id_d = [[qo_from_frac(c_fl) if rr == cc else QO_ZERO for cc in range(d_c_d)] for rr in range(d_c_d)]
        A_dil_d = [id_d] + [
            [[qo_scale_frac(Aa[rr][cc], s_fl) for cc in range(d_c_d)] for rr in range(d_c_d)]
            for Aa in A_base_d
        ]
        # Verify exact isometry K_lambda^dagger K_lambda == I_{d_C}
        iso_d = [[QO_ZERO] * d_c_d for _ in range(d_c_d)]
        for Aa in A_dil_d:
            AdA = qo_mat_mul(qo_mat_dagger(Aa), Aa)
            for rr in range(d_c_d):
                for cc in range(d_c_d):
                    iso_d[rr][cc] = qo_add(iso_d[rr][cc], AdA[rr][cc])
        _, _, G_dil_d, _ = _gram_delta_from_kraus(A_dil_d)
        eta_base_pr = qo_sub(QO_ONE, _kraus_pure_fidelity_unnorm(A_base_d, probe_d))
        eta_dil_pr = qo_sub(QO_ONE, _kraus_pure_fidelity_unnorm(A_dil_d, probe_d))
        if not (
            all(iso_d[rr][cc] == (QO_ONE if rr == cc else QO_ZERO) for rr in range(d_c_d) for cc in range(d_c_d))
            and G_dil_d[0][0] == qo_from_frac(lam_fl * op2_base_d)
            and eta_dil_pr == qo_scale_frac(eta_base_pr, lam_fl)
            and fdiv(G_dil_d[0][0][0], lam_fl * eta_base_d) == want_rat_d
            and lam_fl * eta_base_d < Fraction(4, 10000)
        ):
            dil_ok = False

    # Exact d_C = 5 simultaneous C*_eta(5) = C*_D(5) = 64/25 block-diagonal real-overlap witness in O(10)
    U_dc5 = _build_controlled_v_eps_unitary(5, qo_from_frac(Fraction(3, 5)), qo_from_frac(Fraction(4, 5)))
    A_dc5 = _extract_kraus_A(U_dc5, 2, 5, x_in=0)
    _, _, G_dc5, _ = _gram_delta_from_kraus(A_dc5)
    w_dc5 = (QO_INV_SQRT2, QO_INV_SQRT2, QO_ZERO, QO_ZERO, QO_ZERO)
    w_dc5_proj = _outer_ket_bra(w_dc5)
    rho_dc5 = _reduced_cat_dm_from_kraus(A_dc5, w_dc5)
    rk_dc5, d2_dc5 = dm_exact_rank2_trace_dist_sq(rho_dc5, w_dc5_proj)
    eta_dc5 = qo_sub(QO_ONE, dm_pure_fidelity_qo(rho_dc5, w_dc5))
    c_star_5, t_star_5, _ = _exact_c_star_eta(5)
    dc5_ok = (
        qo_is_unitary(U_dc5)
        and c_star_5 == Fraction(64, 25) and t_star_5 == F1
        and rk_dc5 and d2_dc5 == qo_from_frac(Fraction(1, 25))
        and eta_dc5 == qo_from_frac(Fraction(1, 5))
        and G_dc5[0][0] == qo_from_frac(Fraction(64, 125))
        and fdiv(G_dc5[0][0][0], Fraction(1, 5)) == Fraction(64, 25) == c_star_5
        and qo_is_hermitian_psd(
            [[qo_sub(qo_from_frac(c_star_5 * Fraction(1, 5)) if rr == cc else QO_ZERO, G_dc5[rr][cc]) for cc in range(5)] for rr in range(5)]
        )
    )
    # Fixed-work closure (Theorem 2):
    # (a) Exact fixed d_W = d_C family A_0 = diag(alpha, 1..1), A_j = sqrt((1-|alpha|^2)/(d-1)) |j><0|
    #     with alpha = (z + e^{i*theta})/(1 + z) satisfies 1 - |alpha|^2 == z |1 - alpha|^2 and attains
    #     exact ||Delta||_op^2 / eta_max == C^*_{d_C} IDENTICALLY for every theta in (0, pi] (both at
    #     theta = pi recovering alpha in {-5/11, -19/31, -55/61} AND at small rational Weierstrass
    #     theta with t = 1/128 giving eta_max -> 0+ at fixed d_W = d_C, padding to all d_W >= d_C).
    # (b) Exact fixed d_W = 1 (pure catalyst unitary V_C = diag(i, 1..1)) attains C^*_eta(d_C, 1) = 4(1-1/d_C)^2.
    fixed_dw_ok = True
    t_sm = Fraction(1, 128)
    cp_sm = fdiv(F1 - t_sm * t_sm, F1 + t_sm * t_sm)
    sp_sm = fdiv(Fraction(2, 1) * t_sm, F1 + t_sm * t_sm)
    for d_c_f, z_opt_f, want_alpha_pi, want_c_f in (
        (2, Fraction(3, 8), Fraction(-5, 11), Fraction(25, 16)),
        (3, Fraction(6, 25), Fraction(-19, 31), Fraction(121, 63)),
        (4, Fraction(3, 58), Fraction(-55, 61), Fraction(361, 160)),
    ):
        a_d_f = Fraction((d_c_f - 1) * (d_c_f - 1), d_c_f * d_c_f)
        kap_f = Fraction(d_c_f - 2, d_c_f - 1)
        for c_th, s_th in ((FM1, F0), (cp_sm, sp_sm)):
            al_re = fdiv(z_opt_f + c_th, F1 + z_opt_f)
            al_im = fdiv(s_th, F1 + z_opt_f)
            if c_th == FM1 and (al_re != want_alpha_pi or al_im != F0):
                fixed_dw_ok = False
            abs2_al = al_re * al_re + al_im * al_im
            oma_abs2 = (F1 - al_re) * (F1 - al_re) + al_im * al_im
            one_m_abs2 = F1 - abs2_al
            if one_m_abs2 != z_opt_f * oma_abs2 or not (F0 < one_m_abs2 < F1):
                fixed_dw_ok = False
            # Kraus completeness at d_W = d_C: |alpha|^2 + (d-1) * s^2 == 1
            s2_f = fdiv(one_m_abs2, Fraction(d_c_f - 1, 1))
            if abs2_al + Fraction(d_c_f - 1, 1) * s2_f != F1:
                fixed_dw_ok = False
            B_f = Fraction(2, 1) * (F1 - al_re) - s2_f
            A_f = oma_abs2 - s2_f
            eta_f = fdiv(B_f * B_f, Fraction(4, 1) * A_f)
            op2_f = a_d_f * oma_abs2 + one_m_abs2
            if not (
                B_f == (F1 + kap_f * z_opt_f) * oma_abs2
                and A_f == (F1 - fdiv(z_opt_f, Fraction(d_c_f - 1, 1))) * oma_abs2
                and fdiv(op2_f, eta_f) == want_c_f
                and (c_th != cp_sm or eta_f < Fraction(1, 1000))
            ):
                fixed_dw_ok = False
    # Fixed d_W = 1 single-exceptional-eigenphase witness V_C = diag(i, 1..1) for d_C in {2, 3, 4, 5}
    for d_c_1 in (2, 3, 4, 5):
        V_dw1 = [[QO_I if (r == 0 and c == 0) else (QO_ONE if r == c else QO_ZERO) for c in range(d_c_1)] for r in range(d_c_1)]
        _, _, G_dw1, _ = _gram_delta_from_kraus([V_dw1])
        # On |tau> = (|0> + |1>)/sqrt(2), |<tau|V_C|tau>|^2 = |(i+1)/2|^2 = 1/2 => eta_max = 1/2
        t_pair = tuple(QO_INV_SQRT2 if k in (0, 1) else QO_ZERO for k in range(d_c_1))
        eta_dw1 = qo_sub(QO_ONE, _kraus_pure_fidelity([V_dw1], t_pair))
        want_op2_dw1 = Fraction(2 * (d_c_1 - 1) * (d_c_1 - 1), d_c_1 * d_c_1)
        want_c_dw1 = Fraction(4 * (d_c_1 - 1) * (d_c_1 - 1), d_c_1 * d_c_1)
        M_psd_dw1 = [
            [qo_sub(qo_from_frac(want_op2_dw1) if r == c else QO_ZERO, G_dw1[r][c]) for c in range(d_c_1)]
            for r in range(d_c_1)
        ]
        if not (
            qo_is_unitary(V_dw1)
            and eta_dw1 == qo_from_frac(FHALF)
            and G_dw1[0][0] == qo_from_frac(want_op2_dw1)
            and qo_is_hermitian_psd(M_psd_dw1)
            and fdiv(want_op2_dw1, FHALF) == want_c_dw1
        ):
            fixed_dw_ok = False
    record_inner_witness(4 + 6 + 4)
    check(
        hh_dc34_ok and dil_ok and dc5_ok and fixed_dw_ok,
        "sec2_thm2_all_dc_exact_closure_O21_O28_workflag_dilation_dc5_and_fixed_dw_1_ge_dc",
    )

    # Complete exact all-d_C >= 2 trace-distance rigidity closure C*_D(d_C) (Theorem 2(3), (5)):
    # - d_C = 2: C*_D(2) = sqrt(7/3) via measure-and-flip channel (11/24, 13/24, 7/8, 1/8) + affine Kraus-rank
    #   compression at a = 256/179 (Kraus rank 3 -> C*_D(2, 3) = sqrt(7/3); 0 < a <= 1 -> small-error d_W = 4)
    #   and two-parameter variational bound at p = 3/4, u = (1 + sqrt(3/7))/2.
    # - d_C = 3, 4 (n = 2, 3): exact algebraic values obtained from the unique roots s_n in (1, 2) of the
    #   auxiliary integer quartics Q_n(s) = n^2 (n s - 1)^2 (n s^2 + 1) - (n+1)(2n+1)^2 s^2 = 0, certified by
    #   150-step exact Fraction bisection + direct < 2^{-100} interval-width checks + affine Kraus-rank
    #   compression at a = 2 - t (Kraus rank d_C -> C*_D(3, 3) = C*_D(3), C*_D(4, 4) = C*_D(4); a -> 0^+ -> d_W = d_C + 1).
    # - d_C >= 5 (n >= 4): Q_n(1) > 0 confirms crossover vanishes and C*_D(d_C) = 4(1 - 1/d_C)^2 (with d_W >= 2
    #   suffice for both finite-error and small-error attainment, and d_W = 1 attaining 4(1 - 1/d_C)^2 at D_max = 1).
    def _rat_sqrt_bounds(fr_pos, bits=120):
        """Rigorous rational interval [lo, hi] obeying lo^2 <= fr_pos < hi^2 with hi - lo = 2^{-bits}."""
        if fr_pos <= F0:
            raise ValueError("RAT_SQRT_REQUIRES_POSITIVE")
        scale = 1 << bits
        m_int = isqrt((fr_pos.numerator * scale * scale) // fr_pos.denominator)
        lo_r = Fraction(m_int, scale)
        hi_r = Fraction(m_int + 1, scale)
        if not (lo_r * lo_r <= fr_pos < hi_r * hi_r):
            raise RuntimeError("RAT_SQRT_BRACKET_FAILED")
        return lo_r, hi_r

    cd_all_ok = True
    cd_inner_evals = 0
    # (a) d_C = 2: exact measure-and-flip Kraus channel attaining C*_D(2) = sqrt(7/3)
    w00_2 = Fraction(11, 24)
    w10_2 = Fraction(13, 24)
    w11_2 = Fraction(7, 8)
    w01_2 = Fraction(1, 8)
    G00_2 = fdiv(w00_2, Fraction(4, 1)) + w10_2 + fdiv(w11_2, Fraction(4, 1))
    G11_2 = fdiv(w00_2, Fraction(4, 1)) + fdiv(w11_2, Fraction(4, 1)) + w01_2
    if not (
        w00_2 + w10_2 == F1
        and w11_2 + w01_2 == F1
        and G00_2 == Fraction(7, 8)
        and G11_2 == Fraction(11, 24)
        and G11_2 < G00_2
        and fdiv(G00_2 * G00_2, Fraction(21, 64)) == Fraction(7, 3)
    ):
        cd_all_ok = False
    # Exact affine Kraus-rank compression for d_C = 2:
    # E_a = (1 - a) Id + a E has diagonal-sector Gram matrix B_a with det(B_a) = a(256 - 179a)/192.
    # At a = 256/179: B_a has positive diagonals (121/537, 147/179) and rank 1 (det = 0), yielding
    # Kraus rank 3 (K_0 = (11 P_0 - 21 P_1)/sqrt(537), K_1 = sqrt(416/537)|1><0|, K_2 = sqrt(96/537)|0><1|),
    # certifying C*_D(2, 3) = sqrt(7/3); and 0 < a <= 1 gives B_a > 0 (Kraus rank 4, small-error d_W = 4).
    a_opt2 = Fraction(256, 179)
    for a_d2 in (Fraction(1, 100), FHALF, F1, a_opt2):
        b00_a = F1 - w10_2 * a_d2
        b11_a = F1 - w01_2 * a_d2
        b01_a = F1 - a_d2
        det_ba = b00_a * b11_a - b01_a * b01_a
        det_form = fdiv(a_d2 * (Fraction(256, 1) - Fraction(179, 1) * a_d2), Fraction(192, 1))
        if not (
            b00_a > F0 and b11_a > F0 and det_ba == det_form
            and b00_a + w10_2 * a_d2 == F1 and b11_a + w01_2 * a_d2 == F1
        ):
            cd_all_ok = False
        if a_d2 == a_opt2:
            if not (
                b00_a == Fraction(121, 537)
                and b11_a == Fraction(147, 179)
                and b01_a == Fraction(-77, 179)
                and det_ba == F0
                and Fraction(256 + 416, 537) == a_opt2 * G00_2
                and Fraction(256 + 96, 537) == a_opt2 * G11_2
                and a_opt2 * a_opt2 * Fraction(21, 64) < F1
            ):
                cd_all_ok = False
        else:
            if not (det_ba > F0):
                cd_all_ok = False
        cd_inner_evals += 1
    # Exact upper-bound coefficient matching at p = 3/4, (2u - 1)^2 = 3/7
    p_d2 = Fraction(3, 4)
    two_u_m1_sq = Fraction(3, 7)
    u_1mu_d2 = fdiv(F1 - two_u_m1_sq, Fraction(4, 1))
    S2_d2 = p_d2 * (F1 - p_d2) * u_1mu_d2
    A_d2 = Fraction(1, 4)
    if not (
        Fraction(4, 1) * S2_d2 == Fraction(4, 1) * A_d2 * A_d2 * two_u_m1_sq
        and p_d2 * p_d2 * two_u_m1_sq == (F1 - A_d2) * (F1 - A_d2) * two_u_m1_sq
        and (F1 - p_d2) * (F1 - p_d2) * two_u_m1_sq == A_d2 * A_d2 * two_u_m1_sq
        and Fraction(34000, 14641) < Fraction(7, 3) < Fraction(25, 16) * Fraction(25, 16)
        and fpow(Fraction(1527525231, int_pow(10, 9)), 2) < Fraction(7, 3) < fpow(Fraction(1527525232, int_pow(10, 9)), 2)
    ):
        cd_all_ok = False
    d2_pops = (
        F0, Fraction(1, 4), FHALF, Fraction(2, 3), Fraction(3, 4),
        Fraction(4, 5), Fraction(7, 8), Fraction(121, 170), F1,
    )
    for p_s in d2_pops:
        diag_s = fdiv(Fraction(2, 1) * p_s, Fraction(3, 1)) - Fraction(1, 8)
        d2_val = p_s * (F1 - p_s) + diag_s * diag_s
        d2_can = Fraction(21, 64) - fdiv(Fraction(5, 1), Fraction(9, 1)) * (p_s - p_d2) * (p_s - p_d2)
        if d2_val != d2_can or d2_val > Fraction(21, 64) or ((p_s == p_d2) != (d2_val == Fraction(21, 64))):
            cd_all_ok = False
        cd_inner_evals += 1

    # (b) d_C = 3, 4 (n = 2, 3): 150-step exact Fraction bisection on auxiliary quartic Q_n(s) = 0,
    #     direct < 2^{-100} derived C*_D(d_C) interval-width enforcement, sampled maximum regression,
    #     and exact affine Kraus-rank compression (a = 2 - t -> Kraus rank d_C; a -> 0^+ -> Kraus rank d_C + 1).
    ten12 = int_pow(10, 12)
    eps_2m100 = Fraction(1, 1 << 100)
    for n_cd, want_lo_num, want_hi_num, want_eta_ub, want_q_coeffs in (
        (2, 1910175966058, 1910175966059, Fraction(121, 63), (32, -32, -51, -16, 4)),
        (3, 2255742216751, 2255742216752, Fraction(361, 160), (243, -162, -88, -54, 9)),
    ):
        fn = Fraction(n_cd, 1)
        fnp1 = Fraction(n_cd + 1, 1)
        A_cd = Fraction(n_cd * n_cd, (n_cd + 1) * (n_cd + 1))

        def _eval_qn(sv, _fn=fn, _fnp1=fnp1):
            t1 = _fn * sv - F1
            return _fn * _fn * t1 * t1 * (_fn * sv * sv + F1) - _fnp1 * (Fraction(2, 1) * _fn + F1) * (Fraction(2, 1) * _fn + F1) * sv * sv

        def _eval_qn_exp(sv, _c=want_q_coeffs):
            return (((_c[0] * sv + _c[1]) * sv + _c[2]) * sv + _c[3]) * sv + _c[4]

        for sv_chk in (F0, F1, Fraction(3, 2), Fraction(2, 1), Fraction(5, 3)):
            if _eval_qn(sv_chk) != _eval_qn_exp(sv_chk):
                cd_all_ok = False
        if not (_eval_qn(F1) < F0 < _eval_qn(Fraction(2, 1))):
            cd_all_ok = False
        s_lo = F1
        s_hi = Fraction(2, 1)
        for _ in range(150):
            s_mid = fdiv(s_lo + s_hi, Fraction(2, 1))
            if _eval_qn(s_mid) < F0:
                s_lo = s_mid
            else:
                s_hi = s_mid
        if not (
            s_hi - s_lo == Fraction(1, 1 << 150)
            and F1 < s_lo < s_hi < Fraction(2, 1)
            and _eval_qn(s_lo) < F0 <= _eval_qn(s_hi)
        ):
            cd_all_ok = False
        P_lo = fdiv(fn * s_lo * s_lo + F1, fnp1 * s_lo)
        P_hi = fdiv(fn * s_hi * s_hi + F1, fnp1 * s_hi)
        # Verify exact algebraic identity P(s) - 1 == (s - 1)(n s - 1) / ((n + 1) s) proving partial_r f(p, u) == 0
        if not (
            P_lo - F1 == fdiv((s_lo - F1) * (fn * s_lo - F1), fnp1 * s_lo)
            and P_hi - F1 == fdiv((s_hi - F1) * (fn * s_hi - F1), fnp1 * s_hi)
            and P_lo > F1
        ):
            cd_all_ok = False
        sP_lo = s_lo * P_lo
        sP_hi = s_hi * P_hi
        rt_lo, _ = _rat_sqrt_bounds(sP_lo, bits=120)
        _, rt_hi = _rat_sqrt_bounds(sP_hi, bits=120)
        # Upper-bound slack s - 1 < 1 < sqrt(s P) certifies (1 - p)(2u - 1) < S strictly
        if not (s_hi - F1 < F1 < rt_lo):
            cd_all_ok = False
        t_lo = fdiv(fn * (s_lo - F1), fnp1 * rt_hi)
        t_hi = fdiv(fn * (s_hi - F1), fnp1 * rt_lo)
        if not (F0 < t_lo < t_hi < F1):
            cd_all_ok = False
        G00_lo = Fraction(2, 1) * A_cd + (F1 - A_cd) * t_lo
        Gjj_hi = fdiv(Fraction(2, 1) - t_lo, fnp1 * fnp1)
        if not (Gjj_hi < G00_lo):
            cd_all_ok = False
        cd_lo = fdiv(A_cd * (F1 + P_lo) * (F1 + s_lo), rt_hi)
        cd_hi = fdiv(A_cd * (F1 + P_hi) * (F1 + s_hi), rt_lo)
        want_lo_f = Fraction(want_lo_num, ten12)
        want_hi_f = Fraction(want_hi_num, ten12)
        if not (
            Fraction(4, 1) * A_cd < want_lo_f < cd_lo < cd_hi < want_hi_f < want_eta_ub
            and F0 < cd_hi - cd_lo < eps_2m100
        ):
            cd_all_ok = False
        # Midpoint attainment & 7-point sampled maximum regression on D(r) (strict concavity proved analytically)
        s_m = fdiv(s_lo + s_hi, Fraction(2, 1))
        P_m = fdiv(fn * s_m * s_m + F1, fnp1 * s_m)
        rt_m_lo, rt_m_hi = _rat_sqrt_bounds(s_m * P_m, bits=120)
        rt_m = fdiv(rt_m_lo + rt_m_hi, Fraction(2, 1))
        t_m = fdiv(fn * (s_m - F1), fnp1 * rt_m)
        p_m = fdiv(P_m, F1 + P_m)
        G00_m = Fraction(2, 1) * A_cd + (F1 - A_cd) * t_m
        c_lin = fdiv((fn - F1) * t_m, Fraction(2, 1) * fn)
        c_rad = fdiv((fn + F1) * t_m, Fraction(2, 1) * fn)

        def _D_bounds(r_val, _cl=c_lin, _cr=c_rad):
            rad_arg = r_val * (F1 - r_val) + _cr * _cr * r_val * r_val
            if rad_arg == F0:
                return _cl * r_val, _cl * r_val
            rl, rh = _rat_sqrt_bounds(rad_arg, bits=120)
            return _cl * r_val + rl, _cl * r_val + rh

        Dm_lo, Dm_hi = _D_bounds(p_m)
        ratio_m_lo = fdiv(G00_m, Dm_hi)
        ratio_m_hi = fdiv(G00_m, Dm_lo)
        if not (
            ratio_m_lo <= ratio_m_hi
            and (max(ratio_m_hi, cd_hi) - min(ratio_m_lo, cd_lo)) < eps_2m100
        ):
            cd_all_ok = False
        for r_tst in (
            F0, Fraction(1, 4), FHALF, p_m - Fraction(1, 100), p_m + Fraction(1, 100), Fraction(3, 4), F1,
        ):
            _, Dr_hi = _D_bounds(r_tst)
            if not (Dr_hi < Dm_lo):
                cd_all_ok = False
            cd_inner_evals += 1
        # Affine Kraus-rank compression for d_C = 3, 4:
        # B_0 = Q + (1-a)P, B_1 = sqrt(a(2-t-a))P, B_{j+1} = sqrt(a t / n)|e_j><e_0| (1 <= j <= n).
        # At a = 2 - t (> 1): B_1 = 0 -> Kraus rank d_C (C*_D(3, 3) = C*_D(3), C*_D(4, 4) = C*_D(4));
        # for 0 < a < 2 - t (incl. a -> 0^+): Kraus rank d_C + 1 (small-error d_W = 4 at d_C=3, d_W = 5 at d_C=4).
        a_max_m = Fraction(2, 1) - t_m
        if not (Fraction(2, 1) - t_hi > F1 and a_max_m * Dm_hi < F1):
            cd_all_ok = False
        for a_aff in (Fraction(1, 100), FHALF, F1, a_max_m):
            b0_p_sq = (F1 - a_aff) * (F1 - a_aff)
            b1_p_sq = a_aff * (Fraction(2, 1) - t_m - a_aff)
            leak_p = a_aff * t_m
            if not (
                b1_p_sq >= F0
                and ((a_aff == a_max_m) == (b1_p_sq == F0))
                and (b0_p_sq + b1_p_sq + leak_p == F1)
                and (b0_p_sq + b1_p_sq == F1 - leak_p)
            ):
                cd_all_ok = False
            cd_inner_evals += 1

    # (c) d_C >= 5 (n >= 4): Q_n(1) > 0 confirms crossover vanishes and C*_D(d_C) = 4(1 - 1/d_C)^2;
    #     plus d_W = 1 single-exceptional-phase check (attains 4(1 - 1/d_C)^2 at D_max = 1 for all d_C >= 2).
    for n_ge5 in (4, 5, 6, 7):
        q_at_1 = (n_ge5 * n_ge5) * (n_ge5 - 1) * (n_ge5 - 1) * (n_ge5 + 1) - (n_ge5 + 1) * (2 * n_ge5 + 1) * (2 * n_ge5 + 1)
        if q_at_1 <= 0:
            cd_all_ok = False
        cd_inner_evals += 1
    for dc_w1 in (2, 3, 4, 5, 8):
        lam_bar_w1 = Fraction(dc_w1 - 2, dc_w1)
        dev_w1_sq = (-F1 - lam_bar_w1) * (-F1 - lam_bar_w1)
        if dev_w1_sq != Fraction(4 * (dc_w1 - 1) * (dc_w1 - 1), dc_w1 * dc_w1):
            cd_all_ok = False
        cd_inner_evals += 1

    record_inner_witness(cd_inner_evals)
    check(
        cd_all_ok,
        "sec2_thm2_all_dc_exact_trace_distance_closure_d2_sqrt7_3_d3_d4_bisection_and_affine_kraus_rank",
    )

    U_89 = _build_u_ent_2q(Fraction(-39, 89), Fraction(80, 89))
    A_89 = _extract_kraus_A(U_89, 2, 2, x_in=0)
    _, _, G_89, _ = _gram_delta_from_kraus(A_89)
    c89 = Fraction(-39, 89)
    eta_max_89 = fdiv(fpow(F1 - c89, 3), Fraction(-8, 1) * c89)
    op2_89 = (F1 - c89 * c89) + fdiv((F1 - c89) * (F1 - c89), Fraction(4, 1))
    check(
        qo_is_unitary(U_89)
        and G_89[0][0] == qo_from_frac(op2_89)
        and fdiv(op2_89, eta_max_89) == Fraction(1599, 1024)
        and Fraction(1599, 1024) < Fraction(25, 16),
        "sec2_thm2_1plus1q_rational_witness_39_80_89_ratio_1599_1024",
    )

    # Continued-fraction convergents a_j/b_j to sqrt(3/2) = [1; bar(4, 2)] following integer part a_0/b_0 = 1/1:
    # Verify BOTH the alternating partial-quotient recurrence (q_j = 4 for odd j, 2 for even j) AND Pell residuals!
    cf_gen = []
    a_p2, b_p2 = 1, 0
    a_p1, b_p1 = 1, 1  # a_0/b_0 = 1/1
    for j_cf in range(1, 8):
        q_cf = 4 if (j_cf & 1) == 1 else 2
        a_cur = q_cf * a_p1 + a_p2
        b_cur = q_cf * b_p1 + b_p2
        cf_gen.append((a_cur, b_cur))
        a_p2, b_p2 = a_p1, b_p1
        a_p1, b_p1 = a_cur, b_cur
    pell_convergents = (
        (5, 4), (11, 9), (49, 40), (109, 89), (485, 396), (1079, 881), (4801, 3920),
    )
    small_eps_ratios = {}
    small_eps_ok = (tuple(cf_gen) == pell_convergents)
    prev_gap = F1
    prev_eta = F1
    rat_j4 = F0
    for idx_p, (a_cf, b_cf) in enumerate(pell_convergents, start=1):
        if (2 * a_cf * a_cf - 3 * b_cf * b_cf) not in (-1, 2):
            small_eps_ok = False
        t_f = Fraction(1, 1 << (2 * idx_p))
        u_f = Fraction(a_cf, b_cf) * t_f
        U_qi, cp, sp, ct, st = _build_small_eps_qi_witness(t_f, u_f)
        if not qo_is_unitary(U_qi):
            small_eps_ok = False
        A_qi = _extract_kraus_A(U_qi, 2, 2, x_in=0)
        _, _, G_qi, _ = _gram_delta_from_kraus(A_qi)
        c2p = cp * cp - sp * sp
        B_c = Fraction(2, 1) - Fraction(2, 1) * ct * c2p - st * st
        A_c = Fraction(2, 1) - Fraction(2, 1) * ct * c2p - Fraction(2, 1) * st * st
        if not (A_c > F0 and F0 < B_c <= Fraction(2, 1) * A_c):
            small_eps_ok = False
        for a_w, b_w in ((0, 1), (1, 1), (1, 0)):
            pf = Fraction(a_w * a_w, a_w * a_w + b_w * b_w)
            got_e = qo_sub(QO_ONE, _kraus_pure_fidelity_unnorm(A_qi, (qo_from_frac(a_w), qo_from_frac(b_w))))
            if got_e != qo_from_frac(B_c * pf - A_c * pf * pf):
                small_eps_ok = False
        e_base_p = qo_from_frac(B_c * FHALF - A_c * FQUART)
        for w_ph in (QO_ONE, QO_OMEGA, QO_I, QO_MONE):
            if qo_sub(QO_ONE, _kraus_pure_fidelity_unnorm(A_qi, (QO_ONE, w_ph))) != e_base_p:
                small_eps_ok = False
        eta_max_qi = fdiv(B_c * B_c, Fraction(4, 1) * A_c)
        op2_qi = G_qi[0][0][0]
        rat_qi = fdiv(op2_qi, eta_max_qi)
        gap_qi = Fraction(25, 16) - rat_qi
        if not (
            F0 < gap_qi < prev_gap
            and F0 < eta_max_qi < prev_eta
            and G_qi[0][1] == QO_ZERO
            and qo_real_cmp(G_qi[0][0], G_qi[1][1]) >= 0
        ):
            small_eps_ok = False
        prev_gap = gap_qi
        prev_eta = eta_max_qi
        if idx_p == 4:
            rat_j4 = rat_qi
        small_eps_ratios[f"j{idx_p}_{a_cf}_{b_cf}"] = (
            f"eta_lt_2^{-((eta_max_qi.denominator // eta_max_qi.numerator).bit_length() - 1)}" if eta_max_qi < F1 else str(eta_max_qi),
            f"gap_lt_2^{-((gap_qi.denominator // gap_qi.numerator).bit_length() - 1)}",
        )
    # Finding #13: Assert exact binary Fraction thresholds (< 2^{-49} and < 2^{-25})!
    if not (prev_gap < Fraction(1, 1 << 49) and prev_eta < Fraction(1, 1 << 25)):
        small_eps_ok = False
    z_fixed_11_9 = Fraction(121, 81)
    lim_fixed_11_9 = fdiv((F1 + z_fixed_11_9) * (Fraction(4, 1) - z_fixed_11_9), Fraction(4, 1))
    fix_rats = []
    fix_unit_ok = True
    for t_fix_den in (1024, 2048):
        U_fix, cp_f, sp_f, ct_f, st_f = _build_small_eps_qi_witness(Fraction(1, t_fix_den), Fraction(11, 9 * t_fix_den))
        if not qo_is_unitary(U_fix):
            fix_unit_ok = False
        A_fix = _extract_kraus_A(U_fix, 2, 2, x_in=0)
        _, _, G_fix, _ = _gram_delta_from_kraus(A_fix)
        c2p_f = cp_f * cp_f - sp_f * sp_f
        B_fix = Fraction(2, 1) - Fraction(2, 1) * ct_f * c2p_f - st_f * st_f
        A_fix_c = Fraction(2, 1) - Fraction(2, 1) * ct_f * c2p_f - Fraction(2, 1) * st_f * st_f
        fix_rats.append(fdiv(G_fix[0][0][0], fdiv(B_fix * B_fix, Fraction(4, 1) * A_fix_c)))
    rat_fix_1024, rat_fix_2048 = fix_rats
    fixed_plateau_ok = (
        fix_unit_ok
        and lim_fixed_11_9 == Fraction(20503, 13122)
        and Fraction(25, 16) - lim_fixed_11_9 == Fraction(1, 104976)
        and lim_fixed_11_9 < rat_fix_2048 < rat_fix_1024 < rat_j4 < Fraction(25, 16)
        and (rat_fix_1024 - lim_fixed_11_9) < Fraction(1, 100_000_000)
        and (Fraction(25, 16) - rat_fix_1024) > Fraction(1, 106_000)
    )
    record_inner_witness(7 * 7 + 2)
    check(small_eps_ok and fixed_plateau_ok, "sec2_thm2_pell_qi_sequence_to_25_16_binary_bounds_and_fixed_11_9_plateau")

    finite_dc_table = {}
    dc_ok = True
    want_c_stars = {
        2: Fraction(25, 16),
        3: Fraction(121, 63),
        4: Fraction(361, 160),
        5: Fraction(64, 25),
        6: Fraction(25, 9),
        8: Fraction(49, 16),
    }
    for d_c in (2, 3, 4, 5, 6, 8):
        a_d = Fraction((d_c - 1) * (d_c - 1), d_c * d_c)
        c_old = F1 + Fraction(3, 1) * a_d
        c_new = (F1 + a_d) * (F1 + a_d)
        c_star_d, t_star_d, p_star_d = _exact_c_star_eta(d_c)
        lb_bd = Fraction(4, 1) * a_d
        if not (
            c_star_d == want_c_stars[d_c]
            and c_new == c_old - a_d * (F1 - a_d)
            and lb_bd <= c_star_d <= c_new < c_old < Fraction(4, 1)
            and (d_c == 2 or c_star_d < c_new)
            and (d_c < 5 or (t_star_d == F1 and c_star_d == lb_bd))
        ):
            dc_ok = False
        finite_dc_table[d_c] = (str(lb_bd), str(c_star_d), str(c_new), str(c_old))
    dc34_fo_ok = True
    for d_c, l2, want_lim, key_lbl in (
        (3, Fraction(6, 25), Fraction(121, 63), "d3_exact_opt"),
        (4, Fraction(3, 58), Fraction(361, 160), "d4_exact_opt"),
        (4, Fraction(1, 20), Fraction(8673, 3844), "d4_analytic_ref"),
        (3, Fraction(2401, 10000), Fraction(8674054328, 4516243209), "d3_fixed_slope_lim"),
        (4, Fraction(81, 1600), Fraction(1543113, 683929), "d4_fixed_slope_lim"),
    ):
        a_d = Fraction((d_c - 1) * (d_c - 1), d_c * d_c)
        A_v = F1 - fdiv(l2, d_c - 1)
        B_v = F1 + fdiv(l2 * Fraction(d_c - 2, 1), d_c - 1)
        vmax = fdiv(B_v * B_v, Fraction(4, 1) * A_v)
        rat_d = fdiv(a_d + l2, vmax)
        c_star_d, _, _ = _exact_c_star_eta(d_c)
        if not (rat_d == want_lim and B_v <= Fraction(2, 1) * A_v and Fraction(4, 1) * a_d < rat_d <= c_star_d):
            dc34_fo_ok = False
        finite_dc_table[key_lbl] = str(rat_d)
    if Fraction(8674054328, 4516243209) == Fraction(121, 63) or Fraction(1543113, 683929) == Fraction(361, 160):
        dc34_fo_ok = False

    dc34_real_ok = True
    u3_pperp_ok = False
    for d_c_r, d_w_r, builder_fn, slope_f, t_r, test_vecs, min_rat in (
        (
            3, 3, _build_exact_dc3_unitary, Fraction(49, 100), Fraction(1, 128),
            (
                (QO_ZERO, QO_ONE, QO_ZERO),
                (QO_ONE, QO_ZERO, QO_ZERO),
                (QO_ONE, QO_ONE, QO_ZERO),
                (QO_ONE, QO_I, QO_OMEGA),
                (qo_from_frac(2), QO_OMEGA, qo_scale_frac(QO_I, Fraction(3, 1))),
            ),
            Fraction(19206, 10000),
        ),
        (
            4, 10, _build_exact_dc4_unitary, Fraction(9, 40), Fraction(1, 128),
            (
                (QO_ZERO, QO_ONE, QO_ZERO, QO_ZERO),
                (QO_ONE, QO_ZERO, QO_ZERO, QO_ZERO),
                (QO_ONE, QO_ONE, QO_ZERO, QO_ZERO),
                (QO_ONE, QO_I, QO_MONE, qo_from_frac(2)),
                (qo_from_frac(3), QO_OMEGA, qo_scale_frac(QO_I, Fraction(2, 1)), QO_ONE),
            ),
            Fraction(8673, 3844),
        ),
    ):
        u_r = slope_f * t_r
        U_r, cp_r, sp_r, ct_r, st_r = builder_fn(t_r, u_r)
        if not qo_is_unitary(U_r):
            dc34_real_ok = False
        A_r = _extract_kraus_A(U_r, d_w_r, d_c_r, x_in=0)
        iso_sum = [[QO_ZERO] * d_c_r for _ in range(d_c_r)]
        for Aa in A_r:
            AdA = qo_mat_mul(qo_mat_dagger(Aa), Aa)
            for rr in range(d_c_r):
                for cc in range(d_c_r):
                    iso_sum[rr][cc] = qo_add(iso_sum[rr][cc], AdA[rr][cc])
        for rr in range(d_c_r):
            for cc in range(d_c_r):
                if iso_sum[rr][cc] != (QO_ONE if rr == cc else QO_ZERO):
                    dc34_real_ok = False
        _, _, G_r, _ = _gram_delta_from_kraus(A_r)
        two_omc = Fraction(2, 1) * (F1 - ct_r * cp_r)
        B_r = two_omc - fdiv(st_r * st_r, Fraction(d_c_r - 1, 1))
        A_r_c = two_omc - fdiv(Fraction(d_c_r, 1) * st_r * st_r, Fraction(d_c_r - 1, 1))
        if not (A_r_c > F0 and F0 < B_r <= Fraction(2, 1) * A_r_c):
            dc34_real_ok = False
        for tv in test_vecs:
            p_tv = fdiv(qo_abs2(tv[0])[0], qo_norm2(tv)[0])
            got_e_tv = qo_sub(QO_ONE, _kraus_pure_fidelity_unnorm(A_r, tv))
            if got_e_tv != qo_from_frac(B_r * p_tv - A_r_c * p_tv * p_tv):
                dc34_real_ok = False
        eta_max_r = fdiv(B_r * B_r, Fraction(4, 1) * A_r_c)
        op2_r = G_r[0][0][0]
        if G_r[0][0] != qo_from_frac(op2_r):
            dc34_real_ok = False
        M_opnorm_r = [[qo_sub(qo_from_frac(op2_r) if rr == cc else QO_ZERO, G_r[rr][cc]) for cc in range(d_c_r)] for rr in range(d_c_r)]
        if not qo_is_hermitian_psd(M_opnorm_r):
            dc34_real_ok = False
        c_star_r, _, _ = _exact_c_star_eta(d_c_r)
        M_psd_r = [[qo_sub(qo_from_frac(c_star_r * eta_max_r) if rr == cc else QO_ZERO, G_r[rr][cc]) for cc in range(d_c_r)] for rr in range(d_c_r)]
        if not qo_is_hermitian_psd(M_psd_r):
            dc34_real_ok = False
        rat_r = fdiv(op2_r, eta_max_r)
        a_d_r = Fraction((d_c_r - 1) * (d_c_r - 1), d_c_r * d_c_r)
        if not (Fraction(4, 1) * a_d_r < min_rat < rat_r < c_star_r):
            dc34_real_ok = False
        finite_dc_table[f"d{d_c_r}_exact_U_ratio_ppm"] = rat_r.numerator * 1_000_000 // rat_r.denominator

        # Execute 4-angle AND weighted 4-angle identities with nonzero P_perp (rank d_C - 2 = 1)
        # and strictly positive measured perpendicular leakage L_perp > 0 on U^{(3)} (d_C = 3)!
        if d_c_r == 3:
            u3_e0 = (QO_ONE, QO_ZERO, QO_ZERO)
            u3_e1 = (QO_ZERO, QO_ONE, QO_ZERO)
            u3_nb0 = (QO_INV_SQRT2, QO_INV_SQRT2, QO_ZERO)
            u3_nb1 = (QO_INV_SQRT2, qo_neg(QO_INV_SQRT2), QO_ZERO)
            ok3_b, _, g3_b, lp3_u, _ = _verify_4angle_pperp_identity(A_r, u3_e0, u3_e1, qo_from_frac(eta_max_r))
            ok3_nb, b3_nb, g3_nb, lp3_nbu, lp3_nbv = _verify_4angle_pperp_identity(A_r, u3_nb0, u3_nb1, qo_from_frac(eta_max_r))
            ok3_w, lp3_wu, _ = _verify_weighted_4angle_pperp_identity(A_r, u3_e0, u3_e1, 3, 2)
            u3_pperp_ok = (
                ok3_b and qo_real_cmp(g3_b, QO_ZERO) > 0 and qo_real_cmp(lp3_u, QO_ZERO) > 0
                and ok3_nb and qo_real_cmp(b3_nb, QO_ZERO) > 0 and qo_real_cmp(g3_nb, QO_ZERO) > 0
                and qo_real_cmp(lp3_nbu, QO_ZERO) > 0 and qo_real_cmp(lp3_nbv, QO_ZERO) > 0
                and ok3_w and qo_real_cmp(lp3_wu, QO_ZERO) > 0
            )
    record_inner_witness(10 + 12)
    check(
        dc_ok and dc34_fo_ok and dc34_real_ok and u3_pperp_ok,
        "sec2_thm2_all_dc_constants_explicit_dc3_U9_dc4_U40_and_nonzero_Pperp_4angle_exact",
    )

    # ------------------------------------------------------------------
    # 6. Theorem 3: Stabilizer-Only 2-Design Rigidity, Stabilizer-Weight Exponential
    #    Op-Norm Separation, 1-Design Collapse, & DQC_1/BQ_U CL lambda-Mixed Boundary
    # ------------------------------------------------------------------
    fid_sum_25 = QO_ZERO
    for s_st in d2_1q:
        fid_sum_25 = qo_add(fid_sum_25, _kraus_pure_fidelity_unnorm(A_25, s_st))
    eta_bar_stab_25 = qo_sub(QO_ONE, qo_scale_frac(fid_sum_25, Fraction(1, 6)))
    p_pw = qo_scale_frac(qo_add(QO_ONE, QO_OMEGA), FHALF)
    p_mw = qo_scale_frac(qo_sub(QO_ONE, QO_OMEGA), FHALF)
    U_fac = [
        [p_pw, QO_ZERO, p_mw, QO_ZERO],
        [QO_ZERO, p_pw, QO_ZERO, p_mw],
        [p_mw, QO_ZERO, p_pw, QO_ZERO],
        [QO_ZERO, p_mw, QO_ZERO, p_pw],
    ]
    A_fac = _extract_kraus_A(U_fac, 2, 2, x_in=0)
    _, _, _, frob_fac = _gram_delta_from_kraus(A_fac)
    t_ket_1 = (QO_INV_SQRT2, qo_mul(QO_OMEGA, QO_INV_SQRT2))
    stab_zero_fac = all(_kraus_pure_fidelity_unnorm(A_fac, s_st) == QO_ONE for s_st in d2_1q)
    magic_auto_fac = (_kraus_pure_fidelity_unnorm(A_fac, t_ket_1) == QO_ONE)
    check(
        frob_25 == qo_scale_frac(eta_bar_stab_25, Fraction(3, 2))
        and qo_is_unitary(U_fac) and stab_zero_fac and frob_fac == QO_ZERO and magic_auto_fac,
        "sec2_thm3_stabilizer_only_frobenius_and_eps0_auto_allhaar_factorization",
    )

    magic_sep_summary = {}
    for n_cat, stab_set in ((1, d2_1q), (2, d2_2q)):
        d_c = 1 << n_cat
        U_m, t_ket = _build_magic_projector_unitary(n_cat)
        A_m = _extract_kraus_A(U_m, 2, d_c, x_in=0)
        _, _, G_m, frob_m = _gram_delta_from_kraus(A_m)
        want_frob = Fraction(2 * (d_c - 1), d_c * d_c)
        want_op2 = Fraction(2 * (d_c - 1) * (d_c - 1), d_c * d_c)
        Gt = qo_mat_vec(G_m, t_ket)
        eig_m_ok = all(Gt[i] == qo_scale_frac(t_ket[i], want_op2) for i in range(d_c))
        M_m_psd = [[qo_sub(qo_from_frac(want_op2) if r == c else QO_ZERO, G_m[r][c]) for c in range(d_c)] for r in range(d_c)]
        psd_m_ok = qo_is_hermitian_psd(M_m_psd)

        fid_sum = QO_ZERO
        max_p = QO_ZERO
        rk2_all_ok = True
        for s_st in stab_set:
            p_s = qo_abs2(qo_inner(s_st, t_ket))
            if qo_real_cmp(p_s, max_p) > 0:
                max_p = p_s
            fid_s = _kraus_pure_fidelity_unnorm(A_m, s_st)
            fid_sum = qo_add(fid_sum, fid_s)
            eta_s = qo_sub(QO_ONE, fid_s)
            s_proj = _outer_ket_bra(s_st)
            rho_s = _kraus_apply_dm(A_m, s_proj)
            rk_ok, d2_s = dm_exact_rank2_trace_dist_sq(rho_s, s_proj)
            want_d2 = qo_mul(p_s, qo_sub(QO_ONE, p_s))
            if (not rk_ok) or (d2_s != want_d2) or (eta_s != qo_scale_frac(want_d2, Fraction(2, 1))):
                rk2_all_ok = False
        record_inner_witness(len(stab_set))
        eta_bar_s = qo_sub(QO_ONE, qo_scale_frac(fid_sum, Fraction(1, len(stab_set))))
        cos2_pi8 = qo_from_qsqrt2_i(FHALF, FQUART, F0, F0)
        want_max_p = cos2_pi8 if n_cat == 1 else qo_mul(cos2_pi8, cos2_pi8)
        sw_vs_sqrt3_ok = qo_real_cmp(qo_mul(cos2_pi8, cos2_pi8), qo_from_frac(Fraction(3, 4))) < 0
        check(
            qo_is_unitary(U_m) and eig_m_ok and psd_m_ok and rk2_all_ok and sw_vs_sqrt3_ok
            and frob_m == qo_from_frac(want_frob)
            and frob_m == qo_scale_frac(eta_bar_s, Fraction(d_c + 1, d_c))
            and max_p == want_max_p,
            f"sec2_thm3_magic_projector_n{n_cat}_stabilizer_2design_vs_opnorm_exact",
        )
        magic_sep_summary[f"n{n_cat}"] = (str(want_frob), str(want_op2), str(max_p[0]), str(max_p[1]))

    beta_sw = qo_from_qsqrt2_i(FHALF, FQUART, F0, F0)
    beta_sw_inv = qo_from_qsqrt2_i(Fraction(4, 1), Fraction(-2, 1), F0, F0)
    p_plus_1 = qo_abs2(qo_inner(plus_2, t_ket_1))
    A_plus_1 = qo_scale_frac(qo_add(QO_ONE, QO_INV_SQRT2), FHALF)
    p_plus_sq = qo_mul(p_plus_1, p_plus_1)
    A_plus_4 = qo_mul(qo_mul(A_plus_1, A_plus_1), qo_mul(A_plus_1, A_plus_1))
    naive_jensen_reg_ok = (
        qo_mul(beta_sw, beta_sw_inv) == QO_ONE
        and p_plus_1 == beta_sw
        and A_plus_1 == beta_sw
        and p_plus_sq == qo_from_qsqrt2_i(Fraction(3, 8), Fraction(1, 4), F0, F0)
        and A_plus_4 == qo_from_qsqrt2_i(Fraction(17, 64), Fraction(3, 16), F0, F0)
        and qo_real_cmp(p_plus_sq, A_plus_4) > 0
    )
    exp_sep_ok = naive_jensen_reg_ok
    beta_pow = QO_ONE
    beta_inv_pow = QO_ONE
    for n_step in range(1, 97):
        beta_pow = qo_mul(beta_pow, beta_sw)
        beta_inv_pow = qo_mul(beta_inv_pow, beta_sw_inv)
        if n_step in (4, 8, 16, 32, 64, 96):
            d_c = 1 << n_step
            op2_n = Fraction(2 * (d_c - 1) * (d_c - 1), d_c * d_c)
            # Certified lower bound ||Delta||_op^4 * beta^{-n_C} on the squared separation ratio
            lb_sq_sw = qo_scale_frac(beta_inv_pow, op2_n * op2_n)
            m2_half_sq = qo_from_frac(fpow(op2_n, 4) * fpow(Fraction(4, 3), n_step))
            if qo_real_cmp(qo_mul(lb_sq_sw, lb_sq_sw), m2_half_sq) <= 0:
                exp_sep_ok = False
            # For n_C >= 8, beta^{n_C} < 1/2 so p_s(1 - p_s) is maximized at p_s = beta^{n_C},
            # giving the exact squared separation ratio ||Delta||_op^4 / (beta^{n_C}(1 - beta^{n_C})) > lb_sq_sw!
            if n_step >= 8:
                if qo_real_cmp(beta_pow, qo_from_frac(FHALF)) >= 0:
                    exp_sep_ok = False
                exact_denom_sq = qo_mul(beta_pow, qo_sub(QO_ONE, beta_pow))
                exact_sq_sw = qo_scale_frac(qo_inv(exact_denom_sq), op2_n * op2_n)
                if qo_real_cmp(exact_sq_sw, lb_sq_sw) <= 0:
                    exp_sep_ok = False
            if n_step == 32 and qo_real_cmp(lb_sq_sw, qo_from_frac(Fraction(500, 1))) <= 0:
                exp_sep_ok = False
            if n_step == 64 and qo_real_cmp(lb_sq_sw, qo_from_frac(Fraction(100_000, 1))) <= 0:
                exp_sep_ok = False
            if n_step == 96 and qo_real_cmp(lb_sq_sw, qo_from_frac(Fraction(10_000_000, 1))) <= 0:
                exp_sep_ok = False
    check(
        exp_sep_ok,
        "sec2_thm3_stabilizer_weight_exp_separation_to_n96_and_n1_plus_jensen_regression",
        category="tradeoff_probe",
    )

    # Finding #2: Catalyst-controlled CNOT (A_0 = |0><0|, A_1 = |1><1|, c_0 = c_1 = 1/2,
    # G_CNOT = (1/2) I_2, ||Delta_CNOT||_op^2 = 1/2) vs. I_W tensor Z_C (G_{I tensor Z} = I_2,
    # ||Delta_{I tensor Z}||_op^2 = 1): explicit Gram-matrix and PSD checks for BOTH!
    U_cnot = [
        [QO_ONE, QO_ZERO, QO_ZERO, QO_ZERO],
        [QO_ZERO, QO_ZERO, QO_ZERO, QO_ONE],
        [QO_ZERO, QO_ZERO, QO_ONE, QO_ZERO],
        [QO_ZERO, QO_ONE, QO_ZERO, QO_ZERO],
    ]
    basis_ce_ok = True
    half_id2 = [[qo_from_frac(FHALF), QO_ZERO], [QO_ZERO, qo_from_frac(FHALF)]]
    for U_ce, want_c_ce, want_op2_ce, want_frob_ce in (
        (U_cnot, (qo_from_frac(FHALF), qo_from_frac(FHALF)), FHALF, FHALF),
        (U_iz, (QO_ZERO, QO_ZERO), F1, F1),
    ):
        A_ce = _extract_kraus_A(U_ce, 2, 2, x_in=0)
        c_ce, _, G_ce, fr_ce = _gram_delta_from_kraus(A_ce)
        want_G_ce = [[qo_from_frac(want_op2_ce) if r == c else QO_ZERO for c in range(2)] for r in range(2)]
        M_ce_psd = [[qo_sub(qo_from_frac(want_op2_ce) if r == c else QO_ZERO, G_ce[r][c]) for c in range(2)] for r in range(2)]
        if (
            not qo_is_unitary(U_ce)
            or tuple(c_ce) != want_c_ce
            or G_ce != want_G_ce
            or fr_ce != qo_from_frac(want_frob_ce)
            or not qo_is_hermitian_psd(M_ce_psd)
        ):
            basis_ce_ok = False
        for b_ket in (e0_2, e1_2):
            bp = _outer_ket_bra(b_ket)
            if _kraus_apply_dm(A_ce, bp) != bp:
                basis_ce_ok = False
        if _kraus_apply_dm(A_ce, half_id2) != half_id2:
            basis_ce_ok = False
    check(basis_ce_ok, "sec2_thm3_negctrl_1design_basis_and_mixed_collapse_cnot_half_and_IZ_one")

    A_cnot = _extract_kraus_A(U_cnot, 2, 2, x_in=0)
    plus_p1 = _outer_ket_bra(plus_2)
    rho_17_mix = _kraus_apply_dm(A_ent, half_id2)
    rk_17m, d2_17m = dm_exact_rank2_trace_dist_sq(rho_17_mix, half_id2)
    d_17_mix = Fraction(32, 289)
    e0_p1 = _outer_ket_bra(e0_2)
    rk_17p, d2_17p = dm_exact_rank2_trace_dist_sq(_kraus_apply_dm(A_ent, e0_p1), e0_p1)
    d_17_pure0 = Fraction(64, 289)
    lam_boundary_ok = (
        rk_17m and d2_17m == qo_from_frac(d_17_mix * d_17_mix)
        and rk_17p and d2_17p == qo_from_frac(d_17_pure0 * d_17_pure0)
    )
    for lam in (F0, FQUART, FHALF, Fraction(3, 4), F1):
        rho_l_plus = [
            [qo_add(qo_scale_frac(half_id2[i][j], F1 - lam), qo_scale_frac(plus_p1[i][j], lam)) for j in range(2)]
            for i in range(2)
        ]
        rk_u, d2_u = dm_exact_rank2_trace_dist_sq(_kraus_apply_dm(A_cnot, rho_l_plus), rho_l_plus)
        if (not rk_u) or d2_u != qo_from_frac(fdiv(lam * lam, Fraction(4, 1))):
            lam_boundary_ok = False
        rho_l_e0 = [
            [qo_add(qo_scale_frac(half_id2[i][j], F1 - lam), qo_scale_frac(e0_p1[i][j], lam)) for j in range(2)]
            for i in range(2)
        ]
        rk_nu, d2_nu = dm_exact_rank2_trace_dist_sq(_kraus_apply_dm(A_ent, rho_l_e0), rho_l_e0)
        d_nu_exact = (F1 - lam) * d_17_mix + lam * d_17_pure0
        if (not rk_nu) or d2_nu != qo_from_frac(d_nu_exact * d_nu_exact):
            lam_boundary_ok = False
        if lam * d_17_pure0 > d_nu_exact + (F1 - lam) * d_17_mix:
            lam_boundary_ok = False
    record_inner_witness(10)
    check(lam_boundary_ok, "sec2_thm3_dqc1_bqucl_lambda_mixed_boundary_unital_and_nonunital_exact")

    # ------------------------------------------------------------------
    # 7. Theorem 4: Multi-Step Sequential Composition Across (H1)/(H2)/(H3),
    #    Exact First-Lobe Tightness 0 < L*a <= pi/2 (L = 1..16), Periodic Turnover (L = 32),
    #    Out-of-Lobe Pythagorean Counterexamples, & Large-Angle Endpoint Split (a > pi/4 => L = 1)
    # ------------------------------------------------------------------
    s_half = Fraction(21, 221)
    c_half = Fraction(220, 221)
    cos_th = c_half * c_half - s_half * s_half
    sin_th = Fraction(2, 1) * s_half * c_half
    eps_1 = s_half * s_half
    check(cos_th * cos_th + sin_th * sin_th == F1, "sec2_thm4_pythagorean_21_220_221_exact_rotation")

    U_pos = _build_ry_ctrl_unitary(cos_th, sin_th)
    U_neg = _build_ry_ctrl_unitary(cos_th, -sin_th)
    A_pos = _extract_kraus_A(U_pos, 2, 2, x_in=0)
    A_pos_x1 = _extract_kraus_A(U_pos, 2, 2, x_in=1)
    A_neg = _extract_kraus_A(U_neg, 2, 2, x_in=0)
    check(qo_is_unitary(U_pos) and qo_is_unitary(U_neg), "sec2_thm4_step_unitaries_exact")

    rk_x0, d2_x0 = dm_exact_rank2_trace_dist_sq(_kraus_apply_dm(A_pos, plus_p1), plus_p1)
    rk_x1, d2_x1 = dm_exact_rank2_trace_dist_sq(_kraus_apply_dm(A_pos_x1, plus_p1), plus_p1)
    yplus_plus = (
        qo_from_frac(FHALF),
        qo_from_frac(FHALF),
        qo_scale_frac(QO_I, FHALF),
        qo_scale_frac(QO_I, FHALF),
    )
    out_h3 = qo_mat_vec(U_pos, yplus_plus)
    rho_c_h3 = [[QO_ZERO, QO_ZERO], [QO_ZERO, QO_ZERO]]
    for w_b in (0, 1):
        vec_w = (out_h3[2 * w_b], out_h3[2 * w_b + 1])
        op_w = _outer_ket_bra(vec_w)
        for rr in range(2):
            for cc in range(2):
                rho_c_h3[rr][cc] = qo_add(rho_c_h3[rr][cc], op_w[rr][cc])
    rk_h3, d2_h3 = dm_exact_rank2_trace_dist_sq(rho_c_h3, plus_p1)
    check(
        rk_x0 and rk_x1
        and d2_x0 == qo_from_frac(eps_1 * eps_1)
        and d2_x1 == qo_from_frac(eps_1 * eps_1)
        and rk_h3 and d2_h3 == qo_from_frac(eps_1)
        and s_half > eps_1,
        "sec2_thm4_h2_basis_restoration_vs_h3_yplus_phase_kickback_counterexample",
    )

    V_bar_1 = [
        [qo_scale_frac(qo_add(U_pos[0][0], U_pos[1][1]), FHALF), qo_scale_frac(qo_add(U_pos[0][2], U_pos[1][3]), FHALF)],
        [qo_scale_frac(qo_add(U_pos[2][0], U_pos[3][1]), FHALF), qo_scale_frac(qo_add(U_pos[2][2], U_pos[3][3]), FHALF)],
    ]
    comp_ok = True
    comp_table = {}
    id4 = [[QO_ONE if i == j else QO_ZERO for j in range(4)] for i in range(4)]
    id2 = [[QO_ONE if i == j else QO_ZERO for j in range(2)] for i in range(2)]

    for L_steps in (1, 2, 4, 8, 16, 32):
        rho_fresh = plus_p1
        rho_fresh_alt = plus_p1
        for step_i in range(L_steps):
            rho_fresh = _kraus_apply_dm(A_pos, rho_fresh)
            rho_fresh_alt = _kraus_apply_dm(A_pos if (step_i & 1) == 0 else A_neg, rho_fresh_alt)
        rk_f, d2_fresh = dm_exact_rank2_trace_dist_sq(rho_fresh, plus_p1)
        rk_fa, d2_fresh_alt = dm_exact_rank2_trace_dist_sq(rho_fresh_alt, plus_p1)
        want_d_fresh = fdiv(F1 - fpow(cos_th, L_steps), Fraction(2, 1))
        if (
            (not rk_f) or (not rk_fa)
            or d2_fresh != qo_from_frac(want_d_fresh * want_d_fresh)
            or d2_fresh_alt != d2_fresh
            or not (want_d_fresh <= Fraction(L_steps, 1) * eps_1)
        ):
            comp_ok = False

        U_pow = id4
        U_alt = id4
        V_bar_pow = id2
        for step_i in range(L_steps):
            U_pow = qo_mat_mul(U_pos, U_pow)
            U_alt = qo_mat_mul(U_pos if (step_i & 1) == 0 else U_neg, U_alt)
            V_bar_pow = qo_mat_mul(V_bar_1, V_bar_pow)

        A_pow = _extract_kraus_A(U_pow, 2, 2, x_in=0)
        _, _, G_pow, _ = _gram_delta_from_kraus(A_pow)
        rk_r, d2_reuse = dm_exact_rank2_trace_dist_sq(_kraus_apply_dm(A_pow, plus_p1), plus_p1)
        sl, cl = F0, F1
        for _ in range(L_steps):
            sl, cl = sl * c_half + cl * s_half, cl * c_half - sl * s_half
        want_d_reuse = sl * sl
        want_op2_reuse = sl * sl
        abs_sl = -sl if sl < F0 else sl
        diff_U = [[QO_ZERO] * 4 for _ in range(4)]
        for rw in range(2):
            for cw in range(2):
                vb = V_bar_pow[rw][cw]
                for rc in range(2):
                    for cc in range(2):
                        tgt = vb if rc == cc else QO_ZERO
                        diff_U[rw * 2 + rc][cw * 2 + cc] = qo_sub(U_pow[rw * 2 + rc][cw * 2 + cc], tgt)
        frob_U_normed = qo_scale_frac(qo_frob2(diff_U), FQUART)
        c_half_L = fpow(c_half, L_steps)
        want_frob_U_normed = F1 + c_half_L * c_half_L - Fraction(2, 1) * c_half_L * cl
        hyb_frob_ub = Fraction(L_steps * L_steps, 1) * Fraction(3, 2) * eps_1
        hyb_op_ub = Fraction(L_steps, 1) * Fraction(5, 4) * s_half

        if (
            (not rk_r)
            or d2_reuse != qo_from_frac(want_d_reuse * want_d_reuse)
            or G_pow[0][0] != qo_from_frac(want_op2_reuse)
            or G_pow[1][1] != qo_from_frac(want_op2_reuse)
            or G_pow[0][1] != QO_ZERO
            or not (abs_sl <= hyb_op_ub)
            or frob_U_normed != qo_from_frac(want_frob_U_normed)
            or not (want_frob_U_normed <= hyb_frob_ub)
        ):
            comp_ok = False
        if L_steps in (2, 4, 8, 16) and not (want_d_reuse > Fraction(L_steps, 1) * eps_1 >= want_d_fresh):
            comp_ok = False
        if L_steps in (1, 2, 4, 8, 16) and not (
            Fraction(3, 4) * Fraction(L_steps * L_steps, 1) * eps_1 <= want_frob_U_normed <= hyb_frob_ub
        ):
            comp_ok = False
        d_reuse_ppm = want_d_reuse.numerator * 1_000_000 // want_d_reuse.denominator
        l_eps1_ppm = (Fraction(L_steps, 1) * eps_1).numerator * 1_000_000 // (Fraction(L_steps, 1) * eps_1).denominator
        if L_steps == 16 and not (d_reuse_ppm == 997_684 and l_eps1_ppm == 144_468):
            comp_ok = False
        if L_steps == 32 and not (want_d_reuse < Fraction(32, 1) * eps_1 and d_reuse_ppm == 9_240 and l_eps1_ppm == 288_937):
            comp_ok = False
        fresh_coh_op2 = F1 - fpow(F1 - eps_1, L_steps)
        if not (
            fresh_coh_op2 <= Fraction(L_steps, 1) * eps_1
            and fresh_coh_op2 <= Fraction(25, 16) * Fraction(L_steps * L_steps, 1) * eps_1
        ):
            comp_ok = False
        if (L_steps & 1) == 0 and U_alt != id4:
            comp_ok = False
        comp_table[f"L{L_steps}"] = {
            "D_fresh_ppm": want_d_fresh.numerator * 1_000_000 // want_d_fresh.denominator,
            "L_eps1_ppm": l_eps1_ppm,
            "D_reuse_ppm": d_reuse_ppm,
            "frob_U_normed_ppm": want_frob_U_normed.numerator * 1_000_000 // want_frob_U_normed.denominator,
            "alt_reuse_exact_id": (U_alt == id4),
        }

    # Finding #3: Exact rational first-lobe cutoff certification (0 < a < pi/4, cos(La) > 0 for L=1..16,
    # sin(17a) > 0 and cos(17a) < 0 => pi/2 < 17a < pi => floor(pi/theta) = 16), plus L=17 peak comparison
    # (D_reuse(17) = 997,789 ppm > 997,684 ppm = D_reuse(16) and F_17^2/(17^2 eps_1) > 0.745),
    # and L=33 turnover (1 ppm)!
    all33_ok = (F0 < s_half and s_half * s_half < FHALF and c_half > F0)
    sl_i, cl_i = F0, F1
    ch_i = F1
    ct_i = F1
    dr16_ppm = 0
    dr17_ppm = 0
    for L_i in range(1, 34):
        sl_i, cl_i = sl_i * c_half + cl_i * s_half, cl_i * c_half - sl_i * s_half
        ch_i *= c_half
        ct_i *= cos_th
        dr_i = sl_i * sl_i
        df_i = fdiv(F1 - ct_i, Fraction(2, 1))
        fl2_i = F1 + ch_i * ch_i - Fraction(2, 1) * ch_i * cl_i
        dr_i_ppm = dr_i.numerator * 1_000_000 // dr_i.denominator
        if 1 <= L_i <= 16:
            if not (sl_i > F0 and cl_i > F0):
                all33_ok = False
            if not (
                Fraction(3, 4) * Fraction(L_i * L_i, 1) * eps_1 <= fl2_i <= Fraction(3, 2) * Fraction(L_i * L_i, 1) * eps_1
            ):
                all33_ok = False
        if 2 <= L_i <= 16 and not (dr_i > Fraction(L_i, 1) * eps_1 >= df_i):
            all33_ok = False
        if L_i == 16:
            dr16_ppm = dr_i_ppm
        if L_i == 17:
            dr17_ppm = dr_i_ppm
            # Exact rational proof that 17a in (pi/2, pi) AND out-of-lobe non-necessity at L=17!
            if not (
                sl_i > F0 and cl_i < F0
                and dr17_ppm == 997_789 and dr17_ppm > dr16_ppm == 997_684
                and fl2_i > Fraction(745, 1000) * Fraction(17 * 17, 1) * eps_1
            ):
                all33_ok = False
        if L_i == 32 and not (dr_i < Fraction(32, 1) * eps_1 and dr_i_ppm == 9_240):
            all33_ok = False
        if L_i == 33 and not (dr_i_ppm == 1):
            all33_ok = False

    # Out-of-first-lobe Pythagorean counterexamples (k=20, L=63) and (k=50, L=157)
    # PLUS large-angle endpoint split witness (a > pi/4 => L = 1, F_1^2 = sin^2(a) = eps_1)
    # AND explicit out-of-lobe non-necessity control (L = 2, sin a = 4/5, cos a = 3/5 => 2a > pi/2 yet F_2^2/(4 eps_1) = 13/25)!
    out_of_lobe_ok = True
    ool_ratios_inv = []
    for k_p, L_p in ((20, 63), (50, 157)):
        sk_p = Fraction(2 * k_p, k_p * k_p + 1)
        ck_p = Fraction(k_p * k_p - 1, k_p * k_p + 1)
        eps_p = sk_p * sk_p
        sl_p, cl_p = F0, F1
        ch_p = F1
        for _ in range(L_p):
            sl_p, cl_p = sl_p * ck_p + cl_p * sk_p, cl_p * ck_p - sl_p * sk_p
            ch_p *= ck_p
        fl2_p = F1 + ch_p * ch_p - Fraction(2, 1) * ch_p * cl_p
        l2e_p = Fraction(L_p * L_p, 1) * eps_p
        if not (Fraction(6, 1) <= Fraction(L_p, 1) * sk_p <= Fraction(7, 1) and l2e_p > Fraction(38, 1)):
            out_of_lobe_ok = False
        ool_ratios_inv.append(l2e_p.numerator * fl2_p.denominator // (l2e_p.denominator * fl2_p.numerator))
    if not (ool_ratios_inv[0] > 400 and ool_ratios_inv[1] > 2500 and ool_ratios_inv[1] > 5 * ool_ratios_inv[0]):
        out_of_lobe_ok = False
    # Large-angle endpoint split (L = 1) + out-of-lobe non-necessity witness (L = 2) at sin a = 4/5, cos a = 3/5:
    s_lg, c_lg = Fraction(4, 5), Fraction(3, 5)
    U_lg = _build_ry_ctrl_unitary(c_lg * c_lg - s_lg * s_lg, Fraction(2, 1) * s_lg * c_lg)
    Vb_lg = [
        [qo_scale_frac(qo_add(U_lg[0][0], U_lg[1][1]), FHALF), qo_scale_frac(qo_add(U_lg[0][2], U_lg[1][3]), FHALF)],
        [qo_scale_frac(qo_add(U_lg[2][0], U_lg[3][1]), FHALF), qo_scale_frac(qo_add(U_lg[2][2], U_lg[3][3]), FHALF)],
    ]
    diff_lg = [
        [
            qo_sub(U_lg[rw * 2 + rc][cw * 2 + cc], Vb_lg[rw][cw] if rc == cc else QO_ZERO)
            for cw in range(2) for cc in range(2)
        ]
        for rw in range(2) for rc in range(2)
    ]
    frob_lg = qo_scale_frac(qo_frob2(diff_lg), FQUART)
    cos2a_lg = c_lg * c_lg - s_lg * s_lg  # -7/25 < 0 => 2a > pi/2 (out of first lobe!)
    f2_sq_lg = F1 + fpow(c_lg, 4) - Fraction(2, 1) * c_lg * c_lg * cos2a_lg  # 832/625
    rat_l2_lg = fdiv(f2_sq_lg, Fraction(4, 1) * s_lg * s_lg)  # 13/25
    # Since pi > 314/100, 4/pi^2 < 4/(314/100)^2 = 40000/98596 < 13/25 < 3/2!
    lg_endpoint_ok = (
        qo_is_unitary(U_lg)
        and s_lg * s_lg > FHALF
        and frob_lg == qo_from_frac(s_lg * s_lg)
        and cos2a_lg == Fraction(-7, 25) and cos2a_lg < F0
        and f2_sq_lg == Fraction(832, 625)
        and rat_l2_lg == Fraction(13, 25)
        and Fraction(40000, 98596) < rat_l2_lg < Fraction(3, 2)
    )

    record_inner_witness(6 * 4 + 3 + 33 + 2 + 2)
    check(
        comp_ok and all33_ok and out_of_lobe_ok and lg_endpoint_ok,
        "sec2_thm4_multistep_composition_all33_cutoff_signs_L17_ool_and_nonnecessity",
    )

    # ------------------------------------------------------------------
    # 8. Theorem 5: Classical-Basis vs. Maximally-Mixed Marginal vs. Superposition Trichotomy
    #    on 1+2 and 1+3 qubit non-factorizable circuits in Q(zeta_8)
    # ------------------------------------------------------------------
    V_I = [[QO_ONE, QO_ZERO], [QO_ZERO, QO_ONE]]
    V_HTH = [[p_pw, p_mw], [p_mw, p_pw]]
    V_X = [[QO_ZERO, QO_ONE], [QO_ONE, QO_ZERO]]
    V_MI = [[QO_MONE, QO_ZERO], [QO_ZERO, QO_MONE]]
    check(
        qo_is_unitary(V_HTH) and qo_is_unitary(V_X) and qo_is_unitary(V_MI),
        "sec2_thm5_1q_gate_templates_unitary",
    )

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
    check(m2_inv_hth == qo_from_frac(Fraction(3, 4)), "sec2_thm5_hth_state_exact_renyi2_magic_3_4")

    trichotomy_summary = {}
    regime_specs = (
        (
            "clifford_vs_T_magic",
            V_HTH,
            qo_from_qsqrt2_i(Fraction(6, 8), Fraction(1, 8), F0, F0),
            qo_from_qsqrt2_i(Fraction(3, 4), Fraction(1, 8), F0, F0),
            qo_from_qsqrt2_i(Fraction(2, 16), Fraction(-1, 16), F0, F0),
        ),
        (
            "bitflip_X",
            V_X,
            qo_from_frac(FHALF),
            qo_from_frac(FHALF),
            qo_from_frac(FQUART),
        ),
        (
            "pure_phase_kickback",
            V_MI,
            QO_ONE,
            QO_ZERO,
            QO_ONE,
        ),
    )

    for m_cat in (2, 3):
        d_c = 1 << m_cat
        amp_plus = qo_from_frac(FHALF) if m_cat == 2 else qo_scale_frac(QO_INV_SQRT2, FHALF)
        plus_sv = tuple([amp_plus] * d_c)
        plus_proj = _outer_ket_bra(plus_sv)
        inv_dc = Fraction(1, d_c)

        for r_name, V_alt, want_pur, want_fid, want_d2 in regime_specs:
            v_list = [V_alt if (t.bit_count() & 1) else V_I for t in range(d_c)]
            U_bd = _block_diag_unitary_from_vlist(v_list)
            A_bd = _extract_kraus_A(U_bd, 2, d_c, x_in=0)

            basis_exact = True
            for t in range(d_c):
                et = tuple(QO_ONE if j == t else QO_ZERO for j in range(d_c))
                rho_t = _reduced_cat_dm_from_kraus(A_bd, et)
                if rho_t != _outer_ket_bra(et):
                    basis_exact = False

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

            rho_plus = _reduced_cat_dm_from_kraus(A_bd, plus_sv)
            pur_plus = dm_purity_qo(rho_plus)
            fid_plus = dm_pure_fidelity_qo(rho_plus, plus_sv)
            rk2_p, d2_plus = dm_exact_rank2_trace_dist_sq(rho_plus, plus_proj)

            check(
                qo_is_unitary(U_bd) and basis_exact and mixed_marg_exact
                and rk2_p and pur_plus == want_pur and fid_plus == want_fid and d2_plus == want_d2
                and w_pur_mix == want_pur,
                f"sec2_thm5_trichotomy_1plus{m_cat}q_{r_name}",
            )
            trichotomy_summary[f"1+{m_cat}q_{r_name}"] = (
                str(d2_plus[0]), str(d2_plus[1]), str(pur_plus[0]), str(pur_plus[1])
            )
        record_inner_witness(3 * (d_c + 2))

    records.append(
        f"RIG:{rigidity_table}|DC:{finite_dc_table}|SEPS:{small_eps_ratios}"
        f"|MAG:{magic_sep_summary}|COMP:{comp_table}|TRICH:{trichotomy_summary}"
    )
    return {
        "rigidity_1to3q_eps_table": rigidity_table,
        "nonblock_entangling_eta_max": "64/289",
        "u_25_16_exact_ratio": "25/16",
        "u_89_1plus1q_ratio": "1599/1024",
        "small_eps_pell_ratios": small_eps_ratios,
        "finite_dc_bounds": finite_dc_table,
        "magic_projector_sep": magic_sep_summary,
        "multistep_composition": comp_table,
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


def _freeze_cat_pool(pool):
    """Convert mutable level-allocated catalyst pool to an immutable hashable snapshot."""
    return tuple((tuple(a), tuple(b), tuple(c), tuple(e)) for (a, b, c, e) in pool)


def _reduced_cat_dm_from_actual_snapshots(branch_map, initial_cats):
    """Build exact reduced catalyst density matrix strictly from observed final catalyst
    snapshots (NEVER from assumed input indices). Any unexpected output catalyst snapshot
    is assigned a fresh orthogonal basis index >= len(initial_cats) so corruption is caught."""
    cat_to_idx = {}
    all_cats = []
    for c_init in initial_cats:
        if c_init not in cat_to_idx:
            cat_to_idx[c_init] = len(all_cats)
            all_cats.append(c_init)
    all_in_init = True
    for (_, ck), amp in branch_map.items():
        if amp != QO_ZERO and ck not in cat_to_idx:
            all_in_init = False
            cat_to_idx[ck] = len(all_cats)
            all_cats.append(ck)
    rho = _reduced_cat_dm_from_branch_dict(branch_map, cat_to_idx, len(all_cats))
    return rho, len(all_cats), all_in_init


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

    # Exhaustive over BINARY inputs: all 16 = 2^4 binary vectors (N=4) and all 256 = 2^8 binary vectors (N=8).
    # Prime-field references use _direct_dft_fp; cyclotomic quotient-ring references use exact Q(zeta_8) evaluation mod M.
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
        "sec3_cdft_n4_butterfly_f5_and_z8mod9_exhaustive_binary_inputs_all16",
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
        "sec3_cdft_n8_butterfly_f17_and_z8mod17_exhaustive_binary_inputs_all256",
    )

    # ------------------------------------------------------------------
    # 2. Theorems 6 and 7: Live 16-Branch Coherent Lifting & 3-Tier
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

        # (A) Theorem 6: Clean-output unmasked readout + nonlinear phase oracle + uncompute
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

        # Verify BOTH exact Tier-1 formulas independently:
        #   Tr(rho_T^2)      = sum_{a,a'} p_a p_{a'} |<psi_T|S_{a'-a}|psi_T>|^2
        #   F(rho_T, |psi_T>) = sum_a p_a |<psi_T|S_a|psi_T>|^2
        tier1_formula_pur = QO_ZERO
        tier1_formula_fid = QO_ZERO
        for ix1 in range(4):
            p_a1 = qo_abs2(alpha_sv[ix1])
            ov_f = QO_ZERO
            for ic1, tv1 in enumerate(cat_vecs):
                tv1_sh_f = tuple((tv1[j] + true_dfts[ix1][j]) % p_mod for j in range(N_pt))
                ic2_f = cat_idx.get(tv1_sh_f)
                if ic2_f is not None:
                    ov_f = qo_add(ov_f, qo_mul(qo_conj(beta_sv[ic2_f]), beta_sv[ic1]))
            tier1_formula_fid = qo_add(tier1_formula_fid, qo_mul(p_a1, qo_abs2(ov_f)))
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
            and tier1_formula_fid == fid_leak_a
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

    # Tier-1 Exact Negative Controls (Theorem 7(1)):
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
        "sec3_thm7_tier1_translation_invariant_and_eigenstate_zero_entanglement_negctrls",
    )

    # Tier-1 Exact Disjoint-Coset Regression (Theorem 7(1), separating purity=1 from fidelity=1):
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
        "sec3_thm7_tier1_disjoint_coset_purity_one_fidelity_zero_regression",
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
        "sec3_thm6_coherent_complex_z8mod9_n4_cdft_output_exact_fid1_pur1",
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
        "sec3_thm6_coherent_complex_z8mod17_n8_cdft_output_exact_fid1_pur1",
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
        "sec3_thm7_tier2_operator_order_Smina_P_Sa_Pinv_gives_plus_zeta8",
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
        "sec3_thm7_tier2_char_linear_shift_uncomp_pur1_fid0_D1_mixed_invis_vs_comp_fid1",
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
        "sec3_thm7_uncomp_char_general_fidelity_formula_and_unbalanced_controls",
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
        "sec3_thm7_rank1_minor_separability_ce_and_f5_5shift_zero_indicator",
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
V48_DEC_X = tuple((v + 1) // 7 for v in range(48))
V48_DEC_Y = tuple((v + 1) % 7 for v in range(48))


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
                    if st_r != 0:
                        raise _ChildResidualError("RAW_CHILD_R_LAMBDA_RESIDUAL_NONZERO")
            if r < 3:
                st_l = _mv_mul_node(
                    mv, f_tabs, L, 1, XL, YL, cat_pool, depth + 1,
                    dec_c=dec_c, u_override=u_override, stats=stats,
                )
                if st_l != 0:
                    raise _ChildResidualError("RAW_CHILD_L_LAMBDA_RESIDUAL_NONZERO")
        st_w = _mv_mul_node(
            mv, f_tabs, L, 3, XL, YL, cat_pool, depth + 1,
            dec_c=dec_c, u_override=u_override, stats=stats,
        )
        if st_w != 0:
            raise _ChildResidualError("RAW_CHILD_WRAP_LAMBDA_RESIDUAL_NONZERO")
        return 0

    lam_reg = [0]

    def _act_lam_add(r, s):
        phi1 = (sum(_mv_eval_exp_vec(mv, XL, u_override)) % 7) * (
            sum(_mv_eval_exp_vec(mv, XR, u_override)) % 7
        ) % 7
        lam_reg[0] = (lam_reg[0] + dec_c[r] * dec_c[s] * phi1) % 7

    _snake_pass(_act_lam_add)
    lam_val = lam_reg[0]
    if record_lam is not None:
        record_lam.append(lam_val)
    if lam_val == 0:
        raise _ZeroDenominatorError("RAW_MUL_LAMBDA_ZERO")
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

    _apply_shear(Y_out, X_out, 1, 1)
    _apply_shear(X_out, Y_out, 6, 5)
    _apply_shear(Y_out, X_out, 1, 1)
    for l in range(d):
        X_out[l], Y_out[l] = Y_out[l], (-X_out[l]) % 7

    if not skip_uncompute_lam:
        def _act_lam_sub(r, s):
            phi1 = (sum(_mv_eval_exp_vec(mv, XL, u_override)) % 7) * (
                sum(_mv_eval_exp_vec(mv, XR, u_override)) % 7
            ) % 7
            lam_reg[0] = (lam_reg[0] - dec_c[r] * dec_c[s] * phi1) % 7

        _snake_pass(_act_lam_sub)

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
                st_r = _mv_mul_node(mv, f_tabs, R, s_step, XR, YR, cat_pool, 1, dec_c=dec_c, u_override=u_override)
                if st_r != 0:
                    raise _ChildResidualError("RAW_ROOT_CHILD_R_RESIDUAL_NONZERO")
        if r < 3:
            st_l = _mv_mul_node(mv, f_tabs, L, 1, XL, YL, cat_pool, 1, dec_c=dec_c, u_override=u_override)
            if st_l != 0:
                raise _ChildResidualError("RAW_ROOT_CHILD_L_RESIDUAL_NONZERO")
    st_w = _mv_mul_node(mv, f_tabs, L, 3, XL, YL, cat_pool, 1, dec_c=dec_c, u_override=u_override)
    if st_w != 0:
        raise _ChildResidualError("RAW_ROOT_CHILD_WRAP_RESIDUAL_NONZERO")
    if acc_1 == 0:
        raise _ZeroDenominatorError("RAW_ROOT_LAMBDA_ZERO")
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
        if check_active_ref is not None and active_indices_v48(tape_blocks, sigma) != check_active_ref:
            raise RuntimeError("V48_REUSED_ACTIVE_SET_BROKEN")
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
        if check_active_ref is not None and active_indices_v48(tape_blocks, sigma) != check_active_ref:
            raise RuntimeError("BINTAPE_ACTIVE_SET_INVARIANCE_BROKEN")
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
                    st_b = _mv_mul_node_bintape(
                        mv, f_tabs, R, s_step, None, None, tape_blocks, sigma,
                        level_slots, depth + 1, check_active_ref=check_active_ref,
                        out_in_tape_slots=R_slots,
                    )
                    if st_b != 0:
                        raise _ChildResidualError("V48_BINTAPE_CHILD_R_RESIDUAL_NONZERO")
            if r < 3:
                st_b = _mv_mul_node_bintape(
                    mv, f_tabs, L, 1, None, None, tape_blocks, sigma,
                    level_slots, depth + 1, check_active_ref=check_active_ref,
                    out_in_tape_slots=L_slots,
                )
                if st_b != 0:
                    raise _ChildResidualError("V48_BINTAPE_CHILD_L_RESIDUAL_NONZERO")
        st_b = _mv_mul_node_bintape(
            mv, f_tabs, L, 3, None, None, tape_blocks, sigma,
            level_slots, depth + 1, check_active_ref=check_active_ref,
            out_in_tape_slots=L_slots,
        )
        if st_b != 0:
            raise _ChildResidualError("V48_BINTAPE_CHILD_WRAP_RESIDUAL_NONZERO")

    lam_reg = [0]

    def _act_lam(r, s):
        phi1 = (sum(_bintape_eval_exp(mv, tape_blocks, sigma, L_slots)) % 7) * (
            sum(_bintape_eval_exp(mv, tape_blocks, sigma, R_slots)) % 7
        ) % 7
        lam_reg[0] = (lam_reg[0] + DEC7_C[r] * DEC7_C[s] * phi1) % 7

    _snake_pass(_act_lam)
    if lam_reg[0] == 0:
        raise _ZeroDenominatorError("BINTAPE_V48_LAMBDA_ZERO")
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
    if check_active_ref is not None and active_indices_v48(tape_blocks, sigma) != check_active_ref:
        raise RuntimeError("BINTAPE_ACTIVE_SET_INVARIANCE_BROKEN")
    return lam_reg[0]


def _mv_eval_root_bintape(mv, f_tabs, node, raw_tape_blocks, height, dec_c=DEC7_C):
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
                st_b = _mv_mul_node_bintape(
                    mv, f_tabs, R, s_step, None, None, raw_tape_blocks, sigma,
                    level_slots, 1, check_active_ref=act, out_in_tape_slots=R_slots,
                )
                if st_b != 0:
                    raise _ChildResidualError("V48_ROOT_CHILD_R_RESIDUAL_NONZERO")
        if r < 3:
            st_b = _mv_mul_node_bintape(
                mv, f_tabs, L, 1, None, None, raw_tape_blocks, sigma,
                level_slots, 1, check_active_ref=act, out_in_tape_slots=L_slots,
            )
            if st_b != 0:
                raise _ChildResidualError("V48_ROOT_CHILD_L_RESIDUAL_NONZERO")
    st_b = _mv_mul_node_bintape(
        mv, f_tabs, L, 3, None, None, raw_tape_blocks, sigma,
        level_slots, 1, check_active_ref=act, out_in_tape_slots=L_slots,
    )
    if st_b != 0:
        raise _ChildResidualError("V48_ROOT_CHILD_WRAP_RESIDUAL_NONZERO")
    if active_indices_v48(raw_tape_blocks, sigma) != act:
        raise RuntimeError("V48_ROOT_BINTAPE_ACTIVE_SET_BROKEN")
    if acc_1 == 0:
        raise _ZeroDenominatorError("V48_ROOT_BINTAPE_LAMBDA_ZERO")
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
    # Theorem 8(1): Self-Contained Lucas+CRT Grolmusz S-MV Family over Z_6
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
        d_a2b1 == 2604126
        and N_a2b1 == 4778297805535254000
        and bf_cubic == 2943308137555883504
        and N_a2b1 > bf_cubic,
        "sec4_m6_grolmusz_a2b1_n250_beats_prime_cubic_bound_exact",
    )

    # ------------------------------------------------------------------
    # Theorem 10: Sparse 4-Term F_7 Decoder & Raw Valid-Domain SL_2(F_7) Core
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
    nc1_corrupt = False
    try:
        _mv_mul_node(mv8, f_tabs, nd_nc, 1, X_nc, Y_nc, _make_cat_pool(d8, 1, 3), 0, u_override=U_corrupt)
        nc1_corrupt = (X_nc != X_nc_exp)
    except _ZeroDenominatorError:
        nc1_corrupt = True
    check(nc1_corrupt, "sec5_v48_negctrl_non_S_inner_product_corrupts_output")

    X_nc2 = [((l + 2) % 6) + 1 for l in range(d8)]
    Y_nc2 = [(l * 3 + 1) % 7 for l in range(d8)]
    nc2_corrupt = False
    try:
        _mv_mul_node(mv8, f_tabs, nd_nc, 1, X_nc2, Y_nc2, _make_cat_pool(d8, 1, 3), 0, dec_c=(1, 1, 3, 0))
        nc2_corrupt = (X_nc2 != X_nc_exp)
    except _ZeroDenominatorError:
        nc2_corrupt = True
    check(nc2_corrupt, "sec5_v48_negctrl_omitted_decoder_term_corrupts_output")

    # raw-register controls (label-dependent zero-X behavior on raw core, raising _ZeroDenominatorError)
    nd_01 = ("int", 1, ("leaf", 0), ("leaf", 1))
    nd_55 = ("int", 1, ("leaf", 55), ("leaf", 1))
    raw_ctrl_ok = True
    # (1) All catalyst registers zero -> raises _ZeroDenominatorError, restored
    p_zero = [([0] * d8, [0] * d8, [0] * d8, [0] * d8)]
    p_zero_s = _snap_cat_pool(p_zero)
    try:
        _mv_mul_node(mv8, f_tabs, nd_01, 1, [1] * d8, [0] * d8, p_zero, 0)
        raw_ctrl_ok = False
    except _ZeroDenominatorError as exc_rz1:
        if "RAW_MUL_LAMBDA_ZERO" not in str(exc_rz1) or p_zero != p_zero_s:
            raw_ctrl_ok = False
    # (2) Only XL[0] == 0 -> raises _ZeroDenominatorError, restored
    p_xl0 = [([0] + [1] * (d8 - 1), [0] * d8, [1] * d8, [0] * d8)]
    p_xl0_s = _snap_cat_pool(p_xl0)
    try:
        _mv_mul_node(mv8, f_tabs, nd_01, 1, [1] * d8, [0] * d8, p_xl0, 0)
        raw_ctrl_ok = False
    except _ZeroDenominatorError as exc_rz2:
        if "RAW_MUL_LAMBDA_ZERO" not in str(exc_rz2) or p_xl0 != p_xl0_s:
            raw_ctrl_ok = False
    # (3) Only XL[1] == 0 -> raises _ZeroDenominatorError on label 0 (u_0[1]=3!=0) YET succeeds (0) on label 55 (u_55[1]=0)
    p_xl1 = [([1, 0] + [1] * (d8 - 2), [0] * d8, [1] * d8, [0] * d8)]
    p_xl1_s = _snap_cat_pool(p_xl1)
    try:
        _mv_mul_node(mv8, f_tabs, nd_01, 1, [1] * d8, [0] * d8, p_xl1, 0)
        raw_ctrl_ok = False
    except _ZeroDenominatorError as exc_rz3:
        if "RAW_MUL_LAMBDA_ZERO" not in str(exc_rz3) or p_xl1 != p_xl1_s:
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
    # (5) Nested height-2 invalid deeper XL[0] == 0 -> raises _ZeroDenominatorError
    p_h2_bad = _make_cat_pool(d8, 2, seed_offset=1)
    p_h2_bad[1][0][0] = 0
    try:
        _mv_eval_root_single_pass(mv8, f_tabs, t_h2_rev, p_h2_bad)
        raw_ctrl_ok = False
    except _ZeroDenominatorError as exc_rz4:
        if "LAMBDA_ZERO" not in str(exc_rz4):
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
    # Theorem 11: Unrestricted Arbitrary Binary Catalytic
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
    """Exact least integer n >= k with C(n, k) >= target_N via binary search (validates k >= 0, target_N >= 1)."""
    if k < 0:
        raise ValueError("BINOM_K_NEGATIVE")
    if target_N < 1:
        raise ValueError("BINOM_TARGET_LT_1")
    if k == 0:
        if target_N == 1:
            return 0
        raise ValueError("BINOM_K0_TARGET_GT_1")
    if target_N == 1:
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
    """Exact global minimum dimension d_6* = min_{(a',b',n'): n' >= w', N_6(a',b',n') >= target_N} d_6(a',b',n')
    with proven tail stopping bound!
    Since N_6 = C(n', w'-1) <= 2^{n'}, any valid n' satisfies n' >= n_min = ilog2_ceil(target_N).
    Also D = max(2^{a'}-1, 3^{b'}-1) satisfies d_6 >= C(n_min, D).
    Once C(n_min, D) >= best_d (with D <= n_min // 2), every larger D (up to n_min // 2) has
    C(n_min, D) >= best_d; and if D > n_min // 2 then w'-1 >= 2*D > n_min so n' >= w' >= 2*D + 1
    implies C(n', D) >= C(2*D + 1, D) which is strictly increasing in D and already >= best_d."""
    if target_N < 1:
        raise ValueError("CROSSOVER_TARGET_LT_1")
    n_lb = ilog2_ceil(target_N)
    best_d = None
    best_params = None

    # First find a sharp upper bound from small balanced (a', b') with admissible n' >= w' = w_m1 + 1
    for a_e in range(1, 6):
        for b_e in range(1, 4):
            w_m1 = (1 << a_e) * int_pow(3, b_e) - 1
            n_req = max(w_m1 + 1, _min_n_for_binom_ge(w_m1, target_N))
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
    pair_rows = []
    for a_e in range(1, a_max):
        for b_e in range(1, b_max):
            d_deg = max((1 << a_e) - 1, int_pow(3, b_e) - 1)
            if d_deg >= d_stop:
                continue
            checked_pairs += 1
            w_m1 = (1 << a_e) * int_pow(3, b_e) - 1
            n_req = max(w_m1 + 1, _min_n_for_binom_ge(w_m1, target_N))
            _, d_cur = grolmusz_m6_dim_and_N(n_req, a_e, b_e)
            pair_rows.append((a_e, b_e, d_deg, w_m1, n_req, d_cur, d_cur.bit_length()))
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
    return best_d, best_params, d_stop, tail_lb_c1, tail_lb_c2, checked_pairs, tie_count, tuple(pair_rows)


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
        if check_active_ref is not None and active_indices_v960(tape_blocks, sigma) != check_active_ref:
            raise RuntimeError("V960_REUSED_ACTIVE_SET_BROKEN")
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
        if check_active_ref is not None and active_indices_v960(tape_blocks, sigma) != check_active_ref:
            raise RuntimeError("V960_ACTIVE_SET_INVARIANCE_BROKEN")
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
                    st_30 = _mv30_mul_node_bintape(
                        mv, f_tabs, R, s_step, None, tape_blocks, sigma,
                        level_slots, depth + 1, dec_c=dec_c, u_override=u_override,
                        stats=stats, check_active_ref=check_active_ref,
                        out_in_tape_slots=R_slots,
                    )
                    if st_30 != 0:
                        raise _ChildResidualError("V960_BINTAPE_CHILD_R_RESIDUAL_NONZERO")
            if r < 7:
                st_30 = _mv30_mul_node_bintape(
                    mv, f_tabs, L, 1, None, tape_blocks, sigma,
                    level_slots, depth + 1, dec_c=dec_c, u_override=u_override,
                    stats=stats, check_active_ref=check_active_ref,
                    out_in_tape_slots=L_slots,
                )
                if st_30 != 0:
                    raise _ChildResidualError("V960_BINTAPE_CHILD_L_RESIDUAL_NONZERO")
        # Wraparound L by -7 == 23 mod 30 (R is already at s = 0 because r=7 is odd!)
        st_30 = _mv30_mul_node_bintape(
            mv, f_tabs, L, 23, None, tape_blocks, sigma,
            level_slots, depth + 1, dec_c=dec_c, u_override=u_override,
            stats=stats, check_active_ref=check_active_ref,
            out_in_tape_slots=L_slots,
        )
        if st_30 != 0:
            raise _ChildResidualError("V960_BINTAPE_CHILD_WRAP_RESIDUAL_NONZERO")

    lam_reg = [0]

    def _act_lam(r, s):
        eL = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, L_slots, u_override)
        eR = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, R_slots, u_override)
        phi1 = ((sum(eL) % 31) * (sum(eR) % 31)) % 31
        lam_reg[0] = (lam_reg[0] + dec_c[r] * dec_c[s] * phi1) % 31

    _snake_pass(_act_lam)
    if lam_reg[0] == 0:
        raise _ZeroDenominatorError("V960_BINTAPE_LAMBDA_ZERO")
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
    if check_active_ref is not None and active_indices_v960(tape_blocks, sigma) != check_active_ref:
        raise RuntimeError("V960_ACTIVE_SET_INVARIANCE_BROKEN")
    return lam_reg[0]


def _mv30_eval_root_bintape_h1(mv, f_tabs, node, raw_tape_blocks, dec_c=DEC31_C):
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
            c = (dec_c[r] * dec_c[s]) % 31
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
                st_30 = _mv30_mul_node_bintape(
                    mv, f_tabs, R, s_step, None, raw_tape_blocks, sigma,
                    level_slots, 1, check_active_ref=act, out_in_tape_slots=R_slots,
                )
                if st_30 != 0:
                    raise _ChildResidualError("V960_ROOT_CHILD_R_RESIDUAL_NONZERO")
        if r < 7:
            st_30 = _mv30_mul_node_bintape(
                mv, f_tabs, L, 1, None, raw_tape_blocks, sigma,
                level_slots, 1, check_active_ref=act, out_in_tape_slots=L_slots,
            )
            if st_30 != 0:
                raise _ChildResidualError("V960_ROOT_CHILD_L_RESIDUAL_NONZERO")
    st_30 = _mv30_mul_node_bintape(
        mv, f_tabs, L, 23, None, raw_tape_blocks, sigma,
        level_slots, 1, check_active_ref=act, out_in_tape_slots=L_slots,
    )
    if st_30 != 0:
        raise _ChildResidualError("V960_ROOT_CHILD_WRAP_RESIDUAL_NONZERO")
    if active_indices_v960(raw_tape_blocks, sigma) != act:
        raise RuntimeError("V960_ROOT_BINTAPE_ACTIVE_SET_BROKEN")
    if acc_1 == 0:
        raise _ZeroDenominatorError("V960_ROOT_BINTAPE_LAMBDA_ZERO")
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
    # 1. Theorem 8: 3-Prime m = 30 CRT + Lucas Grolmusz Polynomial & S_30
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

    # Exact Global Crossover Proof (Theorem 9): at (a=3, b=2, c=1), n=720:
    # (i) Cardinality comparison: N_30 (715 bits) beats degree-7 Babai-Frankl C(d_30+7, 7) (412 bits) by 303 bits;
    # (ii) Dimension comparison: d_30 (61 bits) strictly beats the unique global minimum (tie_count == 1) over the
    #      specified positive-exponent binomial 2-prime m=6 Grolmusz family (104 bits) by 43 bits (ratio 7,794,015,631,783).
    N_x, d_x = grolmusz_m30_dim_and_N(720, 3, 2, 1)
    bf7_x = binom_int(d_x + 7, 7)
    d6_opt, d6_params, d6_stop, d6_tail1, d6_tail2, d6_checked, d6_ties, d6_rows = (
        prove_exact_m6_global_min_dim_for_N(N_x)
    )
    want_8pairs = (
        (1, 1, 2, 5, 28743476061982458201546753327576798572379775, 288),
        (1, 2, 8, 17, 32776588412982, 344),
        (2, 1, 3, 11, 180251618828500190686, 200),
        (2, 2, 8, 35, 19598451, 179),
        (3, 1, 7, 23, 21456833736, 228),
        (3, 2, 8, 71, 29331, 104),
        (4, 1, 15, 47, 696827, 251),
        (4, 2, 15, 143, 1795, 122),
    )
    got_8pairs = tuple((a_e, b_e, dd, wm1, nr, db) for (a_e, b_e, dd, wm1, nr, _, db) in d6_rows)
    check(
        N_x > bf7_x
        and N_x.bit_length() == 715
        and d_x == 1741955300791568011 and d_x.bit_length() == 61
        and bf7_x.bit_length() == 412
        and (N_x.bit_length() - bf7_x.bit_length()) == 303
        and d6_tail1 > d6_opt and d6_tail1.bit_length() == 108
        and d6_tail2 > d6_opt and d6_tail2.bit_length() == 712
        and d6_opt == 13576826844238082181137388943651 and d6_opt.bit_length() == 104
        and (d6_opt.bit_length() - d_x.bit_length()) == 43
        and (d6_opt // d_x) == 7794015631783
        and d6_params == (3, 2, 29331)
        and d6_stop == 16
        and d6_checked == 8
        and d6_ties == 1
        and got_8pairs == want_8pairs,
        "sec4_m30_exact_global_crossover_m30_pinned_vs_bf7_and_specified_m6_family_unique",
    )

    # Exact floor-based balanced 3-prime Grolmusz family matching Theorem 8(2)!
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
    # 2. Theorems 10 & 11: Exact 8-Term Sparse F_31 Decoder & V_960 Binary Tape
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
    corrupt_child_lam=False,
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
        if check_active_ref is not None and active_indices_v48(tape_blocks, sigma) != check_active_ref:
            raise RuntimeError("V48_REUSED_ACTIVE_SET_BROKEN")
        return 0
    d = mv["d"]
    N = mv["N"]
    V_mat = mv["V_mat"]
    dec_x = V48_DEC_X
    dec_y = V48_DEC_Y

    def _get_pair(idx, l):
        v = tape_blocks[reg_slots[idx][l]] ^ sigma
        return dec_x[v], dec_y[v]

    def _set_pair(idx, l, x, y):
        tape_blocks[reg_slots[idx][l]] = (7 * x + y - 1) ^ sigma

    if node[0] == "leaf":
        vx = V_mat[node[1]]
        out_sl = reg_slots[idx_out]
        for l in range(d):
            vl = vx[l]
            if vl:
                gp = GAMMA7_POW[(alpha * vl) % 6]
                gm = GAMMA7_POW[((-alpha) * vl) % 6]
                st_l = out_sl[l]
                v = tape_blocks[st_l] ^ sigma
                tape_blocks[st_l] = (7 * ((dec_x[v] * gp) % 7) + ((dec_y[v] * gm) % 7) - 1) ^ sigma
        if check_active_ref is not None and active_indices_v48(tape_blocks, sigma) != check_active_ref:
            raise RuntimeError("V48_REUSED_ACTIVE_SET_BROKEN")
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
                        corrupt_child_lam=corrupt_child_lam,
                    )
                    if st != 0:
                        raise _ChildResidualError("V48_3REG_CHILD_R_RESIDUAL_NONZERO")
            if r < 3:
                st = _mv6_mul_node_reused_3reg(
                    mv, f_tabs, L, 1, reg_slots, idx_a, idx_out, idx_b,
                    tape_blocks, sigma, stats=stats,
                    check_active_ref=check_active_ref, raw_core_mode=raw_core_mode,
                    corrupt_child_lam=corrupt_child_lam,
                )
                if st != 0:
                    raise _ChildResidualError("V48_3REG_CHILD_L_RESIDUAL_NONZERO")
        st_w = _mv6_mul_node_reused_3reg(
            mv, f_tabs, L, 3, reg_slots, idx_a, idx_out, idx_b,
            tape_blocks, sigma, stats=stats,
            check_active_ref=check_active_ref, raw_core_mode=raw_core_mode,
            corrupt_child_lam=corrupt_child_lam,
        )
        if st_w != 0:
            raise _ChildResidualError("V48_3REG_CHILD_WRAP_RESIDUAL_NONZERO")
        return 0

    lam_reg = [0]

    def _act_lam(r, s):
        eL = _f7_eval_exp_slots(mv, tape_blocks, sigma, reg_slots[idx_a], raw_core_mode)
        eR = _f7_eval_exp_slots(mv, tape_blocks, sigma, reg_slots[idx_b], raw_core_mode)
        phi1 = ((sum(eL) % 7) * (sum(eR) % 7)) % 7
        lam_reg[0] = (lam_reg[0] + DEC7_C[r] * DEC7_C[s] * phi1) % 7

    _snake_pass(_act_lam)
    if lam_reg[0] == 0:
        if stats is not None:
            stats["lam_zero_hits"] = stats.get("lam_zero_hits", 0) + 1
        raise _ZeroDenominatorError("V48_3REG_LAMBDA_ZERO")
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

    _apply_shear(True, 1, 1)
    _apply_shear(False, 6, 5)
    _apply_shear(True, 1, 1)
    for l in range(d):
        x, y = _get_pair(idx_out, l)
        _set_pair(idx_out, l, y, (-x) % 7)

    def _act_unlam(r, s):
        eL = _f7_eval_exp_slots(mv, tape_blocks, sigma, reg_slots[idx_a], raw_core_mode)
        eR = _f7_eval_exp_slots(mv, tape_blocks, sigma, reg_slots[idx_b], raw_core_mode)
        phi1 = ((sum(eL) % 7) * (sum(eR) % 7)) % 7
        lam_reg[0] = (lam_reg[0] - DEC7_C[r] * DEC7_C[s] * phi1) % 7

    if not corrupt_child_lam:
        _snake_pass(_act_unlam)
    if check_active_ref is not None and active_indices_v48(tape_blocks, sigma) != check_active_ref:
        raise RuntimeError("V48_REUSED_ACTIVE_SET_BROKEN")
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
        if check_active_ref is not None and active_indices_v960(tape_blocks, sigma) != check_active_ref:
            raise RuntimeError("V960_REUSED_ACTIVE_SET_BROKEN")
        return 0
    d = mv["d"]
    N = mv["N"]
    V_mat = mv["V_mat"]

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
        if check_active_ref is not None and active_indices_v960(tape_blocks, sigma) != check_active_ref:
            raise RuntimeError("V960_REUSED_ACTIVE_SET_BROKEN")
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
                    st_30 = _mv30_mul_node_reused_3reg(
                        mv, f_tabs, R, s_step, reg_slots, idx_b, idx_out, idx_a,
                        tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                    )
                    if st_30 != 0:
                        raise _ChildResidualError("V960_3REG_CHILD_R_RESIDUAL_NONZERO")
            if r < 7:
                st_30 = _mv30_mul_node_reused_3reg(
                    mv, f_tabs, L, 1, reg_slots, idx_a, idx_out, idx_b,
                    tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                )
                if st_30 != 0:
                    raise _ChildResidualError("V960_3REG_CHILD_L_RESIDUAL_NONZERO")
        st_30 = _mv30_mul_node_reused_3reg(
            mv, f_tabs, L, 23, reg_slots, idx_a, idx_out, idx_b,
            tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
        )
        if st_30 != 0:
            raise _ChildResidualError("V960_3REG_CHILD_WRAP_RESIDUAL_NONZERO")

    lam_reg = [0]

    def _act_lam(r, s):
        eL = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, reg_slots[idx_a])
        eR = _f31_eval_exp_from_slots(mv, tape_blocks, sigma, reg_slots[idx_b])
        phi1 = ((sum(eL) % 31) * (sum(eR) % 31)) % 31
        lam_reg[0] = (lam_reg[0] + DEC31_C[r] * DEC31_C[s] * phi1) % 31

    _snake_pass(_act_lam)
    if lam_reg[0] == 0:
        raise _ZeroDenominatorError("V960_3REG_LAMBDA_ZERO")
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
    if check_active_ref is not None and active_indices_v960(tape_blocks, sigma) != check_active_ref:
        raise RuntimeError("V960_REUSED_ACTIVE_SET_BROKEN")
    return lam_reg[0]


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
        if check_active_ref is not None and active_indices_v48(tape_blocks, sigma) != check_active_ref:
            raise RuntimeError("V48_ROOT_REV_ACTIVE_SET_BROKEN")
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
                        raise _ChildResidualError("V48_ROOT_REV_CHILD_R_RESIDUAL_NONZERO")
            if r < 3:
                st = _mv6_mul_node_reused_3reg(
                    mv, f_tabs, L, 1, reg_slots, 1, 0, 2,
                    tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                )
                if st != 0:
                    raise _ChildResidualError("V48_ROOT_REV_CHILD_L_RESIDUAL_NONZERO")
        st = _mv6_mul_node_reused_3reg(
            mv, f_tabs, L, 3, reg_slots, 1, 0, 2,
            tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
        )
        if st != 0:
            raise _ChildResidualError("V48_ROOT_REV_CHILD_WRAP_RESIDUAL_NONZERO")

    # Stage 1: Forward accumulation
    _root_snake_pass(1)
    if acc_1[0] == 0:
        raise _ZeroDenominatorError("V48_ROOT_REV_LAMBDA_ZERO")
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
    if check_active_ref is not None and active_indices_v48(tape_blocks, sigma) != check_active_ref:
        raise RuntimeError("V48_ROOT_REV_ACTIVE_SET_BROKEN")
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
        if check_active_ref is not None and active_indices_v960(tape_blocks, sigma) != check_active_ref:
            raise RuntimeError("V960_ROOT_REV_ACTIVE_SET_BROKEN")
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
                        raise _ChildResidualError("V960_ROOT_REV_CHILD_R_RESIDUAL_NONZERO")
            if r < 7:
                st = _mv30_mul_node_reused_3reg(
                    mv, f_tabs, L, 1, reg_slots, 1, 0, 2,
                    tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                )
                if st != 0:
                    raise _ChildResidualError("V960_ROOT_REV_CHILD_L_RESIDUAL_NONZERO")
        st = _mv30_mul_node_reused_3reg(
            mv, f_tabs, L, 23, reg_slots, 1, 0, 2,
            tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
        )
        if st != 0:
            raise _ChildResidualError("V960_ROOT_REV_CHILD_WRAP_RESIDUAL_NONZERO")

    _root_snake_pass(1)
    if acc_1[0] == 0:
        raise _ZeroDenominatorError("V960_ROOT_REV_LAMBDA_ZERO")
    lam_inv = INV31[acc_1[0]]
    x_root = 0
    place = 1
    for kd in range(n_dig):
        x_root += ((acc_digs[kd] * lam_inv) % 31) * place
        place *= 31
    out_reg_box[0] ^= x_root
    _root_snake_pass(30)
    if check_active_ref is not None and active_indices_v960(tape_blocks, sigma) != check_active_ref:
        raise RuntimeError("V960_ROOT_REV_ACTIVE_SET_BROKEN")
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
        # P_6(1) == 1 (note P_6(3^5) == 1 also occurs mod 7; full codeword check X_reg == gamma^{v_z} below filters non-codewords)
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
    """Execute the coherent unitary V_48 QCSPACE checks (Theorem 13) with non-circular
    actual-snapshot reduced density matrices, independent fixed-catalyst propagation,
    full active-set checkpoints, and explicit mutation controls."""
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
    check(bij_ok, "sec5_thm13_elementary_sl2_f7_gates_exact_bijections_294")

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
    check(inj_ok, "sec5_thm13_injective_output_encoding_and_register_decoder_56")

    # 3. Live 16-branch coherent Q(zeta_8) execution on valid-domain raw core WITH GENUINE
    #    output-register phase oracle O_h(X_r, Y_r) + broken-identity negative control
    in_pairs = ((13, 41), (7, 52), (2, 19), (44, 5))
    # Independent classical expected targets
    indep_f_vals = tuple(_mv_true_eval(("int", 1, ("leaf", lx), ("leaf", rx)), N8) for lx, rx in in_pairs)
    indep_parities = tuple(v & 1 for v in indep_f_vals)
    check(sum(indep_parities) in (1, 2, 3), "sec5_thm13_superposed_inputs_nontrivial_phase_oracle")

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
    cat_branches_frozen = tuple(_freeze_cat_pool(cb) for cb in cat_branches)
    X0_clean = (1,) * d8
    Y0_clean = (0,) * d8

    lam_observed = [[0] * 4 for _ in range(4)]
    mid_branch_map = {}
    after_kickback_states = {}
    bad_identity_states = {}
    all_anc_zero_mid = True
    for ix, (lx, rx) in enumerate(in_pairs):
        nd = ("int", 1, ("leaf", lx), ("leaf", rx))
        for ic in range(4):
            amp = qo_mul(alpha_sv[ix], beta_sv[ic])
            pool = _snap_cat_pool(cat_branches[ic])
            X_r, Y_r = list(X0_clean), list(Y0_clean)
            lam_log = []
            lam_rem = _mv_mul_node(mv8, f_tabs, nd, 1, X_r, Y_r, pool, 0, record_lam=lam_log)
            lam_observed[ix][ic] = lam_log[0]
            cat_snap_mid = _freeze_cat_pool(pool)
            if lam_rem != 0:
                all_anc_zero_mid = False
            wk_mid = (ix, tuple(X_r), tuple(Y_r), lam_rem)
            mid_branch_map[(wk_mid, cat_snap_mid)] = qo_add(
                mid_branch_map.get((wk_mid, cat_snap_mid), QO_ZERO), amp
            )

            # GENUINE output-register Boolean oracle reading ONLY (X_r, Y_r)
            ph_bit = _mv_decode_parity_from_output_reg(mv8, X_r, Y_r)
            amp_ph = qo_neg(amp) if ph_bit else amp
            lam_rem2 = _mv_mul_node(mv8, f_tabs, nd, 5, X_r, Y_r, pool, 0)
            cat_snap_fin = _freeze_cat_pool(pool)
            key_fin = (
                ix,
                1 if (tuple(X_r) == X0_clean and tuple(Y_r) == Y0_clean) else 0,
                cat_snap_fin,
                lam_rem2,
            )
            after_kickback_states[key_fin] = qo_add(after_kickback_states.get(key_fin, QO_ZERO), amp_ph)

            # Broken identity negative control: U_bad = I leaves (X0_clean, Y0_clean) unchanged!
            bad_ph_bit = _mv_decode_parity_from_output_reg(mv8, X0_clean, Y0_clean)
            amp_bad = qo_neg(amp) if bad_ph_bit else amp
            bad_identity_states[(ix, 1, cat_branches_frozen[ic], 0)] = qo_add(
                bad_identity_states.get((ix, 1, cat_branches_frozen[ic], 0), QO_ZERO), amp_bad
            )
    record_inner_witness(16 * 2)

    distinct_lams = len({lam_observed[ix][ic] for ix in range(4) for ic in range(4)})
    check(distinct_lams == 6, "sec5_thm13_exact_all_6_distinct_lambdas_exercised")

    # Catalyst reduced density matrix built strictly from ACTUAL final frozen catalyst snapshots!
    mid_norm2 = QO_ZERO
    for amp in mid_branch_map.values():
        mid_norm2 = qo_add(mid_norm2, qo_abs2(amp))
    rho_cat_mid, n_mid_cats, mid_all_init = _reduced_cat_dm_from_actual_snapshots(mid_branch_map, cat_branches_frozen)
    beta_mid_pad = beta_sv + (QO_ZERO,) * (n_mid_cats - len(beta_sv))
    check(
        all_anc_zero_mid and mid_all_init and n_mid_cats == 4 and mid_norm2 == QO_ONE
        and dm_pure_fidelity_qo(rho_cat_mid, beta_mid_pad) == QO_ONE
        and dm_purity_qo(rho_cat_mid) == QO_ONE,
        "sec5_thm13_16branch_coherent_umv_exact_unitarity_and_catalyst_fidelity_1",
    )

    # Compare genuine output-register kickback against INDEPENDENT classical target + verify broken identity fails!
    target_alpha = tuple(qo_neg(alpha_sv[ix]) if indep_parities[ix] else alpha_sv[ix] for ix in range(4))
    kickback_exact = all(
        after_kickback_states.get((ix, 1, cat_branches_frozen[ic], 0), QO_ZERO) == qo_mul(target_alpha[ix], beta_sv[ic])
        for ix in range(4) for ic in range(4)
    ) and len(after_kickback_states) == 16
    bad_id_caught = any(
        bad_identity_states.get((ix, 1, cat_branches_frozen[ic], 0), QO_ZERO) != qo_mul(target_alpha[ix], beta_sv[ic])
        for ix in range(4) for ic in range(4)
    )
    check(
        kickback_exact and bad_id_caught,
        "sec5_thm13_genuine_output_reg_kickback_exact_and_broken_identity_caught",
    )

    # 4. Live Omitted-Pass-0^{-1} Negative Control: exact F == 1/2, purity == 55/128
    #    Built strictly from ACTUAL final frozen catalyst snapshots (NOT assumed index ic)!
    leak_branch_map = {}
    for ix, (lx, rx) in enumerate(in_pairs):
        nd = ("int", 1, ("leaf", lx), ("leaf", rx))
        for ic in range(4):
            amp = qo_mul(alpha_sv[ix], beta_sv[ic])
            pool = _snap_cat_pool(cat_branches[ic])
            X_r, Y_r = list(X0_clean), list(Y0_clean)
            lam_leaked = _mv_mul_node(mv8, f_tabs, nd, 1, X_r, Y_r, pool, 0, skip_uncompute_lam=True)
            cat_snap_leak = _freeze_cat_pool(pool)
            wk_leak = (ix, tuple(X_r), tuple(Y_r), lam_leaked)
            leak_branch_map[(wk_leak, cat_snap_leak)] = qo_add(
                leak_branch_map.get((wk_leak, cat_snap_leak), QO_ZERO), amp
            )
    record_inner_witness(16)
    rho_cat_leak, n_leak_cats, leak_all_init = _reduced_cat_dm_from_actual_snapshots(leak_branch_map, cat_branches_frozen)
    beta_leak_pad = beta_sv + (QO_ZERO,) * (n_leak_cats - len(beta_sv))
    fid_cat_leak = dm_pure_fidelity_qo(rho_cat_leak, beta_leak_pad)
    pur_cat_leak = dm_purity_qo(rho_cat_leak)
    check(
        leak_all_init and n_leak_cats == 4
        and fid_cat_leak == (FHALF, F0, F0, F0) and pur_cat_leak == (Fraction(55, 128), F0, F0, F0),
        "sec5_thm13_negctrl_leaked_lambda_actual_snapshot_fid_half_purity_55_128",
    )

    # Independent fixed-catalyst control: ACTUALLY execute the incomplete circuit (skip_uncompute_lam=True)
    # on fixed initial catalyst cat_branches[0] across all 4 superposed inputs, reconstructing rho_fixed_c0
    # strictly from actual final frozen catalyst snapshots!
    fixed_c0_branch_map = {}
    fixed_c0_lams = set()
    for ix, (lx, rx) in enumerate(in_pairs):
        nd = ("int", 1, ("leaf", lx), ("leaf", rx))
        pool = _snap_cat_pool(cat_branches[0])
        X_r, Y_r = list(X0_clean), list(Y0_clean)
        lam_leaked_0 = _mv_mul_node(mv8, f_tabs, nd, 1, X_r, Y_r, pool, 0, skip_uncompute_lam=True)
        fixed_c0_lams.add(lam_leaked_0)
        cat_snap_0 = _freeze_cat_pool(pool)
        wk_0 = (ix, tuple(X_r), tuple(Y_r), lam_leaked_0)
        fixed_c0_branch_map[(wk_0, cat_snap_0)] = qo_add(
            fixed_c0_branch_map.get((wk_0, cat_snap_0), QO_ZERO), alpha_sv[ix]
        )
    record_inner_witness(4)
    rho_fixed_c0, n_fc0_cats, fc0_all_init = _reduced_cat_dm_from_actual_snapshots(
        fixed_c0_branch_map, (cat_branches_frozen[0],)
    )
    beta_fc0_pad = (QO_ONE,) + (QO_ZERO,) * (n_fc0_cats - 1)
    check(
        fc0_all_init and n_fc0_cats == 1 and len(fixed_c0_lams) == 3
        and rho_fixed_c0 == [[QO_ONE]]
        and dm_purity_qo(rho_fixed_c0) == QO_ONE
        and dm_pure_fidelity_qo(rho_fixed_c0, beta_fc0_pad) == QO_ONE,
        "sec5_thm13_fixed_catalyst_control_live_circuit_actual_snapshot_purity_1",
    )

    # 5. Live 16-branch Coherent Superposition on UNRESTRICTED Binary Catalytic Tapes
    #    4 inputs x 4 unrestricted binary tapes exercising ALL 4 DISTINCT canonical masks
    #    sigma* = (0, 16, 32, 48), with runtime check_active_ref enabled AND actual final tape snapshots!
    R_h1 = 2 * d8
    K_h1 = ceil_div_int(4 * R_h1, 3)
    bin_cat_branches = (
        tuple([0] * K_h1),
        tuple([63] * K_h1),
        tuple([32] * 35 + [48] * 40 + [16] * (K_h1 - 75)),
        tuple([16, 32, 48] * (K_h1 // 3)),
    )
    bin_sigmas = tuple(find_xor_mask_v48(b_t, R_h1) for b_t in bin_cat_branches)
    bin_branch_map = {}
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
            lam_r = _mv_mul_node_bintape(mv8, f_tabs, nd, 1, X_r, Y_r, buf, sig, lvl, 0, check_active_ref=act)
            cat_mid_b = tuple(buf)
            sig_uncomp = sig ^ find_xor_mask_v48(buf, R_h1)
            if lam_r != 0 or sig_uncomp != 0 or cat_mid_b != bin_cat_branches[ic]:
                bin_anc_all_zero = False
            wk_b = (ix, tuple(X_r), tuple(Y_r), lam_r, sig_uncomp)
            bin_branch_map[(wk_b, cat_mid_b)] = qo_add(bin_branch_map.get((wk_b, cat_mid_b), QO_ZERO), amp)

            # Genuine output-register phase oracle + reverse uncompute on unrestricted binary tape!
            ph_b = _mv_decode_parity_from_output_reg(mv8, X_r, Y_r)
            amp_p = qo_neg(amp) if ph_b else amp
            sig2 = find_xor_mask_v48(buf, R_h1)
            act2 = active_indices_v48(buf, sig2)
            lvl2 = [(act2[:d8], act2[d8 : 2 * d8])]
            lam_r2 = _mv_mul_node_bintape(mv8, f_tabs, nd, 5, X_r, Y_r, buf, sig2, lvl2, 0, check_active_ref=act2)
            cat_fin_b = tuple(buf)
            sig_uncomp2 = sig2 ^ find_xor_mask_v48(buf, R_h1)
            k_fin = (
                ix,
                1 if (tuple(X_r) == X0_clean and tuple(Y_r) == Y0_clean) else 0,
                cat_fin_b,
                lam_r2,
                sig_uncomp2,
            )
            bin_kickback[k_fin] = qo_add(bin_kickback.get(k_fin, QO_ZERO), amp_p)
    record_inner_witness(16 * 2)
    rho_bin_cat, n_bin_cats, bin_all_init = _reduced_cat_dm_from_actual_snapshots(bin_branch_map, bin_cat_branches)
    beta_bin_pad = beta_sv + (QO_ZERO,) * (n_bin_cats - len(beta_sv))
    bin_kb_exact = all(
        bin_kickback.get((ix, 1, bin_cat_branches[ic], 0, 0), QO_ZERO) == qo_mul(target_alpha[ix], beta_sv[ic])
        for ix in range(4) for ic in range(4)
    ) and len(bin_kickback) == 16
    check(
        bin_anc_all_zero and bin_all_init and n_bin_cats == 4 and bin_sigmas == (0, 16, 32, 48)
        and dm_pure_fidelity_qo(rho_bin_cat, beta_bin_pad) == QO_ONE
        and dm_purity_qo(rho_bin_cat) == QO_ONE
        and bin_kb_exact,
        "sec5_thm13_16branch_unrestricted_binary_tape_all_4_masks_coherent_fid1",
    )

    # 6. Live 4-Branch Height-2 Coherent QCSPACE Lifts:
    #    (a) Raw field-register core (_mv_mul_node) on mv8 (N=56, d=37) with actual snapshots;
    #    (b) Level-allocated unrestricted binary-tape (_mv_mul_node_bintape) on mv8 (N=56, d=37, 1,188-bit V_48 tapes)
    #        with check_active_ref enabled AND actual final tape snapshots!
    h2_in = (
        ("int", 1, ("int", 2, ("leaf", 13), ("leaf", 41)), ("int", 3, ("leaf", 7), ("leaf", 52))),
        ("int", 1, ("int", 2, ("leaf", 0), ("leaf", 55)), ("int", 3, ("leaf", 28), ("leaf", 14))),
    )
    h2_wants = tuple(_mv_true_eval(nd2, N8) for nd2 in h2_in)
    h2_cats = (_make_cat_pool(d8, 2, seed_offset=2), _make_cat_pool(d8, 2, seed_offset=29))
    h2_cats_frozen = tuple(_freeze_cat_pool(cb) for cb in h2_cats)
    h2_beta = (QO_INV_SQRT2, qo_mul(QO_OMEGA, QO_INV_SQRT2))
    h2_branch_map = {}
    h2_branch_targets_ok = True
    for ix, nd2 in enumerate(h2_in):
        want_z = h2_wants[ix]
        X_want = tuple(GAMMA7_POW[mv8["V_mat"][want_z][l]] for l in range(d8))
        for ic in range(2):
            amp = qo_mul(QO_INV_SQRT2, h2_beta[ic])
            pool = _snap_cat_pool(h2_cats[ic])
            X_r, Y_r = list(X0_clean), list(Y0_clean)
            lam_r = _mv_mul_node(mv8, f_tabs, nd2, 1, X_r, Y_r, pool, 0)
            cat_snap_h2 = _freeze_cat_pool(pool)
            if (
                lam_r != 0 or cat_snap_h2 != h2_cats_frozen[ic]
                or tuple(X_r) != X_want or tuple(Y_r) != Y0_clean
                or _mv_decode_parity_from_output_reg(mv8, X_r, Y_r) != (want_z & 1)
            ):
                h2_branch_targets_ok = False
            wk_h2 = (ix, tuple(X_r), tuple(Y_r), lam_r)
            h2_branch_map[(wk_h2, cat_snap_h2)] = qo_add(h2_branch_map.get((wk_h2, cat_snap_h2), QO_ZERO), amp)
    record_inner_witness(4)
    rho_h2_cat, n_h2_cats, h2_all_init = _reduced_cat_dm_from_actual_snapshots(h2_branch_map, h2_cats_frozen)
    h2_beta_pad = h2_beta + (QO_ZERO,) * (n_h2_cats - len(h2_beta))
    check(
        h2_branch_targets_ok and h2_all_init and n_h2_cats == 2
        and dm_pure_fidelity_qo(rho_h2_cat, h2_beta_pad) == QO_ONE
        and dm_purity_qo(rho_h2_cat) == QO_ONE,
        "sec5_thm13_height2_4branch_raw_core_nested_coherent_and_branchwise_targets_exact",
    )

    # (b) Genuine 4-branch level-allocated unrestricted binary-tape coherent H2 lift on V_48 (1,188-bit tapes)!
    R_h2_bin = 4 * d8  # 148 virtual pairs across 2 tree levels
    K_h2_bin = ceil_div_int(4 * R_h2_bin, 3)  # 198 raw 6-bit blocks = 1,188 bits
    h2_bin_tapes = (tuple([0] * K_h2_bin), tuple([63] * K_h2_bin))
    h2_bin_sigs = tuple(find_xor_mask_v48(tp, R_h2_bin) for tp in h2_bin_tapes)
    h2_bin_map = {}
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
            lam_r = _mv_mul_node_bintape(mv8, f_tabs, tr, 1, X_r, Y_r, buf, sig, lvl_sl, 0, check_active_ref=act)
            cat_snap_h2b = tuple(buf)
            sig_un = sig ^ find_xor_mask_v48(buf, R_h2_bin)
            if (
                lam_r != 0 or sig_un != 0 or cat_snap_h2b != h2_bin_tapes[ic]
                or tuple(X_r) != X_want or tuple(Y_r) != Y0_clean
                or _mv_decode_parity_from_output_reg(mv8, X_r, Y_r) != (want_z & 1)
            ):
                h2_bin_ok = False
            wk_h2b = (ix, tuple(X_r), tuple(Y_r), lam_r, sig_un)
            h2_bin_map[(wk_h2b, cat_snap_h2b)] = qo_add(h2_bin_map.get((wk_h2b, cat_snap_h2b), QO_ZERO), amp)
    record_inner_witness(4)
    rho_h2_bin, n_h2b_cats, h2b_all_init = _reduced_cat_dm_from_actual_snapshots(h2_bin_map, h2_bin_tapes)
    h2b_beta_pad = h2_beta + (QO_ZERO,) * (n_h2b_cats - len(h2_beta))
    check(
        h2_bin_ok and h2b_all_init and n_h2b_cats == 2 and h2_bin_sigs == (0, 16)
        and dm_pure_fidelity_qo(rho_h2_bin, h2b_beta_pad) == QO_ONE
        and dm_purity_qo(rho_h2_bin) == QO_ONE,
        "sec5_thm13_height2_4branch_bintape_v48_level_allocated_coherent_fid1",
    )

    # 7. Finding #8 Mutation Controls:
    #    (a) Corrupting a final catalyst snapshot MUST be caught by _reduced_cat_dm_from_actual_snapshots!
    #    (b) Zero-denominator acc_1 == 0 in _mv_eval_root_bintape & _mv30_eval_root_bintape_h1 MUST fail closed!
    mut_map = {}
    mut_done = False
    for (wk, ck), amp in mid_branch_map.items():
        if not mut_done:
            # Corrupt first entry of the frozen catalyst snapshot
            bad_ck = ((ck[0][0][0] ^ 1,) + ck[0][0][1:], ck[0][1], ck[0][2], ck[0][3])
            mut_map[(wk, (bad_ck,) + ck[1:])] = amp
            mut_done = True
        else:
            mut_map[(wk, ck)] = amp
    rho_mut, n_mut_cats, mut_in_init = _reduced_cat_dm_from_actual_snapshots(mut_map, cat_branches_frozen)
    beta_mut_pad = beta_sv + (QO_ZERO,) * (n_mut_cats - len(beta_sv))
    fid_mut = dm_pure_fidelity_qo(rho_mut, beta_mut_pad)
    snap_mut_caught = (not mut_in_init) and (n_mut_cats == 5) and (qo_real_cmp(fid_mut, QO_ONE) < 0)

    zden_v48_caught = False
    try:
        _mv_eval_root_bintape(mv8, f_tabs, ("int", 1, ("leaf", 13), ("leaf", 41)), list(bin_cat_branches[0]), 1, dec_c=(0, 0, 0, 0))
    except _ZeroDenominatorError as exc_v48:
        zden_v48_caught = ("V48_ROOT_BINTAPE_LAMBDA_ZERO" in str(exc_v48))
    mv30_zden = build_crt_sum_m30_mv(use_full_72=False)
    ft30_zden = {1: _mv30_build_ftab(1, 30)}
    zden_v960_caught = False
    try:
        _mv30_eval_root_bintape_h1(mv30_zden, ft30_zden, ("int", 1, ("leaf", 5), ("leaf", 23)), [0] * 22, dec_c=(0,) * 8)
    except _ZeroDenominatorError as exc_v960:
        zden_v960_caught = ("V960_ROOT_BINTAPE_LAMBDA_ZERO" in str(exc_v960))
    check(
        snap_mut_caught and zden_v48_caught and zden_v960_caught,
        "sec5_thm13_mutation_controls_corrupted_snapshot_and_zero_denom_rejected",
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
    # 1. Theorem 12: HPR-Style 3-Register Reuse on Equivariant V_48 (h = 1, 2, 3)
    #    with post-shear & root-step active-set checkpoints across ALL positive Module 5 binary-tape runs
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
    # (pinned exact counts: raw raises _ZeroDenominatorError after 2,610 calls, 501 zero-X, 1 zero-lam; V_48 returns 0 after 6,481 calls, 1,281 zero-X, 0 zero-lam)
    buf_raw = [phi_v48_enc(1, 0)] * 15 + [0] * (K_3reg - 15)
    sig_raw = 0
    act_raw = active_indices_v48(buf_raw, sig_raw)
    reg_raw = (act_raw[:5], act_raw[5:10], act_raw[10:15])
    st_raw = {"calls": 0}
    raw_lam_zero_caught = False
    try:
        _mv6_mul_node_reused_3reg(
            mv12, f_tabs12, t_h2_bal, 1, reg_raw, 0, 1, 2,
            list(buf_raw), sig_raw, stats=st_raw, raw_core_mode=True,
        )
    except _ZeroDenominatorError as exc_raw:
        raw_lam_zero_caught = ("V48_3REG_LAMBDA_ZERO" in str(exc_raw))
    buf_v48_same = list(buf_raw)
    st_v48_same = {"calls": 0}
    res_v48_same = _mv6_mul_node_reused_3reg(
        mv12, f_tabs12, t_h2_bal, 1, reg_raw, 0, 1, 2,
        buf_v48_same, sig_raw, stats=st_v48_same, check_active_ref=act_raw, raw_core_mode=False,
    )
    check(
        raw_lam_zero_caught and st_raw["calls"] == 2610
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
        check_active_ref=act0_maskshift,
    )
    mid_tape_maskshift = list(tape_maskshift)
    want_mid_maskshift = [22, 50, 22, 50, 50, 50] + [0] * 14
    act_mid_maskshift = active_indices_v48(tape_maskshift, sig0_maskshift)
    sig_mid_canon = find_xor_mask_v48(tape_maskshift, R_3reg)
    rc_inv_maskshift = _mv6_mul_node_reused_3reg(
        mv12, f_tabs12, ("leaf", 0), 5, reg_maskshift, 0, 1, 2, tape_maskshift, sig0_maskshift,
        check_active_ref=act0_maskshift,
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

    # Mutation control: deliberate positive child residual in height-2 3-register recursion
    # MUST raise _ChildResidualError fail-closed (never silently vanish when child local goes out of scope)!
    child_res_v48_caught = False
    try:
        buf_mut_v48 = [0] * K_3reg
        act_mut_v48 = active_indices_v48(buf_mut_v48, 0)
        rsl_mut_v48 = (act_mut_v48[:5], act_mut_v48[5:10], act_mut_v48[10:15])
        _mv6_mul_node_reused_3reg(
            mv12, f_tabs12, t_h2_bal, 1, rsl_mut_v48, 0, 1, 2, buf_mut_v48, 0,
            check_active_ref=act_mut_v48, corrupt_child_lam=True,
        )
    except _ChildResidualError as exc_c48:
        child_res_v48_caught = ("V48_3REG_CHILD_" in str(exc_c48) and "RESIDUAL_NONZERO" in str(exc_c48))
    check(child_res_v48_caught, "sec5_thm12_mutation_control_v48_3reg_nonzero_child_residual_caught")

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
# MODULE 6 (SECTIONS 4-5): GENERAL-r SQUARE-FREE ANTIPODAL CATALYSIS,
#            UNIVERSAL 1-BIT MSB & OPTIMAL c_q-BIT SUBGROUPS, LIVE r = 4
#            (m = 210, q = 211, V_44520), & 4-PRIME GLOBAL CROSSOVER
# ===========================================================================

def crt_idempotents_squarefree(primes):
    """Exact CRT idempotents e_1, ..., e_r mod m = prod p_j satisfying e_j == delta_{jk} mod p_k."""
    m = 1
    for p in primes:
        m *= p
    idems = []
    for p in primes:
        other = m // p
        inv_o = mod_inv_coprime(other, p)
        idems.append((other * inv_o) % m)
    return m, tuple(idems)


def canonical_sm_set(primes):
    """Exact canonical Grolmusz target set S_m of size 2^r - 1 for square-free m = prod p_j."""
    m, idems = crt_idempotents_squarefree(primes)
    r = len(primes)
    sm = []
    for mask in range(1, 1 << r):
        s = 0
        for j in range(r):
            if (mask >> j) & 1:
                s += idems[j]
        sm.append(s % m)
    return m, idems, frozenset(sm)


def build_general_fq_decoder(primes, q, gamma):
    """Build exact normalized degree-(2^r - 1) decoder P_m(X) in F_q[X]:
    P_m(1) = 1 and P_m(gamma^s) = 0 for all s in S_m."""
    m, idems, sm = canonical_sm_set(primes)
    gpow = tuple(mod_pow(gamma, k, q) for k in range(m))
    poly = [1]
    for s in sorted(sm):
        rt = gpow[s]
        poly = _poly_mul_mod_p(poly, [(-rt) % q, 1], q)
    v1 = _poly_eval_mod_p(poly, 1, q)
    inv_v1 = mod_inv_prime(v1, q)
    coeffs = tuple((c * inv_v1) % q for c in poly)
    return m, idems, sm, gpow, coeffs


def grolmusz_general_poly(k, primes, exps, m, idems):
    """Exact Grolmusz CRT-Lucas polynomial F_{a_1..a_r}(k) = 1 - sum_j e_j C(k, p_j^{a_j}-1) mod m."""
    acc = 1
    for p, a, ej in zip(primes, exps, idems):
        deg = int_pow(p, a) - 1
        acc -= ej * (binom_int(k, deg) % p)
    return acc % m


def grolmusz_general_dim_and_N(n, primes, exps):
    w = 1
    d_set = {0}
    for p, a in zip(primes, exps):
        pa = int_pow(p, a)
        w *= pa
        d_set.add(pa - 1)
    N_val = binom_int(n, w - 1)
    d_val = sum(binom_int(n, r_deg) for r_deg in d_set)
    return N_val, d_val, w


def prove_exact_specified_grolmusz_global_min(target_N, primes):
    """Exact global minimum dimension over the specified positive-exponent binomial Grolmusz family
    for distinct primes (p_1, ..., p_r) (r >= 2) with a_j >= 1, admissible n' >= w' = prod p_j^{a_j},
    and N(n', a) = C(n', w' - 1) >= target_N, with rigorous two-branch tail certification and tie counting."""
    r = len(primes)
    if r < 2:
        raise ValueError("CROSSOVER_PRIMES_LT_2")
    if target_N < 1:
        raise ValueError("CROSSOVER_TARGET_LT_1")
    n_lb = ilog2_ceil(target_N)
    best_d = None
    best_params = None

    def _seed_rec(idx, cur_exps, cur_w):
        nonlocal best_d, best_params
        if idx == r:
            if cur_w - 1 > n_lb:
                return
            nr = max(cur_w, _min_n_for_binom_ge(cur_w - 1, target_N))
            _, dc, _ = grolmusz_general_dim_and_N(nr, primes, cur_exps)
            if best_d is None or dc < best_d:
                best_d = dc
                best_params = tuple(cur_exps) + (nr,)
            return
        p = primes[idx]
        a = 1
        while True:
            pa = int_pow(p, a)
            if pa > 64 or cur_w * pa > max(n_lb, 256):
                break
            _seed_rec(idx + 1, cur_exps + [a], cur_w * pa)
            a += 1

    _seed_rec(0, [], 1)
    if best_d is None:
        base_exps = tuple(1 for _ in range(r))
        w0 = 1
        for p in primes:
            w0 *= p
        nr0 = max(w0, _min_n_for_binom_ge(w0 - 1, target_N))
        _, best_d, _ = grolmusz_general_dim_and_N(nr0, primes, base_exps)
        best_params = base_exps + (nr0,)

    d_stop = 1
    while binom_int(max(n_lb, 2 * d_stop + 1), d_stop) <= best_d:
        d_stop += 1

    max_exps = []
    for p in primes:
        a_lim = 1
        while int_pow(p, a_lim) - 1 < d_stop:
            a_lim += 1
        max_exps.append(a_lim)

    checked = 0
    ex_best_d = None
    ex_best_params = None
    tie_count = 0

    def _exhaust_rec(idx, cur_exps, cur_dmax, cur_w):
        nonlocal ex_best_d, ex_best_params, tie_count, checked
        if idx == r:
            if cur_dmax >= d_stop:
                return
            checked += 1
            nr = max(cur_w, _min_n_for_binom_ge(cur_w - 1, target_N))
            _, dc, _ = grolmusz_general_dim_and_N(nr, primes, cur_exps)
            if ex_best_d is None or dc < ex_best_d:
                ex_best_d = dc
                ex_best_params = tuple(cur_exps) + (nr,)
                tie_count = 1
            elif dc == ex_best_d:
                tie_count += 1
            return
        p = primes[idx]
        for a in range(1, max_exps[idx]):
            pa = int_pow(p, a)
            _exhaust_rec(idx + 1, cur_exps + [a], max(cur_dmax, pa - 1), cur_w * pa)

    _exhaust_rec(0, [], 0, 1)
    if ex_best_d is None or ex_best_d > best_d:
        raise RuntimeError("TAIL_BOX_MISSED_SEED")

    tail_c1 = binom_int(n_lb, d_stop)
    d_mid = (n_lb // 2) + 1
    tail_c2 = binom_int(2 * d_mid + 1, d_mid)
    return ex_best_d, ex_best_params, d_stop, tail_c1, tail_c2, checked, tie_count


def build_crt_sum_general_mv(primes, block_sizes, use_extra_row=False):
    """Construct compact exact S_m-MV family for any square-free m = prod p_j via CRT idempotents."""
    m, idems = crt_idempotents_squarefree(primes)
    u_blocks = []
    v_blocks = []
    for p, kj in zip(primes, block_sizes):
        us = []
        vs = []
        for i in range(kj):
            us.append(tuple(0 if c == i else 1 for c in range(kj)))
            vs.append(tuple(1 if c == i else 0 for c in range(kj)))
        if use_extra_row:
            if kj != p:
                raise ValueError("EXTRA_ROW_REQUIRES_KJ_EQ_P")
            us.append(tuple(1 for _ in range(kj)))
            vs.append(tuple(p - 1 for _ in range(kj)))
        u_blocks.append(tuple(us))
        v_blocks.append(tuple(vs))

    d_tot = sum(block_sizes)
    U_nz = []
    V_mat = []

    def _prod_rec(idx, u_acc, v_acc):
        if idx == len(primes):
            U_nz.append(tuple((l, c) for l, c in enumerate(u_acc) if c != 0))
            V_mat.append(tuple(v_acc))
            return
        ej = idems[idx]
        for u_b, v_b in zip(u_blocks[idx], v_blocks[idx]):
            _prod_rec(
                idx + 1,
                u_acc + [(ej * c) % m for c in u_b],
                v_acc + list(v_b),
            )

    _prod_rec(0, [], [])
    is_bin_v = all(val in (0, 1) for row in V_mat for val in row)
    v_ones = tuple(
        tuple(z for z in range(len(V_mat)) if V_mat[z][l] == 1)
        for l in range(d_tot)
    ) if is_bin_v else None
    return {
        "m": m,
        "primes": tuple(primes),
        "N": len(V_mat),
        "d": d_tot,
        "U_nz": tuple(U_nz),
        "V_mat": tuple(V_mat),
        "V_ones": v_ones,
        "is_binary_v": is_bin_v,
    }


def _enc_trace_u32(*vals):
    """Encode nonnegative integer trace arguments as fixed-width 4-byte big-endian unsigned words
    (supports arbitrary moduli q, block counts K, mask indices, and virtual indices < 2^32)."""
    return b"".join(v.to_bytes(4, "big") for v in vals)


class ReversibleGateTracer:
    """Macroscopic schedule-descriptor invariance tracer:
    hashes every explicitly emitted (op_code, wires_bytes) descriptor (with fixed-width 4-byte
    big-endian integer argument encoding) into a rolling SHA-256 digest and counts recorded
    descriptors. Certifies branch-independent macroscopic descriptor schedules across tested runs;
    does NOT trace CPython opcodes or certify complete bit-level elementary reversible gate
    compilation (kept explicitly OPEN under Obligations O1-O4)."""

    def __init__(self):
        self._h = sha256()
        self.counts = {}
        self.total_gates = 0

    def emit(self, op_code, wires_bytes):
        self._h.update(op_code)
        self._h.update(wires_bytes)
        self.counts[op_code] = self.counts.get(op_code, 0) + 1
        self.total_gates += 1

    def digest(self):
        return self._h.hexdigest()


class GeneralCatalyticMVEngine:
    """Unified parameterized General-(r, m, q) Equivariant V_{q^2-1} 3-Register Catalytic Engine
    supporting both the Universal 1-Bit MSB Mask (K = 2R, 1 mask bit) and the Optimal c_q-Bit
    Subgroup M_q, fixed-stored-mask active-set invariance, zero-clean-target U_root_rev, and
    branchless traced oblivious scans with reverse active-count & mask-count uncomputation."""

    def __init__(self, primes, q, gamma, mv, mask_mode="msb1", build_vq_tables=True):
        self.primes = tuple(primes)
        self.r = len(self.primes)
        self.q = q
        self.gamma = gamma
        self.mv = mv
        self.mask_mode = mask_mode
        self.m, self.idems, self.sm, self.gpow, self.dec_c = build_general_fq_decoder(
            self.primes, q, gamma
        )
        self.deg_r = (1 << self.r) - 1
        self.terms_r = 1 << self.r
        self.wrap_alpha = self.m - self.deg_r
        self.branch_factor = 5 * (1 << (2 * self.r))
        self.inv_q = tuple(0 if a == 0 else mod_inv_prime(a, q) for a in range(q))
        self.vq_size = q * q - 1
        self.w_q = ilog2_ceil(self.vq_size)
        self.W_q = 1 << self.w_q
        self.s_q = ctz_int(self.vq_size)
        self.c_q = self.w_q - self.s_q
        self.u_q = self.vq_size >> self.s_q
        self.msb_mask = 1 << (self.w_q - 1)
        d_mv = mv["d"]
        u_dense = []
        for row in mv["U_nz"]:
            arr = [0] * d_mv
            for l, e in row:
                arr[l] = e
            u_dense.append(tuple(arr))
        self.u_dense = tuple(u_dense)
        self.exp_bits = ilog2_ceil(self.m)

        # Precompute V_{q^2-1} lookup tables (used in M6 and M7 height-2 paths incl. Witness B';
        # Witness A's scalar-streaming loop bypasses psi_tab/exp_tab while reading u_dense and V_mat;
        # build_vq_tables=False supports lightweight large-q psi/mask trace regressions without
        # materializing a (q^2-1)-entry table).
        inv_q = self.inv_q
        if build_vq_tables:
            self.dec_x = tuple((v + 1) // q for v in range(self.vq_size))
            self.dec_y = tuple((v + 1) % q for v in range(self.vq_size))
            self.psi_tab = tuple(
                self.dec_x[v] if self.dec_x[v] != 0 else inv_q[self.dec_y[v]]
                for v in range(self.vq_size)
            )
            needed_exps = sorted({e for row in mv["U_nz"] for (_, e) in row})
            self.exp_tab = {0: (1,) * q}
            for e in needed_exps:
                self.exp_tab[e] = tuple(mod_pow(b, e, q) for b in range(q))
        else:
            self.dec_x = ()
            self.dec_y = ()
            self.psi_tab = ()
            self.exp_tab = {}

    def required_blocks(self, r_needed):
        """Sufficient block count K_sufficient guaranteeing >= r_needed active slots."""
        if self.mask_mode == "msb1":
            return 2 * r_needed
        return ceil_div_int(self.W_q * r_needed, self.vq_size)

    def candidate_masks(self):
        if self.mask_mode == "msb1":
            return (0, self.msb_mask)
        return tuple(h << self.s_q for h in range(1 << self.c_q))

    def find_mask(self, tape_blocks, r_needed):
        """Canonical lexicographically first mask sigma with >= r_needed active blocks."""
        vq_size = self.vq_size
        for sig in self.candidate_masks():
            cnt = 0
            for b in tape_blocks:
                if (b ^ sig) < vq_size:
                    cnt += 1
            if cnt >= r_needed:
                return sig
        raise RuntimeError("GENERAL_VQ_PIGEONHOLE_FAILED")

    def oblivious_find_mask_traced(self, tape_blocks, r_needed, tracer=None, fine_trace=False):
        """Branchless fixed-schedule oblivious mask selection with reverse count uncomputation."""
        vq_size = self.vq_size
        masks = self.candidate_masks()
        K = len(tape_blocks)
        found = 0
        chosen = 0
        mask_hist = [0] * len(masks)
        for m_idx, sig in enumerate(masks):
            cnt = 0
            for t in range(K):
                act_f = 1 if (tape_blocks[t] ^ sig) < vq_size else 0
                cnt += act_f
                if tracer is not None and fine_trace:
                    wb = _enc_trace_u32(m_idx, t)
                    tracer.emit(b"CMP_LT_XOR", wb)
                    tracer.emit(b"CTRL_INC", wb)
                    tracer.emit(b"UN_CMP_LT_XOR", wb)
            pass_f = 1 if cnt >= r_needed else 0
            take_f = (1 - found) & pass_f
            chosen ^= take_f * sig
            found ^= take_f
            mask_hist[m_idx] ^= take_f
            if tracer is not None and fine_trace:
                mb = _enc_trace_u32(m_idx)
                tracer.emit(b"CMP_GE_XOR", mb)
                tracer.emit(b"AND_TOFFOLI", mb)
                tracer.emit(b"OBLIV_MUX_XOR", mb)
                tracer.emit(b"CNOT", mb)
                tracer.emit(b"CNOT_HIST", mb)
            for t in range(K - 1, -1, -1):
                act_f = 1 if (tape_blocks[t] ^ sig) < vq_size else 0
                cnt -= act_f
                if tracer is not None and fine_trace:
                    wb = _enc_trace_u32(m_idx, t)
                    tracer.emit(b"CMP_LT_XOR", wb)
                    tracer.emit(b"CTRL_DEC", wb)
                    tracer.emit(b"UN_CMP_LT_XOR", wb)
            if cnt != 0:
                raise RuntimeError("OBLIV_FIND_MASK_CNT_NOT_UNCOMPUTED")
        found ^= 1
        if found != 0:
            raise RuntimeError("OBLIV_FIND_MASK_PIGEONHOLE_FAILED")
        if tracer is not None:
            if fine_trace:
                tracer.emit(b"X_UNCOMPUTE_FOUND", b"\x00")
            else:
                tracer.emit(b"OBLIV_FIND_MASK_FWD_REV", _enc_trace_u32(len(masks), K))
        return chosen, tuple(mask_hist)

    def oblivious_uncompute_mask_traced(self, tape_blocks, r_needed, chosen_in, mask_hist_in, tracer=None, fine_trace=False):
        """Exact bijective reverse of oblivious_find_mask_traced restoring chosen -> 0 and mask_hist -> 0^M."""
        vq_size = self.vq_size
        masks = self.candidate_masks()
        K = len(tape_blocks)
        chosen = chosen_in
        mask_hist = list(mask_hist_in)
        found = 1
        for m_idx in range(len(masks) - 1, -1, -1):
            sig = masks[m_idx]
            cnt = 0
            for t in range(K):
                act_f = 1 if (tape_blocks[t] ^ sig) < vq_size else 0
                cnt += act_f
                if tracer is not None and fine_trace:
                    wb = _enc_trace_u32(m_idx, t)
                    tracer.emit(b"CMP_LT_XOR", wb)
                    tracer.emit(b"CTRL_INC", wb)
                    tracer.emit(b"UN_CMP_LT_XOR", wb)
            take_f = mask_hist[m_idx]
            pass_f = 1 if cnt >= r_needed else 0
            found ^= take_f
            chosen ^= take_f * sig
            expected_take = (1 - found) & pass_f
            mask_hist[m_idx] ^= expected_take
            if tracer is not None and fine_trace:
                mb = _enc_trace_u32(m_idx)
                tracer.emit(b"REV_MASK_STEP", mb)
            for t in range(K - 1, -1, -1):
                act_f = 1 if (tape_blocks[t] ^ sig) < vq_size else 0
                cnt -= act_f
                if tracer is not None and fine_trace:
                    wb = _enc_trace_u32(m_idx, t)
                    tracer.emit(b"CMP_LT_XOR", wb)
                    tracer.emit(b"CTRL_DEC", wb)
                    tracer.emit(b"UN_CMP_LT_XOR", wb)
            if cnt != 0:
                raise RuntimeError("OBLIV_UNCOMP_MASK_CNT_DIRTY")
        if tracer is not None and not fine_trace:
            tracer.emit(b"OBLIV_UNCOMP_MASK_FWD_REV", _enc_trace_u32(len(masks), K))
        if chosen != 0 or found != 0 or any(v != 0 for v in mask_hist):
            raise RuntimeError("OBLIV_UNCOMP_MASK_DIRTY")
        return chosen, tuple(mask_hist), found

    def active_indices(self, tape_blocks, sigma):
        vq_size = self.vq_size
        return tuple([t for t, b in enumerate(tape_blocks) if (b ^ sigma) < vq_size])

    def phi_enc(self, x, y):
        if x == 0 and y == 0:
            raise RuntimeError("GENERAL_VQ_ENCODE_ZERO_PAIR")
        return self.q * x + y - 1

    def oblivious_psi_traced(self, x, y, tracer=None, fine_trace=False):
        """Branchless fixed-schedule psi_q(x, y) via oblivious full-table lookup of inv_q[y]."""
        q = self.q
        inv_q = self.inv_q
        inv_y = 0
        for k in range(q):
            eq_k = 1 if y == k else 0
            inv_y ^= eq_k * inv_q[k]
        is_x0 = 1 if x == 0 else 0
        psi_val = (1 - is_x0) * x + is_x0 * inv_y
        if tracer is not None:
            if fine_trace:
                tracer.emit(b"OBLIV_TABLE_XOR", _enc_trace_u32(q))
                tracer.emit(b"OBLIV_MUX_XOR", b"\x01")
            else:
                tracer.emit(b"OBLIV_PSI_Q", _enc_trace_u32(q))
        if psi_val == 0:
            raise RuntimeError("OBLIV_PSI_ZERO")
        return psi_val

    def read_slot(self, tape_blocks, sigma, slot_t):
        v = tape_blocks[slot_t] ^ sigma
        return self.dec_x[v], self.dec_y[v]

    def write_slot(self, tape_blocks, sigma, slot_t, x, y):
        if x == 0 and y == 0:
            raise RuntimeError("GENERAL_VQ_ENCODE_ZERO_PAIR")
        tape_blocks[slot_t] = (self.q * x + y - 1) ^ sigma

    def oblivious_read_virtual_traced(self, tape_blocks, sigma, v_idx, tracer=None, fine_trace=False):
        """Branchless fixed-length oblivious read of v_idx-th active slot with reverse active-count cleanup."""
        vq_size = self.vq_size
        K = len(tape_blocks)
        ac = 0
        got_v = 0
        hit_cnt = 0
        if tracer is not None and fine_trace:
            for t in range(K):
                unm = tape_blocks[t] ^ sigma
                act_f = 1 if unm < vq_size else 0
                eq_f = 1 if ac == v_idx else 0
                hit_f = act_f & eq_f
                got_v ^= hit_f * unm
                hit_cnt += hit_f
                ac += act_f
                wb = _enc_trace_u32(v_idx, t)
                tracer.emit(b"CMP_LT_XOR", wb)
                tracer.emit(b"CMP_EQ_XOR", wb)
                tracer.emit(b"AND_TOFFOLI", wb)
                tracer.emit(b"OBLIV_MUX_XOR", wb)
                tracer.emit(b"CTRL_INC", wb)
                tracer.emit(b"UN_CMP_LT_XOR", wb)
            for t in range(K - 1, -1, -1):
                act_f = 1 if (tape_blocks[t] ^ sigma) < vq_size else 0
                ac -= act_f
                wb = _enc_trace_u32(v_idx, t)
                tracer.emit(b"CMP_LT_XOR", wb)
                tracer.emit(b"CTRL_DEC", wb)
                tracer.emit(b"UN_CMP_LT_XOR", wb)
        else:
            for bt in tape_blocks:
                unm = bt ^ sigma
                act_f = 1 if unm < vq_size else 0
                hit_f = act_f & (1 if ac == v_idx else 0)
                got_v ^= hit_f * unm
                hit_cnt += hit_f
                ac += act_f
            for bt in reversed(tape_blocks):
                ac -= 1 if (bt ^ sigma) < vq_size else 0
            if tracer is not None:
                tracer.emit(b"OBLIV_READ_FWD_REV", _enc_trace_u32(v_idx, K))
        if ac != 0 or hit_cnt != 1:
            raise RuntimeError("OBLIV_READ_AC_OR_HIT_FAILED")
        return self.dec_x[got_v], self.dec_y[got_v]

    def oblivious_write_virtual_traced(self, tape_blocks, sigma, v_idx, x, y, tracer=None, fine_trace=False):
        """Branchless fixed-length oblivious virtual-slot replacement with reverse active-count cleanup.
        Note: isolated `tape_blocks[t] ^= hit_f * (tape_blocks[t] ^ enc_block)` is a functional replacement
        primitive (many-to-one in isolation for a fixed enc_block); reversibility of the composed shear
        relies on the surrounding SL_2(F_q) algebra (see Open Obligation O2)."""
        vq_size = self.vq_size
        enc_block = self.phi_enc(x, y) ^ sigma
        K = len(tape_blocks)
        ac = 0
        hit_cnt = 0
        if tracer is not None and fine_trace:
            for t in range(K):
                act_f = 1 if (tape_blocks[t] ^ sigma) < vq_size else 0
                eq_f = 1 if ac == v_idx else 0
                hit_f = act_f & eq_f
                tape_blocks[t] ^= hit_f * (tape_blocks[t] ^ enc_block)
                hit_cnt += hit_f
                ac += act_f
                wb = _enc_trace_u32(v_idx, t)
                tracer.emit(b"CMP_LT_XOR", wb)
                tracer.emit(b"CMP_EQ_XOR", wb)
                tracer.emit(b"AND_TOFFOLI", wb)
                tracer.emit(b"OBLIV_WRITE_XOR", wb)
                tracer.emit(b"CTRL_INC", wb)
                tracer.emit(b"UN_CMP_LT_XOR", wb)
            for t in range(K - 1, -1, -1):
                act_f = 1 if (tape_blocks[t] ^ sigma) < vq_size else 0
                ac -= act_f
                wb = _enc_trace_u32(v_idx, t)
                tracer.emit(b"CMP_LT_XOR", wb)
                tracer.emit(b"CTRL_DEC", wb)
                tracer.emit(b"UN_CMP_LT_XOR", wb)
        else:
            for t in range(K):
                bt = tape_blocks[t]
                act_f = 1 if (bt ^ sigma) < vq_size else 0
                hit_f = act_f & (1 if ac == v_idx else 0)
                tape_blocks[t] = bt ^ (hit_f * (bt ^ enc_block))
                hit_cnt += hit_f
                ac += act_f
            for bt in reversed(tape_blocks):
                ac -= 1 if (bt ^ sigma) < vq_size else 0
            if tracer is not None:
                tracer.emit(b"OBLIV_WRITE_FWD_REV", _enc_trace_u32(v_idx, K))
        if ac != 0 or hit_cnt != 1:
            raise RuntimeError("OBLIV_WRITE_AC_OR_HIT_FAILED")

    def stream_eval_single_e_traced(self, tape_blocks, sigma, reg_idx, i_idx, tracer=None, fine_trace=False):
        """Scalar-streaming monomial evaluation avoiding psis/eL/eR allocations inside the streaming loop."""
        d = self.mv["d"]
        q = self.q
        base_v = reg_idx * d
        u_row = self.u_dense[i_idx]
        ebits = self.exp_bits
        e_acc = 1
        for l in range(d):
            x, y = self.oblivious_read_virtual_traced(tape_blocks, sigma, base_v + l, tracer=tracer, fine_trace=fine_trace)
            pv = self.oblivious_psi_traced(x, y, tracer=tracer, fine_trace=fine_trace)
            exp_val = u_row[l]
            fac = 1
            cur = pv
            for b_pos in range(ebits):
                bit = (exp_val >> b_pos) & 1
                mul_arg = (1 - bit) * 1 + bit * cur
                fac = (fac * mul_arg) % q
                cur = (cur * cur) % q
            e_acc = (e_acc * fac) % q
            if tracer is not None:
                tracer.emit(b"MOD_EXP_MUL", _enc_trace_u32(reg_idx, l, ebits))
        return e_acc

    def eval_exp_slots(self, tape_blocks, sigma, slots):
        psi_tab = self.psi_tab
        exp_tab = self.exp_tab
        q = self.q
        psis = [psi_tab[tape_blocks[t] ^ sigma] for t in slots]
        u_nz = self.mv["U_nz"]
        out = [1] * len(u_nz)
        for idx_r, row in enumerate(u_nz):
            acc = 1
            for l, e in row:
                acc *= exp_tab[e][psis[l]]
            out[idx_r] = acc % q
        return out

    def eval_exp_virtual_reg_traced(self, tape_blocks, sigma, reg_idx, tracer=None, fine_trace=False):
        """Finite-engine register evaluation for height-2 traced executions (materializes psis and monomials)."""
        d = self.mv["d"]
        base = reg_idx * d
        q = self.q
        psis = [
            self.oblivious_psi_traced(
                *self.oblivious_read_virtual_traced(tape_blocks, sigma, base + l, tracer=tracer, fine_trace=fine_trace),
                tracer=tracer, fine_trace=fine_trace,
            )
            for l in range(d)
        ]
        exp_tab = self.exp_tab
        u_dense = self.u_dense
        out = [1] * len(u_dense)
        for idx_r, row in enumerate(u_dense):
            acc = 1
            for l in range(d):
                acc *= exp_tab[row[l]][psis[l]]
            out[idx_r] = acc % q
        if tracer is not None:
            tracer.emit(b"EVAL_REG_MONOMIALS", _enc_trace_u32(reg_idx, d, len(out)))
        return out

    def mul_node_reused_3reg(
        self, f_tabs, node, alpha, reg_slots, idx_out, idx_a, idx_b,
        tape_blocks, sigma, stats=None, check_active_ref=None, oblivious=False,
        tracer=None, fine_trace=False, oracle_fn=None, corrupt_child_lam=False,
    ):
        """General-(r, m, q) height-independent 3-register catalytic multiplication on V_{q^2-1}."""
        if stats is not None:
            stats["calls"] += 1
        m = self.m
        q = self.q
        alpha %= m
        if alpha == 0:
            if check_active_ref is not None and self.active_indices(tape_blocks, sigma) != check_active_ref:
                raise RuntimeError("GENERAL_VQ_ACTIVE_SET_BROKEN")
            return 0
        d = self.mv["d"]
        N = self.mv["N"]
        V_mat = self.mv["V_mat"]
        gpow = self.gpow
        dec_c = self.dec_c
        T_r = self.terms_r
        D_r = self.deg_r
        wrap_a = self.wrap_alpha

        def _get_pair(r_idx, l):
            if oblivious:
                return self.oblivious_read_virtual_traced(tape_blocks, sigma, r_idx * d + l, tracer=tracer, fine_trace=fine_trace)
            return self.read_slot(tape_blocks, sigma, reg_slots[r_idx][l])

        def _set_pair(r_idx, l, x, y):
            if oblivious:
                self.oblivious_write_virtual_traced(tape_blocks, sigma, r_idx * d + l, x, y, tracer=tracer, fine_trace=fine_trace)
            else:
                self.write_slot(tape_blocks, sigma, reg_slots[r_idx][l], x, y)

        def _eval_e(r_idx):
            if oblivious:
                return self.eval_exp_virtual_reg_traced(tape_blocks, sigma, r_idx, tracer=tracer, fine_trace=fine_trace)
            return self.eval_exp_slots(tape_blocks, sigma, reg_slots[r_idx])

        dec_x = self.dec_x
        dec_y = self.dec_y

        if node[0] == "leaf":
            vx = V_mat[node[1]]
            if oblivious:
                for l in range(d):
                    vl = vx[l]
                    gp = gpow[(alpha * vl) % m]
                    gm = gpow[((-alpha) * vl) % m]
                    x, y = self.oblivious_read_virtual_traced(tape_blocks, sigma, idx_out * d + l, tracer=tracer, fine_trace=fine_trace)
                    self.oblivious_write_virtual_traced(tape_blocks, sigma, idx_out * d + l, (x * gp) % q, (y * gm) % q, tracer=tracer, fine_trace=fine_trace)
                    if tracer is not None:
                        tracer.emit(b"LEAF_DIAG_MUL", _enc_trace_u32(idx_out, l))
            else:
                out_sl = reg_slots[idx_out]
                for l in range(d):
                    vl = vx[l]
                    if vl:
                        st_l = out_sl[l]
                        v_dec = tape_blocks[st_l] ^ sigma
                        nx = (dec_x[v_dec] * gpow[(alpha * vl) % m]) % q
                        ny = (dec_y[v_dec] * gpow[((-alpha) * vl) % m]) % q
                        tape_blocks[st_l] = (q * nx + ny - 1) ^ sigma
            if check_active_ref is not None and self.active_indices(tape_blocks, sigma) != check_active_ref:
                raise RuntimeError("GENERAL_VQ_ACTIVE_SET_BROKEN")
            return 0

        _, tag, L, R = node
        ftab = None if oracle_fn is not None else f_tabs[tag]
        ftab_nz = (
            tuple((i, j, z) for i, row in enumerate(ftab) for j, z in enumerate(row) if z != 0)
            if (ftab is not None and not oblivious)
            else None
        )

        def _snake_pass(action_fn):
            for r_i in range(T_r):
                s_seq = range(T_r) if (r_i & 1) == 0 else range(T_r - 1, -1, -1)
                s_step = 1 if (r_i & 1) == 0 else (m - 1)
                for idx_s, s_i in enumerate(s_seq):
                    action_fn(r_i, s_i)
                    if idx_s < D_r:
                        st_g = self.mul_node_reused_3reg(
                            f_tabs, R, s_step, reg_slots, idx_b, idx_out, idx_a,
                            tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                            oblivious=oblivious, tracer=tracer, fine_trace=fine_trace, oracle_fn=oracle_fn,
                            corrupt_child_lam=corrupt_child_lam,
                        )
                        if st_g != 0:
                            raise _ChildResidualError("GENERAL_VQ_CHILD_R_RESIDUAL_NONZERO")
                if r_i < D_r:
                    st_g = self.mul_node_reused_3reg(
                        f_tabs, L, 1, reg_slots, idx_a, idx_out, idx_b,
                        tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                        oblivious=oblivious, tracer=tracer, fine_trace=fine_trace, oracle_fn=oracle_fn,
                        corrupt_child_lam=corrupt_child_lam,
                    )
                    if st_g != 0:
                        raise _ChildResidualError("GENERAL_VQ_CHILD_L_RESIDUAL_NONZERO")
            st_g = self.mul_node_reused_3reg(
                f_tabs, L, wrap_a, reg_slots, idx_a, idx_out, idx_b,
                tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                oblivious=oblivious, tracer=tracer, fine_trace=fine_trace, oracle_fn=oracle_fn,
                corrupt_child_lam=corrupt_child_lam,
            )
            if st_g != 0:
                raise _ChildResidualError("GENERAL_VQ_CHILD_WRAP_RESIDUAL_NONZERO")

        lam_reg = [0]

        def _act_lam(r_i, s_i):
            eL = _eval_e(idx_a)
            eR = _eval_e(idx_b)
            phi1 = ((sum(eL) % q) * (sum(eR) % q)) % q
            lam_reg[0] = (lam_reg[0] + dec_c[r_i] * dec_c[s_i] * phi1) % q
            if tracer is not None:
                tracer.emit(b"LAM_ACC_STEP", _enc_trace_u32(r_i, s_i))

        _snake_pass(_act_lam)
        if lam_reg[0] == 0:
            raise _ZeroDenominatorError("GENERAL_VQ_LAMBDA_ZERO")
        lam_inv = self.inv_q[lam_reg[0]]

        def _apply_shear(is_update_y, sign_mod_q, exp_sign):
            v_ones = self.mv["V_ones"] if (oracle_fn is None and not oblivious) else None
            if v_ones is not None:
                g_diff = (gpow[(exp_sign * alpha) % m] - 1) % q
            elif oracle_fn is None:
                h_tab = [
                    tuple(gpow[(exp_sign * alpha * V_mat[z][l]) % m] for z in range(N))
                    for l in range(d)
                ]

            def _act_sh(r_i, s_i):
                eL = _eval_e(idx_a)
                eR = _eval_e(idx_b)
                coef = (sign_mod_q * lam_inv * dec_c[r_i] * dec_c[s_i]) % q
                if oracle_fn is not None:
                    phi_vec = [0] * d
                    for i_v in range(N):
                        ei = eL[i_v]
                        for j_v in range(N):
                            z_v = oracle_fn(tag, i_v, j_v, None)
                            ee = (ei * eR[j_v]) % q
                            vz = V_mat[z_v]
                            for l in range(d):
                                h_v = gpow[(exp_sign * alpha * vz[l]) % m]
                                phi_vec[l] = (phi_vec[l] + ee * h_v) % q
                    for l in range(d):
                        phi_l = phi_vec[l]
                        x, y = _get_pair(idx_out, l)
                        if is_update_y:
                            y = (y + coef * x * phi_l) % q
                        else:
                            x = (x + coef * y * phi_l) % q
                        _set_pair(idx_out, l, x, y)
                        if tracer is not None:
                            tracer.emit(b"STREAM_SHEAR_UPDATE", _enc_trace_u32(idx_out, l, 1 if is_update_y else 0))
                else:
                    if ftab_nz is not None:
                        W = [0] * N
                        s_nz = 0
                        for i_nz, j_nz, z_nz in ftab_nz:
                            p_ij = eL[i_nz] * eR[j_nz]
                            W[z_nz] += p_ij
                            s_nz += p_ij
                        W[0] = (sum(eL) * sum(eR) - s_nz) % q
                        for z_i in range(1, N):
                            if W[z_i]:
                                W[z_i] %= q
                    else:
                        W = [0] * N
                        for ei, row in zip(eL, ftab):
                            for z, er in zip(row, eR):
                                W[z] += ei * er
                        W = [w % q for w in W]
                    if v_ones is not None:
                        w_tot = sum(W) % q
                        for l in range(d):
                            w1 = 0
                            for z in v_ones[l]:
                                w1 += W[z]
                            phi_l = (w_tot + g_diff * (w1 % q)) % q
                            x, y = _get_pair(idx_out, l)
                            if is_update_y:
                                y = (y + coef * x * phi_l) % q
                            else:
                                x = (x + coef * y * phi_l) % q
                                if x == 0 and stats is not None:
                                    stats["mid_shear_x_zero_events"] = stats.get("mid_shear_x_zero_events", 0) + 1
                            _set_pair(idx_out, l, x, y)
                    else:
                        if oblivious:
                            for l in range(d):
                                hl = h_tab[l]
                                phi_l = 0
                                for z in range(N):
                                    phi_l += hl[z] * W[z]
                                phi_l %= q
                                x, y = _get_pair(idx_out, l)
                                if is_update_y:
                                    y = (y + coef * x * phi_l) % q
                                else:
                                    x = (x + coef * y * phi_l) % q
                                _set_pair(idx_out, l, x, y)
                                if tracer is not None:
                                    tracer.emit(b"FTAB_SHEAR_UPDATE", _enc_trace_u32(idx_out, l, 1 if is_update_y else 0))
                        else:
                            out_sl = reg_slots[idx_out]
                            for l in range(d):
                                hl = h_tab[l]
                                phi_l = 0
                                for z in range(N):
                                    wz = W[z]
                                    if wz:
                                        phi_l += hl[z] * wz
                                phi_l %= q
                                st_l = out_sl[l]
                                v_dec = tape_blocks[st_l] ^ sigma
                                x = dec_x[v_dec]
                                y = dec_y[v_dec]
                                if is_update_y:
                                    y = (y + coef * x * phi_l) % q
                                else:
                                    x = (x + coef * y * phi_l) % q
                                    if x == 0 and stats is not None:
                                        stats["mid_shear_x_zero_events"] = stats.get("mid_shear_x_zero_events", 0) + 1
                                tape_blocks[st_l] = (q * x + y - 1) ^ sigma
                if check_active_ref is not None:
                    if self.active_indices(tape_blocks, sigma) != check_active_ref:
                        raise RuntimeError("GENERAL_VQ_ACTIVE_SET_BROKEN")

            _snake_pass(_act_sh)

        _apply_shear(True, 1, 1)
        _apply_shear(False, q - 1, m - 1)
        _apply_shear(True, 1, 1)
        for l in range(d):
            x, y = _get_pair(idx_out, l)
            _set_pair(idx_out, l, y, (-x) % q)
            if tracer is not None:
                tracer.emit(b"QUARTER_TURN", _enc_trace_u32(idx_out, l))

        def _act_unlam(r_i, s_i):
            eL = _eval_e(idx_a)
            eR = _eval_e(idx_b)
            phi1 = ((sum(eL) % q) * (sum(eR) % q)) % q
            lam_reg[0] = (lam_reg[0] - dec_c[r_i] * dec_c[s_i] * phi1) % q
            if tracer is not None:
                tracer.emit(b"UNLAM_ACC_STEP", _enc_trace_u32(r_i, s_i))

        if not corrupt_child_lam:
            _snake_pass(_act_unlam)
        if check_active_ref is not None and self.active_indices(tape_blocks, sigma) != check_active_ref:
            raise RuntimeError("GENERAL_VQ_ACTIVE_SET_BROKEN")
        return lam_reg[0]

    def root_extract_rev_3reg(
        self, f_tabs, node, out_reg_box, reg_slots, tape_blocks, sigma,
        dec_override=None, u_override=None, stats=None, check_active_ref=None,
        oblivious=False, tracer=None, fine_trace=False, oracle_fn=None,
    ):
        """General-(r, m, q) zero-clean-target reversible root extraction U_root_rev."""
        q = self.q
        m = self.m
        N = self.mv["N"]
        n_dig = _base_q_digits_needed(N, q)
        if node[0] == "leaf":
            out_reg_box[0] ^= node[1]
            if check_active_ref is not None and self.active_indices(tape_blocks, sigma) != check_active_ref:
                raise RuntimeError("GENERAL_VQ_ROOT_ACTIVE_SET_BROKEN")
            return 0, (0,) * n_dig

        _, tag, L, R = node
        ftab = None if oracle_fn is not None else f_tabs[tag]
        dec_c = self.dec_c if dec_override is None else dec_override
        T_r = self.terms_r
        D_r = self.deg_r
        wrap_a = self.wrap_alpha

        dig_tab = None
        if oracle_fn is None:
            dig_tab = []
            for z in range(N):
                tmp = z
                ds = []
                for _ in range(n_dig):
                    ds.append(tmp % q)
                    tmp //= q
                dig_tab.append(tuple(ds))

        acc_1 = [0]
        acc_digs = [0] * n_dig

        def _eval_e_root(r_idx):
            if u_override is not None:
                psi_tab = self.psi_tab
                exp_tab = self.exp_tab
                psis = [psi_tab[tape_blocks[t] ^ sigma] for t in reg_slots[r_idx]]
                out = []
                for row in u_override:
                    acc = 1
                    for l, e in row:
                        acc = (acc * (exp_tab[e][psis[l]] if e in exp_tab else mod_pow(psis[l], e, q))) % q
                    out.append(acc)
                return out
            if oblivious:
                return self.eval_exp_virtual_reg_traced(tape_blocks, sigma, r_idx, tracer=tracer, fine_trace=fine_trace)
            return self.eval_exp_slots(tape_blocks, sigma, reg_slots[r_idx])

        def _root_snake(sign_mod_q):
            for r_i in range(T_r):
                s_seq = range(T_r) if (r_i & 1) == 0 else range(T_r - 1, -1, -1)
                s_step = 1 if (r_i & 1) == 0 else (m - 1)
                for idx_s, s_i in enumerate(s_seq):
                    eL = _eval_e_root(1)
                    eR = _eval_e_root(2)
                    c = (sign_mod_q * dec_c[r_i] * dec_c[s_i]) % q
                    a1 = 0
                    ad = [0] * n_dig
                    if oracle_fn is not None:
                        for i_v in range(N):
                            ei = eL[i_v]
                            for j_v in range(N):
                                pr = ei * eR[j_v]
                                z_v = oracle_fn(tag, i_v, j_v, None)
                                a1 += pr
                                tmp_z = z_v
                                for kd in range(n_dig):
                                    ad[kd] += pr * (tmp_z % q)
                                    tmp_z //= q
                        if tracer is not None:
                            tracer.emit(b"ROOT_STREAM_ACC", _enc_trace_u32(r_i, s_i, n_dig))
                    else:
                        for ei, row in zip(eL, ftab):
                            for z, er in zip(row, eR):
                                pr = ei * er
                                a1 += pr
                                dz = dig_tab[z]
                                for kd in range(n_dig):
                                    ad[kd] += pr * dz[kd]
                    acc_1[0] = (acc_1[0] + c * (a1 % q)) % q
                    for kd in range(n_dig):
                        acc_digs[kd] = (acc_digs[kd] + c * (ad[kd] % q)) % q
                    if check_active_ref is not None:
                        if self.active_indices(tape_blocks, sigma) != check_active_ref:
                            raise RuntimeError("GENERAL_VQ_ROOT_ACTIVE_SET_BROKEN")
                    if idx_s < D_r:
                        st = self.mul_node_reused_3reg(
                            f_tabs, R, s_step, reg_slots, 2, 0, 1,
                            tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                            oblivious=oblivious, tracer=tracer, fine_trace=fine_trace, oracle_fn=oracle_fn,
                        )
                        if st != 0:
                            raise _ChildResidualError("GENERAL_VQ_ROOT_CHILD_R_RESIDUAL_NONZERO")
                if r_i < D_r:
                    st = self.mul_node_reused_3reg(
                        f_tabs, L, 1, reg_slots, 1, 0, 2,
                        tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                        oblivious=oblivious, tracer=tracer, fine_trace=fine_trace, oracle_fn=oracle_fn,
                    )
                    if st != 0:
                        raise _ChildResidualError("GENERAL_VQ_ROOT_CHILD_L_RESIDUAL_NONZERO")
            st = self.mul_node_reused_3reg(
                f_tabs, L, wrap_a, reg_slots, 1, 0, 2,
                tape_blocks, sigma, stats=stats, check_active_ref=check_active_ref,
                oblivious=oblivious, tracer=tracer, fine_trace=fine_trace, oracle_fn=oracle_fn,
            )
            if st != 0:
                raise _ChildResidualError("GENERAL_VQ_ROOT_CHILD_WRAP_RESIDUAL_NONZERO")

        _root_snake(1)
        if acc_1[0] == 0:
            raise _ZeroDenominatorError("GENERAL_VQ_ROOT_LAMBDA_ZERO")
        lam_inv = self.inv_q[acc_1[0]]
        x_root = 0
        place = 1
        for kd in range(n_dig):
            x_root += ((acc_digs[kd] * lam_inv) % q) * place
            place *= q
        out_reg_box[0] ^= x_root
        if tracer is not None:
            tracer.emit(b"ROOT_BASEQ_READOUT_XOR", _enc_trace_u32(n_dig))
        _root_snake(q - 1)
        if check_active_ref is not None and self.active_indices(tape_blocks, sigma) != check_active_ref:
            raise RuntimeError("GENERAL_VQ_ROOT_ACTIVE_SET_BROKEN")
        return acc_1[0], tuple(acc_digs)

    def root_extract_rev_3reg_zero_mat_streaming_traced(
        self, node, out_reg_box, tape_blocks, sigma, oracle_fn, tracer,
        check_active_ref=None, fine_trace=True,
    ):
        """Scalar-streaming Height-1 U_root_rev witness avoiding psis/eL/eR/W/h_tab/dig_tab/f_tabs
        inside its streaming loop while reading pre-built u_dense, V_mat, and engine lookup tables;
        traces 1/144 (= 64/9,216) live oracle calls per run at i_v == 0, j_v == 0."""
        q = self.q
        m = self.m
        N = self.mv["N"]
        d = self.mv["d"]
        n_dig = _base_q_digits_needed(N, q)
        _, tag, L, R = node
        if L[0] != "leaf" or R[0] != "leaf":
            raise ValueError("ZERO_MAT_STREAMING_WITNESS_HEIGHT1_ONLY")
        dec_c = self.dec_c
        T_r = self.terms_r
        D_r = self.deg_r
        wrap_a = self.wrap_alpha
        gpow = self.gpow
        V_mat = self.mv["V_mat"]

        def _leaf_update_obliv(reg_idx, leaf_val, step_alpha):
            vx = V_mat[leaf_val]
            step_m = step_alpha % m
            for l in range(d):
                vl = vx[l]
                gp = gpow[(step_m * vl) % m]
                gm = gpow[((-step_m) * vl) % m]
                x, y = self.oblivious_read_virtual_traced(tape_blocks, sigma, reg_idx * d + l, tracer=tracer, fine_trace=fine_trace)
                self.oblivious_write_virtual_traced(tape_blocks, sigma, reg_idx * d + l, (x * gp) % q, (y * gm) % q, tracer=tracer, fine_trace=fine_trace)
                tracer.emit(b"LEAF_DIAG_MUL", _enc_trace_u32(reg_idx, l))
            if check_active_ref is not None and self.active_indices(tape_blocks, sigma) != check_active_ref:
                raise RuntimeError("ZERO_MAT_STREAM_ACTIVE_SET_BROKEN")

        acc_1 = 0
        acc_digs = [0] * n_dig

        def _stream_snake(sign_mod_q):
            nonlocal acc_1
            for r_i in range(T_r):
                s_seq = range(T_r) if (r_i & 1) == 0 else range(T_r - 1, -1, -1)
                s_step = 1 if (r_i & 1) == 0 else (m - 1)
                for idx_s, s_i in enumerate(s_seq):
                    c = (sign_mod_q * dec_c[r_i] * dec_c[s_i]) % q
                    for i_v in range(N):
                        ei = self.stream_eval_single_e_traced(tape_blocks, sigma, 1, i_v, tracer=tracer, fine_trace=False)
                        for j_v in range(N):
                            ej = self.stream_eval_single_e_traced(tape_blocks, sigma, 2, j_v, tracer=tracer, fine_trace=False)
                            z_v = oracle_fn(tag, i_v, j_v, tracer if (i_v == 0 and j_v == 0) else None)
                            pr = (ei * ej) % q
                            acc_1 = (acc_1 + c * pr) % q
                            tmp_z = z_v
                            for kd in range(n_dig):
                                acc_digs[kd] = (acc_digs[kd] + c * pr * (tmp_z % q)) % q
                                tmp_z //= q
                            tracer.emit(b"STREAM_MOD_MUL_ADD", _enc_trace_u32(i_v, j_v))
                    if check_active_ref is not None:
                        if self.active_indices(tape_blocks, sigma) != check_active_ref:
                            raise RuntimeError("ZERO_MAT_STREAM_ACTIVE_SET_BROKEN")
                    if idx_s < D_r:
                        _leaf_update_obliv(2, R[1], s_step)
                if r_i < D_r:
                    _leaf_update_obliv(1, L[1], 1)
            _leaf_update_obliv(1, L[1], wrap_a)

        _stream_snake(1)
        if acc_1 == 0:
            raise _ZeroDenominatorError("ZERO_MAT_STREAM_LAMBDA_ZERO")
        lam_inv = 0
        for k in range(q):
            lam_inv ^= (1 if acc_1 == k else 0) * self.inv_q[k]
        tracer.emit(b"OBLIV_TABLE_XOR", _enc_trace_u32(q))
        x_root = 0
        place = 1
        for kd in range(n_dig):
            x_root += ((acc_digs[kd] * lam_inv) % q) * place
            place *= q
        out_reg_box[0] ^= x_root
        tracer.emit(b"ROOT_BASEQ_READOUT_XOR", _enc_trace_u32(n_dig))
        _stream_snake(q - 1)
        if check_active_ref is not None and self.active_indices(tape_blocks, sigma) != check_active_ref:
            raise RuntimeError("ZERO_MAT_STREAM_ACTIVE_SET_BROKEN")
        return acc_1, tuple(acc_digs)


def _mv_f_generic(tag, i, j, N):
    return (i * i + 5 * i * j + 7 * j + tag * 11 + (i ^ j)) % N


def _mv_eval_generic(node, N):
    if node[0] == "leaf":
        return node[1]
    _, tag, L, R = node
    return _mv_f_generic(tag, _mv_eval_generic(L, N), _mv_eval_generic(R, N), N)


def run_module_6_general_r_and_live_r4_v44520():
    set_section("M6_SEC4_5_GENERAL_R_AND_LIVE_R4_V44520")
    records = []

    # 1. Universal General-r Antipodal Decoder Theorem across r = 2..5 + odd controls + gamma=41 regression
    decoder_specs = (
        ((2, 3), 7, 3),
        ((2, 3, 5), 31, 3),
        ((2, 3, 5, 7), 211, 2),
        ((2, 3, 5, 7, 11), 2311, 3),
    )
    dec_summary = {}
    dec211_exact = None
    for primes, q, gamma in decoder_specs:
        r = len(primes)
        m, idems, sm, gpow, coeffs = build_general_fq_decoder(primes, q, gamma)
        ord_ok = is_prime_exact(q) and ((q - 1) % m == 0) and (mult_order_mod_p(gamma, q) == m)
        idem_ok = (sum(idems) % m == 1) and all(
            (idems[j] % primes[k]) == (1 if j == k else 0)
            for j in range(r) for k in range(r)
        )
        odd_primes = primes[1:]
        g2 = (gamma * gamma) % q
        m_odd, _, _, _, coeffs_odd = build_general_fq_decoder(odd_primes, q, g2)
        inv2 = mod_inv_prime(2, q)
        q_even_poly = []
        for c_o in coeffs_odd:
            q_even_poly.append((c_o * inv2) % q)
            q_even_poly.append(0)
        q_even_poly.pop()
        prod_antip = tuple(_poly_mul_mod_p([1, 1], q_even_poly, q))
        paired_ok = all(coeffs[2 * k] == coeffs[2 * k + 1] for k in range(1 << (r - 1)))
        antip_ok = (prod_antip == coeffs) and (len(coeffs) == (1 << r)) and (coeffs[-1] != 0)
        evals = [_poly_eval_mod_p(coeffs, gpow[t], q) for t in range(m)]
        eval_ok = (
            evals[0] == 1
            and all(evals[s] == 0 for s in sm)
            and all(evals[t] != 0 for t in range(1, m) if t not in sm)
        )
        record_inner_witness(m)
        check(
            ord_ok and idem_ok and len(sm) == (1 << r) - 1
            and m == 2 * m_odd and paired_ok and antip_ok and eval_ok,
            f"sec4_genr_antipodal_decoder_r{r}_m{m}_q{q}_exact",
        )
        if r == 4:
            dec211_exact = coeffs
        dec_summary[f"r{r}_m{m}_q{q}"] = {"deg": len(coeffs) - 1, "c0": coeffs[0], "c_top": coeffs[-1]}

    want_dec211 = (45, 45, 172, 172, 148, 148, 41, 41, 200, 200, 15, 15, 119, 119, 210, 210)
    _, _, _, _, dec211_g41 = build_general_fq_decoder((2, 3, 5, 7), 211, 41)
    want_dec211_g41 = (88, 88, 71, 71, 192, 192, 165, 165, 37, 37, 71, 71, 95, 95, 20, 20)
    check(
        dec211_exact == want_dec211
        and mult_order_mod_p(41, 211) == 210
        and dec211_g41 == want_dec211_g41
        and all(dec211_g41[2 * k] == dec211_g41[2 * k + 1] for k in range(8))
        and len(set(dec211_g41)) == 7,
        "sec4_genr_r4_m210_q211_dec15_g2_pinned_and_g41_7distinct_regression",
    )

    odd_nc_ok = True
    for o_primes, q, gamma in (((3, 5), 31, 9), ((3, 5, 7), 211, 4)):
        _, _, sm_o, gpow_o, c_o = build_general_fq_decoder(o_primes, q, gamma)
        val_m1 = _poly_eval_mod_p(c_o, q - 1, q)
        if val_m1 == 0 or _poly_eval_mod_p(c_o, 1, q) != 1:
            odd_nc_ok = False
        if not all(_poly_eval_mod_p(c_o, gpow_o[s], q) == 0 for s in sm_o):
            odd_nc_ok = False
    check(odd_nc_ok, "sec4_genr_negctrl_odd_moduli_m15_m105_no_1plusX_factor")

    m210, idems210, S210 = canonical_sm_set((2, 3, 5, 7))
    lucas210_ok = (idems210 == (105, 70, 126, 120)) and (len(S210) == 15)
    for exps in ((1, 1, 1, 1), (2, 1, 1, 1), (1, 2, 1, 1)):
        w = (1 << exps[0]) * int_pow(3, exps[1]) * int_pow(5, exps[2]) * int_pow(7, exps[3])
        off = set()
        for k in range(w):
            v = grolmusz_general_poly(k, (2, 3, 5, 7), exps, m210, idems210)
            if k == w - 1:
                if v != 0:
                    lucas210_ok = False
            else:
                off.add(v)
        if off != S210:
            lucas210_ok = False
        record_inner_witness(w)
    check(lucas210_ok, "sec4_genr_lucas_crt_m210_w210_420_630_hits_all15_S210")

    # 2. Universal 1-Bit MSB Mask Theorem (exhaustively through ALL 8,388,608 ambient blocks at q = 2311!),
    #    Optimal c_q-Bit Subgroup M_q, q=5 R=1 non-minimality control, & V_44520 equivariance / 3-shear
    mask_theory_ok = True
    mask_table = {}
    for q in (3, 5, 7, 11, 13, 17, 31, 61, 211, 2311):
        vq = q * q - 1
        wq = ilog2_ceil(vq)
        Wq = 1 << wq
        sq = ctz_int(vq)
        cq = wq - sq
        uq = vq >> sq
        if sq < 3 or (2 * vq <= Wq) or ((uq & 1) == 0):
            mask_theory_ok = False
        msb = 1 << (wq - 1)
        for b in range(Wq):
            if not (b < vq or (b ^ msb) < vq):
                mask_theory_ok = False
                break
        record_inner_witness(Wq)
        mask_table[q] = (wq, sq, cq, f"{uq}/{1 << cq}")

    subgrp_unif_ok = True
    for q_u in (3, 5, 7, 17, 31):
        vq_u = q_u * q_u - 1
        wq_u = ilog2_ceil(vq_u)
        sq_u = ctz_int(vq_u)
        cq_u = wq_u - sq_u
        uq_u = vq_u >> sq_u
        masks_u = tuple(h << sq_u for h in range(1 << cq_u))
        for b in range(1 << wq_u):
            cnt_u = 0
            for sig_u in masks_u:
                if (b ^ sig_u) < vq_u:
                    cnt_u += 1
            if cnt_u != uq_u:
                subgrp_unif_ok = False
                break
        record_inner_witness(1 << wq_u)
    masks_211 = tuple(h << 3 for h in range(1 << 13))
    for b_211 in (0, 1, 7, 8, 11752, 32767, 32768, 44519, 44520, 50000, 55134, 65535):
        cnt_211 = sum(1 for sig_u in masks_211 if (b_211 ^ sig_u) < 44520)
        if cnt_211 != 5565:
            subgrp_unif_ok = False
    record_inner_witness(12 * 8192)

    vq211 = 211 * 211 - 1
    k_ladder = {}
    for k_bits in (1, 2, 3, 4, 5, 13):
        shift = 16 - k_bits
        q_cnt = vq211 >> shift
        k_ladder[k_bits] = f"{q_cnt}/{1 << k_bits}"
    k_suff_q5_r1 = ceil_div_int(32 * 1, 24)
    q5_masks = (0, 8, 16, 24)
    q5_k1_all_ok = all(max((1 if (b ^ sig_5) < 24 else 0) for sig_5 in q5_masks) == 1 for b in range(32))
    check(
        mask_theory_ok and subgrp_unif_ok
        and mask_table[3] == (3, 3, 0, "1/1")
        and mask_table[7] == (6, 4, 2, "3/4")
        and mask_table[31] == (10, 6, 4, "15/16")
        and mask_table[211] == (16, 3, 13, "5565/8192")
        and mask_table[2311] == (23, 4, 19, "333795/524288")
        and k_ladder == {1: "1/2", 2: "2/4", 3: "5/8", 4: "10/16", 5: "21/32", 13: "5565/8192"}
        and k_suff_q5_r1 == 2 and q5_k1_all_ok,
        "sec5_genr_universal_1bit_msb_through_q2311_cq_subgroup_and_q5_nonminimality",
    )

    inv211 = tuple(0 if a == 0 else mod_inv_prime(a, 211) for a in range(211))
    bij211_ok = True
    for v in range(44520):
        x = (v + 1) // 211
        y = (v + 1) % 211
        if (x == 0 and y == 0) or (211 * x + y - 1 != v):
            bij211_ok = False
            break
    record_inner_witness(44520)

    def _psi211(x, y):
        return x if x != 0 else inv211[y]

    eq211_ok = True
    sample_pairs = (
        [(0, y) for y in range(1, 211)]
        + [(x, 0) for x in range(1, 211)]
        + [(x, (7 * x + 13) % 211) for x in range(1, 211)]
    )
    for x, y in sample_pairs:
        pv = _psi211(x, y)
        for g in range(1, 211):
            gi = inv211[g]
            gx = (g * x) % 211
            gy = (gi * y) % 211
            if (gx == 0 and gy == 0) or _psi211(gx, gy) != (g * pv) % 211:
                eq211_ok = False
                break
        if not eq211_ok:
            break
    record_inner_witness(len(sample_pairs) * 210)

    sl2_211_ok = True
    sl2_pts = (
        (0, 0), (0, 1), (1, 0), (1, 1), (0, 210), (210, 0), (210, 210), (17, 193),
        (53, 109), (105, 70), (126, 120), (2, 106), (3, 71), (5, 42), (7, 30), (11, 19),
    )
    for g in range(1, 211):
        gi = inv211[g]
        for mu, ze in sl2_pts:
            x, y = mu, ze
            y = (y + g * x) % 211
            x = (x - gi * y) % 211
            y = (y + g * x) % 211
            x, y = y, (-x) % 211
            if x != (g * mu) % 211 or y != (gi * ze) % 211:
                sl2_211_ok = False
                break
        if not sl2_211_ok:
            break
    record_inner_witness(210 * len(sl2_pts))
    check(bij211_ok and eq211_ok and sl2_211_ok, "sec5_genr_v44520_bijection_44520_equivariance_132300_sl2_3shear")

    # 3. Unified General-(r, m, q) 3-Register Engine live at r = 2, 3, 4 (V_44520 + gamma = 41 probe!)
    mv210_576 = build_crt_sum_general_mv((2, 3, 5, 7), (2, 3, 5, 7), use_extra_row=True)
    mv210_24 = build_crt_sum_general_mv((2, 3, 5, 7), (2, 2, 2, 3), use_extra_row=False)

    for mv_obj, want_N, want_d in ((mv210_576, 576, 17), (mv210_24, 24, 9)):
        N_c, d_c = mv_obj["N"], mv_obj["d"]
        diag_ok = True
        off_s = set()
        V_mat = mv_obj["V_mat"]
        for i, ui in enumerate(mv_obj["U_nz"]):
            for j in range(N_c):
                vj = V_mat[j]
                ip = sum(coeff * vj[l] for l, coeff in ui) % 210
                if i == j:
                    if ip != 0:
                        diag_ok = False
                else:
                    off_s.add(ip)
        record_inner_witness(N_c * N_c)
        check(
            N_c == want_N and d_c == want_d and N_c > d_c and diag_ok and off_s == S210
            and (want_N != 24 or mv_obj["is_binary_v"]),
            f"sec4_genr_crt_sum_m210_exhaustive_N{want_N}_d{want_d}_all15_S210",
        )

    mv6_12 = build_crt_sum_general_mv((2, 3), (2, 3), use_extra_row=True)
    mv30_30 = build_crt_sum_general_mv((2, 3, 5), (2, 3, 5), use_extra_row=False)
    eng_r2 = GeneralCatalyticMVEngine((2, 3), 7, 3, mv6_12, mask_mode="msb1")
    eng_r3 = GeneralCatalyticMVEngine((2, 3, 5), 31, 3, mv30_30, mask_mode="msb1")
    eng_r4_msb = GeneralCatalyticMVEngine((2, 3, 5, 7), 211, 2, mv210_24, mask_mode="msb1")
    eng_r4_opt = GeneralCatalyticMVEngine((2, 3, 5, 7), 211, 2, mv210_24, mask_mode="optimal")
    eng_r4_g41 = GeneralCatalyticMVEngine((2, 3, 5, 7), 211, 41, mv210_24, mask_mode="msb1")

    check(
        eng_r2.branch_factor == 80 and eng_r2.wrap_alpha == 3
        and eng_r3.branch_factor == 320 and eng_r3.wrap_alpha == 23
        and eng_r4_msb.branch_factor == 1280 and eng_r4_msb.wrap_alpha == 195
        and eng_r4_msb.required_blocks(27) == 54
        and eng_r4_opt.required_blocks(27) == 40
        and eng_r4_g41.branch_factor == 1280 and len(set(eng_r4_g41.dec_c)) == 7,
        "sec5_genr_unified_engine_params_r2_r3_r4_branching_wraparound_exact",
    )

    r23_ok = True
    for eng_cur, leaf_pair in ((eng_r2, (3, 10)), (eng_r3, (5, 23))):
        N_cur = eng_cur.mv["N"]
        d_cur = eng_cur.mv["d"]
        ft_cur = {1: tuple(tuple(_mv_f_generic(1, i, j, N_cur) for j in range(N_cur)) for i in range(N_cur))}
        nd_cur = ("int", 1, ("leaf", leaf_pair[0]), ("leaf", leaf_pair[1]))
        want_v = _mv_eval_generic(nd_cur, N_cur)
        K_cur = eng_cur.required_blocks(3 * d_cur)
        buf = [(eng_cur.W_q - 1) - (t % 7) for t in range(K_cur)]
        snap = list(buf)
        sig = eng_cur.find_mask(buf, 3 * d_cur)
        act = eng_cur.active_indices(buf, sig)
        rsl = (act[:d_cur], act[d_cur : 2 * d_cur], act[2 * d_cur : 3 * d_cur])
        out_b = [0]
        a1_f, ad_f = eng_cur.root_extract_rev_3reg(ft_cur, nd_cur, out_b, rsl, buf, sig, check_active_ref=act)
        z_d = (0,) * _base_q_digits_needed(N_cur, eng_cur.q)
        if sig != eng_cur.msb_mask or out_b[0] != want_v or a1_f != 0 or ad_f != z_d or buf != snap:
            r23_ok = False
        a1_i, ad_i = eng_cur.root_extract_rev_3reg(ft_cur, nd_cur, out_b, rsl, buf, sig, check_active_ref=act)
        if out_b[0] != 0 or a1_i != 0 or ad_i != z_d or buf != snap:
            r23_ok = False
    record_inner_witness(4)
    check(r23_ok, "sec5_genr_unified_engine_live_r2_and_r3_msb1_U_root_rev_fwd_inv_exact")

    f_tabs24 = {1: tuple(tuple(_mv_f_generic(1, i, j, 24) for j in range(24)) for i in range(24))}
    t24_a = ("int", 1, ("leaf", 7), ("leaf", 19))
    t24_b = ("int", 1, ("leaf", 4), ("leaf", 21))
    want24_a = _mv_eval_generic(t24_a, 24)
    want24_b = _mv_eval_generic(t24_b, 24)
    check(
        (want24_a, want24_b) == (14, 11) and (want24_a & 1, want24_b & 1) == (0, 1),
        "sec5_genr_r4_v44520_tree_roots_14_11_and_parities_0_1_pinned",
    )

    r4_mul_ok = True
    r4_mul_summary = {}
    for mode_lbl, eng_cur, raw_tape in (
        ("msb1_sig0", eng_r4_msb, [t * 31 for t in range(54)]),
        ("msb1_sig32768", eng_r4_msb, [50000 + (t * 23) % 15000 for t in range(54)]),
        ("opt13_k40_adv", eng_r4_opt, [44520 + (t * 101) % 21000 for t in range(40)]),
    ):
        buf = list(raw_tape)
        snap = list(raw_tape)
        sig = eng_cur.find_mask(buf, 27)
        act = eng_cur.active_indices(buf, sig)
        rsl = (act[:9], act[9:18], act[18:27])
        orig_r0 = [eng_cur.read_slot(buf, sig, t) for t in rsl[0]]
        orig_r1 = [buf[t] for t in rsl[1]]
        orig_r2 = [buf[t] for t in rsl[2]]
        st = {"calls": 0}
        lam_f = eng_cur.mul_node_reused_3reg(
            f_tabs24, t24_a, 1, rsl, 0, 1, 2, buf, sig, stats=st, check_active_ref=act,
        )
        after_r0 = [eng_cur.read_slot(buf, sig, t) for t in rsl[0]]
        # Finding #12: Verify BOTH scratch registers AND all untouched tape blocks immediately AFTER forward mul, BEFORE inverse!
        rsl0_set = frozenset(rsl[0])
        fwd_scratch_untouched_ok = (
            [buf[t] for t in rsl[1]] == orig_r1
            and [buf[t] for t in rsl[2]] == orig_r2
            and all(buf[t] == snap[t] for t in range(len(buf)) if t not in rsl0_set)
        )
        want_r0 = [
            (
                (orig_r0[l][0] * eng_cur.gpow[mv210_24["V_mat"][want24_a][l]]) % 211,
                (orig_r0[l][1] * eng_cur.gpow[(-mv210_24["V_mat"][want24_a][l]) % 210]) % 211,
            )
            for l in range(9)
        ]
        lam_u = eng_cur.mul_node_reused_3reg(
            f_tabs24, t24_a, 209, rsl, 0, 1, 2, buf, sig, check_active_ref=act,
        )
        if (
            lam_f != 0 or lam_u != 0 or st["calls"] != 1281
            or not fwd_scratch_untouched_ok
            or after_r0 != want_r0
            or [buf[t] for t in rsl[1]] != orig_r1
            or [buf[t] for t in rsl[2]] != orig_r2
            or buf != snap
            or (sig ^ eng_cur.find_mask(buf, 27)) != 0
        ):
            r4_mul_ok = False
        r4_mul_summary[mode_lbl] = {
            "K": len(raw_tape),
            "sigma": sig,
            "calls": st["calls"],
            "x0_events": st.get("mid_shear_x_zero_events", 0),
        }
    record_inner_witness(6)
    check(
        r4_mul_ok
        and r4_mul_summary["msb1_sig0"] == {"K": 54, "sigma": 0, "calls": 1281, "x0_events": 12}
        and r4_mul_summary["msb1_sig32768"] == {"K": 54, "sigma": 32768, "calls": 1281, "x0_events": 10}
        and r4_mul_summary["opt13_k40_adv"] == {"K": 40, "sigma": 4096, "calls": 1281, "x0_events": 6},
        "sec5_genr_r4_v44520_h1_3reg_mul_calls1281_msb1_and_opt13_x0_pinned",
    )

    tape_r4_reg = [55134] * 28 + [0] * 26
    snap_r4_reg = list(tape_r4_reg)
    sig0_r4 = eng_r4_msb.find_mask(tape_r4_reg, 27)
    act0_r4 = eng_r4_msb.active_indices(tape_r4_reg, sig0_r4)
    rsl_r4 = (act0_r4[:9], act0_r4[9:18], act0_r4[18:27])
    rc_r4_f = eng_r4_msb.mul_node_reused_3reg(
        f_tabs24, ("leaf", 0), 1, rsl_r4, 0, 1, 2, tape_r4_reg, sig0_r4, check_active_ref=act0_r4,
    )
    act_mid_r4 = eng_r4_msb.active_indices(tape_r4_reg, sig0_r4)
    sig_mid_r4 = eng_r4_msb.find_mask(tape_r4_reg, 27)
    mid_slot0 = tape_r4_reg[0]
    rc_r4_i = eng_r4_msb.mul_node_reused_3reg(
        f_tabs24, ("leaf", 0), 209, rsl_r4, 0, 1, 2, tape_r4_reg, sig0_r4, check_active_ref=act0_r4,
    )
    sig_fin_r4 = eng_r4_msb.find_mask(tape_r4_reg, 27)
    check(
        sig0_r4 == 32768 and rc_r4_f == 0 and mid_slot0 == 33084
        and act_mid_r4 == act0_r4
        and sig_mid_r4 == 0 and sig_mid_r4 != sig0_r4
        and rc_r4_i == 0 and tape_r4_reg == snap_r4_reg and sig_fin_r4 == 32768,
        "sec5_genr_r4_v44520_fixed_stored_mask_invariant_vs_canonical_shift",
    )

    # Live r = 4 (V_44520) zero-clean-target U_root_rev (512 child calls/invocation),
    # across msb1, opt13, AND independently probed at alternative primitive root gamma = 41!
    r4_root_ok = True
    for eng_cur, raw_tape in (
        (eng_r4_msb, [0] * 54),
        (eng_r4_msb, [65535] * 54),
        (eng_r4_opt, [44520 + (t * 101) % 21000 for t in range(40)]),
        (eng_r4_g41, [50000 + (t * 29) % 15000 for t in range(54)]),
    ):
        buf = list(raw_tape)
        snap = list(raw_tape)
        sig = eng_cur.find_mask(buf, 27)
        act = eng_cur.active_indices(buf, sig)
        rsl = (act[:9], act[9:18], act[18:27])
        out_b = [0]
        st_r = {"calls": 0}
        a1_f, ad_f = eng_cur.root_extract_rev_3reg(
            f_tabs24, t24_a, out_b, rsl, buf, sig, stats=st_r, check_active_ref=act,
        )
        if out_b[0] != want24_a or a1_f != 0 or ad_f != (0,) or st_r["calls"] != 512 or buf != snap:
            r4_root_ok = False
        a1_i, ad_i = eng_cur.root_extract_rev_3reg(
            f_tabs24, t24_a, out_b, rsl, buf, sig, check_active_ref=act,
        )
        if out_b[0] != 0 or a1_i != 0 or ad_i != (0,) or buf != snap or (sig ^ eng_cur.find_mask(buf, 27)) != 0:
            r4_root_ok = False
    # Also exercise height-0 leaf root with check_active_ref on general-q engine
    buf_lf = [0] * 54
    act_lf = eng_r4_msb.active_indices(buf_lf, 0)
    ob_lf = [0]
    a1_lf, ad_lf = eng_r4_msb.root_extract_rev_3reg(f_tabs24, ("leaf", 5), ob_lf, None, buf_lf, 0, check_active_ref=act_lf)
    if ob_lf[0] != 5 or a1_lf != 0 or ad_lf != (0,) or buf_lf != [0] * 54:
        r4_root_ok = False
    record_inner_witness(9)
    check(r4_root_ok, "sec5_genr_r4_v44520_zero_clean_target_U_root_rev_calls512_incl_gamma41_probe")

    # Multi-byte fixed-width trace-descriptor regressions at q = 211 (opt13, 8192 masks, sigma = 4096 > 255)
    # and q = 2311 > 255 (oblivious_psi_traced in both coarse and fine trace modes)!
    mb_trace_ok = True
    opt13_tape_tr = [44520 + (t * 101) % 21000 for t in range(40)]
    for ft_mode in (False, True):
        tr_211 = ReversibleGateTracer()
        sig_t, mh_t = eng_r4_opt.oblivious_find_mask_traced(opt13_tape_tr, 27, tracer=tr_211, fine_trace=ft_mode)
        sr_t, mhr_t, fr_t = eng_r4_opt.oblivious_uncompute_mask_traced(
            opt13_tape_tr, 27, sig_t, mh_t, tracer=tr_211, fine_trace=ft_mode,
        )
        if (
            sig_t != 4096 or len(mh_t) != 8192 or sr_t != 0 or fr_t != 0
            or any(v != 0 for v in mhr_t) or tr_211.total_gates <= 0 or len(tr_211.digest()) != 64
        ):
            mb_trace_ok = False
    mv_stub_2311 = {"d": 1, "N": 1, "U_nz": (((0, 1),),), "V_mat": ((0,),)}
    eng_q2311 = GeneralCatalyticMVEngine((2, 3, 5, 7, 11), 2311, 3, mv_stub_2311, mask_mode="msb1", build_vq_tables=False)
    want_inv17_2311 = mod_inv_prime(17, 2311)
    for ft_mode in (False, True):
        tr_2311 = ReversibleGateTracer()
        p0 = eng_q2311.oblivious_psi_traced(0, 17, tracer=tr_2311, fine_trace=ft_mode)
        p1 = eng_q2311.oblivious_psi_traced(17, 42, tracer=tr_2311, fine_trace=ft_mode)
        p2 = eng_q2311.oblivious_psi_traced(2310, 0, tracer=tr_2311, fine_trace=ft_mode)
        if p0 != want_inv17_2311 or p1 != 17 or p2 != 2310 or tr_2311.total_gates != (6 if ft_mode else 3):
            mb_trace_ok = False
    record_inner_witness(10)
    check(mb_trace_ok, "sec5_genr_multibyte_trace_q211_opt13_and_q2311_psi_regressions")

    r4_cats = (
        tuple([t * 19 for t in range(54)]),
        tuple([50000 + (t * 23) % 15000 for t in range(54)]),
    )
    r4_beta = (QO_INV_SQRT2, qo_mul(QO_OMEGA, QO_INV_SQRT2))
    r4_st_mid = {}
    r4_st_kick = {}
    r4_coh_ok = True
    for ix, (tr, want_r) in enumerate(((t24_a, want24_a), (t24_b, want24_b))):
        for ic, ct in enumerate(r4_cats):
            amp = qo_mul(QO_INV_SQRT2, r4_beta[ic])
            buf = list(ct)
            sig = eng_r4_msb.find_mask(buf, 27)
            act = eng_r4_msb.active_indices(buf, sig)
            rsl = (act[:9], act[9:18], act[18:27])
            out_b = [0]
            a1_1, ad_1 = eng_r4_msb.root_extract_rev_3reg(
                f_tabs24, tr, out_b, rsl, buf, sig, check_active_ref=act,
            )
            cat_mid = tuple(buf)
            sig_un1 = sig ^ eng_r4_msb.find_mask(cat_mid, 27)
            if out_b[0] != want_r or a1_1 != 0 or ad_1 != (0,) or sig_un1 != 0 or cat_mid != ct:
                r4_coh_ok = False
            r4_st_mid[((ix, out_b[0], a1_1, ad_1, sig_un1), cat_mid)] = qo_add(
                r4_st_mid.get(((ix, out_b[0], a1_1, ad_1, sig_un1), cat_mid), QO_ZERO), amp
            )
            ph = out_b[0] & 1
            amp_p = qo_neg(amp) if ph else amp
            a1_2, ad_2 = eng_r4_msb.root_extract_rev_3reg(
                f_tabs24, tr, out_b, rsl, buf, sig, check_active_ref=act,
            )
            cat_fin = tuple(buf)
            sig_un2 = sig ^ eng_r4_msb.find_mask(cat_fin, 27)
            r4_st_kick[((ix, out_b[0], a1_2, ad_2, sig_un2), cat_fin)] = qo_add(
                r4_st_kick.get(((ix, out_b[0], a1_2, ad_2, sig_un2), cat_fin), QO_ZERO), amp_p
            )
    record_inner_witness(8)
    rho_r4 = _reduced_cat_dm_from_branch_dict(r4_st_mid, {r4_cats[0]: 0, r4_cats[1]: 1}, 2)
    r4_kb_ok = all(
        r4_st_kick.get(((ix, 0, 0, (0,), 0), r4_cats[ic]), QO_ZERO)
        == qo_mul(qo_neg(QO_INV_SQRT2) if (ix == 1) else QO_INV_SQRT2, r4_beta[ic])
        for ix in range(2) for ic in range(2)
    ) and len(r4_st_kick) == 4
    check(
        r4_coh_ok
        and dm_pure_fidelity_qo(rho_r4, r4_beta) == QO_ONE
        and dm_purity_qo(rho_r4) == QO_ONE
        and r4_kb_ok,
        "sec5_genr_r4_v44520_4branch_coherent_U_root_rev_fwd_kickback_inv_fid1",
    )

    buf_nc = [0] * 54
    sig_nc = eng_r4_msb.find_mask(buf_nc, 27)
    act_nc = eng_r4_msb.active_indices(buf_nc, sig_nc)
    rsl_nc = (act_nc[:9], act_nc[9:18], act_nc[18:27])
    bad_dec211 = eng_r4_msb.dec_c[:15] + (0,)
    out_nc1 = [0]
    nc1_ok = False
    try:
        eng_r4_msb.root_extract_rev_3reg(f_tabs24, t24_a, out_nc1, rsl_nc, list(buf_nc), sig_nc, dec_override=bad_dec211)
        nc1_ok = (out_nc1[0] != want24_a)
    except _ZeroDenominatorError as exc_nc1:
        nc1_ok = ("GENERAL_VQ_ROOT_LAMBDA_ZERO" in str(exc_nc1))
    bad_u = list(mv210_24["U_nz"])
    bad_u[0] = ((0, 2),) + tuple((l, c) for (l, c) in bad_u[0] if l != 0)
    out_nc2 = [0]
    nc2_ok = False
    try:
        eng_r4_msb.root_extract_rev_3reg(f_tabs24, t24_a, out_nc2, rsl_nc, list(buf_nc), sig_nc, u_override=tuple(bad_u))
        nc2_ok = (out_nc2[0] != want24_a)
    except _ZeroDenominatorError as exc_nc2:
        nc2_ok = ("GENERAL_VQ_ROOT_LAMBDA_ZERO" in str(exc_nc2))
    # Direct root-level zero-denominator negative control on general-q reversible-root engine
    gen_root_zero_den_caught = False
    try:
        eng_r4_msb.root_extract_rev_3reg(
            f_tabs24, t24_a, [0], rsl_nc, list(buf_nc), sig_nc, dec_override=(0,) * 16,
        )
    except _ZeroDenominatorError as exc_rzg:
        gen_root_zero_den_caught = ("GENERAL_VQ_ROOT_LAMBDA_ZERO" in str(exc_rzg))
    # Mutation control: GeneralCatalyticMVEngine.mul_node_reused_3reg MUST catch nonzero child residual!
    gen_child_res_caught = False
    try:
        ft_r2_mut = {1: tuple(tuple(_mv_f_generic(1, i, j, 12) for j in range(12)) for i in range(12))}
        nd_r2_h2_mut = ("int", 1, ("int", 1, ("leaf", 2), ("leaf", 7)), ("leaf", 5))
        buf_r2_mut = [0] * eng_r2.required_blocks(15)
        act_r2_mut = eng_r2.active_indices(buf_r2_mut, 0)
        rsl_r2_mut = (act_r2_mut[:5], act_r2_mut[5:10], act_r2_mut[10:15])
        eng_r2.mul_node_reused_3reg(
            ft_r2_mut, nd_r2_h2_mut, 1, rsl_r2_mut, 0, 1, 2, buf_r2_mut, 0,
            check_active_ref=act_r2_mut, corrupt_child_lam=True,
        )
    except _ChildResidualError as exc_gen:
        gen_child_res_caught = ("GENERAL_VQ_CHILD_" in str(exc_gen) and "RESIDUAL_NONZERO" in str(exc_gen))
    check(
        nc1_ok and nc2_ok and gen_root_zero_den_caught and gen_child_res_caught,
        "sec5_genr_negctrls_r4_v44520_omitted_c15_nonS210_root_zero_denom_and_child_residual",
    )

    # 4. 4-Prime Global Integer Crossover at (3, 2, 1, 1), n = 5040 + Admissibility/Domain Guards + Colex Streaming
    # Boundary & domain-guard regressions on crossover optimizers (n' >= w', k == 0, r >= 2)
    xover_dom_ok = True
    d1_m6, p1_m6, _, _, _, _, _, _ = prove_exact_m6_global_min_dim_for_N(1)
    d1_gen, p1_gen, _, _, _, _, _ = prove_exact_specified_grolmusz_global_min(1, (2, 3))
    if not (d1_m6 == 22 and p1_m6 == (1, 1, 6) and d1_gen == 22 and p1_gen == (1, 1, 6)):
        xover_dom_ok = False
    for bad_call in (
        lambda: _min_n_for_binom_ge(0, 2),
        lambda: _min_n_for_binom_ge(-1, 1),
        lambda: _min_n_for_binom_ge(1, 0),
        lambda: prove_exact_m6_global_min_dim_for_N(0),
        lambda: prove_exact_specified_grolmusz_global_min(10, (2,)),
        lambda: prove_exact_specified_grolmusz_global_min(0, (2, 3)),
    ):
        caught_ve = False
        try:
            bad_call()
        except ValueError:
            caught_ve = True
        if not caught_ve:
            xover_dom_ok = False
    if _min_n_for_binom_ge(0, 1) != 0:
        xover_dom_ok = False
    record_inner_witness(9)
    check(xover_dom_ok, "sec5_genr_crossover_helper_admissibility_n_ge_w_and_domain_guards")

    N_210, d_210, w_210 = grolmusz_general_dim_and_N(5040, (2, 3, 5, 7), (3, 2, 1, 1))
    bf15 = binom_int(d_210 + 15, 15)
    d30_opt, p30_opt, stop30, t30_1, t30_2, chk30, tie30 = prove_exact_specified_grolmusz_global_min(N_210, (2, 3, 5))
    d6_opt, p6_opt, stop6, t6_1, t6_2, chk6, tie6 = prove_exact_specified_grolmusz_global_min(N_210, (2, 3))
    n_lb_210 = ilog2_ceil(N_210)
    check(
        w_210 == 2520
        and N_210.bit_length() == 5034
        and d_210 == 10284911256951922088217391 and d_210.bit_length() == 84
        and bf15.bit_length() == 1207
        and (N_210.bit_length() - bf15.bit_length()) == 3827
        and stop30 <= (n_lb_210 // 2)
        and t30_1 > d30_opt and t30_1.bit_length() == 161
        and t30_2 > d30_opt and t30_2.bit_length() == 5031
        and d30_opt == 14599984316887866931719724300488072852116938961
        and d30_opt.bit_length() == 154
        and (d30_opt.bit_length() - d_210.bit_length()) == 70
        and (d30_opt // d_210) == 1419553747439409346335
        and p30_opt == (3, 2, 1, 2219395)
        and stop30 == 17 and chk30 == 8 and tie30 == 1
        and stop6 <= (n_lb_210 // 2)
        and t6_1 > d6_opt and t6_1.bit_length() == 333
        and t6_2 > d6_opt and t6_2.bit_length() == 5031
        and d6_opt.bit_length() == 328
        and (d6_opt.bit_length() - d_210.bit_length()) == 244
        and p6_opt == (5, 3, 18616)
        and stop6 == 40 and chk6 == 15 and tie6 == 1,
        "sec4_genr_exact_4prime_global_crossover_n5040_unique_vs_bf15_m30_and_m6",
    )

    stream_mem_ok = True
    for rk_chk in (0, 1, 15, 31):
        ref_sub = colex_unrank_subset(rk_chk, 209, 212)
        if len(ref_sub) != 209 or colex_rank_subset(ref_sub) != rk_chk:
            stream_mem_ok = False
        ref_set = frozenset(ref_sub)
        for el in range(212):
            if stream_colex_member(el, rk_chk, 209, 212) != (el in ref_set):
                stream_mem_ok = False
                break
    stream_ranks = (0, 1, 5, 11, 20, 31)
    stream_mv_ok = True
    for rk_a in stream_ranks:
        for rk_b in stream_ranks:
            inter_sz = stream_colex_intersection_size(rk_a, rk_b, 209, 212)
            ip_p = grolmusz_general_poly(inter_sz, (2, 3, 5, 7), (1, 1, 1, 1), m210, idems210)
            if rk_a == rk_b:
                if ip_p != 0:
                    stream_mv_ok = False
            elif ip_p not in S210:
                stream_mv_ok = False
    record_inner_witness(4 * 212 + 36)
    check(stream_mem_ok and stream_mv_ok, "sec4_genr_streaming_colex_membership_and_mv_pairs_m210_n212")

    bal_r_table = {}
    bal_r_ok = True
    prime_tuples = ((2, 3), (2, 3, 5), (2, 3, 5, 7), (2, 3, 5, 7, 11))
    exact_L = 100000
    row_bits = []
    for p_tup in prime_tuples:
        r_cur = len(p_tup)
        M_val = p_tup[-1]
        while (int_pow(M_val, r_cur) - 1) * ilog2_floor(M_val) < exact_L:
            M_val += 1
        if M_val > p_tup[-1] and (int_pow(M_val - 1, r_cur) - 1) * ilog2_floor(M_val - 1) >= exact_L:
            bal_r_ok = False
        exps = []
        w_cur = 1
        for p_j in p_tup:
            a_j = 1
            while int_pow(p_j, a_j) < M_val:
                a_j += 1
            exps.append(a_j)
            w_cur *= int_pow(p_j, a_j)
        n_cur = M_val * w_cur
        r_max = max(int_pow(p_j, a_j) - 1 for p_j, a_j in zip(p_tup, exps))
        d_exact = sum(binom_int(n_cur, s_deg) for s_deg in ({0} | {int_pow(p_j, a_j) - 1 for p_j, a_j in zip(p_tup, exps)}))
        n_lb_bits = (w_cur - 1) * ilog2_floor(M_val)
        if n_lb_bits < exact_L or r_max >= (n_cur // 2):
            bal_r_ok = False
        row_bits.append(d_exact.bit_length())
        bal_r_table[f"L100k_r{r_cur}"] = (M_val, tuple(exps), n_cur, d_exact.bit_length(), n_lb_bits)
    if not (row_bits[2] < row_bits[1] < row_bits[0] and row_bits[3] < row_bits[1]):
        bal_r_ok = False

    L_big = 1 << 30
    big_ubs = []
    for p_tup in prime_tuples:
        r_cur = len(p_tup)
        lo_m, hi_m = p_tup[-1], 2
        while (int_pow(hi_m, r_cur) - 1) * ilog2_floor(hi_m) < L_big:
            hi_m *= 2
        while lo_m < hi_m:
            mid_m = (lo_m + hi_m) // 2
            if (int_pow(mid_m, r_cur) - 1) * ilog2_floor(mid_m) >= L_big:
                hi_m = mid_m
            else:
                lo_m = mid_m + 1
        M_val = lo_m
        exps = []
        w_cur = 1
        for p_j in p_tup:
            a_j = 1
            while int_pow(p_j, a_j) < M_val:
                a_j += 1
            exps.append(a_j)
            w_cur *= int_pow(p_j, a_j)
        n_cur = M_val * w_cur
        r_max = max(int_pow(p_j, a_j) - 1 for p_j, a_j in zip(p_tup, exps))
        ub_bits = ilog2_ceil(r_cur + 1) + r_max * ilog2_ceil(n_cur)
        big_ubs.append(ub_bits)
        bal_r_table[f"L2p30_r{r_cur}_ub"] = (M_val, tuple(exps), ub_bits)
    if not (big_ubs[3] < big_ubs[2] < big_ubs[1] < big_ubs[0]):
        bal_r_ok = False
    check(bal_r_ok, "sec4_genr_balanced_family_scaling_r2_to_r5_monotone_cascade", category="tradeoff_probe")

    records.append(f"DEC:{dec_summary}|XOVER:d210_{d_210.bit_length()}b_d30_{d30_opt.bit_length()}b_d6_{d6_opt.bit_length()}b|R4MUL:{r4_mul_summary}")
    return {
        "dec211_coeffs": dec211_exact,
        "mask_table": mask_table,
        "r4_mul_summary": r4_mul_summary,
        "crossover_n5040_a3211": {
            "N210_bits": N_210.bit_length(),
            "d210_exact": d_210,
            "d210_bits": d_210.bit_length(),
            "bf15_bits": bf15.bit_length(),
            "bf15_diff_bits": N_210.bit_length() - bf15.bit_length(),
            "d30_global_min_exact": d30_opt,
            "d30_global_min_bits": d30_opt.bit_length(),
            "d30_diff_bits": d30_opt.bit_length() - d_210.bit_length(),
            "d30_opt_params": p30_opt,
            "d30_stop": stop30,
            "d30_checked": chk30,
            "d6_global_min_bits": d6_opt.bit_length(),
            "d6_opt_params": p6_opt,
            "d6_stop": stop6,
            "d6_checked": chk6,
        },
        "balanced_r2_to_r5_table": bal_r_table,
        "digest": sha256("|".join(records).encode("utf-8")).hexdigest()[:16],
    }


# ===========================================================================
# MODULE 7 (SECTION 5.4): QUALIFIED FINITE MODEL-A TOY TM, GATHER GADGET,
#            FINITE BIJECTIVE BENNETT XOR CLEANUP, & SCHEDULE-DESCRIPTOR SUITE
# ===========================================================================

TOY_TM_DELTA = {
    (0, 0): (3, 1, 1),
    (0, 1): (2, 0, 1),
    (1, 0): (2, 0, 1),
    (1, 1): (3, 1, 1),
    (2, 0): (0, 1, -1),
    (2, 1): (1, 0, 1),
    (3, 0): (1, 0, -1),
    (3, 1): (0, 1, 1),
}


def run_toy_tm_direct(x_int):
    """Direct 4-step execution of strictly block-respecting 1-tape TM M_toy on 4-bit input x."""
    tape = [(x_int >> k) & 1 for k in range(4)]
    st = 0
    pos = 0
    blk2_idx = None
    for step in range(4):
        if step == 2:
            blk2_idx = pos // 2
        st, w, mv = TOY_TM_DELTA[(st, tape[pos])]
        tape[pos] = w
        pos += mv
    accept = 1 if st == 1 else 0
    return accept, blk2_idx, tuple(tape), st


def toy_tm_delta_rev_gate_circuit(st_q, sym_q):
    """Exact branchless Boolean transition formula matching TOY_TM_DELTA on all 8/8 entries
    (embedded reversibly as the input-preserving XOR oracle (st, sym, out) -> (st, sym, out ^ delta(st, sym)))."""
    p = (st_q >> 1) & 1
    qb = st_q & 1
    s = sym_q & 1
    w_o = qb ^ s ^ 1
    nst_o = ((p ^ 1) << 1) | (w_o ^ p)
    mv_o = 1 - ((p & (1 ^ s)) << 1)
    return nst_o, w_o, mv_o


def _toy_tm_independent_ref_oracle(tag, pi_graph, i_val, j_val):
    """Independent reference oracle built directly from TOY_TM_DELTA (no shared code with
    bennett_rev_block_sim_bijective or toy_tm_total_oracle), returning (val, is_valid_domain)."""
    if tag == 1:
        if not (0 <= i_val < 4 and j_val == 0):
            return 0, False
        cells = [i_val & 1, (i_val >> 1) & 1]
        st, pos = 0, 0
        for _ in range(2):
            st, w_sym, mv = TOY_TM_DELTA[(st, cells[pos])]
            cells[pos] = w_sym
            pos += mv
        cross = 1 if pos == 2 else 0
        if cross != pi_graph:
            return 0, True
        new_b0 = cells[0] | (cells[1] << 1)
        return 1 + 4 * (st & 1) + new_b0, True
    if not (1 <= i_val <= 8 and 0 <= j_val < 4):
        return 0, False
    code = i_val - 1
    st1 = (code >> 2) & 1
    upd_b0 = code & 3
    active_blk = upd_b0 if pi_graph == 0 else j_val
    cells = [active_blk & 1, (active_blk >> 1) & 1]
    st, pos = st1, 0
    for _ in range(2):
        st, w_sym, mv = TOY_TM_DELTA[(st, cells[pos])]
        cells[pos] = w_sym
        pos += mv
    return 2 - (st & 1), True


def bennett_rev_block_sim_bijective(blk_bits_2, st_in_bit, valid_in_bit=1, tracer=None):
    """Finite b=2 bijective Bennett reversible block simulator with XOR history storage and erasure."""
    c0 = blk_bits_2 & 1
    c1 = (blk_bits_2 >> 1) & 1
    st = st_in_bit & 1
    off = 0
    val = valid_in_bit & 1

    h_st0 = 0 ^ st
    h_off0 = 0 ^ off
    is_off1 = 1 if off == 1 else 0
    h_sym0 = 0 ^ ((1 - is_off1) * c0 + is_off1 * c1)
    h_val0 = 0 ^ val
    p0 = (h_st0 >> 1) & 1
    w0 = (h_st0 & 1) ^ h_sym0 ^ 1
    nst0 = ((p0 ^ 1) << 1) | (w0 ^ p0)
    mv0 = 1 - ((p0 & (1 ^ h_sym0)) << 1)
    ok0 = 1 if (0 <= h_off0 <= 1) else 0
    st ^= h_st0 ^ nst0
    c0 ^= (1 if h_off0 == 0 else 0) * (h_sym0 ^ w0)
    c1 ^= (1 if h_off0 == 1 else 0) * (h_sym0 ^ w0)
    off += mv0
    val ^= h_val0 ^ (h_val0 & ok0)
    if tracer is not None:
        tracer.emit(b"BIJ_BENNETT_STEP_FWD", b"\x00")

    h_st1 = 0 ^ st
    h_off1 = 0 ^ off
    is_off1 = 1 if off == 1 else 0
    h_sym1 = 0 ^ ((1 - is_off1) * c0 + is_off1 * c1)
    h_val1 = 0 ^ val
    p1 = (h_st1 >> 1) & 1
    w1 = (h_st1 & 1) ^ h_sym1 ^ 1
    nst1 = ((p1 ^ 1) << 1) | (w1 ^ p1)
    mv1 = 1 - ((p1 & (1 ^ h_sym1)) << 1)
    ok1 = 1 if (0 <= h_off1 <= 1) else 0
    st ^= h_st1 ^ nst1
    c0 ^= (1 if h_off1 == 0 else 0) * (h_sym1 ^ w1)
    c1 ^= (1 if h_off1 == 1 else 0) * (h_sym1 ^ w1)
    off += mv1
    val ^= h_val1 ^ (h_val1 & ok1)
    if tracer is not None:
        tracer.emit(b"BIJ_BENNETT_STEP_FWD", b"\x01")

    new_blk = c0 | (c1 << 1)
    st_out = st & 1
    cross_next = 1 if off == 2 else 0
    valid_out = val
    if tracer is not None:
        tracer.emit(b"BIJ_BENNETT_COPY_OUT", b"\x00")

    p1r = (h_st1 >> 1) & 1
    w1r = (h_st1 & 1) ^ h_sym1 ^ 1
    nst1r = ((p1r ^ 1) << 1) | (w1r ^ p1r)
    mv1r = 1 - ((p1r & (1 ^ h_sym1)) << 1)
    ok1r = 1 if (0 <= h_off1 <= 1) else 0
    val ^= h_val1 ^ (h_val1 & ok1r)
    off -= mv1r
    c0 ^= (1 if h_off1 == 0 else 0) * (h_sym1 ^ w1r)
    c1 ^= (1 if h_off1 == 1 else 0) * (h_sym1 ^ w1r)
    st ^= h_st1 ^ nst1r
    h_val1 ^= val
    is_off1 = 1 if off == 1 else 0
    h_sym1 ^= (1 - is_off1) * c0 + is_off1 * c1
    h_off1 ^= off
    h_st1 ^= st
    if tracer is not None:
        tracer.emit(b"BIJ_BENNETT_STEP_REV", b"\x01")

    p0r = (h_st0 >> 1) & 1
    w0r = (h_st0 & 1) ^ h_sym0 ^ 1
    nst0r = ((p0r ^ 1) << 1) | (w0r ^ p0r)
    mv0r = 1 - ((p0r & (1 ^ h_sym0)) << 1)
    ok0r = 1 if (0 <= h_off0 <= 1) else 0
    val ^= h_val0 ^ (h_val0 & ok0r)
    off -= mv0r
    c0 ^= (1 if h_off0 == 0 else 0) * (h_sym0 ^ w0r)
    c1 ^= (1 if h_off0 == 1 else 0) * (h_sym0 ^ w0r)
    st ^= h_st0 ^ nst0r
    h_val0 ^= val
    is_off1 = 1 if off == 1 else 0
    h_sym0 ^= (1 - is_off1) * c0 + is_off1 * c1
    h_off0 ^= off
    h_st0 ^= st
    if tracer is not None:
        tracer.emit(b"BIJ_BENNETT_STEP_REV", b"\x00")

    hist_rem = ((h_st0, h_off0, h_sym0, h_val0), (h_st1, h_off1, h_sym1, h_val1))
    if (
        c0 != (blk_bits_2 & 1) or c1 != ((blk_bits_2 >> 1) & 1)
        or st != (st_in_bit & 1) or off != 0 or val != (valid_in_bit & 1)
        or hist_rem != ((0, 0, 0, 0), (0, 0, 0, 0))
    ):
        raise RuntimeError("BIJECTIVE_BENNETT_UNCOMPUTE_FAILED")
    return new_blk, st_out, cross_next, valid_out, hist_rem


def toy_tm_total_oracle(tag, pi_graph, i_val, j_val, tracer=None):
    """Total branchless block-summary function on all (i, j) in {0..11}^2
    (embedded reversibly as the input-preserving XOR oracle (tag, pi, i, j, out) -> (tag, pi, i, j, out ^ f))."""
    if tag == 1:
        dom_ok = (1 if i_val < 4 else 0) & (1 if j_val == 0 else 0)
        in_blk = i_val & 3
        new_b0, st1, cross, v_out, _ = bennett_rev_block_sim_bijective(in_blk, 0, dom_ok, tracer=tracer)
        match_pi = 1 if cross == pi_graph else 0
        ok_f = v_out & match_pi
        return ok_f * (1 + 4 * st1 + new_b0)
    dom_ok = (1 if (1 <= i_val <= 8) else 0) & (1 if j_val < 4 else 0)
    code = (i_val - 1) & 7
    st1 = (code >> 2) & 1
    upd_b0 = code & 3
    is_pi1 = 1 if pi_graph == 1 else 0
    active_blk = (1 - is_pi1) * upd_b0 + is_pi1 * (j_val & 3)
    _, st2, _, v_out, _ = bennett_rev_block_sim_bijective(active_blk, st1, dom_ok, tracer=tracer)
    return v_out * (2 - st2)


def build_toy_tm_treeeval_ftabs(pi_graph):
    """Materialize finite 12x12 oracle tables from toy_tm_total_oracle for 64/64 classical checks."""
    return {
        1: tuple(tuple(toy_tm_total_oracle(1, pi_graph, i, j, tracer=None) for j in range(12)) for i in range(12)),
        2: tuple(tuple(toy_tm_total_oracle(2, pi_graph, i, j, tracer=None) for j in range(12)) for i in range(12)),
    }


def compute_hpr_uniform_params(T_val, primes, n_len=16, k_tapes=1, c_w=2):
    """Uniform O(log T)-space parameter generator over valid candidates T >= max(n, 16)
    with b(T) = ceil(sqrt(T)), instantiated here with Williams Lemma 2.1's (k+1)-tape
    block-respecting conversion (B = ceil(c_w * T / b)) and Williams Sec. 3.2's
    fan-in d' = 2(k+1) predecessor bound (distinct from HPR Thm. 5.1's general
    machine-dependent constants r(M), c(M))."""
    if T_val < max(n_len, 16):
        raise ValueError("HPR_CANDIDATE_T_BELOW_DOMAIN")
    b = ceil_isqrt(T_val)
    if ilog2_ceil(T_val) > b or b > T_val:
        raise RuntimeError("HPR_BLOCK_DOMAIN_VIOLATION")
    tapes_br = k_tapes + 1
    fan_in = 2 * tapes_br
    gather_depth = ilog2_ceil(fan_in)
    B = ceil_div_int(c_w * T_val, b)
    h_bin = B * gather_depth
    r = len(primes)
    L_b = max(8, 2 * fan_in * b)
    M = primes[-1]
    while (int_pow(M, r) - 1) * ilog2_floor(M) < L_b:
        M += 1
    exps = []
    w = 1
    for p in primes:
        a = 1
        while int_pow(p, a) < M:
            a += 1
        exps.append(a)
        w *= int_pow(p, a)
    n_mv = M * w
    return {
        "T": T_val, "b": b, "B": B, "tapes_br": tapes_br, "fan_in": fan_in,
        "gather_depth": gather_depth, "h_bin": h_bin, "L_b": L_b,
        "M": M, "exps": tuple(exps), "w": w, "n_mv": n_mv,
    }


def run_variable_time_tm_halting_oracle(x_bits, T_cand, c_w=2):
    """Finite variable-halting-time countdown doubling & reversible flag-cleanup witness
    (halting at t_M(x) = n + val(x[0..min(7,n)-1]) + 1 with c_w sub-steps per step;
    transitions are disabled after EXACTLY c_w * T_cand active substeps so remaining
    block-padding substeps act strictly as identity operations, ensuring halted == (T_cand >= t_M(x)))."""
    n = len(x_bits)
    b = ceil_isqrt(T_cand)
    B = ceil_div_int(c_w * T_cand, b)
    horizon = B * b
    active_limit = c_w * T_cand
    delay = 0
    for j in range(min(7, n)):
        delay |= (x_bits[j] << j)
    pos = 0
    par = 0
    phase = 0
    halted = 0
    accept = 0
    sub_step = 0
    for step_idx in range(horizon):
        if step_idx >= active_limit or halted:
            continue
        sub_step += 1
        if sub_step < c_w:
            continue
        sub_step = 0
        if phase == 0:
            par ^= x_bits[pos]
            pos += 1
            if pos == n:
                phase = 1
        elif phase == 1:
            if delay == 0:
                halted = 1
                accept = par
            else:
                delay -= 1
    return halted, accept


def run_module_7_finite_model_a_toy_tm_suite():
    set_section("M7_SEC5_FINITE_MODEL_A_TOY_TM_AND_GATHER_SUITE")
    records = []

    # 1. Uniform parameter generation to T = 2^20 + domain guard + countdown doubling & flag cleanup
    param_ok = True
    for log_T in (4, 8, 12, 16, 20):
        T_v = 1 << log_T
        pm = compute_hpr_uniform_params(T_v, (2, 3, 5, 7), n_len=16, k_tapes=1, c_w=2)
        b_want = 1 << (log_T // 2)
        if pm["b"] != b_want or pm["B"] != 2 * b_want or pm["tapes_br"] != 2 or pm["fan_in"] != 4 or pm["gather_depth"] != 2:
            param_ok = False
        if (pm["w"] - 1) * ilog2_floor(pm["M"]) < pm["L_b"]:
            param_ok = False
    domain_guard_ok = False
    try:
        compute_hpr_uniform_params(64, (2, 3, 5, 7), n_len=100)
    except ValueError:
        domain_guard_ok = True

    # Finding #7: Complete doubling + reverse-cleanup routine on ALL 16 short n=4 inputs
    # AND all 6 n=16 delays (including delay 16: t_M = 33, asserting T_cand=31,32 DO NOT HALT
    # despite B*b = 66, while T_cand=33 halts, and asserting T_stop >= t_M(x) and h(T_stop/2) == 0)!
    def _run_full_doubling_and_cleanup(xb_in):
        n_cur = len(xb_in)
        delay_cur = 0
        for j in range(min(7, n_cur)):
            delay_cur |= (xb_in[j] << j)
        t_true_cur = n_cur + delay_cur + 1
        want_par_cur = sum(xb_in) & 1
        k_0 = max(ilog2_ceil(n_cur), 4)
        k_exp = k_0
        done = 0
        exact_pred_ok = True
        while done == 0:
            T_cand = 1 << k_exp
            h_f, _ = run_variable_time_tm_halting_oracle(xb_in, T_cand, c_w=2)
            if h_f != (1 if T_cand >= t_true_cur else 0):
                exact_pred_ok = False
            done ^= h_f
            if done == 0:
                k_exp += 1
        T_stop = 1 << k_exp
        h_r, a_r = run_variable_time_tm_halting_oracle(xb_in, T_stop, c_w=2)
        if h_r != 1:
            exact_pred_ok = False
        ans_d = 0 ^ a_r
        done ^= h_r
        prev_failed_ok = True
        if k_exp > k_0:
            h_imm_prev, _ = run_variable_time_tm_halting_oracle(xb_in, T_stop >> 1, c_w=2)
            if h_imm_prev != 0:
                prev_failed_ok = False
        while k_exp > k_0:
            k_exp -= 1
            h_prev, _ = run_variable_time_tm_halting_oracle(xb_in, 1 << k_exp, c_w=2)
            if h_prev != 0:
                prev_failed_ok = False
        k_exp ^= k_0
        ok_all = (
            exact_pred_ok and prev_failed_ok
            and ans_d == want_par_cur and done == 0 and k_exp == 0
            and T_stop >= max(t_true_cur, n_cur, 16)
            and T_stop < 2 * max(t_true_cur, n_cur, 16)
        )
        return ok_all, t_true_cur, T_stop, ans_d

    doub_ok = True
    doub_trace = {}
    short_stops = set()
    for x4_int in range(16):
        small_x = tuple((x4_int >> j) & 1 for j in range(4))
        ok_s, _, tstop_s, _ = _run_full_doubling_and_cleanup(small_x)
        short_stops.add(tstop_s)
        if not ok_s:
            doub_ok = False
    if short_stops != {16, 32}:
        doub_ok = False

    # Mandatory delay-16 boundary regression: n = 16, delay = 16 => t_true = 33.
    # At T_cand = 32, b = 6, B = 11, B*b = 66, yet active_limit = 64 => MUST NOT HALT!
    xb_d16 = tuple(((16 >> j) & 1) if j < 7 else (1 if j == 15 else 0) for j in range(16))
    want_par_d16 = sum(xb_d16) & 1
    if (
        run_variable_time_tm_halting_oracle(xb_d16, 31, c_w=2) != (0, 0)
        or run_variable_time_tm_halting_oracle(xb_d16, 32, c_w=2) != (0, 0)
        or run_variable_time_tm_halting_oracle(xb_d16, 33, c_w=2) != (1, want_par_d16)
    ):
        doub_ok = False

    for delay_v in (0, 8, 16, 25, 60, 120):
        xb = tuple(((delay_v >> j) & 1) if j < 7 else (1 if j == 15 else 0) for j in range(16))
        ok_d, t_true, T_stop, ans_d = _run_full_doubling_and_cleanup(xb)
        if not ok_d:
            doub_ok = False
        doub_trace[delay_v] = (t_true, T_stop, ans_d)
    if tuple(doub_trace[d_v][1] for d_v in (0, 8, 16, 25, 60, 120)) != (32, 32, 64, 64, 128, 256):
        doub_ok = False
    record_inner_witness(len(doub_trace) + 16 + 3)
    check(param_ok and domain_guard_ok and doub_ok, "sec5_modela_hpr_params_to_2p20_countdown_exact_horizon_delay16_and_all16_doubling")

    # 2. M_toy block-respecting + branchless transition formula (XOR oracle) + finite b=2 Bennett + 576/576 ref oracle
    direct_table = {}
    graph_acc_counts = {(0, 0): 0, (0, 1): 0, (1, 0): 0, (1, 1): 0}
    strictly_blk_resp = True
    for x in range(16):
        acc, true_pi, _, _ = run_toy_tm_direct(x)
        direct_table[x] = (acc, true_pi)
        graph_acc_counts[(true_pi, acc)] += 1
        t_chk = [(x >> k) & 1 for k in range(4)]
        st_c, pos_c = 0, 0
        for step_c in range(4):
            if step_c < 2 and pos_c not in (0, 1):
                strictly_blk_resp = False
            if step_c >= 2 and pos_c not in (2 * true_pi, 2 * true_pi + 1):
                strictly_blk_resp = False
            st_c, w_c, mv_c = TOY_TM_DELTA[(st_c, t_chk[pos_c])]
            t_chk[pos_c] = w_c
            pos_c += mv_c
    check(
        strictly_blk_resp and graph_acc_counts == {(0, 0): 4, (0, 1): 4, (1, 0): 4, (1, 1): 4},
        "sec5_modela_toy_tm_strictly_block_respecting_balanced_4_4_4_4",
    )

    bennett_bij_ok = True
    bennett_evals = 0
    for blk_in in range(4):
        for st_in in (0, 1):
            for vin in (0, 1):
                nb, so, cr, vo, hrem = bennett_rev_block_sim_bijective(blk_in, st_in, vin)
                c_dir = [blk_in & 1, (blk_in >> 1) & 1]
                s_dir, p_dir = st_in, 0
                for _ in range(2):
                    s_dir, w_d, mv_d = TOY_TM_DELTA[(s_dir, c_dir[p_dir])]
                    c_dir[p_dir] = w_d
                    p_dir += mv_d
                if (
                    nb != (c_dir[0] | (c_dir[1] << 1)) or so != s_dir
                    or cr != (1 if p_dir == 2 else 0) or vo != vin
                    or hrem != ((0, 0, 0, 0), (0, 0, 0, 0))
                ):
                    bennett_bij_ok = False
                bennett_evals += 1
    # Exhaustive 576/576 independent reference-oracle comparison across both tags,
    # both graphs, and all (i, j) in [12]^2, separately counting valid (72) vs. malformed (504)
    # entries, plus input-preserving XOR-oracle bijection verification across all 16 targets!
    ref576_ok = True
    valid_cnt_576 = 0
    malform_cnt_576 = 0
    for tag_t in (1, 2):
        for pi_t in (0, 1):
            for i_t in range(12):
                for j_t in range(12):
                    got_o = toy_tm_total_oracle(tag_t, pi_t, i_t, j_t, tracer=None)
                    ref_o, is_val = _toy_tm_independent_ref_oracle(tag_t, pi_t, i_t, j_t)
                    if got_o != ref_o:
                        ref576_ok = False
                    if is_val:
                        valid_cnt_576 += 1
                    else:
                        malform_cnt_576 += 1
                        if got_o != 0:
                            ref576_ok = False
                    # Input-preserving XOR embedding (tag, pi, i, j, y) -> (tag, pi, i, j, y ^ f) over ALL 16 target values (9,216 checks)
                    img_y = set()
                    for y_tgt in range(16):
                        y1 = y_tgt ^ got_o
                        img_y.add(y1)
                        if (y1 ^ got_o) != y_tgt:
                            ref576_ok = False
                        bennett_evals += 1
                    if len(img_y) != 16:
                        ref576_ok = False
    malform_traces = set()
    for pi_m in (0, 1):
        for tag_t, i_t, j_t, want_m in ((1, 10, 0, 0), (1, 2, 5, 0), (2, 0, 1, 0), (2, 11, 2, 0), (2, 3, 9, 0)):
            tr_m = ReversibleGateTracer()
            got_m = toy_tm_total_oracle(tag_t, pi_m, i_t, j_t, tracer=tr_m)
            if got_m != want_m:
                bennett_bij_ok = False
            malform_traces.add((tag_t, tr_m.digest()))
    tr_v1 = ReversibleGateTracer()
    toy_tm_total_oracle(1, 0, 0, 0, tracer=tr_v1)
    tr_v2 = ReversibleGateTracer()
    toy_tm_total_oracle(2, 0, 1, 0, tracer=tr_v2)
    malform_sync_ok = (len(malform_traces) == 2 and (1, tr_v1.digest()) in malform_traces and (2, tr_v2.digest()) in malform_traces)
    # Verify branchless Boolean transition formula + input-preserving XOR embedding bijection on 8 * 16 = 128 states
    delta_ckt_ok = True
    xor_img = set()
    for st_q in range(4):
        for sym_q in range(2):
            out_t = toy_tm_delta_rev_gate_circuit(st_q, sym_q)
            if out_t != TOY_TM_DELTA[(st_q, sym_q)]:
                delta_ckt_ok = False
            enc_d = (out_t[0] << 2) | (out_t[1] << 1) | (1 if out_t[2] == 1 else 0)
            for tgt_y in range(16):
                y1 = tgt_y ^ enc_d
                xor_img.add((st_q, sym_q, y1))
                if (y1 ^ enc_d) != tgt_y:
                    delta_ckt_ok = False
    if len(xor_img) != 128:
        delta_ckt_ok = False
    record_inner_witness(bennett_evals)
    check(
        delta_ckt_ok and bennett_bij_ok and ref576_ok and malform_sync_ok
        and valid_cnt_576 == 72 and malform_cnt_576 == 504 and bennett_evals == 9232,
        "sec5_modela_finite_b2_bennett_xor_oracle_9216_and_independent_576_ref_exact",
    )

    # 3. Literal HPR Lemma 3.6 (arXiv:2602.14320v3, p. 17) Complete Depth-2 Padded Binary Gather Gadgets
    #    (a) Tier 1 (preserves f_3): Literal 4-leaf (x0, x1, x2, 0), 2-gather-node, 8-bit padded binary gadget
    #        for f_3: {0,1,2}^3 -> [12] (max = 10; 4-bit symbols -> 8-bit labels [256]), with unified validation
    #        in BOTH value and bit-query helpers, reachable-domain 27 * 24 = 648 bit-query checks (explicitly
    #        distinguished from complete ambient 256 x 256 truth-table verification), and dummy/padding rejections;
    #    (b) Tier 2 (preserves g_3 := f_3 mod 4, extended by 0 on unused symbol 3): Literal 4-leaf, 2-gather-node,
    #        4-bit padded binary gadget (2-bit symbols -> 4-bit labels [16]) executed LIVE on V_48 3-reg U_root_rev
    #        (N = 16, d = 8) with independently hardcoded expected g_3 outputs (2, 0, 0) contrasted against f_3 (10, 8, 0);
    #    (c) Tier 3 (preserves f_3): Retained compact N = 12 pruned radix-3 semantic analogue live on V_48 (27/27 + 3/3).
    mv6_12 = build_crt_sum_general_mv((2, 3), (2, 3), use_extra_row=True)
    eng_v48 = GeneralCatalyticMVEngine((2, 3), 7, 3, mv6_12, mask_mode="optimal")

    def _f3_target(x0, x1, x2):
        return (x0 + 2 * x1 + 3 * x2 + (x0 ^ x2)) % 12

    def _g3_target_2bit(x0, x1, x2):
        """2-bit live target g_3: {0,1,2,3}^3 -> {0,1,2,3} defined by f_3 mod 4 on {0,1,2}^3,
        extended totally by 0 whenever any unused symbol x_i == 3."""
        if x0 >= 3 or x1 >= 3 or x2 >= 3:
            return 0
        return _f3_target(x0, x1, x2) & 3

    # (a) Tier 1: Literal 8-bit padded HPR Lemma 3.6 complete depth-2 binary gather gadget preserving f_3
    def _hpr_l36_gather_8b(left_lbl, right_lbl):
        if (left_lbl >> 4) != 0 or (right_lbl >> 4) != 0:
            raise ValueError("HPR_L36_NONZERO_INPUT_PADDING")
        return (left_lbl & 15) | ((right_lbl & 15) << 4)

    def _hpr_l36_unpack_validate_8b(l_pack, r_pack):
        x0_u = l_pack & 15
        x1_u = (l_pack >> 4) & 15
        x2_u = r_pack & 15
        xdum_u = (r_pack >> 4) & 15
        if xdum_u != 0:
            raise ValueError("HPR_L36_NONZERO_DUMMY_SLOT")
        if x0_u >= 3 or x1_u >= 3 or x2_u >= 3:
            raise ValueError("HPR_L36_DOMAIN_OUT_OF_RANGE")
        return x0_u, x1_u, x2_u

    def _hpr_l36_root_8b(l_pack, r_pack):
        x0_u, x1_u, x2_u = _hpr_l36_unpack_validate_8b(l_pack, r_pack)
        return _f3_target(x0_u, x1_u, x2_u)

    def _hpr_l36_bit_query_gather(left_lbl, right_lbl, bit_k):
        if (left_lbl >> 4) != 0 or (right_lbl >> 4) != 0:
            raise ValueError("HPR_L36_NONZERO_INPUT_PADDING")
        if bit_k < 0 or bit_k >= 8:
            raise ValueError("HPR_L36_BIT_INDEX_OUT_OF_RANGE")
        return ((left_lbl >> bit_k) & 1) if bit_k < 4 else ((right_lbl >> (bit_k - 4)) & 1)

    def _hpr_l36_bit_query_root(l_pack, r_pack, bit_k):
        if bit_k < 0 or bit_k >= 8:
            raise ValueError("HPR_L36_BIT_INDEX_OUT_OF_RANGE")
        _hpr_l36_unpack_validate_8b(l_pack, r_pack)
        if bit_k >= 4:
            return 0
        x0_b = sum((_hpr_l36_bit_query_gather(l_pack & 15, (l_pack >> 4) & 15, j) << j) for j in range(4))
        x1_b = sum((_hpr_l36_bit_query_gather(l_pack & 15, (l_pack >> 4) & 15, j + 4) << j) for j in range(4))
        x2_b = sum((_hpr_l36_bit_query_gather(r_pack & 15, (r_pack >> 4) & 15, j) << j) for j in range(4))
        return (_f3_target(x0_b, x1_b, x2_b) >> bit_k) & 1

    l36_pad8_ok = True
    l36_evals = 0
    max_f3_seen = 0
    for x0 in range(3):
        for x1 in range(3):
            for x2 in range(3):
                l_nd = _hpr_l36_gather_8b(x0, x1)
                r_nd = _hpr_l36_gather_8b(x2, 0)
                out_8b = _hpr_l36_root_8b(l_nd, r_nd)
                want_8b = _f3_target(x0, x1, x2)
                if want_8b > max_f3_seen:
                    max_f3_seen = want_8b
                if out_8b != want_8b or (out_8b >> 4) != 0 or (r_nd >> 4) != 0:
                    l36_pad8_ok = False
                l36_evals += 1
                for bk in range(8):
                    if _hpr_l36_bit_query_gather(x0, x1, bk) != ((l_nd >> bk) & 1):
                        l36_pad8_ok = False
                    if _hpr_l36_bit_query_gather(x2, 0, bk) != ((r_nd >> bk) & 1):
                        l36_pad8_ok = False
                    if _hpr_l36_bit_query_root(l_nd, r_nd, bk) != ((out_8b >> bk) & 1):
                        l36_pad8_ok = False
                    l36_evals += 3
    dum_rej = False
    try:
        _hpr_l36_root_8b(_hpr_l36_gather_8b(1, 2), _hpr_l36_gather_8b(0, 1))
    except ValueError as exc_d:
        dum_rej = ("NONZERO_DUMMY_SLOT" in str(exc_d))
    l36_evals += 1
    dum_bq_rej = False
    try:
        _hpr_l36_bit_query_root(_hpr_l36_gather_8b(1, 2), _hpr_l36_gather_8b(0, 1), 0)
    except ValueError as exc_db:
        dum_bq_rej = ("NONZERO_DUMMY_SLOT" in str(exc_db))
    l36_evals += 1
    pad_rej = False
    try:
        _hpr_l36_gather_8b(16, 0)
    except ValueError as exc_p:
        pad_rej = ("NONZERO_INPUT_PADDING" in str(exc_p))
    l36_evals += 1
    if not (max_f3_seen == 10 and dum_rej and dum_bq_rej and pad_rej):
        l36_pad8_ok = False

    # (b) Tier 2: Literal 4-leaf, 2-gather-node, 4-bit padded HPR Lemma 3.6 gadget (2-bit symbols -> 4-bit labels [16])
    #     preserving g_3 := f_3 mod 4 (extended totally by 0 on unused symbol 3), executed LIVE on V_48 U_root_rev!
    g3_diff_f3_cnt = 0
    g3_total_ext_ok = True
    for x0 in range(4):
        for x1 in range(4):
            for x2 in range(4):
                gv = _g3_target_2bit(x0, x1, x2)
                if x0 < 3 and x1 < 3 and x2 < 3:
                    want_f3 = (x0 + 2 * x1 + 3 * x2 + (x0 ^ x2)) % 12
                    want_g3 = want_f3 % 4
                    if gv != want_g3 or _f3_target(x0, x1, x2) != want_f3:
                        g3_total_ext_ok = False
                    if gv != want_f3:
                        g3_diff_f3_cnt += 1
                else:
                    if gv != 0:
                        g3_total_ext_ok = False
                l36_evals += 1
    mv6_16 = build_crt_sum_general_mv((2, 3), (4, 4), use_extra_row=False)
    mv6_16_ok = (mv6_16["N"] == 16 and mv6_16["d"] == 8 and mv6_16["is_binary_v"])
    for i16, u16 in enumerate(mv6_16["U_nz"]):
        for j16 in range(16):
            v16 = mv6_16["V_mat"][j16]
            ip16 = sum(c16 * v16[l16] for l16, c16 in u16) % 6
            if (i16 == j16 and ip16 != 0) or (i16 != j16 and ip16 not in (1, 3, 4)):
                mv6_16_ok = False
            l36_evals += 1
    eng_v48_16 = GeneralCatalyticMVEngine((2, 3), 7, 3, mv6_16, mask_mode="optimal")
    f_g2b = tuple(
        tuple((i | (j << 2)) if (i < 4 and j < 4) else 0 for j in range(16))
        for i in range(16)
    )
    f_r2b = tuple(
        tuple(
            _g3_target_2bit(l_p & 3, (l_p >> 2) & 3, r_p & 3)
            if ((r_p >> 2) == 0)
            else 0
            for r_p in range(16)
        )
        for l_p in range(16)
    )
    ftabs_l36_pad4 = {1: f_g2b, 2: f_g2b, 3: f_r2b}
    buf_l36_16 = [63] * 32
    snap_l36_16 = list(buf_l36_16)
    sig_l36_16 = eng_v48_16.find_mask(buf_l36_16, 24)
    act_l36_16 = eng_v48_16.active_indices(buf_l36_16, sig_l36_16)
    rsl_l36_16 = (act_l36_16[:8], act_l36_16[8:16], act_l36_16[16:24])
    l36_pad4_live_ok = (mv6_16_ok and g3_total_ext_ok and g3_diff_f3_cnt == 19)
    # Independently pinned expected outputs contrasting g_3 (2, 0, 0) vs. f_3 (10, 8, 0)
    for x0, x1, x2, want_g3_pin, want_f3_pin in (
        (0, 1, 2, 2, 10),
        (2, 0, 1, 0, 8),
        (2, 2, 2, 0, 0),
    ):
        nd_pad4 = ("int", 3, ("int", 1, ("leaf", x0), ("leaf", x1)), ("int", 2, ("leaf", x2), ("leaf", 0)))
        ob4 = [0]
        a1_4, ad_4 = eng_v48_16.root_extract_rev_3reg(
            ftabs_l36_pad4, nd_pad4, ob4, rsl_l36_16, buf_l36_16, sig_l36_16, check_active_ref=act_l36_16,
        )
        if (
            ob4[0] != want_g3_pin or _g3_target_2bit(x0, x1, x2) != want_g3_pin
            or _f3_target(x0, x1, x2) != want_f3_pin
            or (ob4[0] >> 2) != 0 or a1_4 != 0 or ad_4 != (0, 0) or buf_l36_16 != snap_l36_16
        ):
            l36_pad4_live_ok = False
        l36_evals += 1

    # (c) Tier 3: Retained compact N = 12 pruned radix-3 semantic analogue preserving f_3 live on V_48
    f_gather_r3 = tuple(
        tuple((3 * i + j) if (i < 3 and j < 3) else 0 for j in range(12))
        for i in range(12)
    )
    f_eval3_r3 = tuple(
        tuple(_f3_target(i // 3, i % 3, j) if (i < 9 and j < 3) else 0 for j in range(12))
        for i in range(12)
    )
    ftabs_r3 = {1: f_gather_r3, 2: f_eval3_r3}
    l36_r3_ok = True
    for x0 in range(3):
        for x1 in range(3):
            for x2 in range(3):
                if f_eval3_r3[f_gather_r3[x0][x1]][x2] != _f3_target(x0, x1, x2):
                    l36_r3_ok = False
                l36_evals += 1
    buf_l36 = [63] * 20
    snap_l36 = list(buf_l36)
    sig_l36 = eng_v48.find_mask(buf_l36, 15)
    act_l36 = eng_v48.active_indices(buf_l36, sig_l36)
    rsl_l36 = (act_l36[:5], act_l36[5:10], act_l36[10:15])
    for x0, x1, x2, want_f3_pin in ((0, 1, 2, 10), (2, 0, 1, 8), (2, 2, 2, 0)):
        nd_l36 = ("int", 2, ("int", 1, ("leaf", x0), ("leaf", x1)), ("leaf", x2))
        ob = [0]
        a1_l, ad_l = eng_v48.root_extract_rev_3reg(ftabs_r3, nd_l36, ob, rsl_l36, buf_l36, sig_l36, check_active_ref=act_l36)
        if ob[0] != want_f3_pin or a1_l != 0 or ad_l != (0, 0) or buf_l36 != snap_l36:
            l36_r3_ok = False
        l36_evals += 1
    record_inner_witness(l36_evals)
    check(
        l36_pad8_ok and l36_pad4_live_ok and l36_r3_ok and l36_evals == 1031,
        "sec5_modela_hpr_lemma36_8bit_f3_4bit_g3_live_v48_and_radix3_f3_analogue",
    )

    # 4. Full 64/64 Cartesian Classical Compiled Toy TM Matrix + mult-2 counter + missing-graph negctrl
    ftabs_by_pi = {pi: build_toy_tm_treeeval_ftabs(pi) for pi in (0, 1)}

    def _run_compiled_toy_tm_fast(x_int, tape_buf, pi_list=(0, 1)):
        sig = eng_v48.find_mask(tape_buf, 15)
        act = eng_v48.active_indices(tape_buf, sig)
        rsl = (act[:5], act[5:10], act[10:15])
        blk0_init = x_int & 3
        blk1_init = (x_int >> 2) & 3
        tree_nd = ("int", 2, ("int", 1, ("leaf", blk0_init), ("leaf", 0)), ("leaf", blk1_init))
        cnt = 0
        acc_ok = True
        calls_tot = 0
        for pi in pi_list:
            out_b = [0]
            st1 = {"calls": 0}
            a1_1, ad_1 = eng_v48.root_extract_rev_3reg(ftabs_by_pi[pi], tree_nd, out_b, rsl, tape_buf, sig, stats=st1, check_active_ref=act)
            calls_tot += st1["calls"]
            if a1_1 != 0 or ad_1 != (0, 0):
                acc_ok = False
            cnt += 1 if out_b[0] == 1 else 0
            st2 = {"calls": 0}
            a1_2, ad_2 = eng_v48.root_extract_rev_3reg(ftabs_by_pi[pi], tree_nd, out_b, rsl, tape_buf, sig, stats=st2, check_active_ref=act)
            calls_tot += st2["calls"]
            if out_b[0] != 0 or a1_2 != 0 or ad_2 != (0, 0):
                acc_ok = False
        fwd_cnt = cnt
        ans = 1 if fwd_cnt > 0 else 0
        for pi in reversed(pi_list):
            out_b = [0]
            st3 = {"calls": 0}
            a1_3, ad_3 = eng_v48.root_extract_rev_3reg(ftabs_by_pi[pi], tree_nd, out_b, rsl, tape_buf, sig, stats=st3, check_active_ref=act)
            calls_tot += st3["calls"]
            if a1_3 != 0 or ad_3 != (0, 0):
                acc_ok = False
            cnt -= 1 if out_b[0] == 1 else 0
            st4 = {"calls": 0}
            a1_4, ad_4 = eng_v48.root_extract_rev_3reg(ftabs_by_pi[pi], tree_nd, out_b, rsl, tape_buf, sig, stats=st4, check_active_ref=act)
            calls_tot += st4["calls"]
            if out_b[0] != 0 or a1_4 != 0 or ad_4 != (0, 0):
                acc_ok = False
        sig_rem = sig ^ eng_v48.find_mask(tape_buf, 15)
        return ans, cnt, fwd_cnt, acc_ok, sig, sig_rem, calls_tot

    adv_tapes_tm = (
        [0] * 20,
        [63] * 20,
        [32] * 7 + [48] * 8 + [16] * 5,
        [16, 32, 48] * 6 + [16, 32],
    )
    all64_ok = True
    masks_seen_tm = set()
    calls_seen_tm = set()
    for x in range(16):
        want_acc, _ = direct_table[x]
        for ti in range(4):
            buf = list(adv_tapes_tm[ti])
            snap = list(buf)
            ans, cnt_r, fwd_cnt_r, acc_ok, sig_u, sig_r, c_tot = _run_compiled_toy_tm_fast(x, buf, pi_list=(0, 1))
            masks_seen_tm.add(sig_u)
            calls_seen_tm.add(c_tot)
            if ans != want_acc or fwd_cnt_r != want_acc or cnt_r != 0 or (not acc_ok) or sig_r != 0 or buf != snap:
                all64_ok = False
    record_inner_witness(64)
    check(
        all64_ok and masks_seen_tm == {0, 16, 32, 48} and calls_seen_tm == {5376},
        "sec5_modela_compiled_toy_tm_full_64of64_cartesian_matrix_calls5376",
    )

    acc_pi1_x = next(x for x in range(16) if direct_table[x] == (1, 1))
    buf_m2 = list(adv_tapes_tm[1])
    snap_m2 = list(buf_m2)
    ans_m2, cnt_m2, fwd_cnt_m2, acc_m2, _, sig_m2, calls_m2 = _run_compiled_toy_tm_fast(acc_pi1_x, buf_m2, pi_list=(0, 1, 1))
    check(
        ans_m2 == 1 and fwd_cnt_m2 == 2 and (fwd_cnt_m2 & 1) == 0
        and calls_m2 == 8064 and cnt_m2 == 0 and acc_m2 and sig_m2 == 0 and buf_m2 == snap_m2,
        "sec5_modela_compiled_toy_tm_multiplicity2_reversible_counter_exact",
    )

    buf_nc_tm = list(adv_tapes_tm[0])
    ans_nc_tm, cnt_nc_tm, fwd_nc_tm, _, _, _, _ = _run_compiled_toy_tm_fast(acc_pi1_x, buf_nc_tm, pi_list=(0,))
    check(
        ans_nc_tm == 0 and fwd_nc_tm == 0 and direct_table[acc_pi1_x] == (1, 1) and cnt_nc_tm == 0,
        "sec5_modela_negctrl_missing_graph_pi1_fails_accepting_input",
    )

    # 5. Macroscopic Schedule-Descriptor Invariance & Coherent Restoration Witnesses (A, B, B')
    coh_xs = (
        next(x for x in range(16) if direct_table[x] == (0, 0)),
        next(x for x in range(16) if direct_table[x] == (1, 0)),
        next(x for x in range(16) if direct_table[x] == (0, 1)),
        next(x for x in range(16) if direct_table[x] == (1, 1)),
    )
    coh_wants = tuple(direct_table[x][0] for x in coh_xs)
    coh_alphas = (
        qo_scale_frac(QO_ONE, FHALF),
        qo_scale_frac(QO_OMEGA, FHALF),
        qo_scale_frac(QO_I, FHALF),
        qo_scale_frac(QO_OMEGA3, FHALF),
    )
    coh_cats = (tuple(adv_tapes_tm[0]), tuple(adv_tapes_tm[1]))
    coh_betas = (QO_INV_SQRT2, qo_mul(QO_OMEGA, QO_INV_SQRT2))

    # Witness (A): Height-1 scalar-streaming 8-branch coherent (275,806 recorded descriptors)
    zm_wants = tuple(direct_table[x][1] for x in coh_xs)
    zm_st_mid = {}
    zm_st_kick = {}
    zm_digests = set()
    zm_gate_totals = set()
    zm_ok = True
    for ix, x_val in enumerate(coh_xs):
        blk0_init = x_val & 3
        nd_h1 = ("int", 1, ("leaf", blk0_init), ("leaf", 0))
        for ic, ct in enumerate(coh_cats):
            amp = qo_mul(coh_alphas[ix], coh_betas[ic])
            buf = list(ct)
            tr_f = ReversibleGateTracer()
            sig_f, mhist_f = eng_v48.oblivious_find_mask_traced(buf, 15, tracer=tr_f, fine_trace=True)
            act_f = eng_v48.active_indices(buf, sig_f)
            out_b = [0]
            a1_1, ad_1 = eng_v48.root_extract_rev_3reg_zero_mat_streaming_traced(
                nd_h1, out_b, buf, sig_f,
                lambda tg, iv, jv, tr_in: toy_tm_total_oracle(tg, 1, iv, jv, tracer=tr_in),
                tracer=tr_f, check_active_ref=act_f, fine_trace=True,
            )
            ans_zm = 1 if out_b[0] > 0 else 0
            tr_f.emit(b"REV_NZ_COPY_XOR", b"\x00")
            a1_2, ad_2 = eng_v48.root_extract_rev_3reg_zero_mat_streaming_traced(
                nd_h1, out_b, buf, sig_f,
                lambda tg, iv, jv, tr_in: toy_tm_total_oracle(tg, 1, iv, jv, tracer=tr_in),
                tracer=tr_f, check_active_ref=act_f, fine_trace=True,
            )
            s_rem_f, mh_rem_f, fnd_rem_f = eng_v48.oblivious_uncompute_mask_traced(
                buf, 15, sig_f, mhist_f, tracer=tr_f, fine_trace=True,
            )
            zm_digests.add(tr_f.digest())
            zm_gate_totals.add(tr_f.total_gates)
            cat_mid = tuple(buf)
            if (
                ans_zm != zm_wants[ix] or out_b[0] != 0
                or a1_1 != 0 or ad_1 != (0, 0) or a1_2 != 0 or ad_2 != (0, 0)
                or s_rem_f != 0 or mh_rem_f != (0, 0, 0, 0) or fnd_rem_f != 0 or cat_mid != ct
            ):
                zm_ok = False
            zm_st_mid[((ix, ans_zm), cat_mid)] = qo_add(zm_st_mid.get(((ix, ans_zm), cat_mid), QO_ZERO), amp)
            amp_p = qo_neg(amp) if ans_zm else amp
            tr_u = ReversibleGateTracer()
            sig_u, mhist_u = eng_v48.oblivious_find_mask_traced(buf, 15, tracer=tr_u, fine_trace=True)
            a1_3, ad_3 = eng_v48.root_extract_rev_3reg_zero_mat_streaming_traced(
                nd_h1, out_b, buf, sig_u,
                lambda tg, iv, jv, tr_in: toy_tm_total_oracle(tg, 1, iv, jv, tracer=tr_in),
                tracer=tr_u, check_active_ref=act_f, fine_trace=True,
            )
            ans_zm_fin = ans_zm ^ (1 if out_b[0] > 0 else 0)
            tr_u.emit(b"REV_NZ_COPY_XOR", b"\x00")
            a1_4, ad_4 = eng_v48.root_extract_rev_3reg_zero_mat_streaming_traced(
                nd_h1, out_b, buf, sig_u,
                lambda tg, iv, jv, tr_in: toy_tm_total_oracle(tg, 1, iv, jv, tracer=tr_in),
                tracer=tr_u, check_active_ref=act_f, fine_trace=True,
            )
            s_rem_u, mh_rem_u, fnd_rem_u = eng_v48.oblivious_uncompute_mask_traced(
                buf, 15, sig_u, mhist_u, tracer=tr_u, fine_trace=True,
            )
            zm_digests.add(tr_u.digest())
            zm_gate_totals.add(tr_u.total_gates)
            cat_fin = tuple(buf)
            if (
                ans_zm_fin != 0 or out_b[0] != 0
                or a1_3 != 0 or ad_3 != (0, 0) or a1_4 != 0 or ad_4 != (0, 0)
                or s_rem_u != 0 or mh_rem_u != (0, 0, 0, 0) or fnd_rem_u != 0 or cat_fin != ct
            ):
                zm_ok = False
            zm_st_kick[((ix, ans_zm_fin), cat_fin)] = qo_add(zm_st_kick.get(((ix, ans_zm_fin), cat_fin), QO_ZERO), amp_p)
    record_inner_witness(16)
    rho_zm = _reduced_cat_dm_from_branch_dict(zm_st_mid, {coh_cats[0]: 0, coh_cats[1]: 1}, 2)
    zm_kb_ok = all(
        zm_st_kick.get(((ix, 0), coh_cats[ic]), QO_ZERO)
        == qo_mul(qo_neg(coh_alphas[ix]) if zm_wants[ix] else coh_alphas[ix], coh_betas[ic])
        for ix in range(4) for ic in range(2)
    ) and len(zm_st_kick) == 8
    zm_gates_exact = next(iter(zm_gate_totals))
    zm_trace_sha = next(iter(zm_digests))
    check(
        zm_ok and len(zm_digests) == 1 and len(zm_gate_totals) == 1
        and zm_gates_exact == 275806
        and zm_trace_sha[:16] == "cfe9a2ae1e8f38db"
        and dm_pure_fidelity_qo(rho_zm, coh_betas) == QO_ONE
        and dm_purity_qo(rho_zm) == QO_ONE
        and zm_kb_ok,
        "sec5_modela_witnessA_scalar_streaming_8branch_schedule_invariance_fid1",
    )

    # Witness (B): Full Height-2 Compiled Toy TM 8-Branch Coherent (247,055 descriptors, 5,376 calls)
    # + Witness (B'): Height-2 Live-Oracle Equivalence (30,915 descriptors, 672 calls)
    def _run_compiled_toy_tm_traced(x_int, tape_buf, pi_list=(0, 1)):
        tr = ReversibleGateTracer()
        sig, mhist = eng_v48.oblivious_find_mask_traced(tape_buf, 15, tracer=tr, fine_trace=False)
        act = eng_v48.active_indices(tape_buf, sig)
        blk0_init = x_int & 3
        blk1_init = (x_int >> 2) & 3
        tree_nd = ("int", 2, ("int", 1, ("leaf", blk0_init), ("leaf", 0)), ("leaf", blk1_init))
        cnt = 0
        acc_ok = True
        calls_tot = 0
        for pi in pi_list:
            out_b = [0]
            st1 = {"calls": 0}
            a1_1, ad_1 = eng_v48.root_extract_rev_3reg(
                ftabs_by_pi[pi], tree_nd, out_b, None, tape_buf, sig,
                stats=st1, check_active_ref=act, oblivious=True, tracer=tr, fine_trace=False,
            )
            calls_tot += st1["calls"]
            if a1_1 != 0 or ad_1 != (0, 0):
                acc_ok = False
            eq1 = 1 if out_b[0] == 1 else 0
            cnt += eq1
            tr.emit(b"REV_CNT_CTRL_INC", _enc_trace_u32(pi))
            st2 = {"calls": 0}
            a1_2, ad_2 = eng_v48.root_extract_rev_3reg(
                ftabs_by_pi[pi], tree_nd, out_b, None, tape_buf, sig,
                stats=st2, check_active_ref=act, oblivious=True, tracer=tr, fine_trace=False,
            )
            calls_tot += st2["calls"]
            if out_b[0] != 0 or a1_2 != 0 or ad_2 != (0, 0):
                acc_ok = False
        ans = 1 if cnt > 0 else 0
        tr.emit(b"REV_ANS_NZ_XOR", b"\x00")
        for pi in reversed(pi_list):
            out_b = [0]
            st3 = {"calls": 0}
            a1_3, ad_3 = eng_v48.root_extract_rev_3reg(
                ftabs_by_pi[pi], tree_nd, out_b, None, tape_buf, sig,
                stats=st3, check_active_ref=act, oblivious=True, tracer=tr, fine_trace=False,
            )
            calls_tot += st3["calls"]
            if a1_3 != 0 or ad_3 != (0, 0):
                acc_ok = False
            eq1 = 1 if out_b[0] == 1 else 0
            cnt -= eq1
            tr.emit(b"REV_CNT_CTRL_DEC", _enc_trace_u32(pi))
            st4 = {"calls": 0}
            a1_4, ad_4 = eng_v48.root_extract_rev_3reg(
                ftabs_by_pi[pi], tree_nd, out_b, None, tape_buf, sig,
                stats=st4, check_active_ref=act, oblivious=True, tracer=tr, fine_trace=False,
            )
            calls_tot += st4["calls"]
            if out_b[0] != 0 or a1_4 != 0 or ad_4 != (0, 0):
                acc_ok = False
        s_rem, mh_rem, fnd_rem = eng_v48.oblivious_uncompute_mask_traced(tape_buf, 15, sig, mhist, tracer=tr, fine_trace=False)
        if mh_rem != (0, 0, 0, 0) or fnd_rem != 0:
            acc_ok = False
        return ans, cnt, acc_ok, s_rem, calls_tot, tr.total_gates, tr.digest()

    tm_st_mid = {}
    tm_st_kick = {}
    tm_digests = set()
    tm_gates_set = set()
    tm_calls_set = set()
    tm_coh_ok = True
    for ix, x_val in enumerate(coh_xs):
        for ic, ct in enumerate(coh_cats):
            amp = qo_mul(coh_alphas[ix], coh_betas[ic])
            buf = list(ct)
            ans_f, cnt_f, acc_f, sig_f, c_f, g_f, dig_f = _run_compiled_toy_tm_traced(x_val, buf, pi_list=(0, 1))
            tm_digests.add(dig_f)
            tm_gates_set.add(g_f)
            tm_calls_set.add(c_f)
            cat_mid = tuple(buf)
            if ans_f != coh_wants[ix] or cnt_f != 0 or (not acc_f) or sig_f != 0 or cat_mid != ct:
                tm_coh_ok = False
            tm_st_mid[((ix, ans_f, cnt_f, sig_f), cat_mid)] = qo_add(
                tm_st_mid.get(((ix, ans_f, cnt_f, sig_f), cat_mid), QO_ZERO), amp
            )
            amp_p = qo_neg(amp) if ans_f else amp
            ans_u, cnt_u, acc_u, sig_u, c_u, g_u, dig_u = _run_compiled_toy_tm_traced(x_val, buf, pi_list=(0, 1))
            tm_digests.add(dig_u)
            tm_gates_set.add(g_u)
            tm_calls_set.add(c_u)
            ans_final = ans_f ^ ans_u
            cat_fin = tuple(buf)
            if ans_final != 0 or cnt_u != 0 or (not acc_u) or sig_u != 0 or cat_fin != ct:
                tm_coh_ok = False
            tm_st_kick[((ix, ans_final, cnt_u, sig_u), cat_fin)] = qo_add(
                tm_st_kick.get(((ix, ans_final, cnt_u, sig_u), cat_fin), QO_ZERO), amp_p
            )
    record_inner_witness(16)
    rho_tm = _reduced_cat_dm_from_branch_dict(tm_st_mid, {coh_cats[0]: 0, coh_cats[1]: 1}, 2)
    tm_kb_ok = all(
        tm_st_kick.get(((ix, 0, 0, 0), coh_cats[ic]), QO_ZERO)
        == qo_mul(qo_neg(coh_alphas[ix]) if coh_wants[ix] else coh_alphas[ix], coh_betas[ic])
        for ix in range(4) for ic in range(2)
    ) and len(tm_st_kick) == 8
    h2_gates_exact = next(iter(tm_gates_set))
    h2_calls_exact = next(iter(tm_calls_set))
    h2_trace_sha = next(iter(tm_digests))

    h2_live_digs = set()
    h2_live_gates = set()
    h2_live_ok = True
    for x_lv, pi_lv in ((0, 0), (15, 1)):
        nd_lv = ("int", 2, ("int", 1, ("leaf", x_lv & 3), ("leaf", 0)), ("leaf", (x_lv >> 2) & 3))
        want_lv = ftabs_by_pi[pi_lv][2][ftabs_by_pi[pi_lv][1][x_lv & 3][0]][(x_lv >> 2) & 3]
        ora_lv = (lambda tg, iv, jv, tr_in, _p=pi_lv: toy_tm_total_oracle(tg, _p, iv, jv, tracer=tr_in))
        for ct_lv in coh_cats:
            buf_lv = list(ct_lv)
            tr_lv = ReversibleGateTracer()
            sig_lv, mh_lv = eng_v48.oblivious_find_mask_traced(buf_lv, 15, tracer=tr_lv, fine_trace=False)
            act_lv = eng_v48.active_indices(buf_lv, sig_lv)
            out_lv = [0]
            st_lv = {"calls": 0}
            a1_lv, ad_lv = eng_v48.root_extract_rev_3reg(
                None, nd_lv, out_lv, None, buf_lv, sig_lv,
                stats=st_lv, check_active_ref=act_lv, oblivious=True, tracer=tr_lv, fine_trace=False, oracle_fn=ora_lv,
            )
            sr_lv, mhr_lv, fr_lv = eng_v48.oblivious_uncompute_mask_traced(buf_lv, 15, sig_lv, mh_lv, tracer=tr_lv, fine_trace=False)
            h2_live_digs.add(tr_lv.digest())
            h2_live_gates.add(tr_lv.total_gates)
            if (
                out_lv[0] != want_lv or a1_lv != 0 or ad_lv != (0, 0)
                or st_lv["calls"] != 672 or sr_lv != 0 or mhr_lv != (0, 0, 0, 0) or fr_lv != 0
                or tuple(buf_lv) != ct_lv
            ):
                h2_live_ok = False
    record_inner_witness(4)
    check(
        tm_coh_ok
        and len(tm_digests) == 1
        and tm_calls_set == {5376}
        and tm_gates_set == {247055}
        and h2_trace_sha[:16] == "a0b0a8e967f70368"
        and dm_pure_fidelity_qo(rho_tm, coh_betas) == QO_ONE
        and dm_purity_qo(rho_tm) == QO_ONE
        and tm_kb_ok,
        "sec5_modela_witnessB_h2_coherent_schedule_invariance_fid1",
    )
    check(
        h2_live_ok
        and len(h2_live_digs) == 1
        and h2_live_gates == {30915},
        "sec5_modela_witnessBprime_h2_live_oracle_equivalence_4runs",
    )

    # 6. Williams Lemma 2.1 ((k+1)-Tape) + Sec. 3.2 Fan-In (d' = 2(k+1)) & Itemized Stack Width (ceil(log2 q) + 2r + 7) Probe
    k_tape_ok = True
    k_tape_table = {}
    gd_seq = []
    for k_tapes in (1, 2, 3, 4):
        tapes_br = k_tapes + 1
        fan_in = 2 * tapes_br
        gather_depth = ilog2_ceil(fan_in)
        gd_seq.append(gather_depth)
        T_ex = 1 << 100
        b_ex = ceil_isqrt(T_ex)
        B_ex = ceil_div_int(2 * T_ex, b_ex)
        h_bin = B_ex * gather_depth
        T_cmp = 1 << 1024
        b_cmp = ceil_isqrt(T_cmp)
        B_cmp = ceil_div_int(2 * T_cmp, b_cmp)
        h_cmp = B_cmp * gather_depth
        s_clean_proxy = h_cmp + (fan_in * b_cmp)
        s_williams_cm = isqrt(T_cmp * 1024)
        if not (s_clean_proxy < s_williams_cm and gather_depth <= 4):
            k_tape_ok = False
        k_tape_table[f"k{k_tapes}_br{tapes_br}_c{fan_in}"] = (gather_depth, h_bin.bit_length(), s_clean_proxy.bit_length())
    if tuple(gd_seq) != (2, 3, 3, 4):
        k_tape_ok = False
    stack_bits_ok = all(
        ilog2_ceil(5 * 6) == 5 and (ilog2_ceil(q_s) + 2 * r_s + 7) == want_sb
        for (r_s, q_s, want_sb) in ((2, 7, 14), (3, 31, 18), (4, 211, 23), (5, 2311, 29))
    )
    check(k_tape_ok and stack_bits_ok, "sec5_modela_williams_kplus1_sec32_fanin_2kp1_and_stack_width_probe", category="tradeoff_probe")

    records.append(f"TOY_XS:{coh_xs}|ZM_G:{zm_gates_exact}|ZM_SHA:{zm_trace_sha[:16]}|H2_C:{h2_calls_exact}|H2_G:{h2_gates_exact}|H2_SHA:{h2_trace_sha[:16]}|DOUB:{doub_trace}")
    return {
        "doubling_trace": doub_trace,
        "toy_tm_quadrants": graph_acc_counts,
        "toy_tm_coherent_xs": coh_xs,
        "toy_tm_coherent_wants": coh_wants,
        "zm_streaming_descriptors_per_run": zm_gates_exact,
        "zm_streaming_trace_sha256_prefix": zm_trace_sha[:16],
        "h2_synchronized_calls_per_run": h2_calls_exact,
        "h2_synchronized_descriptors_per_run": h2_gates_exact,
        "h2_trace_sha256_prefix": h2_trace_sha[:16],
        "k_tape_conversion": k_tape_table,
        "digest": sha256("|".join(records).encode("utf-8")).hexdigest()[:16],
    }


# ===========================================================================
# MODULE 8 (SECTION 6): RANDOMIZED-VS-QUANTUM WILLIAMS-BEN DANIEL WEDGE,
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
    # Theorem 14(1): Catastrophic Bias of Independent Blockwise Averaging
    # ------------------------------------------------------------------
    and_summary = {}
    for h in (2, 3, 4):
        k_g = 1 << (h - 2)
        ps_par, pi_par = _eval_and_tree_shared_vs_indep(h, 1, "parity")
        want_pi_par = Fraction(1, 1 << k_g)
        check(ps_par == F1 and pi_par == want_pi_par, f"sec6_thm14_and_parity_h{h}_exact")
        and_summary[f"h{h}_par"] = (str(ps_par), str(pi_par))

        if h in (2, 3):
            ps_eq, pi_eq = _eval_and_tree_shared_vs_indep(h, 2, "full_eq")
            want_pi_eq = Fraction(1, 1 << (2 * k_g))
            check(ps_eq == F1 and pi_eq == want_pi_eq, f"sec6_thm14_and_fulleq_h{h}_b2_exact")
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
            f"sec6_thm14_bpp_signflip_h{h}_b{b_bits}_{mode}_q{q_exp}",
        )
        flip_summary[f"h{h}_b{b_bits}_{mode}"] = (str(s0), str(s1), str(i0), str(i1))

    # ------------------------------------------------------------------
    # Theorem 14(2): Black-Box Block-Transition Support-Size Obstruction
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
    check(supp_bounds_ok, "sec6_thm14_blackbox_support_threshold_b2_to_5")

    # ------------------------------------------------------------------
    # Theorem 14(2): Existential Sharp k-Wise Independence Threshold k = b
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
    check(kwise_ok, "sec6_thm14_existential_kwise_threshold_k_eq_b_for_b2_to_6")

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
        "sec6_thm14_mixture_scope_control_not_all_kwise_hit_half",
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
        "sec6_thm14_rao_abi_orthonormality_and_tight_b3_k2",
    )

    # ------------------------------------------------------------------
    # Theorem 14(2): Honest Parseval & Bent Small-Bias Control (b = 6, M = 28)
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
        "sec6_thm14_honest_scope_bent_small_bias_parseval_exact",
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
    # Theorem 15(1): Exact Read-Once Marginal Propagation & Linear l1-Contraction
    # ------------------------------------------------------------------
    t_h2 = _build_ro_tree(2, seed=1)
    p_prop_h2 = _ro_propagate_exact(t_h2)
    p_glob_h2 = _ro_exhaustive_global(t_h2)
    check(p_prop_h2 == p_glob_h2 and sum(p_prop_h2) == F1, "sec6_thm15_ro_tree_h2_exact_vs_exhaustive_2187")

    ro_err_table = {}
    for h in (2, 3, 4):
        tr = _build_ro_tree(h, seed=3)
        p_ex = _ro_propagate_exact(tr)
        check(sum(p_ex) == F1 and all(q >= F0 for q in p_ex), f"sec6_thm15_ro_tree_h{h}_valid_simplex")
        for prec in (4, 6, 8):
            p_rd, eta_sum = _ro_propagate_rounded(tr, prec)
            l1_actual = sum(abs(p_ex[i] - p_rd[i]) for i in range(4))
            check(
                sum(p_rd) == F1 and eta_sum > F0 and l1_actual > F0 and l1_actual <= eta_sum,
                f"sec6_thm15_ro_tree_h{h}_prec{prec}_nonvacuous_linear_l1_bound",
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
    check(mk_ok, "sec6_thm15_markov_l1_contraction_witness")

    # ------------------------------------------------------------------
    # Theorem 15(2): Live Nisan G_3 PRG over GF(4) (exact 3,280 tapes)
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
    check(two_univ_ok, "sec6_thm15_gf4_affine_hash_exact_2_universal")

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
        "sec6_thm15_nisan_g3_live_16384_seeds_3280_tapes_exact",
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
    check(bro_ok, "sec6_thm15_block_read_once_beats_bendaniel_exact_sq", category="tradeoff_probe")

    # ------------------------------------------------------------------
    # Theorem 16: Exact Zero-Shared-Randomness Separation across ALL k = 1..8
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

    check(q_sep_ok, "sec6_thm16_product_hadamard_l1_linf_and_zero_mid_tv_flip_all_k1_to_8")

    width_ok = True
    for h in (1, 2, 3, 4):
        dim = 1 << h
        sv_s = _apply_hadamard_all_qo([QO_ONE] + [QO_ZERO] * (dim - 1), h)
        l1_s = QO_ZERO
        for a in sv_s:
            l1_s = qo_add(l1_s, qo_real_abs(a))
        l1_p = sum(abs(x) for x in [Fraction(1, dim)] * dim)
        if qo_mul(l1_s, l1_s) != (Fraction(dim, 1), F0, F0, F0) or l1_p != F1:
            width_ok = False
    check(width_ok, "sec6_thm16_product_hadamard_width_sweep_h1_to_4_l1sq_2powh_vs_stochastic_1")

    records.append(
        f"RO_H2_EXACT|RO_ERR:{ro_err_table}|NISAN_G3_T3280_ERR:{nisan_err}|TV:{nisan_tv}|SEC6_THM16_K1_8:{amp_table}"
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
        "sec6_thm16_signed_vs_stochastic_k1_to_8": amp_table,
        "digest": sha256("|".join(records).encode("utf-8")).hexdigest()[:16],
    }


def _run_sec6_proxy_and_pathpair_subsuite():
    # ------------------------------------------------------------------
    # Proposition 5: Exact Conditional Cost-Proxy Minimization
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
    check(cost_ok, "sec6_prop5_exact_interval_min_F2_G2_and_hierarchy_verified", category="tradeoff_probe")

    # Live 3-qubit 8-gate Q(zeta_8) Ben Daniel path-pair summation witness
    p_dense, p_pair, n_pairs = _run_3q_circuit_dense_and_pathpair()
    check(
        p_dense == p_pair and n_pairs == 16
        and p_dense == (FHALF, Fraction(-1, 4), F0, Fraction(1, 4)),
        "sec6_prop5_live_3q_8gate_bendaniel_pathpair_equals_dense_born",
    )

    return {
        "proxy_cost_probes": cost_probes,
        "bendaniel_3q_pathpair_prob_qsqrt2": (str(p_dense[0]), str(p_dense[1])),
        "sub_record": f"SEC6_PROXY_COST:{cost_probes}|PP_EQ_DENSE:{p_dense[0]},{p_dense[1]}",
    }


def run_module_8_williams_bendaniel_wedge():
    set_section("M8_SEC6_WILLIAMS_BENDANIEL_WEDGE_AND_PROXIES")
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
    r6 = run_module_6_general_r_and_live_r4_v44520()
    r7 = run_module_7_finite_model_a_toy_tm_suite()
    r8 = run_module_8_williams_bendaniel_wedge()
    elapsed_ns = monotonic_ns() - t0

    canonical_payload = (
        f"SRC={r0['source_sha256']}|M1={r1}|M2={r2}|M3={r3}|M4={r4}|M5={r5}|M6={r6}|M7={r7}|M8={r8}"
        f"|CHECKS={_CHECK_COUNT}|SECTIONS={sorted(_SECTION_COUNTS.items())}"
        f"|CATS={sorted(_CATEGORY_COUNTS.items())}|INNER={_INNER_WITNESS_EVALS}"
        f"|SEC_INNER={sorted(_SECTION_INNER_EVALS.items())}"
    )
    payload_digest = sha256(canonical_payload.encode("utf-8")).hexdigest()

    print("=== QUANTITATIVE UNITARY CATALYST RIGIDITY & EQUIVARIANT MV CATALYTIC TREEEVAL VERIFIER (v2.0.0) ===")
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
    print(f"m6_sec4_5_genr_r4_dig   : {r6['digest']}")
    print(f"m7_sec5_modela_toytm_dg : {r7['digest']}")
    print(f"m8_sec6_wedge_digest    : {r8['digest']}")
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
