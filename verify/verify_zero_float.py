"""Zero-float exact-Q / exact-Z verification script for:
Exact Real-Cone Entrywise Power Critical Exponents for Cycles and Bipartite Graphs.

Strict AST (0, 0, 0) discipline:
  - 0 float literals
  - 0 float() / float-casting calls
  - 0 imports of math, cmath, numpy, scipy, mpmath, decimal, statistics
All inequalities, matrix identities, Taylor bounds, and TeX constant parity checks
are certified purely in exact integer / rational (fractions.Fraction) arithmetic.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import re
import sys


# ---------------------------------------------------------------------------
# 1. Exact rational interval arithmetic (pure Fraction, rigorous tails)
# ---------------------------------------------------------------------------

def iv_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(prods), max(prods))


def iv_div(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    assert b[0] > 0, "Denominator interval must be strictly positive"
    return iv_mul(a, (Fraction(1, 1) / b[1], Fraction(1, 1) / b[0]))


def iv_sqrt(x: tuple[Fraction, Fraction], bits: int = 80) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure of sqrt([x_lo, x_hi]) for x_lo > 0 via integer isqrt."""
    assert x[0] > 0 and x[0] <= x[1]
    scale = 1 << bits
    # Lower bound for sqrt(x_lo): floor(sqrt(x_lo * scale^2)) / scale
    num_lo = x[0].numerator * (scale * scale) // x[0].denominator
    r_lo = _isqrt(num_lo)
    assert Fraction(r_lo, scale) ** 2 <= x[0]
    # Upper bound for sqrt(x_hi): ceil(sqrt(x_hi * scale^2)) / scale
    num_hi = (x[1].numerator * (scale * scale) + x[1].denominator - 1) // x[1].denominator
    r_hi = _isqrt(num_hi)
    if r_hi * r_hi < num_hi:
        r_hi += 1
    assert Fraction(r_hi, scale) ** 2 >= x[1]
    return (Fraction(r_lo, scale), Fraction(r_hi, scale))


def _isqrt(n: int) -> int:
    assert n >= 0
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def log_rat_interval(r: Fraction, terms: int = 45) -> tuple[Fraction, Fraction]:
    """Rigorous rational enclosure of log(r) for r > 0 using
    log(r) = 2 * sum_{k=0}^{N-1} y^{2k+1}/(2k+1) + tail, where y = (r-1)/(r+1).
    Range reduction divides/multiplies by 2 so y is small, with explicit assert |y| < 1.
    """
    assert r > 0
    if r == Fraction(1, 1):
        return (Fraction(0, 1), Fraction(0, 1))
    # Direct series for log(2) first when r == 2: y = 1/3, |y| < 1!
    if r == Fraction(2, 1):
        y = Fraction(1, 3)
        assert abs(y) < 1
        y2 = y * y
        s = Fraction(0, 1)
        ypow = y
        for k in range(terms):
            s += ypow / (2 * k + 1)
            ypow *= y2
        # Remainder: 2 * sum_{k>=terms} y^{2k+1}/(2k+1) < 2 * y^{2*terms+1} / ((2*terms+1) * (1 - y^2))
        rem = Fraction(2, 1) * ypow / ((2 * terms + 1) * (Fraction(1, 1) - y2))
        lo = Fraction(2, 1) * s
        hi = lo + rem
        return (lo, hi)
    # Range reduce r into [3/4, 3/2] by powers of 2
    p2 = 0
    cur = r
    while cur > Fraction(3, 2):
        cur /= 2
        p2 += 1
    while cur < Fraction(3, 4):
        cur *= 2
        p2 -= 1
    y = (cur - Fraction(1, 1)) / (cur + Fraction(1, 1))
    assert abs(y) < Fraction(1, 3), f"Expected |y| < 1/3 after range reduction, got {y}"
    y2 = y * y
    s = Fraction(0, 1)
    ypow = y
    for k in range(terms):
        s += ypow / (2 * k + 1)
        ypow *= y2
    # Sign of remainder matches sign of y
    abs_rem = Fraction(2, 1) * abs(ypow) / ((2 * terms + 1) * (Fraction(1, 1) - y2))
    base = Fraction(2, 1) * s
    if y >= 0:
        cur_iv = (base, base + abs_rem)
    else:
        cur_iv = (base - abs_rem, base)
    if p2 == 0:
        return cur_iv
    ln2 = log_rat_interval(Fraction(2, 1), terms=terms)
    return iv_add(cur_iv, iv_mul((Fraction(p2, 1), Fraction(p2, 1)), ln2))


def log_interval(x: tuple[Fraction, Fraction], terms: int = 45) -> tuple[Fraction, Fraction]:
    assert x[0] > 0 and x[0] <= x[1]
    lo = log_rat_interval(x[0], terms=terms)[0]
    hi = log_rat_interval(x[1], terms=terms)[1]
    return (lo, hi)


def two_cos_pi_over_2m_interval(m: int) -> tuple[Fraction, Fraction]:
    """Exact algebraic rational enclosures for 2*cos(pi/(2m)) for m in {2, 3, 4, 5, 6}:
      m=2: 2*cos(pi/4)  = sqrt(2)
      m=3: 2*cos(pi/6)  = sqrt(3)
      m=4: 2*cos(pi/8)  = sqrt(2 + sqrt(2))
      m=5: 2*cos(pi/10) = sqrt((5 + sqrt(5))/2)
      m=6: 2*cos(pi/12) = sqrt(2 + sqrt(3))
    """
    if m == 2:
        return iv_sqrt((Fraction(2, 1), Fraction(2, 1)))
    if m == 3:
        return iv_sqrt((Fraction(3, 1), Fraction(3, 1)))
    if m == 4:
        s2 = iv_sqrt((Fraction(2, 1), Fraction(2, 1)))
        return iv_sqrt(iv_add((Fraction(2, 1), Fraction(2, 1)), s2))
    if m == 5:
        s5 = iv_sqrt((Fraction(5, 1), Fraction(5, 1)))
        half = (Fraction(1, 2), Fraction(1, 2))
        return iv_sqrt(iv_mul(half, iv_add((Fraction(5, 1), Fraction(5, 1)), s5)))
    if m == 6:
        s3 = iv_sqrt((Fraction(3, 1), Fraction(3, 1)))
        return iv_sqrt(iv_add((Fraction(2, 1), Fraction(2, 1)), s3))
    raise ValueError(f"Unsupported m={m}")


# ---------------------------------------------------------------------------
# 2. Exact integer / rational matrix helpers
# ---------------------------------------------------------------------------

def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    k_len = len(B)
    m = len(B[0])
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            s = Fraction(0, 1)
            for k in range(k_len):
                s += A[i][k] * B[k][j]
            row.append(s)
        out.append(row)
    return out


def mat_transpose(A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def check_ast_zero_float(script_path: Path) -> tuple[int, int, int]:
    """Audit AST of this file for (float_literals, float_calls, float_imports)."""
    tree = ast.parse(script_path.read_text(encoding="utf-8"))
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics"}
    float_lits = 0
    float_calls = 0
    float_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                float_imports += 1
    return (float_lits, float_calls, float_imports)


# ---------------------------------------------------------------------------
# 3. Verification certificates for Theorems 1, 2, 3, 4
# ---------------------------------------------------------------------------

def verify_tangent_maclaurin_positivity(max_r: int = 39) -> list[int]:
    """Certify exact polynomial recurrence P_0(y) = y, P_{r+1}(y) = (1 + y^2) P_r'(y)
    proving every derivative (tan)^{(2k-1)}(0) = P_{2k-1}(0) > 0 for k = 1..20,
    hence every Maclaurin coefficient a_k = P_{2k-1}(0)/(2k)! > 0 in -log cos(phi).
    """
    # Represent polynomial as list of integer coefficients [c_0, c_1, ...]
    P = [0, 1]  # P_0(y) = y
    tangent_nums = []
    for r in range(max_r):
        # Differentiate P
        dP = [i * P[i] for i in range(1, len(P))]
        # Multiply by (1 + y^2)
        nxt = [0] * (len(dP) + 2)
        for i, c in enumerate(dP):
            nxt[i] += c
            nxt[i + 2] += c
        P = nxt
        assert all(c >= 0 for c in P), f"Negative coefficient at r={r + 1}"
        if (r + 1) % 2 == 1:
            assert P[0] > 0, f"Non-positive tangent number at r={r + 1}"
            tangent_nums.append(P[0])
        else:
            assert P[0] == 0, f"Even derivative of tan at 0 must vanish at r={r + 1}"
    # Known first 6 tangent numbers: 1, 2, 16, 272, 7936, 353792
    assert tangent_nums[:6] == [1, 2, 16, 272, 7936, 353792]
    return tangent_nums


def verify_odd_cycle_signature_identity(m_values: tuple[int, ...] = (1, 2, 3, 4, 5)) -> None:
    """Certify alternating signature S = diag((-1)^0, ..., (-1)^{2m}) flips every edge
    (k, k+1) for k < 2m+1 and preserves the frustrated edge (2m+1, 1) since (-1)^{2m} = +1.
    """
    for m in m_values:
        n = 2 * m + 1
        s = [1 if i % 2 == 0 else -1 for i in range(n)]
        for k in range(n - 1):
            assert s[k] * s[k + 1] == -1
        assert s[n - 1] * s[0] == 1


def verify_even_cycle_constants() -> dict[str, tuple[Fraction, Fraction]]:
    """Compute rigorous rational enclosures for alpha_*(2m) = log(2)/log(2 cos(pi/(2m)))."""
    ln2 = log_rat_interval(Fraction(2, 1))
    out: dict[str, tuple[Fraction, Fraction]] = {}
    for m in (2, 3, 4, 5, 6):
        n = 2 * m
        if m == 2:
            out[f"alpha_star_{n}"] = (Fraction(2, 1), Fraction(2, 1))
        else:
            xi = two_cos_pi_over_2m_interval(m)
            ln_xi = log_interval(xi)
            alpha_iv = iv_div(ln2, ln_xi)
            out[f"alpha_star_{n}"] = alpha_iv
    # Verify strict monotonicity: 2 = alpha_*(4) > alpha_*(6) > alpha_*(8) > alpha_*(10) > alpha_*(12) > 1
    assert out["alpha_star_4"][0] > out["alpha_star_6"][1]
    assert out["alpha_star_6"][0] > out["alpha_star_8"][1]
    assert out["alpha_star_8"][0] > out["alpha_star_10"][1]
    assert out["alpha_star_10"][0] > out["alpha_star_12"][1]
    assert out["alpha_star_12"][0] > Fraction(1, 1)
    return out


def verify_q6_certificate() -> dict[str, object]:
    """Certify the exact 6x6 block-circulant orthogonal witness
    Q_6 = (1/14) circ(14 I_2 - J_2, 3 J_2, -2 J_2).
    """
    A_blk = [[13, -1], [-1, 13]]
    B_blk = [[3, 3], [3, 3]]
    C_blk = [[-2, -2], [-2, -2]]
    blocks = [
        [A_blk, B_blk, C_blk],
        [C_blk, A_blk, B_blk],
        [B_blk, C_blk, A_blk],
    ]
    M14 = [[0] * 6 for _ in range(6)]
    for br in range(3):
        for bc in range(3):
            for i in range(2):
                for j in range(2):
                    M14[2 * br + i][2 * bc + j] = blocks[br][bc][i][j]
    Q6 = [[Fraction(M14[i][j], 14) for j in range(6)] for i in range(6)]
    prod = mat_mul(Q6, mat_transpose(Q6))
    for i in range(6):
        for j in range(6):
            expected = Fraction(1, 1) if i == j else Fraction(0, 1)
            assert prod[i][j] == expected, f"Q6 orthogonality failed at ({i},{j})"
    # Verify row sums and column sums equal 1
    for i in range(6):
        assert sum(Q6[i]) == Fraction(1, 1)
        assert sum(Q6[r][i] for r in range(6)) == Fraction(1, 1)
    # Verify exact row multiset {13, 3, 3, -2, -2, -1}
    for i in range(6):
        assert sorted(M14[i]) == [-2, -2, -1, 3, 3, 13]

    # Exact integer derivative certificate at alpha = 1^+: 13^13 * 3^6 > 2^4 * 14^14
    deriv_lhs = (13 ** 13) * (3 ** 6)
    deriv_rhs = (2 ** 4) * (14 ** 14)
    assert deriv_lhs == 220795952705752437
    assert deriv_rhs == 177792109208928256
    assert deriv_lhs > deriv_rhs

    # Exact integer 20th-power rational interval certificate at alpha = 21/20:
    L13 = Fraction(5542, 375)
    L3 = Fraction(2377, 750)
    U2 = Fraction(1553, 750)
    U14 = Fraction(639, 40)
    assert L13.numerator ** 20 < (13 ** 21) * (L13.denominator ** 20)
    assert L3.numerator ** 20 < (3 ** 21) * (L3.denominator ** 20)
    assert U2.numerator ** 20 > (2 ** 21) * (U2.denominator ** 20)
    assert U14.numerator ** 20 > (14 ** 21) * (U14.denominator ** 20)
    margin = L13 + Fraction(2, 1) * L3 - Fraction(2, 1) * U2 - Fraction(1, 1) - U14
    assert margin == Fraction(1, 1000) and margin > 0

    return {
        "M14": M14,
        "deriv_lhs": deriv_lhs,
        "deriv_rhs": deriv_rhs,
        "L13": str(L13),
        "L3": str(L3),
        "U2": str(U2),
        "U14": str(U14),
        "margin_21_20": str(margin),
    }


def verify_fano_pg22_certificate() -> dict[str, object]:
    """Certify Fano plane PG(2, 2) Singer circulant (n=7, D={0, 1, 3} mod 7)
    and exact 5th-power integer certificate at alpha = 6/5.
    """
    v = 7
    D = {0, 1, 3}
    N7 = [[Fraction(1 if (j - i) % v in D else 0, 1) for j in range(v)] for i in range(v)]
    NNt = mat_mul(N7, mat_transpose(N7))
    for i in range(v):
        for j in range(v):
            expected = Fraction(3, 1) if i == j else Fraction(1, 1)
            assert NNt[i][j] == expected

    # Exact algebraic orthogonality in Q(sqrt(2)):
    # a = (2*sqrt(2) + 1)/7 = (1/7) + (2/7)*sqrt(2)
    # b = (3*sqrt(2) - 2)/14 = (-1/7) + (3/14)*sqrt(2)
    a0, a1 = Fraction(1, 7), Fraction(2, 7)
    b0, b1 = Fraction(-1, 7), Fraction(3, 14)
    def qsqrt2_mul(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    a_sq = qsqrt2_mul((a0, a1), (a0, a1))
    b_sq = qsqrt2_mul((b0, b1), (b0, b1))
    ab = qsqrt2_mul((a0, a1), (b0, b1))
    # 3*a^2 + 4*b^2 == 1
    diag = (3 * a_sq[0] + 4 * b_sq[0], 3 * a_sq[1] + 4 * b_sq[1])
    assert diag == (Fraction(1, 1), Fraction(0, 1))
    # a^2 - 4*a*b + 2*b^2 == 0
    off = (a_sq[0] - 4 * ab[0] + 2 * b_sq[0], a_sq[1] - 4 * ab[1] + 2 * b_sq[1])
    assert off == (Fraction(0, 1), Fraction(0, 1))
    # 3*a - 4*b == 1
    row_sum = (3 * a0 - 4 * b0, 3 * a1 - 4 * b1)
    assert row_sum == (Fraction(1, 1), Fraction(0, 1))

    # Exact rational bounds for sqrt(2) and 5th-power certificate at alpha = 6/5
    s2_lo = Fraction(1393, 985)
    s2_hi = Fraction(577, 408)
    assert s2_lo ** 2 < 2 < s2_hi ** 2
    a_lo = (2 * s2_lo + 1) / 7
    b_hi = (3 * s2_hi - 2) / 14
    assert a_lo == Fraction(3771, 6895)
    assert b_hi == Fraction(305, 1904)
    La = Fraction(121, 250)
    Ub = Fraction(14, 125)
    assert (La.numerator ** 5) * (a_lo.denominator ** 6) < (a_lo.numerator ** 6) * (La.denominator ** 5)
    assert (Ub.numerator ** 5) * (b_hi.denominator ** 6) > (b_hi.numerator ** 6) * (Ub.denominator ** 5)
    margin = Fraction(3, 1) * La - Fraction(4, 1) * Ub - Fraction(1, 1)
    assert margin == Fraction(1, 250) and margin > 0

    return {
        "singer_set_mod_7": sorted(D),
        "s2_lo": str(s2_lo),
        "s2_hi": str(s2_hi),
        "a_lo": str(a_lo),
        "b_hi": str(b_hi),
        "La": str(La),
        "Ub": str(Ub),
        "margin_6_5": str(margin),
    }


def verify_pg24_certificate() -> dict[str, object]:
    """Certify exact rational PG(2, 4) Singer circulant (n=21, D={0, 1, 4, 14, 16} mod 21),
    Q_21 = (3/7) N_21 - (1/14) (J_21 - N_21), and exact integer certificate 75^2 > 14^3 at alpha=3/2.
    """
    v = 21
    D = {0, 1, 4, 14, 16}
    # Check Singer difference property
    diffs = set()
    for x in D:
        for y in D:
            if x != y:
                diffs.add((x - y) % v)
    assert diffs == set(range(1, v))

    N21 = [[Fraction(1 if (j - i) % v in D else 0, 1) for j in range(v)] for i in range(v)]
    NNt = mat_mul(N21, mat_transpose(N21))
    for i in range(v):
        for j in range(v):
            expected = Fraction(5, 1) if i == j else Fraction(1, 1)
            assert NNt[i][j] == expected

    a = Fraction(3, 7)
    b = Fraction(1, 14)
    Q21 = [[a if N21[i][j] == 1 else -b for j in range(v)] for i in range(v)]
    prod = mat_mul(Q21, mat_transpose(Q21))
    for i in range(v):
        for j in range(v):
            expected = Fraction(1, 1) if i == j else Fraction(0, 1)
            assert prod[i][j] == expected
    for i in range(v):
        assert sum(Q21[i]) == Fraction(1, 1)
        assert sum(Q21[r][i] for r in range(v)) == Fraction(1, 1)

    # Exact integer certificate at alpha = 3/2:
    # 5*(3/7)^(3/2) - 16*(1/14)^(3/2) > 1 <=> 30*sqrt(6) - 16 > 14*sqrt(14)
    # <=> 15*sqrt(6) > 8 + 7*sqrt(14) <=> 1350 > 750 + 112*sqrt(14) <=> 75 > 14*sqrt(14) <=> 5625 > 2744
    assert 15 * 15 * 6 == 1350
    assert 8 * 8 + 49 * 14 == 750
    assert 1350 - 750 == 600
    assert 600 // 8 == 75 and 112 // 8 == 14
    assert 75 ** 2 == 5625 and 14 ** 3 == 2744
    assert 75 ** 2 > 14 ** 3

    # Also verify parametric PG(2, m^2) exact rational identities for m = 2..12
    for m in range(2, 13):
        a_m = Fraction(m + 1, m * m + m + 1)
        b_m = Fraction(1, m * (m * m + m + 1))
        assert (m * m + 1) * (a_m ** 2) + (m ** 4) * (b_m ** 2) == Fraction(1, 1)
        assert (a_m ** 2) - 2 * (m * m) * a_m * b_m + (m ** 4 - m * m) * (b_m ** 2) == Fraction(0, 1)
        assert (m * m + 1) * a_m - (m ** 4) * b_m == Fraction(1, 1)

    return {
        "singer_set_mod_21": sorted(D),
        "a": str(a),
        "b": str(b),
        "cert_lhs_sq": 75 ** 2,
        "cert_rhs_cube": 14 ** 3,
    }



def verify_f3_fourier_and_girth6_certificates() -> dict[str, object]:
    """Certify exact rational B_2 = Re(F_{F_3^2}) in (1/6) Z^{9x9} satisfying
    B_2^2 = (1/2)(I_9 + P_inv) and exact integer identity (S S^T - 4 I_13)^2 = 13 I_13 - J_13
    for S = I - P - P^3 - P^9 mod 13.
    """
    pts = [(a, b) for a in range(3) for b in range(3)]
    N = 9
    B2 = [
        [
            Fraction(1, 3) if (x[0] * y[0] + x[1] * y[1]) % 3 == 0 else Fraction(-1, 6)
            for y in pts
        ]
        for x in pts
    ]
    B2_sq = mat_mul(B2, B2)
    idx_map = {p: i for i, p in enumerate(pts)}
    for i, x in enumerate(pts):
        neg_i = idx_map[((-x[0]) % 3, (-x[1]) % 3)]
        for j in range(N):
            expected = (Fraction(1, 2) if i == j else Fraction(0, 1)) + (
                Fraction(1, 2) if neg_i == j else Fraction(0, 1)
            )
            assert B2_sq[i][j] == expected, f"B2^2 mismatch at ({i},{j})"
    # Verify exact row counts: row 0 has 9 entries of 1/3; rows 1..8 have 3 of 1/3 and 6 of -1/6
    assert B2[0].count(Fraction(1, 3)) == 9
    for i in range(1, N):
        assert B2[i].count(Fraction(1, 3)) == 3
        assert B2[i].count(Fraction(-1, 6)) == 6

    # Girth-6 bipartite PG(2, 3) signed circulant S = I - P - P^3 - P^9 mod 13
    m13 = 13
    S = [
        [
            Fraction(1, 1) if (j - i) % m13 == 0
            else (Fraction(-1, 1) if (j - i) % m13 in (1, 3, 9) else Fraction(0, 1))
            for j in range(m13)
        ]
        for i in range(m13)
    ]
    SSt = mat_mul(S, mat_transpose(S))
    M = [
        [SSt[i][j] - (Fraction(4, 1) if i == j else Fraction(0, 1)) for j in range(m13)]
        for i in range(m13)
    ]
    M2 = mat_mul(M, M)
    for i in range(m13):
        for j in range(m13):
            expected = Fraction(12, 1) if i == j else Fraction(-1, 1)
            assert M2[i][j] == expected, f"(S S^T - 4 I)^2 mismatch at ({i},{j})"

    # Verify Q6 exact rational lower bound 1 + 1/(1000 * U14) = 1 + 1/15975 > 1.0000625
    U14 = Fraction(639, 40)
    lb_q6 = Fraction(1, 1) + Fraction(1, 1000) / U14
    assert lb_q6 == Fraction(15976, 15975)
    assert lb_q6 > Fraction(10000625, 10000000)
    return {
        "B2_projection_verified": True,
        "S_mod_13_identity_verified": True,
        "q6_rational_lb": str(lb_q6),
    }


def check_decimal_in_interval(dec_str: str, iv: tuple[Fraction, Fraction], last_digit_tol: int = 1) -> None:
    """Verify a printed decimal string (e.g. '1.261860') is a valid rounded value of iv."""
    s = dec_str.strip()
    if "." in s:
        whole, frac = s.split(".")
        scale = 10 ** len(frac)
        val = Fraction(int(whole) * scale + int(frac), scale)
        eps = Fraction(last_digit_tol, scale)
    else:
        val = Fraction(int(s), 1)
        eps = Fraction(0, 1)
    assert iv[0] <= val + eps and iv[1] >= val - eps, (
        f"Decimal {dec_str} outside certified interval [{iv[0]}, {iv[1]}]"
    )


def verify_tex_parity(repo_root: Path, cycle_ivs: dict[str, tuple[Fraction, Fraction]]) -> None:
    """Check digit-by-digit parity between paper/main.tex and certified constants."""
    tex_path = repo_root / "paper" / "main.tex"
    if not tex_path.exists():
        return
    tex = tex_path.read_text(encoding="utf-8")
    # Author canonical check
    assert "Lluis Eriksson" in tex, "Canonical author name 'Lluis Eriksson' missing"
    assert "Lluís" not in tex and "Llu\\'is" not in tex and "Llu\\'{\\i}s" not in tex, "Accented author name forbidden"
    # Verify key integers appear verbatim
    for exact_int in ("220795952705752437", "177792109208928256", "5625", "2744"):
        assert exact_int in tex, f"Missing exact integer certificate {exact_int} in paper/main.tex"
    # Verify decimal approximations of alpha_*(6), alpha_*(8), alpha_*(10), alpha_*(12) if present
    checks = {
        "alpha_star_6": re.findall(r"1\.2618\d*", tex),
        "alpha_star_8": re.findall(r"1\.1289\d*", tex),
        "alpha_star_10": re.findall(r"1\.0780\d*", tex),
        "alpha_star_12": re.findall(r"1\.0526\d*", tex),
    }
    for key, matches in checks.items():
        assert len(matches) >= 1, f"Expected decimal constant for {key} in paper/main.tex"
        for m_str in matches:
            check_decimal_in_interval(m_str, cycle_ivs[key])


def main() -> int:
    script_path = Path(__file__).resolve()
    repo_root = script_path.parent.parent

    ast_counts = check_ast_zero_float(script_path)
    assert ast_counts == (0, 0, 0), f"AST audit failed: {ast_counts}"

    tangent_nums = verify_tangent_maclaurin_positivity()
    verify_odd_cycle_signature_identity()
    cycle_ivs = verify_even_cycle_constants()
    q6_cert = verify_q6_certificate()
    fano_cert = verify_fano_pg22_certificate()
    pg24_cert = verify_pg24_certificate()
    extra_cert = verify_f3_fourier_and_girth6_certificates()
    verify_tex_parity(repo_root, cycle_ivs)

    summary = {
        "ast_audit": list(ast_counts),
        "tangent_numbers_first_8": tangent_nums[:8],
        "cycle_enclosures_12d": {
            k: [str(v[0].numerator * (10 ** 12) // v[0].denominator),
                str((v[1].numerator * (10 ** 12) + v[1].denominator - 1) // v[1].denominator)]
            for k, v in cycle_ivs.items()
        },
        "q6_cert": q6_cert,
        "fano_pg22_cert": fano_cert,
        "pg24_cert": pg24_cert,
        "extra_cert": extra_cert,
        "status": "ZERO_FLOAT_ALL_PASS",
    }
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())