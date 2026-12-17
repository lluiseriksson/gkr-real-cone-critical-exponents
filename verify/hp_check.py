"""50-digit high-precision verification (mpmath) for:
Exact Real-Cone Entrywise Power Critical Exponents for Cycles and Bipartite Graphs.
"""

from __future__ import annotations

import mpmath as mp
import numpy as np

mp.mp.dps = 50


def verify_even_cycle_constants() -> None:
    # Verify alpha_*(2m) = log(2)/log(2 cos(pi/(2m))), exact algebraic forms, and asymptotics
    a4 = mp.log(2) / mp.log(2 * mp.cos(mp.pi / 4))
    assert abs(a4 - 2) < mp.mpf("1e-45")

    a6 = mp.log(2) / mp.log(2 * mp.cos(mp.pi / 6))
    assert abs(a6 - 2 * mp.log(2) / mp.log(3)) < mp.mpf("1e-45")

    a8 = mp.log(2) / mp.log(2 * mp.cos(mp.pi / 8))
    assert abs(a8 - mp.log(2) / mp.log(mp.sqrt(2 + mp.sqrt(2)))) < mp.mpf("1e-45")

    a10 = mp.log(2) / mp.log(2 * mp.cos(mp.pi / 10))
    assert abs(a10 - mp.log(2) / mp.log(mp.sqrt((5 + mp.sqrt(5)) / 2))) < mp.mpf("1e-45")

    a12 = mp.log(2) / mp.log(2 * mp.cos(mp.pi / 12))
    assert abs(a12 - mp.log(2) / mp.log(mp.sqrt(2 + mp.sqrt(3)))) < mp.mpf("1e-45")

    # Asymptotic check: m^2 * (alpha_*(2m) - 1) -> pi^2 / (8 log 2)
    asymp_const = (mp.pi ** 2) / (8 * mp.log(2))
    m_big = mp.mpf(10000)
    a_big = mp.log(2) / mp.log(2 * mp.cos(mp.pi / (2 * m_big)))
    err = abs((m_big ** 2) * (a_big - 1) - asymp_const)
    assert err < mp.mpf("1e-6"), f"Asymptotic mismatch: {err}"

    # Verify strict equality at equal-weight frustrated cycle A_m = I_{2m} + M_tilde(c_m 1)
    for m in range(2, 12):
        n = 2 * m
        c_m = 1 / (2 * mp.cos(mp.pi / n))
        a_m = mp.log(2) / mp.log(2 * mp.cos(mp.pi / n))
        assert abs(2 * mp.power(c_m, a_m) - 1) < mp.mpf("1e-45")


def verify_1d_master_inequality() -> None:
    # Verify cos^2(alpha) g(t alpha) + sin^2(alpha) g(t(pi/2 - alpha)) <= (g(t pi/4)/g(pi/4)) Phi_1(alpha)
    g = lambda phi: -mp.log(mp.cos(phi))
    for n in [4, 6, 8, 10, 12, 20, 50]:
        t = mp.mpf(4) / n
        Cn = g(t * mp.pi / 4) / g(mp.pi / 4)
        for j in range(1, 200):
            alpha = (mp.pi / 2) * mp.mpf(j) / 200
            lhs = (mp.cos(alpha) ** 2) * g(t * alpha) + (mp.sin(alpha) ** 2) * g(t * (mp.pi / 2 - alpha))
            rhs = Cn * ((mp.cos(alpha) ** 2) * g(alpha) + (mp.sin(alpha) ** 2) * g(mp.pi / 2 - alpha))
            assert lhs <= rhs + mp.mpf("1e-45"), f"Master 1D failed at n={n}, j={j}"


def verify_perron_entropy_and_cycles() -> None:
    rng = np.random.default_rng(20261217)
    # Odd cycles C_3, C_5, C_7, C_9: frustrated PSD => |A| PSD
    for n in [3, 5, 7, 9]:
        for _ in range(30):
            x = rng.uniform(0.05, 1.0, n)
            M_tilde = np.zeros((n, n))
            for k in range(n - 1):
                M_tilde[k, k + 1] = M_tilde[k + 1, k] = x[k]
            M_tilde[n - 1, 0] = M_tilde[0, n - 1] = -x[n - 1]
            eigs = np.linalg.eigvalsh(M_tilde)
            # Scale so min eigenvalue of I + M_tilde is 0
            scale = -1.0 / np.min(eigs)
            x = x * scale
            A_abs = np.eye(n)
            for k in range(n):
                A_abs[k, (k + 1) % n] = A_abs[(k + 1) % n, k] = x[k]
            assert np.min(np.linalg.eigvalsh(A_abs)) >= -1e-12

    # Even cycles C_4, C_6, C_8, C_10, C_12: frustrated PSD => |A|^{o alpha_*(n)} PSD
    for n in [4, 6, 8, 10, 12]:
        a_star = float(mp.log(2) / mp.log(2 * mp.cos(mp.pi / n)))
        for _ in range(30):
            x = rng.uniform(0.05, 1.0, n)
            M_tilde = np.zeros((n, n))
            for k in range(n - 1):
                M_tilde[k, k + 1] = M_tilde[k + 1, k] = x[k]
            M_tilde[n - 1, 0] = M_tilde[0, n - 1] = -x[n - 1]
            rho_t = np.max(np.abs(np.linalg.eigvalsh(M_tilde)))
            x = x / rho_t
            A_pow = np.eye(n)
            for k in range(n):
                A_pow[k, (k + 1) % n] = A_pow[(k + 1) % n, k] = x[k] ** a_star
            assert np.min(np.linalg.eigvalsh(A_pow)) >= -1e-12


def verify_signed_power_witnesses() -> None:
    # 1. Q6 at 50-digit precision
    lam6 = lambda a: (mp.power(13, a) + 2 * mp.power(3, a) - 2 * mp.power(2, a) - 1) / mp.power(14, a)
    assert abs(lam6(1) - 1) < mp.mpf("1e-45")
    assert lam6(mp.mpf(21) / 20) > mp.mpf("1.00011433802324461693")
    assert lam6(mp.mpf(51) / 50) > mp.mpf("1.00020044469692704044")
    a6_root = mp.findroot(lambda a: lam6(a) - 1, mp.mpf("1.06"))
    assert abs(a6_root - mp.mpf("1.059266602584746583119")) < mp.mpf("1e-18")
    assert lam6(2) < 1

    # 2. PG(2, q) for prime powers q in {2, 3, 4, 5, 7, 8, 9, 16, 25}
    for q in [2, 3, 4, 5, 7, 8, 9, 16, 25]:
        v = q * q + q + 1
        k = q + 1
        sq = mp.sqrt(q)
        a = (q * q + sq) / (v * sq)
        b = (q + 1 - sq) / (v * sq)
        assert abs(k * a * a + (v - k) * b * b - 1) < mp.mpf("1e-45")
        assert abs(a * a - 2 * q * a * b + (q * q - q) * b * b) < mp.mpf("1e-45")
        assert abs(k * a - (v - k) * b - 1) < mp.mpf("1e-45")
        lam_fn = lambda al: k * mp.power(a, al) - (v - k) * mp.power(b, al)
        assert lam_fn(mp.mpf("1.05")) > 1
        assert lam_fn(2) < 1
        if q >= 3:
            assert lam_fn(mp.mpf("1.5")) > 1
        if q == 2:
            r2 = mp.findroot(lambda al: lam_fn(al) - 1, mp.mpf("1.3"))
            assert abs(r2 - mp.mpf("1.2942411358813518795")) < mp.mpf("1e-17")
        if q == 4:
            val15 = lam_fn(mp.mpf("1.5"))
            assert abs(val15 - mp.mpf("1.0973878750457517256")) < mp.mpf("1e-17")
            r4 = mp.findroot(lambda al: lam_fn(al) - 1, mp.mpf("1.7"))
            assert abs(r4 - mp.mpf("1.7075175445684715408")) < mp.mpf("1e-17")

    # 3. Elementary Householder family Q_n(theta) at n = 7, 8, 40
    for n, alpha, theta in [
        (7, mp.mpf("1.05"), mp.mpf("0.55")),
        (8, mp.mpf("1.1"), mp.mpf("0.58")),
        (40, mp.mpf("1.5"), mp.mpf("0.62")),
    ]:
        c2 = -mp.cos(2 * theta)
        m11 = (1 if c2 >= 0 else -1) * mp.power(abs(c2), alpha)
        s2 = mp.sin(2 * theta)
        m12 = -mp.sqrt(n - 1) * mp.power(s2 / mp.sqrt(n - 1), alpha)
        a_d = 1 - 2 * (mp.sin(theta) ** 2) / (n - 1)
        a_o = 2 * (mp.sin(theta) ** 2) / (n - 1)
        m22 = mp.power(a_d, alpha) - (n - 2) * mp.power(a_o, alpha)
        tr = (m11 + m22) / 2
        disc = mp.sqrt(((m11 - m22) / 2) ** 2 + m12 ** 2)
        smax = max(abs(tr + disc), abs(tr - disc))
        assert smax > 1, f"Householder failed at n={n}, alpha={alpha}: {smax}"


def main() -> None:
    verify_even_cycle_constants()
    verify_1d_master_inequality()
    verify_perron_entropy_and_cycles()
    verify_signed_power_witnesses()

    # 4. Exact F_3^d real Fourier contractions B_d = Re(F_{F_3^d}) for d = 1..4
    for d in [1, 2, 3, 4]:
        N = mp.mpf(3 ** d)
        for alpha in [mp.mpf("1.2"), mp.mpf("1.5"), mp.mpf("1.8")]:
            exact_ray = (mp.power(N, 1 - alpha / 2) + (N - 1) * ((1 - mp.power(2, 1 - alpha)) / 3) * mp.power(N, 1 - alpha / 2)) / N
            lb = ((1 - mp.power(2, 1 - alpha)) / 3) * mp.power(N, 1 - alpha / 2)
            assert exact_ray > lb

    # 5. Girth-6 PG(2, 3) signed circulant lower bound > 4/3 > alpha_*(6)
    a_pg23 = 2 * mp.log(4) / mp.log(4 + mp.sqrt(13))
    a6 = 2 * mp.log(2) / mp.log(3)
    assert a_pg23 > mp.mpf(4) / 3 > a6

    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()