"""Full pytest suite (with adversarial negative controls) for:
Exact Real-Cone Entrywise Power Critical Exponents for Cycles and Bipartite Graphs.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import subprocess
import sys

import numpy as np
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))
import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_and_certificates() -> None:
    script = REPO_ROOT / "verify" / "verify_zero_float.py"
    assert vzf.check_ast_zero_float(script) == (0, 0, 0)
    assert vzf.main() == 0


def test_high_precision_50_digits() -> None:
    res = subprocess.run(
        [sys.executable, str(REPO_ROOT / "verify" / "hp_check.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in res.stdout


def test_negative_control_even_cycles_below_alpha_star() -> None:
    """Adversarial control: every even cycle C_{2m} fails phi_alpha strictly below alpha_*(2m)."""
    for m in (2, 3, 4, 5, 6):
        n = 2 * m
        c_m = 1.0 / (2.0 * np.cos(np.pi / n))
        a_star = np.log(2.0) / np.log(2.0 * np.cos(np.pi / n))
        # Build A_m = I_n + M_tilde(c_m 1)
        A = np.eye(n)
        for k in range(n - 1):
            A[k, k + 1] = A[k + 1, k] = c_m
        A[n - 1, 0] = A[0, n - 1] = -c_m
        assert np.min(np.linalg.eigvalsh(A)) >= -1e-12
        # At alpha = alpha_*(2m) - 1e-3, phi_alpha[A] must have a strictly negative eigenvalue!
        alpha_bad = a_star - 1e-3
        A_bad = np.abs(A) ** alpha_bad
        assert np.min(np.linalg.eigvalsh(A_bad)) < -1e-5
        # At alpha = alpha_*(2m), phi_alpha[A] is PSD with min eigenvalue 0!
        A_good = np.abs(A) ** a_star
        assert abs(np.min(np.linalg.eigvalsh(A_good))) < 1e-12


def test_negative_control_odd_vs_even_at_alpha_one() -> None:
    """Adversarial control: C_5 preserves PSD at alpha=1, while C_6 strictly fails at alpha=1."""
    # C_5 frustrated at boundary
    n5 = 5
    A5 = np.eye(n5)
    c5 = 0.5  # rho(M_tilde(C_5)) = 2*0.5 = 1
    for k in range(n5 - 1):
        A5[k, k + 1] = A5[k + 1, k] = c5
    A5[n5 - 1, 0] = A5[0, n5 - 1] = -c5
    assert np.min(np.linalg.eigvalsh(A5)) >= -1e-12
    assert np.min(np.linalg.eigvalsh(np.abs(A5))) >= -1e-12

    # C_6 frustrated at boundary
    n6 = 6
    A6 = np.eye(n6)
    c6 = 1.0 / np.sqrt(3.0)
    for k in range(n6 - 1):
        A6[k, k + 1] = A6[k + 1, k] = c6
    A6[n6 - 1, 0] = A6[0, n6 - 1] = -c6
    assert np.min(np.linalg.eigvalsh(A6)) >= -1e-12
    assert np.min(np.linalg.eigvalsh(np.abs(A6))) < -0.15


def test_negative_control_q6_and_pg24_perturbation_and_alpha2() -> None:
    """Adversarial control: Q_6 and Q_{PG(2,4)} break psi_alpha for alpha in (1,2),
    satisfy contractivity at alpha=2, and lose orthogonality under entry perturbation.
    """
    q6_cert = vzf.verify_q6_certificate()
    M14 = np.array(q6_cert["M14"], dtype=float)
    Q6 = M14 / 14.0
    assert np.allclose(Q6 @ Q6.T, np.eye(6), atol=1e-14)
    # Signed power fails at alpha = 1.05, succeeds at alpha = 2.0
    psi_bad = np.sign(Q6) * (np.abs(Q6) ** 1.05)
    psi_good = np.sign(Q6) * (np.abs(Q6) ** 2.0)
    assert np.linalg.norm(psi_bad, 2) > 1.0001
    assert np.linalg.norm(psi_good, 2) <= 1.0 + 1e-12
    # Perturbing one entry breaks orthogonality
    Q6_pert = Q6.copy()
    Q6_pert[0, 0] += 1e-3
    assert not np.allclose(Q6_pert @ Q6_pert.T, np.eye(6), atol=1e-5)

    # PG(2, 4) circulant
    D21 = {0, 1, 4, 14, 16}
    Q21 = np.array([[6.0 / 14.0 if (j - i) % 21 in D21 else -1.0 / 14.0 for j in range(21)] for i in range(21)])
    assert np.allclose(Q21 @ Q21.T, np.eye(21), atol=1e-14)
    assert np.linalg.norm(np.sign(Q21) * (np.abs(Q21) ** 1.5), 2) > 1.097
    assert np.linalg.norm(np.sign(Q21) * (np.abs(Q21) ** 2.0), 2) <= 1.0 + 1e-12


def test_negative_control_decimal_parity_rejects_wrong_digit() -> None:
    """Adversarial control: check_decimal_in_interval rejects a corrupted constant."""
    ivs = vzf.verify_even_cycle_constants()
    with pytest.raises(AssertionError):
        vzf.check_decimal_in_interval("1.261899", ivs["alpha_star_6"])


def test_paper_branding_and_zero_dashes() -> None:
    tex = (REPO_ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    assert "Lluis Eriksson" in tex
    assert "Lluís" not in tex
    assert "--" not in tex
    assert "\u2014" not in tex
    assert "\u2013" not in tex


def test_f3_fourier_exact_growth_law_and_no_stale_refs() -> None:
    w = np.exp(2j * np.pi / 3.0)
    F1 = np.array([[1, 1, 1], [1, w, w**2], [1, w**2, w]]) / np.sqrt(3.0)
    F = np.kron(F1, F1)
    B = np.real(F)
    assert abs(np.linalg.norm(B, 2) - 1.0) < 1e-12
    for alpha in (1.2, 1.5, 1.8):
        val = np.linalg.norm(np.sign(B) * (np.abs(B) ** alpha), 2)
        lb = ((1.0 - 2.0 ** (1.0 - alpha)) / (3.0 ** (2.0 - alpha / 2.0))) * (9.0 ** ((2.0 - alpha) / 2.0))
        ub = 9.0 ** ((2.0 - alpha) / 2.0)
        assert lb < val <= ub + 1e-12
    tex = (REPO_ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    assert "4.7" not in tex
    assert "Art.~10" not in tex
    assert "commutes with" not in tex
