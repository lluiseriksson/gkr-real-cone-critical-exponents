# Exact Real-Cone Entrywise Power Critical Exponents for Cycles and Bipartite Graphs

Author: **Lluis Eriksson**

Companion verification and formalization repository for *Exact Real-Cone Entrywise Power Critical Exponents for Cycles and Bipartite Graphs*, resolving the real-cone entrywise even-power and signed-power problems of Guillot, Khare, and Rajaratnam (*J. Combin. Theory Ser. A* 139, 2016, Proposition 4.3 and Theorem 4.10) across all dimensions.

## Main Theorems

1. **Theorem 1.1 (All Cycles $C_n$, $n \ge 3$):**
   - Odd cycles $C_{2m+1}$ ($m \ge 1$): $\mathcal{H}_{C_{2m+1}}^\phi = [1, \infty)$, $\operatorname{CE}_H^\phi(C_{2m+1}) = 1$.
   - Even cycles $C_{2m}$ ($m \ge 2$): $\mathcal{H}_{C_{2m}}^\phi = [\alpha_*(2m), \infty)$ where $\alpha_*(2m) = \frac{\log 2}{\log(2\cos(\pi/(2m)))}$, irrational and transcendental for all $m \ge 3$.
2. **Theorem 1.3 (All Bipartite Graphs):**
   - $\mathcal{H}_G^\phi \subseteq \mathcal{H}_G^\psi$ for every bipartite graph $G$, tightening the general bipartite threshold from $3$ to $2$: $\{1\} \cup [2, \infty) \subseteq \mathcal{H}_G^\psi \subseteq [1, \infty)$.
   - $\mathcal{H}_G^\phi = [2, \infty)$ for every bipartite graph containing a $4$-cycle; $\operatorname{CE}_H^\phi(G) \ge \alpha_*(2g)$ for girth $2g$.
3. **Theorem 1.4 (Sharp Phase Transition and Polynomial Norm Blow-Up on $K_{n,n}$):**
   - $\sup_{\|B\|_2 \le 1} \|\psi_\alpha(B)\|_2 = 1$ for all $\alpha \in \{1\} \cup [2, \infty)$.
   - For every $\alpha \in (1, 2)$ and every $n \ge 3$, $\frac{1-2^{1-\alpha}}{3^{2-\alpha/2}} n^{(2-\alpha)/2} \le \sup_{\|B\|_2 \le 1} \|\psi_\alpha(B)\|_2 \le n^{(2-\alpha)/2}$ via real parts of normalized $\mathbb{F}_3^d$ Fourier matrices (with orthogonal projective-plane matrices $Q_{PG(2,q)}$ achieving $\Omega(n^{(2-\alpha)/4})$).
   - $\lim_{n \to \infty} \operatorname{CE}_H^\psi(K_{n,n}) = 2$ and $\bigcap_{n \ge 1} \mathcal{H}_{K_{n,n}}^\psi = \{1\} \cup [2, \infty)$.
4. **Theorem 1.5 (Explicit Small-$n$ Refutations for All $n \ge 6$):**
   - Rational $6 \times 6$ block-circulant orthogonal witness $Q_6 = \frac{1}{14}\operatorname{circ}(14 I_2 - J_2, 3 J_2, -2 J_2)$ refuting $\alpha = 21/20$ and $\alpha = 1^+$ for all $n \ge 6$.
   - Singer circulants $Q_{PG(2,2)}$ ($n=7$, refuting $\alpha = 6/5$) and rational $Q_{PG(2,4)}$ ($n=21$, refuting $\alpha = 3/2$ via $75^2 = 5625 > 2744 = 14^3$).
   - Elementary one-parameter Householder reflection family $Q_n(\theta) = I_n - 2uu^T$ (eventual failure for each $\alpha \in (1, 2)$; e.g., $n = 7$ at $\alpha = 1.05$).

## Reproduction Commands

```bash
# Layer 1: Zero-float exact-Q / exact-Z verifier (AST (0, 0, 0)) + TeX parity
python3 verify/verify_zero_float.py

# Layer 2: 50-digit mpmath high-precision verification
python3 verify/hp_check.py

# Layer 3: Full pytest suite with adversarial negative controls
pytest -W error -v

# Layer 4: Pure-Init Lean 4.36.0 formalization and axiom audit
cd lean && lake build --wfail && lake env lean GkrRealCone/AuditAxioms.lean
```

## Lean 4.36.0 Scope Table

All 19 public Lean declarations in `lean/GkrRealCone/` are pure-`Init` (zero `sorry`, zero `admit`, zero `native_decide`) and depend only on standard Lean axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$ (zero `Classical.choice`, zero `Lean.ofReduceBool`). Analytic arguments (Perron-Frobenius, trigonometric Taylor convergence, Gelfond-Schneider transcendence, Bertrand's postulate, and variational operator-norm bounds) are proved analytically in `paper/main.tex`.

| Paper Result | Lean 4.36.0 Declarations (`GkrRealCone`) |
|---|---|
| Theorem 1.1 (odd cycles) | `odd_cycle_alt_sign_edge`, `odd_cycle_alt_sign_wrap` |
| Theorem 1.1 (even cycles) | `chebyshev_sum_ineq`, `tanPoly_odd_const_pos` |
| Corollary 1.2 | `alpha6_irrational` |
| Theorem 1.4 ($PG(2, m^2)$) | `pg2_square_diag_id`, `pg2_square_off_id`, `pg2_square_rowsum_id` |
| Theorem 1.5(a) ($n = 6$) | `q6_orthogonal`, `q6_row_sum`, `q6_col_sum`, `q6_deriv_pos_int`, `q6_alpha_21_20_cert` |
| Theorem 1.5(b) ($n = 7, 21$) | `fano_bibd`, `fano_alpha_6_5_cert`, `pg24_bibd`, `pg24_orthogonal`, `pg24_row_sum`, `pg24_alpha_3_2_cert` |
