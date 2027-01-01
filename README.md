# Parity-Section $L^k$ Difference Energies on $(\mathbb{Z}/4\mathbb{Z})^n$: Exact Shannon Certificates, Babenko--Beckner Phase Transitions, and Parallel GHZ Repetition

Companion Lean 4.36.0 formalization (`lean/Dec2026Bounds/GhzZ4ZeroSum.lean`, `1,831` lines, `0` `sorry`, `0` `native_decide`, `15` audited theorems in `lean/Verify.lean`), pure-integer $(\mathbb{Z}/4\mathbb{Z})$-submodule Shannon certificates, and AST-enforced zero-floating-point Python standard-library verifiers (`verifiers/`, `24/24` adversarial negative-control mutants rejected) for the preprint:

> **Parity-Section $L^k$ Difference Energies on $(\mathbb{Z}/4\mathbb{Z})^n$: Exact Shannon Certificates, Babenko--Beckner Phase Transitions, and Parallel GHZ Repetition**
> Justin Bronder (Corabo Inc., San Jose, CA; ORCID `0009-0006-0452-8314`)
> Preprint: [`hexagon:2612.12062v1`](https://hexagonmath.org/2612.12062v1) · Manuscript: [`paper/z4_parity_section_energies.pdf`](paper/z4_parity_section_energies.pdf) ([`paper/z4_parity_section_energies.tex`](paper/z4_parity_section_energies.tex))

---

## Summary of Verified Results

For any deterministic $n$-round GHZ response map $f : \mathbb{F}_2^n \to \mathbb{F}_2^n$, let $S_f = \{x + 2f(x) : x \in \mathbb{F}_2^n\} \subset G_n := (\mathbb{Z}/4\mathbb{Z})^n$ ($|S_f| = 2^n$) denote its full parity section, $r_{S_f}(d) = |\{(a,b) \in S_f^2 : a - b = d\}|$, $E_k(S_f) = \sum_{d \in G_n} r_{S_f}(d)^k$, and $b_k^* = \sup_{n \ge 1}\max_f E_k(S_f)^{1/n}$ ($k \ge 2$).

| Manuscript Reference | Result | Verification Artifact |
| --- | --- | --- |
| **Theorem 2.1** | $2$-adic OR-carry equivalence $\sum_{i=1}^3 (p_i + 2b_i) \equiv 0 \pmod 4 \iff (p_1 \oplus p_2 \oplus p_3 = 0 \land \bigoplus_i b_i = p_1 \lor p_2)$, $\mathbb{F}_2$-linear gauge invariance, and $W_1 = 3, W_2 = 10, W_3 \ge 31 > W_1 W_2$ | Lean 4 (`GhzZ4ZeroSum.lean`; $W_1 = 3, W_2 \ge 10, W_3 \ge 31$) + `verify_ghz_z4_zerosum.py` ($W_2 \le 10$ exhaustive) |
| **Proposition 2.2** | Grenfell's zero-sum transfer theorem ($W_n \le 2^{\theta n} \iff J \le \theta P_3 + (4 - \theta) A_3$) | Cited from Grenfell (`2612.10449v1`, Theorem 1) |
| **Theorem 2.4** | Strict non-section separation on scalar $\mathbb{Z}/4\mathbb{Z}$ ($m = 1$): $R(\mu_{16}) > 1.7414336 > R(\mu_6) > 1.741217 > \frac{\log_2 27}{\log_2(27/4)} = \max_{A_3 = 0} \frac{J}{P_3}$ | `verify_ghz_z4_zerosum.py` + `witness_ghz_z4_m1.json` |
| **Theorem 2.5** | Single-copy $15$-subgroup polymatroid collapse to $\theta = 2$ and sharp hash-free two-copy inequality $6J \le 11 P_3 + 13 A_3$ (attained at uniform) | Lean 4 (`GhzZ4ZeroSum.lean`) + `verify_ghz_z4_zerosum.py` (scale-$6$ $129$-subgroup optimality witness) |
| **Theorem 2.6** | Section difference injectivity on GHZ wins and high-$m$ failure ($12^{12} > 2^{43}$) of Grenfell's scalar $(19,5;16,16,11)$ inequality whenever $W_m^{24} > 2^{43m}$ | Lean 4 (`GhzZ4ZeroSum.lean`) + `verify_ghz_z4_zerosum.py` |
| **Proposition 2.8** | All-$k$ GHZ Hölder bridge $W_n(f,g,h)^{2k} \le 2^{2(k-1)n} E_k(S_f) E_k(S_g)$, implying $\rho_{\mathrm{GHZ}} \le (2^{-(k+1)} b_k^*)^{1/k}$ | Analytic proof in §2.2 |
| **Theorem 3.1** | Coset-simplex Bauer vertex attainment ($\max_{\mathcal{P}_n} E_2 = \max_{S_f} E_2 \le \frac{1}{2}(8^n + 4^n)$) and $1$-step true-section inductive ratio jump $R_1 = 6, R_2 = 6, R_3 = \frac{54}{7}$ | Analytic proof + `verify_parity_section_energies.py` (exhaustive $n=1,2,3$) |
| **Theorem 3.2** | Single-copy $5$-step hash-free four-term bound $4 H(X_1,X_2,X_3) \le 11 P_4 + 13 A_4$ on $G_m$ (sharp at uniform), implying $E_2(S_f) \le 2^{(11/4)n}$ | Analytic proof + `verify_parity_section_energies.py` |
| **Theorem 3.4** | $19$-row scale-$12$ pure-Shannon section-closed `Q7` identity proving unconditionally $E_2(S_f) \le 2^{(8/3)n} = (4\sqrt[3]{4})^n \approx 6.34960421^n$ | `verify_parity_section_energies.py` + `cert_q7_k2_8_3.json` |
| **Theorem 3.5** | Coset-symmetry cap $r_{S_f}(d) \le 2^{n-1}$ ($d \ne 0$), finite-$n$ cubic interpolation $E_3(S_f) \le \frac{1}{2}\cdot 2^{(11/3)n} + \frac{1}{2}\cdot 8^n$ (tighter at $n = 1$, $\approx 10.3496$), and $17$-row, $26$-equality scale-$6$ `Q7` certificate for $\log_2 E_3(S_f) \le \frac{11}{3}n$ | `verify_parity_section_energies.py` + `cert_q7_k3_11_3.json` |
| **Corollary 3.6** | Sheared parity-section difference injectivity on $(U, V) = (X_1, Y_1 - X_1)$, scale-$19$ pure-Shannon `Q7` bound $E_3(S_f) \le 2^{(66/19)n}$, zero-coupling intersection $(4\cdot\text{unsheared } 8/3 + 1\cdot\text{scale-}1\text{ sheared Iqbal } 76/67)/25$ proving $E_3(S_f) \le 2^{(52/15)n} \approx 11.05530304^n$ ($(2^{52/15}/16)^{1/3} = 2^{-8/45} \approx 0.88406370$), and all-$k$ sheared `Q7` certificates ($k=4$: $13/3$, $k=5$: $85/16$, $k=6$: $151/24$, $k=7$: $349/48$, and $E_k(S_f) \le 2^{(k+1/4)n}$ for all $k \ge 8$) | Lean 4 (`GhzZ4ZeroSum.lean`) + `verify_parity_section_energies.py` + `cert_q7_k3_sheared_66_19.json`, `cert_q7_sheared_iqbal_76_67.json`, `cert_q7_k4..k8` |
| **Theorem 4.1** | Self-contained prime-hashed discrete-Gaussian lower bound $b_k^* \ge b_k^{\mathrm{Gauss}} = \frac{2^{k+2} k^{k/2}}{(k+1)^{(k+1)/2}}$ for all $k \ge 2$ ($b_2^* \ge \frac{32}{3\sqrt{3}} \approx 6.15840287$) | Analytic proof in §4.1 |
| **Theorem 4.3** | Unique $k = 3$ GHZ Hölder tangency ($\rho_{\mathrm{Beckner}}(k) \ge \frac{\sqrt{3}}{2}$ with equality iff $k = 3$) and $k = 4 \to 5$ Gaussian-vs-cube phase transition ($b_k^{\mathrm{Gauss}} > 2^k+2$ for $k=2,3,4$; $2^k+2 > b_k^{\mathrm{Gauss}}$ for all $k \ge 5$; global extremality open) | Lean 4 (`GhzZ4ZeroSum.lean`) + `verify_parity_section_energies.py` |
| **Theorem 5.1** | Delsarte witness $D_2 = 40$ ($\lim_{n\to\infty} D_n^{1/n} \ge \sqrt{40} > 2^{2\theta_{\mathrm{Pan}}-1}$), $D_3 \ge 240$, $n = 3$ Fano-line parity obstruction $D_3 < 288$ ($0 / 16{,}384$ configurations), and all-$n$ subspace projection ($n \ge d_0 \ge 1$) | Analytic proof + `verify_parity_section_energies.py` |
| **Theorem 5.3** | Closed-form all-$n$ ($n \ge 2$) PSD moment matrix $(y, Y)$ proving Level-$2$ Shor+RLT collapses identically to $\frac{1}{2}(8^n + 4^n)$ | Analytic proof + `verify_parity_section_energies.py` |
| **Proposition 5.4 & Theorem 5.5** | Coordinate-iterated mixed-norm collapse (base $\ge 8$ for all $(p,q)$) and exact scale-$75$ closed-lattice `Q7` polymatroid ($2{,}165$ flats, all $2{,}342{,}530$ pairwise lattice submodularities & monotonicities, and $421{,}200$ / $4{,}669{,}920$ ordered $4$-tuples) proving invariance of $8/3$ under $\mathrm{Ing} \ge 0$ and all Matúš cuts $\mathcal{M}_s \ge 0$ ($s \ge 1$) | `verify_parity_section_energies.py` + `witness_q7_matus_closed.json` |

---

## Repository Layout

- `paper/z4_parity_section_energies.tex`, `paper/z4_parity_section_energies.pdf` — Authoritative LaTeX manuscript and compiled PDF.
- `lean/` — Portable Lean 4.36.0 + Mathlib formalization (`Dec2026Bounds/GhzZ4ZeroSum.lean` and `Verify.lean` axiom audit).
- `verifiers/` — Pure Python 3 standard-library zero-float verifiers, exact rational/integer certificates, and `README.txt` (packaged as `anc/` for arXiv).
- `.github/workflows/ci.yml` — Ubuntu CI workflow running the Lean 4 build, `Verify.lean` axiom check, AST zero-float gate, and `24/24` negative-control mutant self-tests.

---

## Reproduction Commands

```bash
# 1. Lean 4.36.0 formalization and Verify.lean axiom audit
cd lean && lake exe cache get && lake build Dec2026Bounds Verify && cd ..

# 2. Pure-stdlib zero-float Python verifiers and 24-mutant negative-control self-tests
python -I -B verifiers/verify_parity_section_energies.py --selftest
python -I -B verifiers/verify_ghz_z4_zerosum.py --selftest
```

## License

Apache License 2.0 (`LICENSE`).
