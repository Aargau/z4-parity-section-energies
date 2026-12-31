Ancillary Verification Suite for:
"Parity-Section L^k Difference Energies on (Z/4Z)^n: Exact Shannon Certificates,
Babenko-Beckner Phase Transitions, and Parallel GHZ Repetition"
Author: Justin Bronder (Corabo Inc., San Jose, CA; bronder@corabo.com)
Repository: https://github.com/Aargau/z4-parity-section-energies

Requirements
------------
- Python >= 3.11 (standard library only; zero third-party pip packages, zero floats).
- Full Lean 4.36.0 formalization (`lean/Dec2026Bounds/GhzZ4ZeroSum.lean`, 1,831 lines,
  0 sorry, 0 native_decide, 15 audited theorems in `lean/Verify.lean`) is archived in `lean/`
  at https://github.com/Aargau/z4-parity-section-energies.

Files in anc/ (and verifiers/)
------------------------------
- cert_q7_k2_8_3.json (sha256: 2b9d3f97994656f795bd12471156daeb1cadf844203950d9dd709e828905818c) :
  Exact 19-inequality, 20-equality scale-12 pure-integer Shannon dual certificate on
  section-closed Q7 over (Z/4Z)^5 proving log_2 E_2(S_f) <= (8/3) n (Theorem 3.4).
- cert_q7_k3_11_3.json (sha256: cb2ac24793d76ed9ba8392765fa6ad9d6c77e9d44904ba3014186260033aa0a5) :
  Exact 17-inequality, 26-equality scale-6 pure-integer Shannon dual certificate on
  section-closed Q7 over (Z/4Z)^5 proving log_2 E_3(S_f) <= (11/3) n on Grenfell's
  cubic difference energy (Theorem 3.5(ii)).
- cert_q7_k3_sheared_66_19.json (sha256: ac9641738b1203fdc0a962b5be1df2d4700aa933a6ecba30d4c2eb50f504e547) :
  Exact 26-inequality (2 CAP + 24 SUB), 29-equality scale-19 pure-integer Shannon dual
  certificate over (Z/4Z)^5 under M. Grenfell's sheared parity-section coordinates
  (U, V) = (X_1, Y_1 - X_1) [GrenfellCubic] (hexagon:2612.11464v1) at exact difference-
  cancellation slope b = 2/3, proving 57 H(X_1, Y_1) - 38 H(Y_1 - X_1) <= 66 n and
  log_2 E_3(S_f) <= (66/19) n (Corollary 3.6; beats both 80/23 and Pantano's non-Shannon
  Q7D_chained + subadditivity bound 150361211623757 / 43229550853458).
- witness_ghz_z4_m1.json (sha256: 1d07248b2d88e8e33c6004109773b258b51e2ecc9f075eaba1e76d7b44bd2b65) :
  Exact integer weights for the 6-atom and 5-orbit 16-atom m=1 non-section separation
  witnesses on Z/4Z (Theorem 2.4), scale-3 27-term 2-copy dual certificate for
  6J <= 11 P_3 + 13 A_3, and 15-subgroup / 129-subgroup extremal polymatroids (Theorem 2.5).
- witness_q7_matus_closed.json (sha256: 277d24249075d35fdf406356fef3d4acdee95e8042417ae73fb1d18974e2eff5) :
  Exact scale-75 integer polymatroid on the complete 2,165-flat join- and symmetry-closed
  Q7 sublattice (37 join-irreducibles, all 2,342,530 pairwise lattice submodularities and
  monotonicities verified) achieving (75 H(A,B), 75 H(A+B)) = (130, 60) => 2 H(A,B) - H(A+B) = 8/3
  while satisfying Ingleton >= 0 across all 421,200 (27-atom) and 4,669,920 (48-atom) ordered
  4-tuples, proving M_s >= 0 (all s >= 1) and E_r >= 0 (all r >= 3) simultaneously (Theorem 5.5).
- verify_parity_section_energies.py : AST-enforced zero-float verifier for Theorems 3.1, 3.2,
  3.4, 3.5, Corollary 3.6, and Theorems 4.3, 5.1, 5.3, and 5.5 (14/14 injected falsehood mutants
  rejected under --selftest).
- verify_ghz_z4_zerosum.py : AST-enforced zero-float verifier for Theorems 2.1, 2.4, 2.5,
  and 2.6 (8/8 injected falsehood mutants rejected under --selftest).

Reproduction Commands (from parent of anc/ or verifiers/)
---------------------------------------------------------
python -I -B anc/verify_parity_section_energies.py
python -I -B anc/verify_ghz_z4_zerosum.py

# Optional 22-mutant adversarial self-tests (14/14 + 8/8):
python -I -B anc/verify_parity_section_energies.py --selftest
python -I -B anc/verify_ghz_z4_zerosum.py --selftest
