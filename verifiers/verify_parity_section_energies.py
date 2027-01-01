#!/usr/bin/env python3
"""Standalone AST-enforced ZERO-FLOAT exact rational verifier for Parity-Section L^k Difference Energies
on (Z/4Z)^n (`z4-parity-section-energies`):
  1. Theorem 3.1 (Small-n & Inductive Jump): Exhaustive exact verification on (Z/4Z)^n (n = 1, 2, and all
     8^4 = 4,096 gauge-reduced sections at n = 3) of max E_2(S_f) = 6^n, the self-dual autocorrelation bound
     E_2(S_f) <= (8^n + 4^n)/2, r_{S_f}(d) <= 2^{n-1} for all d != 0, max E_3(S_f) = 10^n (n = 1, 2, 3), and
     the 1-step true-section inductive ratio jump R_1 = 6, R_2 = 6, R_3 = 216/28 = 54/7.
  2. Theorem 3.2 (Hash-Free 11/4): Exact Howell-submodule verification on (Z/4Z)^3 of the 5-step hash-free
     4-term zero-sum telescoping proof 4 H(X_1, X_2, X_3) <= 11 P_4 + 13 A_4 (sharp at uniform: 24 = 11 + 13),
     implying E_2(S_f) <= 2^{(11/4) n}.
  3. Theorem 3.4 (Exact 8/3 Certificate): Exact Howell-submodule & Pontryagin-meet verification on (Z/4Z)^5
     of the 19-inequality, 20-equality scale-12 pure-integer Shannon certificate (`cert_q7_k2_8_3.json`)
     proving unconditionally that log_2 E_2(S_f) = 2 H(A, B) - H(A + B) <= (8/3) n for all n >= 1.
  4. Theorem 3.5 & Corollary 3.6 (Grenfell Cubic 11/3 & Sheared 66/19 Certificates): Exact Howell-submodule
     verification of the 17-inequality, 26-equality scale-6 pure-integer Shannon certificate (`cert_q7_k3_11_3.json`)
     proving log_2 E_3(S_f) = 3 H(A, B) - 2 H(A + B) <= (11/3) n alongside the finite-n interpolation bound
     E_3(S_f) <= (1/2) * 2^{(11/3) n} + (1/2) * 8^n, and exact sheared parity-section verification over (Z/4Z)^5
     (`cert_q7_k3_sheared_66_19.json`, direct asymmetric b = 2/3 pure-Shannon Q7 certificate under Grenfell's
     sheared coordinates (U, V) = (X_1, Y_1 - X_1)) proving 57 H(X_1, Y_1) - 38 H(Y_1 - X_1) <= 66 n and
     log_2 E_3(S_f) = 3 H(X_1, Y_1) - 2 H(Y_1 - X_1) <= (66/19) n (beating both Iqbal + subadditivity 80/23 and
     Pantano's non-Shannon Q7D_chained + subadditivity 150361211623757 / 43229550853458).
  5. Theorems 4.3, 5.1 & 5.3 (All-k Phase Transitions, Delsarte Fano Obstruction & Level-2 Shor+RLT Collapse):
     Zero-float verification across k = 1..25 of unique k = 3 Babenko-Beckner GHZ Holder tangency and
     k = 4 -> 5 cube phase transition, exact rational verification of Delsarte witnesses D_2 = 40
     (sqrt(40) > 2^{2 theta_Pan - 1}), D_3 >= 240, exhaustive 16,384-configuration proof of the n = 3
     Fano-line parity obstruction (D_3 < 288), and exact zero-float verification at n = 2, 3 of the closed-form
     Level-2 Shor+RLT moment matrix (including all four McCormick Box RLT inequalities and Coset x Bochner RLT)
     achieving (8^n + 4^n)/2 (40 at n = 2, 288 at n = 3).
  6. Theorem 5.5 (Closed-Lattice Integer Q7 Ingleton/Matus Witness): Exact zero-float verification of
     `witness_q7_matus_closed.json` on the complete 2,165-flat join- and symmetry-closed Q7 sublattice:
     inductive join-closure via 37 join-irreducibles, 100% of all (2,165 choose 2) = 2,342,530 pairwise
     monotonicities and lattice submodularities, sound capacities, CI1..CI3, all Q7 symmetries, exact
     complementary slackness at 8/3, and Ingleton >= 0 across all 421,200 (27-atom) and 4,669,920 (48-atom)
     ordered 4-tuples, proving M_s >= 0 for all s >= 1 and E_r >= 0 for all r >= 3.
  7. 14-mutant adversarial negative-control `--selftest`.
"""

from __future__ import annotations
import argparse
import ast
import copy
from fractions import Fraction as F
import hashlib
import itertools
import json
from pathlib import Path
import sys


FORBIDDEN_FLOAT = "fl" + "oat"


class VerificationError(Exception):
    """Raised whenever any mathematical, lattice, or certificate check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def enforce_zero_float_src(src: str, filename: str = "<source>") -> int:
    tree = ast.parse(src, filename=filename)
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant) and type(node.value).__name__ == FORBIDDEN_FLOAT:
            raise VerificationError(
                f"Forbidden non-exact constant literal at {filename}:{getattr(node, 'lineno', -1)}"
            )
        if isinstance(node, ast.Name) and node.id == FORBIDDEN_FLOAT:
            raise VerificationError(
                f"Forbidden float identifier at {filename}:{getattr(node, 'lineno', -1)}"
            )
        if isinstance(node, ast.Attribute) and node.attr == FORBIDDEN_FLOAT:
            raise VerificationError(
                f"Forbidden float attribute at {filename}:{getattr(node, 'lineno', -1)}"
            )
    return nodes


def howell_z4(rows: list[tuple[int, ...]] | tuple[tuple[int, ...], ...], M: int) -> tuple[tuple[int, ...], ...]:
    mat = [[x % 4 for x in r] for r in rows if any(x % 4 != 0 for x in r)]
    if not mat:
        return ()
    out: list[list[int]] = []
    for col in range(M):
        if not mat:
            break
        unit_rows = [i for i, r in enumerate(mat) if r[col] % 2 == 1]
        two_rows = [i for i, r in enumerate(mat) if r[col] == 2]
        if unit_rows:
            piv = mat.pop(unit_rows[0])
            if piv[col] == 3:
                piv = [(-x) % 4 for x in piv]
            new_mat = []
            for r in mat:
                c = r[col]
                if c != 0:
                    r = [(r[j] - c * piv[j]) % 4 for j in range(M)]
                if any(r):
                    new_mat.append(r)
            mat = new_mat
            for prev in out:
                c = prev[col]
                if c != 0:
                    for j in range(M):
                        prev[j] = (prev[j] - c * piv[j]) % 4
            out.append(piv)
        elif two_rows:
            piv = mat.pop(two_rows[0])
            new_mat = []
            for r in mat:
                if r[col] == 2:
                    r = [(r[j] - piv[j]) % 4 for j in range(M)]
                if any(r):
                    new_mat.append(r)
            mat = new_mat
            for prev in out:
                if prev[col] >= 2:
                    for j in range(M):
                        prev[j] = (prev[j] - piv[j]) % 4
            out.append(piv)
            twice = [(2 * x) % 4 for x in piv]
            if any(twice):
                mat.append(twice)
    return tuple(tuple(r) for r in out)


def in_howell(v: tuple[int, ...], h: tuple[tuple[int, ...], ...], M: int) -> bool:
    cur = [x % 4 for x in v]
    piv_by_col: dict[int, tuple[int, ...]] = {}
    for r in h:
        for c in range(M):
            if r[c] != 0:
                piv_by_col[c] = r
                break
    for c in range(M):
        val = cur[c]
        if val == 0:
            continue
        piv = piv_by_col.get(c)
        if piv is None:
            return False
        if piv[c] == 1:
            for j in range(c, M):
                cur[j] = (cur[j] - val * piv[j]) % 4
        elif piv[c] == 2:
            if val != 2:
                return False
            for j in range(c, M):
                cur[j] = (cur[j] - piv[j]) % 4
        else:
            raise VerificationError(f"Invalid Howell pivot {piv[c]}")
    return all(x == 0 for x in cur)


def ann_z4(h: tuple[tuple[int, ...], ...], M: int) -> tuple[tuple[int, ...], ...]:
    if not h:
        return tuple(tuple(1 if i == j else 0 for j in range(M)) for i in range(M))
    piv_by_col: dict[int, tuple[int, ...]] = {}
    for r in h:
        for c in range(M):
            if r[c] != 0:
                piv_by_col[c] = r
                break

    def solve_prefix(y: list[int], start_c: int) -> list[int]:
        for c in range(start_c, -1, -1):
            piv = piv_by_col.get(c)
            if piv is None:
                continue
            s = sum(piv[j] * y[j] for j in range(c + 1, M)) % 4
            if piv[c] == 1:
                y[c] = (-s) % 4
            else:
                require(piv[c] == 2 and s % 2 == 0, f"Invalid order-2 Howell annihilator back-solve at col {c}")
                y[c] = ((-s) % 4) // 2
        return y

    gens: list[tuple[int, ...]] = []
    for k in range(M - 1, -1, -1):
        piv = piv_by_col.get(k)
        if piv is None:
            y = [0] * M
            y[k] = 1
            gens.append(tuple(solve_prefix(y, k - 1)))
        elif piv[k] == 2:
            y = [0] * M
            y[k] = 2
            gens.append(tuple(solve_prefix(y, k - 1)))
    return howell_z4(gens, M)


def meet_z4(h1: tuple[tuple[int, ...], ...], h2: tuple[tuple[int, ...], ...], M: int) -> tuple[tuple[int, ...], ...]:
    if not h1 or not h2:
        return ()
    return ann_z4(howell_z4(ann_z4(h1, M) + ann_z4(h2, M), M), M)


E_A = (1, 0, 0, 0, 0)
E_B = (0, 1, 0, 0, 0)
E_C = (0, 0, 1, 0, 0)
E_D = (0, 0, 0, 1, 0)
E_T = (0, 0, 0, 0, 1)


def lin5(*terms: tuple[int, tuple[int, ...]]) -> tuple[int, ...]:
    out = [0] * 5
    for c, v in terms:
        for j in range(5):
            out[j] = (out[j] + c * v[j]) % 4
    return tuple(out)


Q7_PAIRS = [
    (E_A, E_B),
    (E_A, E_C),
    (E_D, E_B),
    (E_D, E_C),
    (lin5((1, E_A), (1, E_T)), lin5((1, E_B), (3, E_T))),
    (lin5((1, E_A), (1, E_T)), E_C),
    (E_D, lin5((1, E_B), (3, E_T))),
]
SEC_RULES_5 = [(lin5((2, xk)), xk) for xk, _ in Q7_PAIRS] + [(lin5((2, yk)), yk) for _, yk in Q7_PAIRS]
SHEARED_SEC_RULES_5 = [(lin5((2, uk)), uk) for uk, _ in Q7_PAIRS] + [
    (lin5((2, lin5((1, uk), (1, vk)))), lin5((1, uk), (1, vk))) for uk, vk in Q7_PAIRS
]


def make_cl5(rules: list[tuple[tuple[int, ...], tuple[int, ...]]] | None = None):
    active_rules = SEC_RULES_5 if rules is None else rules
    cache: dict[tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...]] = {}

    def cl5(rows) -> tuple[tuple[int, ...], ...]:
        h0 = howell_z4([tuple(r) for r in rows], 5)
        res = cache.get(h0)
        if res is not None:
            return res
        cur = h0
        while True:
            added = [v for v2, v in active_rules if in_howell(v2, cur, 5) and not in_howell(v, cur, 5)]
            if not added:
                cache[h0] = cur
                cache[cur] = cur
                return cur
            cur = howell_z4(list(cur) + added, 5)

    return cl5


def phi_step2(v: tuple[int, ...]) -> tuple[int, ...]:
    w0, w1, w2, w3, w4 = v
    return (w0, w1, w2, w3, (w0 - w1 - w4) % 4)


def phi_swap_bc(v: tuple[int, ...]) -> tuple[int, ...]:
    w0, w1, w2, w3, w4 = v
    if w4 != 0:
        raise VerificationError("phi_swap_bc requires t-coord == 0")
    return (w0, w2, w1, w3, 0)


def phi_swap_ad(v: tuple[int, ...]) -> tuple[int, ...]:
    w0, w1, w2, w3, w4 = v
    if w4 != 0:
        raise VerificationError("phi_swap_ad requires t-coord == 0")
    return (w3, w1, w2, w0, 0)


def section_diff_counts(n: int, carries: tuple[int, ...]) -> dict[tuple[int, ...], int]:
    pts = []
    for x_mask in range(1 << n):
        f_mask = carries[x_mask]
        pt = tuple(((x_mask >> b) & 1) + 2 * ((f_mask >> b) & 1) for b in range(n))
        pts.append(pt)
    diff_cnt: dict[tuple[int, ...], int] = {}
    for a in pts:
        for b in pts:
            d = tuple((a[k] - b[k]) % 4 for k in range(n))
            diff_cnt[d] = diff_cnt.get(d, 0) + 1
    return diff_cnt


def verify_theorem_3_1_small_n_and_inductive_jump() -> tuple[F, F, F]:
    """Exhaustively verifies max E_2(S_f) = 6^n and max E_3(S_f) = 10^n for n = 1, 2, 3 (via all 8^4 = 4,096
    (G_3-translation + Aut(G_3))-reduced sections at n = 3), r(d) <= 2^{n-1} for all d != 0, and exact 1-step
    true-section ratios R_1 = 6, R_2 = 6, R_3 = 216/28 = 54/7."""
    def section_energy(n: int, carries: tuple[int, ...]) -> int:
        return sum(c * c for c in section_diff_counts(n, carries).values())

    e1_vals = []
    e3_1_vals = []
    zero1 = (0,)
    for c1 in itertools.product(range(2), repeat=2):
        dc1 = section_diff_counts(1, c1)
        require(dc1[zero1] == 2, "n=1 r(0) != 2")
        require(all(v <= 1 for d, v in dc1.items() if d != zero1), "n=1 non-zero r(d) > 1")
        e2_1 = sum(v * v for v in dc1.values())
        e3_1 = sum(v * v * v for v in dc1.values())
        require(e3_1 == 8 + (e2_1 - 4), "n=1 cubic identity failed")
        e1_vals.append(e2_1)
        e3_1_vals.append(e3_1)
    require(max(e1_vals) == 6 and max(e3_1_vals) == 10, "n=1 max energy mismatch")
    R1 = F(6, 1)

    max_e2 = 0
    max_e3 = 0
    min_e2 = 999
    R2 = F(0)
    zero2 = (0, 0)
    for c2 in itertools.product(range(4), repeat=4):
        dc2 = section_diff_counts(2, c2)
        require(dc2[zero2] == 4, "n=2 r(0) != 4")
        require(all(v <= 2 for d, v in dc2.items() if d != zero2), "n=2 non-zero r(d) > 2")
        e2 = sum(v * v for v in dc2.values())
        e3 = sum(v * v * v for v in dc2.values())
        require(e2 <= (8 ** 2 + 4 ** 2) // 2, "n=2 self-dual bound failed")
        require(e3 <= 8 ** 2 + 2 * (e2 - 4 ** 2), "n=2 cubic interpolation failed")
        if e2 > max_e2:
            max_e2 = e2
        if e2 < min_e2:
            min_e2 = e2
        if e3 > max_e3:
            max_e3 = e3
        s0 = tuple((c2[0 + 2 * y] >> 1) & 1 for y in (0, 1))
        s1 = tuple((c2[1 + 2 * y] >> 1) & 1 for y in (0, 1))
        r_cur = F(2 * e2, section_energy(1, s0) + section_energy(1, s1))
        if r_cur > R2:
            R2 = r_cur
    require(max_e2 == 36 and min_e2 == 28 and max_e3 == 100, "n=2 min/max energy mismatch")
    require(R2 == F(6, 1), f"Expected R_2 = 6, got {R2}")

    # Exhaustive gauge-reduced check across all 8^4 = 4,096 sections on G_3 (fixing f(0)=f(1)=f(2)=f(4)=0)
    max_e2_3 = 0
    min_e2_3 = 999999
    max_e3_3 = 0
    for c3_v, c5_v, c6_v, c7_v in itertools.product(range(8), repeat=4):
        carries3 = (0, 0, 0, c3_v, 0, c5_v, c6_v, c7_v)
        pts3 = [
            (
                (xm & 1) + 2 * (carries3[xm] & 1),
                ((xm >> 1) & 1) + 2 * ((carries3[xm] >> 1) & 1),
                ((xm >> 2) & 1) + 2 * ((carries3[xm] >> 2) & 1),
            )
            for xm in range(8)
        ]
        cnt3 = [0] * 64
        for a0, a1, a2 in pts3:
            for b0, b1, b2 in pts3:
                idx3 = ((a0 - b0) & 3) | (((a1 - b1) & 3) << 2) | (((a2 - b2) & 3) << 4)
                cnt3[idx3] += 1
        require(cnt3[0] == 8, "n=3 r(0) != 8")
        e2_3 = 64
        e3_3 = 512
        for idx3 in range(1, 64):
            v = cnt3[idx3]
            if v:
                require(v <= 4, f"n=3 non-zero r(d) = {v} > 4")
                v2 = v * v
                e2_3 += v2
                e3_3 += v2 * v
        require(e3_3 <= 512 + 4 * (e2_3 - 64), "n=3 cubic interpolation failed")
        if e2_3 > max_e2_3:
            max_e2_3 = e2_3
        if e2_3 < min_e2_3:
            min_e2_3 = e2_3
        if e3_3 > max_e3_3:
            max_e3_3 = e3_3
    require(max_e2_3 == 216 and min_e2_3 == 120 and max_e3_3 == 1000, f"n=3 exhaustive energy mismatch: {(min_e2_3, max_e2_3, max_e3_3)}")

    all_bent = [c2 for c2 in itertools.product(range(4), repeat=4) if section_energy(2, c2) == 28]
    best_e3_on_bent = 0
    found_216 = False
    for ba in all_bent[:8]:
        if found_216:
            break
        for bb in all_bent:
            if found_216:
                break
            for b0_bits in itertools.product((0, 1), repeat=8):
                c3 = tuple(b0_bits[xm] | ((ba[xm >> 1] if (xm & 1) == 0 else bb[xm >> 1]) << 1) for xm in range(8))
                dc3 = section_diff_counts(3, c3)
                e3_q = sum(v * v for v in dc3.values())
                if e3_q == 216:
                    require(all(v <= 4 for d, v in dc3.items() if d != (0, 0, 0)), "n=3 witness r(d) > 4")
                    best_e3_on_bent = 216
                    found_216 = True
                    break
    require(best_e3_on_bent == 216, "Failed to find n=3 section of energy 216 on two bent slices")
    R3 = F(best_e3_on_bent, 28)
    require(R3 == F(54, 7), f"Expected R_3 = 54/7, got {R3}")
    return R1, R2, R3


def verify_theorem_3_2_hash_free_11_4() -> None:
    """Verifies the exact 5-step pure-Shannon identity on (Z/4Z)^3 proving
    4 H(X_1, X_2, X_3) <= 11 P_4 + 13 A_4 (with X_4 = -X_1 + X_2 + X_3 mod 4)."""
    X1 = (1, 0, 0)
    X2 = (0, 1, 0)
    X3 = (0, 0, 1)
    X4 = (3, 1, 1)

    def lin3(*terms):
        out = [0, 0, 0]
        for c, v in terms:
            for j in range(3):
                out[j] = (out[j] + c * v[j]) % 4
        return tuple(out)

    H3 = howell_z4([X1, X2, X3], 3)
    U13 = howell_z4([lin3((1, X1), (3, X3))], 3)
    U23 = howell_z4([lin3((1, X2), (1, X3))], 3)

    require(howell_z4([X1, lin3((1, X2), (1, X3))], 3) == howell_z4([X1, X4], 3), "Step (11) submodule mismatch")
    require(howell_z4([X2, lin3((1, X1), (3, X3))], 3) == howell_z4([X2, X4], 3), "Step (12) submodule mismatch")
    require(
        howell_z4([X3, lin3((1, X1), (3, X2), (2, X3))], 3) == howell_z4([X3, X4], 3),
        "Step (13) submodule mismatch",
    )
    require(in_howell(lin3((1, X1), (3, X2), (2, X3)), howell_z4(U13 + U23, 3), 3), "Step (13) common difference mismatch")

    S_step5_a = howell_z4([X1, lin3((1, X1), (3, X2), (2, X3))], 3)
    require(in_howell(lin3((2, X2)), S_step5_a, 3), "Step (14) 2*X_2 parity determination failed")
    S_step5_b = howell_z4(list(S_step5_a) + [X2], 3)
    require(in_howell(lin3((2, X3)), S_step5_b, 3), "Step (14) 2*X_3 parity determination failed")
    require(howell_z4(list(S_step5_b) + [X3], 3) == H3, "Step (14) full span failed")

    require(howell_z4(list(U13) + list(U23) + [X3], 3) == H3, "Step (13) join span failed")
    require(
        in_howell(
            lin3((1, X1), (3, X2), (2, X3)),
            meet_z4(howell_z4([X3, lin3((1, X1), (3, X2), (2, X3))], 3), howell_z4(U13 + U23, 3), 3),
            3,
        ),
        "Step (13) Pontryagin meet check failed",
    )
    require((3 + 2 + 3 + 3) == 11 and (11 + 2) == 13 and 4 * 6 == 11 * 1 + 13 * 1, "Coefficient arithmetic failed")


def verify_q7_energy_shannon_cert(cert: dict, target_k: int = 2, scale_den: int = 12, claimed_bound: F = F(8, 3)) -> F:
    """Zero-float Howell-submodule & Pontryagin-meet verifier for section-closed Q7 pure-Shannon certificates
    proving k H(A, B) - (k - 1) H(A + B) <= claimed_bound * n (used for k=2 -> 8/3 and k=3 -> 11/3)."""
    cl5 = make_cl5()

    def as_flat(raw) -> tuple[tuple[int, ...], ...]:
        t = tuple(tuple(int(x) for x in r) for r in raw)
        if cl5(t) != t:
            raise VerificationError(f"Submodule {t} is not closed Howell normal form")
        return t

    section_singletons = {cl5([xk]) for xk, _ in Q7_PAIRS} | {cl5([yk]) for _, yk in Q7_PAIRS}
    two_vecs = [tuple(2 * b for b in bits) for bits in itertools.product((0, 1), repeat=5) if any(bits)]
    two_torsion_rk: dict[tuple[tuple[int, ...], ...], int] = {}
    for rk in (1, 2, 3):
        for comb in itertools.combinations(two_vecs, rk):
            cf = cl5(list(comb))
            two_torsion_rk[cf] = min(two_torsion_rk.get(cf, 99), rk)

    def verify_sound_cap(h: tuple[tuple[int, ...], ...], claimed_c: int) -> None:
        best = sum(2 if any(x % 2 == 1 for x in r) else 1 for r in h)
        if h in two_torsion_rk:
            best = min(best, two_torsion_rk[h])
        contained_secs = [s for s in section_singletons if all(in_howell(r, h, 5) for r in s)]
        for k_s in (1, 2, 3, 4):
            for comb_s in itertools.combinations(contained_secs, k_s):
                joined = cl5([r for s in comb_s for r in s])
                if joined == h:
                    best = min(best, k_s)
                    break
        if claimed_c < best:
            raise VerificationError(f"Unsound capacity bound {claimed_c} < provable {best} on {h}")

    acc: dict[tuple[tuple[int, ...], ...], F] = {}
    rhs_total = F(0)
    den = F(scale_den)

    for w_int, m in cert["ineqs"]:
        if type(w_int) is not int or w_int <= 0:
            raise VerificationError(f"Inequality weight must be positive int, got {w_int}")
        w = F(w_int) / den
        kind = m[0]
        if kind == "CAP":
            h = as_flat(m[1])
            c_val = int(m[2])
            verify_sound_cap(h, c_val)
            acc[h] = acc.get(h, F(0)) + w
            rhs_total += w * F(c_val)
        elif kind == "SUB":
            hi, hj, hjn, hmt = as_flat(m[1]), as_flat(m[2]), as_flat(m[3]), as_flat(m[4])
            if cl5(hi + hj) != hjn:
                raise VerificationError(f"Invalid join in SUB: {hi} v {hj} != {hjn}")
            if not all(in_howell(r, meet_z4(hi, hj, 5), 5) for r in hmt):
                raise VerificationError(f"Invalid meet in SUB: {hmt} not subset {hi} ^ {hj}")
            acc[hjn] = acc.get(hjn, F(0)) + w
            acc[hmt] = acc.get(hmt, F(0)) + w
            acc[hi] = acc.get(hi, F(0)) - w
            acc[hj] = acc.get(hj, F(0)) - w
        elif kind == "MONO":
            h1, h2 = as_flat(m[1]), as_flat(m[2])
            if not all(in_howell(r, h2, 5) for r in h1):
                raise VerificationError(f"Invalid MONO: {h1} not subset {h2}")
            acc[h1] = acc.get(h1, F(0)) + w
            acc[h2] = acc.get(h2, F(0)) - w
        else:
            raise VerificationError(f"Unknown inequality tag: {kind}")

    for w_int, m in cert["eqs"]:
        if type(w_int) is not int or w_int == 0:
            raise VerificationError(f"Invalid equality weight: {w_int}")
        w = F(w_int) / den
        kind = m[0]
        if kind == "EMPTY":
            acc[()] = acc.get((), F(0)) + w
        elif kind == "CI1":
            acc[cl5([E_A, E_B])] = acc.get(cl5([E_A, E_B]), F(0)) + 2 * w
            acc[cl5([E_A, E_B, E_C])] = acc.get(cl5([E_A, E_B, E_C]), F(0)) - w
            acc[cl5([E_A])] = acc.get(cl5([E_A]), F(0)) - w
        elif kind == "CI2":
            acc[cl5([E_A, E_B, E_C])] = acc.get(cl5([E_A, E_B, E_C]), F(0)) + 2 * w
            acc[cl5([E_A, E_B, E_C, E_D])] = acc.get(cl5([E_A, E_B, E_C, E_D]), F(0)) - w
            acc[cl5([E_B, E_C])] = acc.get(cl5([E_B, E_C]), F(0)) - w
        elif kind == "CI3":
            acc[cl5([E_A, E_B, E_C, E_D])] = acc.get(cl5([E_A, E_B, E_C, E_D]), F(0)) + 2 * w
            acc[cl5([E_A, E_B, E_C, E_D, E_T])] = acc.get(cl5([E_A, E_B, E_C, E_D, E_T]), F(0)) - w
            acc[cl5([lin5((1, E_A), (1, E_B)), E_C, E_D])] = acc.get(cl5([lin5((1, E_A), (1, E_B)), E_C, E_D]), F(0)) - w
        elif kind == "SYM_STEP2":
            h, h2 = as_flat(m[1]), as_flat(m[2])
            if cl5([phi_step2(r) for r in h]) != h2:
                raise VerificationError("Invalid SYM_STEP2")
            acc[h] = acc.get(h, F(0)) + w
            acc[h2] = acc.get(h2, F(0)) - w
        elif kind == "SYM_BC":
            h, h2 = as_flat(m[1]), as_flat(m[2])
            if cl5([phi_swap_bc(r) for r in h]) != h2:
                raise VerificationError("Invalid SYM_BC")
            acc[h] = acc.get(h, F(0)) + w
            acc[h2] = acc.get(h2, F(0)) - w
        elif kind == "SYM_AD":
            h, h2 = as_flat(m[1]), as_flat(m[2])
            if cl5([phi_swap_ad(r) for r in h]) != h2:
                raise VerificationError("Invalid SYM_AD")
            acc[h] = acc.get(h, F(0)) + w
            acc[h2] = acc.get(h2, F(0)) - w
        elif kind == "PAIR_ISO":
            _, k_i, u1, v1, c0_raw, ck_raw = m
            if not (1 <= int(k_i) < 7):
                raise VerificationError("Invalid PAIR_ISO index")
            zx, zy = Q7_PAIRS[0]
            xk, yk = Q7_PAIRS[int(k_i)]
            c0, ck = as_flat(c0_raw), as_flat(ck_raw)
            if cl5([lin5((int(u1), zx), (int(v1), zy))]) != c0 or cl5([lin5((int(u1), xk), (int(v1), yk))]) != ck:
                raise VerificationError("PAIR_ISO linear combination mismatch")
            acc[c0] = acc.get(c0, F(0)) + w
            acc[ck] = acc.get(ck, F(0)) - w
        else:
            raise VerificationError(f"Unknown equality tag: {kind}")

    h_ab = cl5([E_A, E_B])
    h_apb = cl5([lin5((1, E_A), (1, E_B))])
    acc[h_ab] = acc.get(h_ab, F(0)) - F(target_k)
    acc[h_apb] = acc.get(h_apb, F(0)) + F(target_k - 1)
    acc.pop((), None)

    nonzero = {h: v for h, v in acc.items() if v != 0}
    if nonzero:
        raise VerificationError(
            f"Dual combination failed to telescope to {target_k} H(A,B) - {target_k-1} H(A+B); residual terms: {len(nonzero)}"
        )
    if rhs_total > claimed_bound:
        raise VerificationError(f"Certified bound {rhs_total} > claimed {claimed_bound}")
    return rhs_total


def verify_sheared_q7_linear_cert(
    cert: dict,
    coeff_uv: int,
    coeff_v: int,
    scale_den: int,
    claimed_bound: F,
    require_grenfell_credit: bool = False,
) -> F:
    """Zero-float Howell-submodule & Pontryagin-meet verifier on (Z/4Z)^5 under Grenfell's
    sheared parity-section coordinates (U, V) = (X_1, Y_1 - X_1), proving:
        coeff_uv * H(U, V) - coeff_v * H(V) <= claimed_bound * n."""
    require(cert.get("coordinate_mode") == "sheared_u_upv", "Expected coordinate_mode == 'sheared_u_upv'")
    require(cert.get("scale") == scale_den, f"Expected scale {scale_den}, got {cert.get('scale')}")
    if require_grenfell_credit:
        require(isinstance(cert.get("credit"), str) and "GrenfellCubic" in cert["credit"], "Missing credit metadata")
    cl5_sh = make_cl5(SHEARED_SEC_RULES_5)

    for idx_p, (uk, vk) in enumerate(Q7_PAIRS):
        diff_cl = cl5_sh([lin5((1, uk), (3, vk))])
        u_2v_cl = cl5_sh([uk, lin5((2, vk))])
        pair_cl = cl5_sh([uk, vk])
        require(diff_cl == pair_cl, f"Sheared Q7 pair {idx_p} failed algebraic difference-injectivity closure")
        require(u_2v_cl == pair_cl, f"Sheared Q7 pair {idx_p} failed <U_r, 2V_r> == <U_r, V_r> closure")

    def as_flat(raw) -> tuple[tuple[int, ...], ...]:
        t = tuple(tuple(int(x) for x in r) for r in raw)
        if cl5_sh(t) != t:
            raise VerificationError(f"Sheared submodule {t} is not closed Howell normal form")
        return t

    sheared_section_singletons = {cl5_sh([uk]) for uk, _ in Q7_PAIRS} | {
        cl5_sh([lin5((1, uk), (1, vk))]) for uk, vk in Q7_PAIRS
    }
    require(cl5_sh([E_B]) not in sheared_section_singletons, "Sheared difference V must not be a section singleton")

    two_vecs = [tuple(2 * b for b in bits) for bits in itertools.product((0, 1), repeat=5) if any(bits)]
    two_torsion_rk: dict[tuple[tuple[int, ...], ...], int] = {}
    for rk in (1, 2, 3):
        for comb in itertools.combinations(two_vecs, rk):
            cf = cl5_sh(list(comb))
            two_torsion_rk[cf] = min(two_torsion_rk.get(cf, 99), rk)

    def provable_cap(h: tuple[tuple[int, ...], ...]) -> int:
        best = sum(2 if any(x % 2 == 1 for x in r) else 1 for r in h)
        if h in two_torsion_rk:
            best = min(best, two_torsion_rk[h])
        contained_secs = [s for s in sheared_section_singletons if all(in_howell(r, h, 5) for r in s)]
        for k_s in (1, 2, 3, 4):
            for comb_s in itertools.combinations(contained_secs, k_s):
                joined = cl5_sh([r for s in comb_s for r in s])
                if joined == h:
                    best = min(best, k_s)
                    break
        return best

    require(provable_cap(cl5_sh([E_B])) == 2, "Expected provable capacity 2 on sheared difference V = Y_1 - X_1")

    def verify_sound_cap(h: tuple[tuple[int, ...], ...], claimed_c: int) -> None:
        best = provable_cap(h)
        if claimed_c < best:
            raise VerificationError(f"Unsound sheared capacity bound {claimed_c} < provable {best} on {h}")

    def accumulate_eqs(acc_map: dict[tuple[tuple[int, ...], ...], F], den_f: F) -> None:
        for w_int, m in cert["eqs"]:
            if type(w_int) is not int or w_int == 0:
                raise VerificationError(f"Invalid equality weight: {w_int}")
            w = F(w_int) / den_f
            kind = m[0]
            if kind == "EMPTY":
                acc_map[()] = acc_map.get((), F(0)) + w
            elif kind == "CI1":
                acc_map[cl5_sh([E_A, E_B])] = acc_map.get(cl5_sh([E_A, E_B]), F(0)) + 2 * w
                acc_map[cl5_sh([E_A, E_B, E_C])] = acc_map.get(cl5_sh([E_A, E_B, E_C]), F(0)) - w
                acc_map[cl5_sh([E_A])] = acc_map.get(cl5_sh([E_A]), F(0)) - w
            elif kind == "CI2":
                acc_map[cl5_sh([E_A, E_B, E_C])] = acc_map.get(cl5_sh([E_A, E_B, E_C]), F(0)) + 2 * w
                acc_map[cl5_sh([E_A, E_B, E_C, E_D])] = acc_map.get(cl5_sh([E_A, E_B, E_C, E_D]), F(0)) - w
                acc_map[cl5_sh([E_B, E_C])] = acc_map.get(cl5_sh([E_B, E_C]), F(0)) - w
            elif kind == "CI3":
                acc_map[cl5_sh([E_A, E_B, E_C, E_D])] = acc_map.get(cl5_sh([E_A, E_B, E_C, E_D]), F(0)) + 2 * w
                acc_map[cl5_sh([E_A, E_B, E_C, E_D, E_T])] = (
                    acc_map.get(cl5_sh([E_A, E_B, E_C, E_D, E_T]), F(0)) - w
                )
                acc_map[cl5_sh([lin5((1, E_A), (1, E_B)), E_C, E_D])] = (
                    acc_map.get(cl5_sh([lin5((1, E_A), (1, E_B)), E_C, E_D]), F(0)) - w
                )
            elif kind == "SYM_STEP2":
                h, h2 = as_flat(m[1]), as_flat(m[2])
                if cl5_sh([phi_step2(r) for r in h]) != h2:
                    raise VerificationError("Invalid sheared SYM_STEP2")
                acc_map[h] = acc_map.get(h, F(0)) + w
                acc_map[h2] = acc_map.get(h2, F(0)) - w
            elif kind == "SYM_BC":
                h, h2 = as_flat(m[1]), as_flat(m[2])
                if cl5_sh([phi_swap_bc(r) for r in h]) != h2:
                    raise VerificationError("Invalid sheared SYM_BC")
                acc_map[h] = acc_map.get(h, F(0)) + w
                acc_map[h2] = acc_map.get(h2, F(0)) - w
            elif kind == "SYM_AD":
                h, h2 = as_flat(m[1]), as_flat(m[2])
                if cl5_sh([phi_swap_ad(r) for r in h]) != h2:
                    raise VerificationError("Invalid sheared SYM_AD")
                acc_map[h] = acc_map.get(h, F(0)) + w
                acc_map[h2] = acc_map.get(h2, F(0)) - w
            else:
                raise VerificationError(f"Unknown sheared equality tag: {kind}")

    h_uv = cl5_sh([E_A, E_B])
    h_v = cl5_sh([E_B])

    acc: dict[tuple[tuple[int, ...], ...], F] = {}
    rhs_total = F(0)
    den = F(scale_den)
    for w_int, m in cert["ineqs"]:
        if type(w_int) is not int or w_int <= 0:
            raise VerificationError(f"Inequality weight must be positive int, got {w_int}")
        w = F(w_int) / den
        kind = m[0]
        if kind == "CAP":
            h = as_flat(m[1])
            c_val = int(m[2])
            verify_sound_cap(h, c_val)
            acc[h] = acc.get(h, F(0)) + w
            rhs_total += w * F(c_val)
        elif kind == "SUB":
            hi, hj, hjn, hmt = as_flat(m[1]), as_flat(m[2]), as_flat(m[3]), as_flat(m[4])
            if cl5_sh(hi + hj) != hjn:
                raise VerificationError(f"Invalid join in sheared SUB: {hi} v {hj} != {hjn}")
            if not all(in_howell(r, meet_z4(hi, hj, 5), 5) for r in hmt):
                raise VerificationError(f"Invalid meet in sheared SUB: {hmt} not subset {hi} ^ {hj}")
            acc[hjn] = acc.get(hjn, F(0)) + w
            acc[hmt] = acc.get(hmt, F(0)) + w
            acc[hi] = acc.get(hi, F(0)) - w
            acc[hj] = acc.get(hj, F(0)) - w
        elif kind == "MONO":
            h1, h2 = as_flat(m[1]), as_flat(m[2])
            if not all(in_howell(r, h2, 5) for r in h1):
                raise VerificationError(f"Invalid sheared MONO: {h1} not subset {h2}")
            acc[h1] = acc.get(h1, F(0)) + w
            acc[h2] = acc.get(h2, F(0)) - w
        else:
            raise VerificationError(f"Unknown sheared inequality tag: {kind}")

    accumulate_eqs(acc, den)
    acc[h_uv] = acc.get(h_uv, F(0)) - F(coeff_uv)
    acc[h_v] = acc.get(h_v, F(0)) + F(coeff_v)
    acc.pop((), None)

    nonzero = {h: v for h, v in acc.items() if v != 0}
    if nonzero:
        raise VerificationError(
            f"Sheared dual combination failed to telescope to {coeff_uv} H(U,V) - {coeff_v} H(V); residual terms: {len(nonzero)}"
        )
    if rhs_total > claimed_bound:
        raise VerificationError(f"Certified sheared bound {rhs_total} > claimed {claimed_bound}")
    return rhs_total


def verify_sheared_q7_cubic_cert(cert: dict, scale_den: int = 19, claimed_bound: F = F(66, 19)) -> F:
    """Zero-float Howell-submodule & Pontryagin-meet verifier on (Z/4Z)^5 for Corollary 3.6(ii)
    (`cert_q7_k3_sheared_66_19.json`), proving 3 H(X_1, Y_1) - 2 H(Y_1 - X_1) <= (66/19) n."""
    rhs_total = verify_sheared_q7_linear_cert(
        cert, coeff_uv=3, coeff_v=2, scale_den=scale_den, claimed_bound=claimed_bound, require_grenfell_credit=True
    )
    # Cross-check exact rational improvements over Pantano Q7D_chained + subadditivity and Iqbal + subadditivity (Remark 3.7)
    d_pan = 125937880980544
    w_x_pan = 86459101706916
    w_xpy_pan = 56400566757181
    pan_exp = F(2 * (w_x_pan + w_xpy_pan) + 2 * (3 * w_x_pan - 2 * d_pan), w_x_pan)
    iqb_exp = F(80, 23)
    require(
        3 * w_x_pan > 2 * d_pan
        and pan_exp == F(150361211623757, 43229550853458)
        and F(66, 19) - iqb_exp == F(-2, 437)
        and F(66, 19) - pan_exp == F(-3712664523155, 821361466215702)
        and F(66, 19) < pan_exp < iqb_exp,
        "Sheared 66/19 rational comparison against Pantano and Iqbal benchmarks failed",
    )
    return rhs_total


def verify_level2_shor_rlt_collapse_exact(n: int) -> F:
    """Verifies in exact zero-float Fraction arithmetic that the closed-form GL_n(Z/4Z)-invariant
    Level-2 Shor + full McCormick Box/Coset/Bochner RLT moment matrix (y, Y) on (Z/4Z)^n satisfies all PSD
    and RLT constraints and achieves objective 4^n * (1 + 2 * Tr(Y)) == (8^n + 4^n) / 2."""
    coords = list(itertools.product(range(4), repeat=n))
    seen: set[tuple[int, ...]] = set()
    var_reps: list[tuple[int, ...]] = []
    coset_of_var: list[tuple[int, ...]] = []
    coset_buckets: dict[tuple[int, ...], list[int]] = {}
    for z in coords:
        if z in seen:
            continue
        p = tuple(c % 2 for c in z)
        if not any(p):
            seen.add(z)
            continue
        nz = tuple((-c) % 4 for c in z)
        seen.add(z)
        seen.add(nz)
        vid = len(var_reps)
        var_reps.append(z)
        coset_of_var.append(p)
        coset_buckets.setdefault(p, []).append(vid)

    m_vars = len(var_reps)
    require(m_vars == ((1 << n) - 1) * (1 << (n - 1)), "Pair variable count mismatch")

    wb: list[list[int]] = []
    for r in range(m_vars):
        xi = var_reps[r]
        row = []
        for c in range(m_vars):
            z = var_reps[c]
            dot = sum(xi[j] * z[j] for j in range(n)) % 4
            row.append(2 if dot == 0 else (-2 if dot == 2 else 0))
        wb.append(row)

    y_val = F(1, 1 << n)
    y_vec = [y_val] * m_vars
    Y_mat: list[list[F]] = [[F(0)] * m_vars for _ in range(m_vars)]
    for i in range(m_vars):
        for j in range(m_vars):
            if coset_of_var[i] != coset_of_var[j]:
                Y_mat[i][j] = F(1, 1 << (2 * n))
            elif i == j:
                Y_mat[i][j] = F(1, 1 << (n + 1))
            else:
                Y_mat[i][j] = F(0)

    # 1. Exact PSD check via Schur complement S = Y - y y^T
    b_n = 1 << (n - 1)
    for i in range(m_vars):
        for j in range(m_vars):
            s_ij = Y_mat[i][j] - y_vec[i] * y_vec[j]
            if coset_of_var[i] != coset_of_var[j]:
                require(s_ij == F(0), "Off-coset Schur complement != 0")
            elif i == j:
                require(s_ij == F(1, 1 << (n + 1)) * (F(1) - F(1, b_n)), "Diagonal Schur complement mismatch")
            else:
                require(s_ij == -F(1, 1 << (n + 1)) * F(1, b_n), "In-coset Schur complement mismatch")

    # 2. All four McCormick Box RLT inequalities & Coset RLT
    for i in range(m_vars):
        for j in range(m_vars):
            require(Y_mat[i][j] >= F(0), "McCormick lower-lower Box RLT failed")
            require(Y_mat[i][j] <= F(1, 2) * y_vec[i], "McCormick upper-lower Box RLT (i) failed")
            require(Y_mat[i][j] <= F(1, 2) * y_vec[j], "McCormick upper-lower Box RLT (j) failed")
            require(
                F(1, 4) - F(1, 2) * y_vec[i] - F(1, 2) * y_vec[j] + Y_mat[i][j] >= F(0),
                "McCormick upper-upper Box RLT (1/2 - y_i)(1/2 - y_j) >= 0 failed",
            )
        for p_bucket in coset_buckets.values():
            require(sum((Y_mat[i][w] for w in p_bucket), F(0)) == F(1, 2) * y_vec[i], "Coset RLT failed")

    # 3. Variable x Bochner & Coset x Bochner RLT
    wb_y = [sum((F(wb[mu][j]) * y_vec[j] for j in range(m_vars)), F(0)) for mu in range(m_vars)]
    require(all(v == F(0) for v in wb_y), "W y != 0")
    yw_mat = [
        [sum((Y_mat[i][j] * F(wb[nu][j]) for j in range(m_vars)), F(0)) for nu in range(m_vars)]
        for i in range(m_vars)
    ]
    for i in range(m_vars):
        for nu in range(m_vars):
            y_wb = yw_mat[i][nu]
            require(y_vec[i] + y_wb >= F(0), "Variable x Bochner lower RLT failed")
            require((F(1, 2) - y_vec[i]) + (F(0) - y_wb) >= F(0), "Variable x Bochner upper RLT failed")
    for p_bucket in coset_buckets.values():
        for nu in range(m_vars):
            require(
                sum((yw_mat[w][nu] for w in p_bucket), F(0)) == F(1, 2) * wb_y[nu],
                "Coset x Bochner RLT failed",
            )

    # 4. Bochner x Bochner RLT: 1 + (WB y)_mu + (WB y)_nu + (WB Y WB^T)_{mu, nu} >= 0
    min_bochner_rlt = F(999)
    for mu in range(m_vars):
        for nu in range(mu, m_vars):
            quad = F(0)
            for p_bucket in coset_buckets.values():
                s_mu = sum(wb[mu][w] for w in p_bucket)
                s_nu = sum(wb[nu][w] for w in p_bucket)
                require(s_mu == 0 and s_nu == 0, "Coset character sum != 0")
                for w in p_bucket:
                    quad += F(wb[mu][w] * wb[nu][w], 1 << (n + 1))
            val = F(1) + wb_y[mu] + wb_y[nu] + quad
            if val < min_bochner_rlt:
                min_bochner_rlt = val
            require(val >= F(0), f"Bochner x Bochner RLT failed at {(mu, nu)}")
    require(min_bochner_rlt == F(0), "Expected tight Bochner x Bochner RLT minimum 0")

    tr_Y = sum((Y_mat[i][i] for i in range(m_vars)), F(0))
    obj = F(1 << (2 * n)) * (F(1) + 2 * tr_Y)
    require(obj == F((8 ** n) + (4 ** n), 2), "Shor+RLT objective mismatch")
    return obj


def verify_all_k_beckner_and_delsarte_fano() -> tuple[int, int]:
    """Verifies in exact zero-float integer/Fraction arithmetic:
      1. Unique k = 3 Babenko-Beckner GHZ Holder tangency and k = 4 -> 5 cube phase transition across k = 1..25.
      2. Explicit Delsarte/Bochner witnesses D_2 = 40 (proving lim D_n^{1/n} >= sqrt(40) > b_Pan) and D_3 >= 240.
      3. Exhaustive 4^7 = 16,384-configuration proof of the n = 3 Fano-line parity obstruction (D_3 < 288).
      4. Closed-form Level-2 Shor+RLT moment collapse to (8^n + 4^n)/2 at n = 2 (40) and n = 3 (288)."""
    for k in range(1, 26):
        lhs_ghz = (k + 1) * ((3 * (k + 1)) ** k)
        rhs_ghz = 4 * ((4 * k) ** k)
        if k == 3:
            require(lhs_ghz == rhs_ghz == 6912, "k=3 Beckner tangency failed")
        else:
            require(lhs_ghz < rhs_ghz, f"k={k} strict Beckner inequality failed")
        if k >= 2:
            cube_sq = ((2 ** k + 2) ** 2) * ((k + 1) ** (k + 1))
            gauss_sq = (2 ** (2 * k + 4)) * (k ** k)
            if k in (2, 3, 4):
                require(cube_sq < gauss_sq, f"k={k} Gauss > cube failed")
            else:
                require(cube_sq > gauss_sq, f"k={k} cube > Gauss failed")

    theta_pan = F(229318770171013, 125937880980544)
    require(2 * theta_pan - 1 < F(661, 250) and (40 ** 125) > (2 ** 661), "sqrt(40) > 2^{2 theta_Pan - 1} failed")

    def check_delsarte_witness(n: int, g_map: dict[tuple[int, ...], F]) -> F:
        coords = list(itertools.product(range(4), repeat=n))
        zero = (0,) * n
        if g_map.get(zero, F(0)) != F(1):
            raise VerificationError("Delsarte witness must have g(0) == 1")
        for z in coords:
            gz = g_map.get(z, F(0))
            if gz < 0:
                raise VerificationError("Negative autocorrelation entry")
            neg_z = tuple((-c) % 4 for c in z)
            if g_map.get(neg_z, F(0)) != gz:
                raise VerificationError("Autocorrelation is not symmetric g(-z) == g(z)")
            if z != zero and all(c % 2 == 0 for c in z) and gz != 0:
                raise VerificationError("Non-zero even difference must have g(2u) == 0")
        for p in itertools.product((0, 1), repeat=n):
            if any(p):
                s_coset = sum(
                    (g_map.get(tuple(p[j] + 2 * u[j] for j in range(n)), F(0)) for u in itertools.product((0, 1), repeat=n)),
                    F(0),
                )
                if s_coset != F(1):
                    raise VerificationError(f"Parity coset {p} sum {s_coset} != 1")
        for xi in coords:
            f_val = F(0)
            for z, gz in g_map.items():
                if gz:
                    dot = sum(xi[j] * z[j] for j in range(n)) % 4
                    if dot == 0:
                        f_val += gz
                    elif dot == 2:
                        f_val -= gz
            if f_val < 0:
                raise VerificationError(f"Bochner positivity failed at xi={xi}: {f_val} < 0")
        return F(4 ** n) * sum((v * v for v in g_map.values()), F(0))

    g1 = {(0,): F(1), (1,): F(1, 2), (3,): F(1, 2)}
    require(check_delsarte_witness(1, g1) == F(6), "D_1 != 6")

    g2 = {
        (0, 0): F(1),
        (0, 1): F(1, 2), (0, 3): F(1, 2),
        (1, 0): F(1, 2), (3, 0): F(1, 2),
        (1, 1): F(1, 2), (3, 3): F(1, 2),
    }
    d2_val = check_delsarte_witness(2, g2)
    require(d2_val == F(40), f"Expected D_2 = 40, got {d2_val}")

    g3 = {(z1[0], z2[0], z2[1]): v1 * v2 for z1, v1 in g1.items() for z2, v2 in g2.items()}
    d3_val = check_delsarte_witness(3, g3)
    require(d3_val == F(240), f"Expected D_3 witness = 240, got {d3_val}")

    coset_pairs_3d: list[list[tuple[tuple[int, int, int], tuple[int, int, int]]]] = []
    odd_char_reps: list[tuple[int, int, int]] = []
    for p in itertools.product((0, 1), repeat=3):
        if not any(p):
            continue
        seen_c: set[tuple[int, int, int]] = set()
        p_pairs = []
        for u in itertools.product((0, 1), repeat=3):
            z = (p[0] + 2 * u[0], p[1] + 2 * u[1], p[2] + 2 * u[2])
            if z in seen_c:
                continue
            nz = ((-z[0]) % 4, (-z[1]) % 4, (-z[2]) % 4)
            seen_c.add(z)
            seen_c.add(nz)
            p_pairs.append((z, nz))
            odd_char_reps.append(z)
        require(len(p_pairs) == 4, "3D coset pair count != 4")
        coset_pairs_3d.append(p_pairs)
    require(len(coset_pairs_3d) == 7 and len(odd_char_reps) == 28, "3D coset/character count mismatch")

    char_rows = []
    for xi in odd_char_reps:
        active_cosets = []
        for ci in range(7):
            vals = []
            for za, _zb in coset_pairs_3d[ci]:
                dot = (xi[0] * za[0] + xi[1] * za[1] + xi[2] * za[2]) % 4
                vals.append(1 if dot == 0 else (-1 if dot == 2 else 0))
            if any(v != 0 for v in vals):
                active_cosets.append((ci, tuple(vals)))
        require(len(active_cosets) == 3, "Fano line size != 3")
        char_rows.append(tuple(active_cosets))

    valid_288_count = 0
    for ch in itertools.product(range(4), repeat=7):
        ok = True
        for r_act in char_rows:
            c0, v0 = r_act[0]
            c1, v1 = r_act[1]
            c2, v2 = r_act[2]
            if 1 + v0[ch[c0]] + v1[ch[c1]] + v2[ch[c2]] < 0:
                ok = False
                break
        if ok:
            valid_288_count += 1
    require(valid_288_count == 0, f"Expected 0 valid D_3=288 configurations, got {valid_288_count}")

    require(verify_level2_shor_rlt_collapse_exact(2) == F(40), "n=2 Shor+RLT != 40")
    require(verify_level2_shor_rlt_collapse_exact(3) == F(288), "n=3 Shor+RLT != 288")
    return int(d2_val), int(d3_val)


def verify_q7_matus_scale3_witness(witness: dict, cert_k2: dict) -> tuple[int, int, int, int]:
    """Zero-float verification of the closed-lattice integer Q7 polymatroid witness
    (`witness_q7_matus_scale3.json`) achieving 2 H(A,B) - H(A+B) = 8/3 while satisfying:
      - closed Howell normal form across all flats in J;
      - 100% inductive join-closure of J via its join-irreducibles;
      - 100% of all (|J| choose 2) pairwise monotonicities and lattice submodularities on (J, v, ^_J)
        (which mathematically entails non-negativity of all multi-atom Shannon CMIs of every arity);
      - sound capacity bounds, CI1..CI3, all Q7 symmetries, and exact complementary slackness against
        `cert_q7_k2_8_3.json`;
      - Ingleton >= 0 across all 421,200 ordered 4-tuples of the 27 surgical atoms (implying Matus M_s >= 0
        for all s >= 1 and DFZ #109 E_r >= 0 for all r >= 3 simultaneously)."""
    cl5 = make_cl5()
    scale = witness.get("scale")
    require(type(scale) is int and scale > 0 and (8 * scale) % 3 == 0, f"Invalid integer scale: {scale}")
    flats_raw = witness["flats"]
    iv = witness.get("vals_scaled", witness.get("vals_3x"))
    require(
        isinstance(iv, list) and len(flats_raw) == len(iv) and len(flats_raw) == int(witness["num_flats"]),
        "Flat count mismatch in witness_q7_matus_closed.json",
    )

    vecs5 = list(itertools.product(range(4), repeat=5))
    v2i5 = {v: i for i, v in enumerate(vecs5)}

    def howell_to_mask5(h: tuple[tuple[int, ...], ...]) -> int:
        pts = [(0, 0, 0, 0, 0)]
        seen = {(0, 0, 0, 0, 0)}
        for r in h:
            new_pts = []
            for p in pts:
                for c in (1, 2, 3):
                    np_v = tuple((p[j] + c * r[j]) % 4 for j in range(5))
                    if np_v not in seen:
                        seen.add(np_v)
                        new_pts.append(np_v)
            pts.extend(new_pts)
        mm = 0
        for p in seen:
            mm |= 1 << v2i5[p]
        return mm

    flats_l: list[tuple[tuple[int, ...], ...]] = []
    f2i: dict[tuple[tuple[int, ...], ...], int] = {}
    masks: list[int] = []
    for idx, raw in enumerate(flats_raw):
        h = tuple(tuple(int(x) for x in r) for r in raw)
        if cl5(h) != h:
            raise VerificationError(f"Flat {idx} is not in closed Howell normal form")
        if h in f2i:
            raise VerificationError(f"Duplicate flat at index {idx}")
        v = iv[idx]
        if type(v) is not int or v < 0:
            raise VerificationError(f"Invalid integer value at flat {idx}: {v}")
        flats_l.append(h)
        f2i[h] = idx
        masks.append(howell_to_mask5(h))

    nf = len(flats_l)
    require(() in f2i and iv[f2i[()]] == 0, "Missing or non-zero empty flat rank")
    empty_idx = f2i[()]

    # Sound capacity bounds (Howell pivot upper bound refined by 2-torsion ranks 1..4 and full rank 5)
    two_vecs = [tuple(2 * b for b in bits) for bits in itertools.product((0, 1), repeat=5) if any(bits)]
    cap = {h: sum(2 if any(x % 2 == 1 for x in r) else 1 for r in h) for h in flats_l}
    cap[()] = 0
    for rk in (1, 2, 3):
        for comb in itertools.combinations(two_vecs, rk):
            cf = cl5(list(comb))
            if cf in cap:
                cap[cf] = min(cap[cf], rk)
    for n_bits in itertools.product((0, 1), repeat=5):
        if any(n_bits):
            basis4 = [
                tuple(2 * b for b in v)
                for v in itertools.product((0, 1), repeat=5)
                if any(v) and (sum(a * b for a, b in zip(n_bits, v)) % 2 == 0)
            ]
            cf = cl5(basis4)
            if cf in cap:
                cap[cf] = min(cap[cf], 4)
    full_h = cl5([E_A, E_B, E_C, E_D, E_T])
    require(full_h in f2i, "Full Q7 module missing from witness lattice")
    cap[full_h] = min(cap[full_h], 5)

    for idx, h in enumerate(flats_l):
        if iv[idx] > scale * cap[h]:
            raise VerificationError(f"Capacity violation on flat {idx}: {iv[idx]} > {scale * cap[h]}")

    # Objective and CI1..CI3 checks
    i_ab = f2i[cl5([E_A, E_B])]
    i_s = f2i[cl5([lin5((1, E_A), (1, E_B))])]
    if 3 * (2 * iv[i_ab] - iv[i_s]) != 8 * scale:
        raise VerificationError(f"Witness does not attain 2 H(A,B) - H(A+B) = 8/3: got ({iv[i_ab]}, {iv[i_s]}) at scale {scale}")

    if 2 * iv[i_ab] != iv[f2i[cl5([E_A, E_B, E_C])]] + iv[f2i[cl5([E_A])]]:
        raise VerificationError("CI1 violated in Matus witness")
    if 2 * iv[f2i[cl5([E_A, E_B, E_C])]] != iv[f2i[cl5([E_A, E_B, E_C, E_D])]] + iv[f2i[cl5([E_B, E_C])]]:
        raise VerificationError("CI2 violated in Matus witness")
    if 2 * iv[f2i[cl5([E_A, E_B, E_C, E_D])]] != iv[f2i[full_h]] + iv[f2i[cl5([lin5((1, E_A), (1, E_B)), E_C, E_D])]]:
        raise VerificationError("CI3 violated in Matus witness")

    # Symmetry invariance across all flats
    for idx, h in enumerate(flats_l):
        h_s2 = cl5([phi_step2(r) for r in h])
        require(h_s2 in f2i and iv[idx] == iv[f2i[h_s2]], "SYM_STEP2 violated in Matus witness")
        if all(r[4] == 0 for r in h):
            h_bc = cl5([phi_swap_bc(r) for r in h])
            h_ad = cl5([phi_swap_ad(r) for r in h])
            require(h_bc in f2i and iv[idx] == iv[f2i[h_bc]], "SYM_BC violated in Matus witness")
            require(h_ad in f2i and iv[idx] == iv[f2i[h_ad]], "SYM_AD violated in Matus witness")

    z0_x, z0_y = Q7_PAIRS[0]
    for xk, yk in Q7_PAIRS[1:]:
        for u1, v1 in itertools.product(range(4), repeat=2):
            c0 = cl5([lin5((u1, z0_x), (v1, z0_y))])
            ck = cl5([lin5((u1, xk), (v1, yk))])
            require(c0 in f2i and ck in f2i and iv[f2i[c0]] == iv[f2i[ck]], "PAIR_ISO violated in Matus witness")

    # Exact complementary slackness against every inequality row in cert_q7_k2_8_3.json
    for _w_int, m in cert_k2["ineqs"]:
        kind = m[0]
        if kind == "CAP":
            h = tuple(tuple(int(x) for x in r) for r in m[1])
            if iv[f2i[h]] != scale * int(m[2]):
                raise VerificationError(f"Complementary slackness failed on CAP {h}")
        elif kind == "SUB":
            hi, hj, hjn, hmt = (tuple(tuple(int(x) for x in r) for r in m[t]) for t in (1, 2, 3, 4))
            if iv[f2i[hjn]] + iv[f2i[hmt]] - iv[f2i[hi]] - iv[f2i[hj]] != 0:
                raise VerificationError("Complementary slackness failed on SUB row")

    # 100% inductive join-closure and complete (nf choose 2) lattice polymatroid verification!
    join_irreds = [int(x) for x in witness["join_irreducible_indices"]]
    require(len(join_irreds) > 0 and all(0 <= g < nf for g in join_irreds), "Invalid join_irreducible_indices")
    step_join_by_bit: dict[int, list[int]] = {}
    for gi, g_idx in enumerate(join_irreds):
        gh = flats_l[g_idx]
        gm = masks[g_idx]
        bit = 1 << gi
        col = [0] * nf
        for idx in range(nf):
            if (masks[idx] & gm) == gm:
                col[idx] = idx
            else:
                jh = cl5(flats_l[idx] + gh)
                if jh not in f2i:
                    raise VerificationError(f"Lattice J is not join-closed at flat {idx} v irred {g_idx}")
                col[idx] = f2i[jh]
        step_join_by_bit[bit] = col

    irr_masks = [0] * nf
    irr2idx: dict[int, int] = {}
    for idx in range(nf):
        im = 0
        cur = empty_idx
        m_idx = masks[idx]
        for gi, g_idx in enumerate(join_irreds):
            if (m_idx & masks[g_idx]) == masks[g_idx]:
                bit = 1 << gi
                im |= bit
                cur = step_join_by_bit[bit][cur]
        if cur != idx:
            raise VerificationError(f"Flat {idx} is not generated by its contained join-irreducibles")
        irr_masks[idx] = im
        irr2idx[im] = idx

    # Verify monotonicity AND lattice submodularity across ALL nf*(nf-1)//2 pairs!
    pairs_checked = 0
    for i in range(nf):
        im_i = irr_masks[i]
        vi = iv[i]
        for j in range(i + 1, nf):
            pairs_checked += 1
            im_j = irr_masks[j]
            vj = iv[j]
            diff_ji = im_j & ~im_i
            if diff_ji == 0:
                # j <= i
                if vj > vi:
                    raise VerificationError(f"Monotonicity violated: flat {j} <= {i} but {vj} > {vi}")
                continue
            if (im_i & ~im_j) == 0:
                # i <= j
                if vi > vj:
                    raise VerificationError(f"Monotonicity violated: flat {i} <= {j} but {vi} > {vj}")
                continue
            mt = irr2idx[im_i & im_j]
            jn = i
            d_tmp = diff_ji
            while d_tmp:
                lsb = d_tmp & -d_tmp
                jn = step_join_by_bit[lsb][jn]
                d_tmp ^= lsb
            if iv[jn] + iv[mt] > vi + vj:
                raise VerificationError(
                    f"Lattice submodularity violated on ({i}, {j}): {iv[jn]} + {iv[mt]} > {vi} + {vj}"
                )
    require(pairs_checked == nf * (nf - 1) // 2, "Pair count mismatch")

    def join_pair(a: int, b: int) -> int:
        d_tmp = irr_masks[b] & ~irr_masks[a]
        cur = a
        while d_tmp:
            lsb = d_tmp & -d_tmp
            cur = step_join_by_bit[lsb][cur]
            d_tmp ^= lsb
        return cur

    # Verify Ingleton >= 0 across all 27*26*25*24 = 421,200 ordered 4-tuples of the 27 surgical atoms
    atoms = [tuple(tuple(int(x) for x in r) for r in a) for a in witness["matus_atoms"]]
    m_a = len(atoms)
    require(m_a == 27, f"Expected 27 surgical atoms, got {m_a}")
    atom_ids = [f2i[a] for a in atoms]
    join2 = [[join_pair(atom_ids[i], atom_ids[j]) for j in range(m_a)] for i in range(m_a)]
    join3 = [[[join_pair(join2[i][j], atom_ids[l]) for l in range(m_a)] for j in range(m_a)] for i in range(m_a)]

    checked = 0
    for comb4 in itertools.combinations(range(m_a), 4):
        for X, Y, Z, W in itertools.permutations(comb4):
            checked += 1
            hX, hY, hZ, hW = iv[atom_ids[X]], iv[atom_ids[Y]], iv[atom_ids[Z]], iv[atom_ids[W]]
            hXY, hXZ, hXW = iv[join2[X][Y]], iv[join2[X][Z]], iv[join2[X][W]]
            hYZ, hYW, hZW = iv[join2[Y][Z]], iv[join2[Y][W]], iv[join2[Z][W]]
            hXYZ, hXYW = iv[join3[X][Y][Z]], iv[join3[X][Y][W]]
            I_XY = hX + hY - hXY
            I_XY_Z = hXZ + hYZ - hZ - hXYZ
            I_XZ_Y = hXY + hYZ - hY - hXYZ
            I_YZ_X = hXY + hXZ - hX - hXYZ
            I_XY_W = hXW + hYW - hW - hXYW
            I_ZW = hZ + hW - hZW
            ing = -I_XY + I_XY_Z + I_XY_W + I_ZW
            if ing < 0 or I_XY_Z < 0 or I_XZ_Y < 0 or I_YZ_X < 0 or I_XY_W < 0 or I_ZW < 0:
                raise VerificationError(f"Ingleton or CMI violation at quadruple {(X, Y, Z, W)}: Ing={ing}")
    require(checked == 421200, f"Expected 421,200 ordered 4-tuples, got {checked}")

    # Also verify Ingleton >= 0 across ALL 48*47*46*45 = 4,669,920 ordered 4-tuples of the 48-atom symmetry closure
    # (exploiting Ing(X,Y;Z,W) == Ing(Y,X;Z,W) == Ing(X,Y;W,Z), so 6 unordered-pair splits per 4-subset = 1,167,480 quartets)
    sym_atoms = [tuple(tuple(int(x) for x in r) for r in a) for a in witness["sym_matus_atoms"]]
    m_sa = len(sym_atoms)
    require(m_sa == 48, f"Expected 48 symmetrized surgical atoms, got {m_sa}")
    s_ids = [f2i[a] for a in sym_atoms]
    s_join2 = [[join_pair(s_ids[i], s_ids[j]) for j in range(m_sa)] for i in range(m_sa)]
    s_join3 = [[[join_pair(s_join2[i][j], s_ids[l]) for l in range(m_sa)] for j in range(m_sa)] for i in range(m_sa)]
    checked_sym48 = 0
    for a, b, c, d in itertools.combinations(range(m_sa), 4):
        for X, Y, Z, W in ((a, b, c, d), (a, c, b, d), (a, d, b, c), (b, c, a, d), (b, d, a, c), (c, d, a, b)):
            checked_sym48 += 4
            hX, hY, hZ, hW = iv[s_ids[X]], iv[s_ids[Y]], iv[s_ids[Z]], iv[s_ids[W]]
            hXY, hXZ, hXW = iv[s_join2[X][Y]], iv[s_join2[X][Z]], iv[s_join2[X][W]]
            hYZ, hYW, hZW = iv[s_join2[Y][Z]], iv[s_join2[Y][W]], iv[s_join2[Z][W]]
            hXYZ, hXYW = iv[s_join3[X][Y][Z]], iv[s_join3[X][Y][W]]
            ing = -(hX + hY - hXY) + (hXZ + hYZ - hZ - hXYZ) + (hXW + hYW - hW - hXYW) + (hZ + hW - hZW)
            if ing < 0:
                raise VerificationError(f"48-atom Ingleton violation at {(X, Y, Z, W)}: Ing={ing}")
    require(checked_sym48 == 4669920, f"Expected 4,669,920 ordered 48-atom 4-tuples, got {checked_sym48}")
    return scale, nf, pairs_checked, checked_sym48


def run_selftest(
    cert_k2: dict,
    cert_k3: dict,
    cert_k3_sheared: dict,
    cert_iqbal: dict,
    cert_k8_sheared: dict,
    witness_matus: dict,
) -> None:
    def expect_fail(name: str, fn):
        try:
            fn()
        except VerificationError as exc:
            print(f"      PASS [{name}]: rejected as expected ({exc})")
            return
        raise VerificationError(f"Mutant {name} WAS NOT REJECTED!")

    # M1: AST float literal injection
    expect_fail("M1_ast_float_literal", lambda: enforce_zero_float_src("b = 6.349\n", "<m1>"))
    # M2: Negative inequality weight
    m2 = copy.deepcopy(cert_k2)
    m2["ineqs"][0][0] = -4
    expect_fail("M2_negative_ineq_weight", lambda: verify_q7_energy_shannon_cert(m2, 2, 12, F(8, 3)))
    # M3: Unsound capacity bound on A + B (claiming H(A + B) <= 1)
    m3 = copy.deepcopy(cert_k2)
    m3["ineqs"].append([1, ["CAP", [[1, 1, 0, 0, 0]], 1]])
    expect_fail("M3_unsound_sum_capacity_cap", lambda: verify_q7_energy_shannon_cert(m3, 2, 12, F(8, 3)))
    # M4: Invalid submodularity join
    m4 = copy.deepcopy(cert_k2)
    for row in m4["ineqs"]:
        if row[1][0] == "SUB":
            row[1][3] = row[1][1]
            break
    expect_fail("M4_invalid_submodularity_join", lambda: verify_q7_energy_shannon_cert(m4, 2, 12, F(8, 3)))
    # M5: Invalid submodularity meet
    m5 = copy.deepcopy(cert_k2)
    for row in m5["ineqs"]:
        if row[1][0] == "SUB":
            row[1][4] = [[0, 0, 0, 1, 0]]
            break
    expect_fail("M5_invalid_submodularity_meet", lambda: verify_q7_energy_shannon_cert(m5, 2, 12, F(8, 3)))
    # M6: Broken telescoping balance on k=2
    m6 = copy.deepcopy(cert_k2)
    m6["ineqs"][0][0] += 1
    expect_fail("M6_telescoping_imbalance_k2", lambda: verify_q7_energy_shannon_cert(m6, 2, 12, F(8, 3)))
    # M7: Invalid SYM_BC applied to flat involving T
    m7 = copy.deepcopy(cert_k2)
    m7["eqs"].append([1, ["SYM_BC", [[0, 0, 0, 0, 1]], [[0, 0, 0, 0, 1]]]])
    expect_fail("M7_illegal_t_dependent_bc_swap", lambda: verify_q7_energy_shannon_cert(m7, 2, 12, F(8, 3)))
    # M8: Overtight k=2 bound claim (5/2 < 8/3)
    expect_fail("M8_overtight_k2_bound_claim", lambda: verify_q7_energy_shannon_cert(cert_k2, 2, 12, F(5, 2)))
    # M9: Corrupted k=3 cubic energy certificate weight
    m9 = copy.deepcopy(cert_k3)
    m9["ineqs"][0][0] += 1
    expect_fail("M9_corrupted_k3_cubic_cert", lambda: verify_q7_energy_shannon_cert(m9, 3, 6, F(11, 3)))
    # M10: Overtight k=3 cubic bound claim (7/2 < 11/3)
    expect_fail("M10_overtight_k3_cubic_bound", lambda: verify_q7_energy_shannon_cert(cert_k3, 3, 6, F(7, 2)))
    # M11: Corrupted CI3 equality / objective in closed-lattice Matus witness
    m11 = copy.deepcopy(witness_matus)
    vals_key = "vals_scaled" if "vals_scaled" in m11 else "vals_3x"
    m11[vals_key][-1] -= 1
    expect_fail("M11_matus_witness_ci_or_cap_corruption", lambda: verify_q7_matus_scale3_witness(m11, cert_k2))
    # M12: Perturbed flat rank breaking symmetry or full-lattice submodularity in Matus witness
    m12 = copy.deepcopy(witness_matus)
    m12[vals_key][1] += 1
    expect_fail("M12_matus_witness_symmetry_submod_corruption", lambda: verify_q7_matus_scale3_witness(m12, cert_k2))
    # M13: Unsound capacity bound claiming H(Y_1 - X_1) <= n on non-section sheared difference V
    m13 = copy.deepcopy(cert_k3_sheared)
    m13["ineqs"].append([1, ["CAP", [[0, 1, 0, 0, 0]], 1]])
    expect_fail("M13_unsound_sheared_v_capacity_cap", lambda: verify_sheared_q7_cubic_cert(m13, 19, F(66, 19)))
    # M14: Overtight sheared k=3 cubic bound claim (65/19 < 66/19)
    expect_fail("M14_overtight_sheared_k3_bound", lambda: verify_sheared_q7_cubic_cert(cert_k3_sheared, 19, F(65, 19)))
    # M15: Overtight sheared Iqbal facet claim (75 < 76)
    expect_fail(
        "M15_overtight_sheared_iqbal_bound",
        lambda: verify_sheared_q7_linear_cert(cert_iqbal, 67, 46, 1, F(75, 1)),
    )
    # M16: Overtight sheared k=8 all-k anchor claim (32/4 < 33/4)
    expect_fail(
        "M16_overtight_sheared_k8_bound",
        lambda: verify_sheared_q7_linear_cert(cert_k8_sheared, 8, 7, 8, F(32, 4)),
    )


def main() -> int:
    if not __debug__:
        sys.stderr.write("ERROR: Refusing to run under python -O (__debug__ is False).\n")
        return 2

    base_dir = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument("--cert", type=Path, default=base_dir / "cert_q7_k2_8_3.json")
    parser.add_argument("--cubic-cert", type=Path, default=base_dir / "cert_q7_k3_11_3.json")
    parser.add_argument("--sheared-cubic-cert", type=Path, default=base_dir / "cert_q7_k3_sheared_66_19.json")
    parser.add_argument("--sheared-iqbal-cert", type=Path, default=base_dir / "cert_q7_sheared_iqbal_76_67.json")
    parser.add_argument("--sheared-k4-cert", type=Path, default=base_dir / "cert_q7_k4_sheared_13_3.json")
    parser.add_argument("--sheared-k5-cert", type=Path, default=base_dir / "cert_q7_k5_sheared_85_16.json")
    parser.add_argument("--sheared-k6-cert", type=Path, default=base_dir / "cert_q7_k6_sheared_151_24.json")
    parser.add_argument("--sheared-k8-cert", type=Path, default=base_dir / "cert_q7_k8_sheared_33_4.json")
    parser.add_argument("--matus-witness", type=Path, default=base_dir / "witness_q7_matus_closed.json")
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()

    src_path = Path(__file__).resolve()
    src = src_path.read_text(encoding="utf-8")
    nodes = enforce_zero_float_src(src, str(src_path))
    sha = hashlib.sha256(src.encode("utf-8")).hexdigest()
    print(f"[0/9] Zero-float AST self-audit PASSED ({nodes} AST nodes, SHA-256: {sha})")

    r1, r2, r3 = verify_theorem_3_1_small_n_and_inductive_jump()
    print(f"[1/9] Theorem 3.1 (Exhaustive n=1,2,3 E_2/E_3 & True-Section Inductive Jump R_1={r1}, R_2={r2}, R_3={r3}) PASSED")

    verify_theorem_3_2_hash_free_11_4()
    print("[2/9] Theorem 3.2 (Single-Copy Hash-Free 4 H_quad <= 11 P_4 + 13 A_4 => log_2 b_2* <= 11/4) PASSED")

    cert_k2 = json.loads(args.cert.read_text(encoding="utf-8"))
    rhs_k2 = verify_q7_energy_shannon_cert(cert_k2, target_k=2, scale_den=12, claimed_bound=F(8, 3))
    require(rhs_k2 == F(8, 3), "k=2 bound != 8/3")
    print(f"[3/9] Theorem 3.4 (19-Row Scale-12 Pure-Shannon Q7 => log_2 b_2* <= {rhs_k2}) PASSED")

    cert_k3 = json.loads(args.cubic_cert.read_text(encoding="utf-8"))
    rhs_k3 = verify_q7_energy_shannon_cert(cert_k3, target_k=3, scale_den=6, claimed_bound=F(11, 3))
    require(rhs_k3 == F(11, 3), "k=3 bound != 11/3")
    print(f"[4/9] Theorem 3.5 (17-Row, 26-Equality Scale-6 Pure-Shannon Q7 on Cubic E_3 => log_2 b_3* <= {rhs_k3}) PASSED")

    cert_k3_sheared = json.loads(args.sheared_cubic_cert.read_text(encoding="utf-8"))
    rhs_k3_sh = verify_sheared_q7_cubic_cert(cert_k3_sheared, scale_den=19, claimed_bound=F(66, 19))
    require(rhs_k3_sh == F(66, 19), "sheared k=3 bound != 66/19")
    print(f"[5/9] Corollary 3.6(ii) (Sheared (Z/4Z)^5 Scale-19 Pure-Shannon Q7 => 57 H(X,Y) - 38 H(Y-X) <= 66n & log_2 b_3* <= {rhs_k3_sh}) PASSED")

    cert_iqbal = json.loads(args.sheared_iqbal_cert.read_text(encoding="utf-8"))
    rhs_iq = verify_sheared_q7_linear_cert(cert_iqbal, coeff_uv=67, coeff_v=46, scale_den=1, claimed_bound=F(76, 1))
    require(rhs_iq == F(76, 1), "sheared Iqbal bound != 76")
    rhs_52_15 = F(4 * rhs_k2 + rhs_iq, 25)
    require(
        F(4 * 2 + 67, 25) == F(3, 1)
        and F(4 * 1 + 46, 25) == F(2, 1)
        and rhs_52_15 == F(52, 15)
        and rhs_52_15 - F(66, 19) == F(-2, 285),
        "52/15 convex combination identity failed",
    )
    cert_k4_sh = json.loads(args.sheared_k4_cert.read_text(encoding="utf-8"))
    cert_k5_sh = json.loads(args.sheared_k5_cert.read_text(encoding="utf-8"))
    cert_k6_sh = json.loads(args.sheared_k6_cert.read_text(encoding="utf-8"))
    cert_k8_sh = json.loads(args.sheared_k8_cert.read_text(encoding="utf-8"))
    b_k4 = verify_sheared_q7_linear_cert(cert_k4_sh, 4, 3, 3, F(13, 3))
    b_k5 = verify_sheared_q7_linear_cert(cert_k5_sh, 5, 4, 16, F(85, 16))
    b_k6 = verify_sheared_q7_linear_cert(cert_k6_sh, 6, 5, 24, F(151, 24))
    b_k8 = verify_sheared_q7_linear_cert(cert_k8_sh, 8, 7, 8, F(33, 4))
    require((b_k4, b_k5, b_k6, b_k8) == (F(13, 3), F(85, 16), F(151, 24), F(33, 4)), "All-k sheared bounds mismatch")
    print(
        f"[6/9] Corollary 3.6(iii)-(iv) (52/15 = (4*(8/3)+76)/25 via scale-1 Iqbal cert & All-k sheared Q7: "
        f"k=4:{b_k4}, k=5:{b_k5}, k=6:{b_k6}, k>=8:k+1/4 via {b_k8}) PASSED"
    )

    d2_v, d3_v = verify_all_k_beckner_and_delsarte_fano()
    print(f"[7/9] Theorems 4.3, 5.1 & 5.3 (All-k Beckner k=3 Uniqueness, k=4->5 Phase Transition, D_2={d2_v}, D_3>={d3_v}, 0/16384 Fano, Shor+RLT Collapse) PASSED")

    witness_matus = json.loads(args.matus_witness.read_text(encoding="utf-8"))
    w_scale, w_nf, w_pairs, n_quads = verify_q7_matus_scale3_witness(witness_matus, cert_k2)
    print(
        f"[8/9] Theorem 5.5 (Scale-{w_scale} Closed-Lattice Q7 Witness at 8/3: {w_nf} flats, "
        f"{w_pairs} pairwise submodularities/monotonicities, {n_quads} ordered 4-tuples Ingleton >= 0) PASSED"
    )

    if args.selftest:
        print("[9/9] Running 16-mutant adversarial negative-control selftest...")
        run_selftest(cert_k2, cert_k3, cert_k3_sheared, cert_iqbal, cert_k8_sh, witness_matus)
    print("ALL PARITY-SECTION ENERGY ZERO-FLOAT CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
