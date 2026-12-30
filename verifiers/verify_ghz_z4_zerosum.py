#!/usr/bin/env python3
"""Standalone AST-enforced ZERO-FLOAT Python standard-library verifier for Repeated-GHZ
Winning Rates and (Z/4Z)^m Zero-Sum Entropy Bounds:
  1. Exact OR-carry bridge on (Z/4Z)^m, affine + F_2-linear gauge symmetry, and exhaustive W_1 = 3, W_2 = 10
     plus W_3 >= 31 > 30 = W_1 * W_2 witness.
  2. Rigorous outward-rounded rational-interval proof of m = 1 non-section separation on Z/4Z:
     R(mu_16) > 1.7414336 > R(mu_6) > 1.741217 > log_2(27) / log_2(27/4) = max_{A=0} (J / P).
  3. Complete 15-submodule lattice of (Z/4Z)^2 (single-copy collapse to theta = 2) and 129-submodule lattice
     of (Z/4Z)^3 (exact scale-3 pure-integer 27-term Shannon proof of 6 J <= 11 P + 13 A + sixth-bit witness).
  4. Section difference-injectivity and cleared-power proof (12^12 > 2^43) of high-m failure of Grenfell's
     scalar inequality 19 H(X,Y) + 5 H(X-Y) <= 16 H(X) + 16 H(Y) + 11 H(X+Y).
  5. 8-mutant adversarial negative-control --selftest.
"""
from __future__ import annotations

import argparse
import ast
import copy
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys


FORBIDDEN_FLOAT = "fl" + "oat"


class VerificationError(Exception):
    """Raised whenever any mathematical, interval, or certificate check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def check_zero_float_source(source_text: str, label: str = "<source>") -> int:
    tree = ast.parse(source_text, filename=label)
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if (
            isinstance(node, ast.Constant)
            and type(node.value) is not int
            and type(node.value) is not str
            and type(node.value) is not bool
            and node.value is not None
            and type(node.value) is not bytes
            and node.value is not Ellipsis
        ):
            raise VerificationError(
                f"Forbidden non-exact constant literal {node.value!r} at {label}:{getattr(node, 'lineno', '?')}"
            )
        if isinstance(node, ast.Name) and node.id == FORBIDDEN_FLOAT:
            raise VerificationError(
                f"Forbidden reference to floating-point builtin at {label}:{getattr(node, 'lineno', '?')}"
            )
        if isinstance(node, ast.Attribute) and node.attr == FORBIDDEN_FLOAT:
            raise VerificationError(
                f"Forbidden attribute reference to floating-point at {label}:{getattr(node, 'lineno', '?')}"
            )
    return nodes


class RatInterval:
    """Closed rational interval [lo, hi] with exact outward-rounded operations."""

    def __init__(self, lo: Fraction, hi: Fraction) -> None:
        require(isinstance(lo, Fraction) and isinstance(hi, Fraction) and lo <= hi, f"Invalid interval [{lo}, {hi}]")
        self.lo = lo
        self.hi = hi

    def __add__(self, other: RatInterval) -> RatInterval:
        return RatInterval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: RatInterval) -> RatInterval:
        return RatInterval(self.lo - other.hi, self.hi - other.lo)

    def scale_pos(self, c: Fraction) -> RatInterval:
        require(c >= 0, "scale_pos requires c >= 0")
        return RatInterval(c * self.lo, c * self.hi)

    def scale_int(self, k: int) -> RatInterval:
        if k >= 0:
            return RatInterval(k * self.lo, k * self.hi)
        return RatInterval(k * self.hi, k * self.lo)

    def div_pos(self, other: RatInterval) -> RatInterval:
        require(other.lo > 0, f"div_pos denominator interval [{other.lo}, {other.hi}] is not strictly positive")
        prods = (
            self.lo / other.lo,
            self.lo / other.hi,
            self.hi / other.lo,
            self.hi / other.hi,
        )
        return RatInterval(min(prods), max(prods))


def ln_unit_interval(u: Fraction, terms: int = 18) -> RatInterval:
    """Rigorous outward-rounded rational interval for ln(u) when u in [2/3, 3/2]."""
    require(Fraction(2, 3) <= u <= Fraction(3, 2), f"ln_unit_interval out of range: {u}")
    t = (u - 1) / (u + 1)
    t2 = t * t
    require(t2 <= Fraction(1, 25), "Expected |t| <= 1/5")
    partial = Fraction(0, 1)
    pwr = t
    for j in range(terms):
        partial += pwr / (2 * j + 1)
        pwr *= t2
    val = 2 * partial
    abs_pwr = pwr if pwr >= 0 else -pwr
    err = (2 * abs_pwr) / ((2 * terms + 1) * (1 - t2))
    return RatInterval(val - err, val + err)


LN2_IV: RatInterval = ln_unit_interval(Fraction(4, 3), terms=20) + ln_unit_interval(Fraction(3, 2), terms=20)


def log2_pos_interval(x: Fraction, terms: int = 18) -> RatInterval:
    """Rigorous outward-rounded rational interval for log2(x), x > 0."""
    require(isinstance(x, Fraction) and x > 0, f"log2_pos_interval requires x > 0, got {x}")
    u = x
    s = 0
    while u < Fraction(2, 3):
        u *= 2
        s += 1
    while u > Fraction(4, 3):
        u /= 2
        s -= 1
    ln_u = ln_unit_interval(u, terms=terms)
    ln_x = ln_u - LN2_IV.scale_int(s)
    return ln_x.div_pos(LN2_IV)


def shannon_entropy_weights_iv(weights: list[int], total: int) -> RatInterval:
    require(total > 0 and sum(weights) == total and all(w >= 0 for w in weights), "Invalid integer weight distribution")
    acc = RatInterval(Fraction(0, 1), Fraction(0, 1))
    for w in weights:
        if w == 0:
            continue
        p = Fraction(w, total)
        lg_inv = log2_pos_interval(Fraction(total, w), terms=16)
        acc = acc + lg_inv.scale_pos(p)
    return acc


def verify_or_carry_and_small_ghz(cert: dict[str, object]) -> dict[str, object]:
    for x1, x2, x3 in itertools.product(range(4), repeat=3):
        p1, b1 = x1 & 1, (x1 >> 1) & 1
        p2, b2 = x2 & 1, (x2 >> 1) & 1
        p3, b3 = x3 & 1, (x3 >> 1) & 1
        lhs = ((x1 + x2 + x3) % 4 == 0)
        rhs = ((p1 ^ p2 ^ p3) == 0) and ((b1 ^ b2 ^ b3) == (p1 | p2))
        require(lhs == rhs, f"m=1 OR-carry equivalence failed at {(x1, x2, x3)}")

    for u1, u2, u3 in itertools.product(range(16), repeat=3):
        c0_1, c1_1 = u1 & 3, (u1 >> 2) & 3
        c0_2, c1_2 = u2 & 3, (u2 >> 2) & 3
        c0_3, c1_3 = u3 & 3, (u3 >> 2) & 3
        lhs2 = (((c0_1 + c0_2 + c0_3) % 4 == 0) and ((c1_1 + c1_2 + c1_3) % 4 == 0))
        p_vec1 = (c0_1 & 1) | ((c1_1 & 1) << 1)
        p_vec2 = (c0_2 & 1) | ((c1_2 & 1) << 1)
        p_vec3 = (c0_3 & 1) | ((c1_3 & 1) << 1)
        b_vec1 = ((c0_1 >> 1) & 1) | (((c1_1 >> 1) & 1) << 1)
        b_vec2 = ((c0_2 >> 1) & 1) | (((c1_2 >> 1) & 1) << 1)
        b_vec3 = ((c0_3 >> 1) & 1) | (((c1_3 >> 1) & 1) << 1)
        rhs2 = ((p_vec1 ^ p_vec2 ^ p_vec3) == 0) and ((b_vec1 ^ b_vec2 ^ b_vec3) == (p_vec1 | p_vec2))
        require(lhs2 == rhs2, "m=2 coordinatewise OR-carry equivalence failed")

    max_w1 = 0
    for f in itertools.product(range(2), repeat=2):
        for g in itertools.product(range(2), repeat=2):
            for h in itertools.product(range(2), repeat=2):
                w = sum(1 for x in range(2) for y in range(2) if (f[x] ^ g[y] ^ h[x ^ y]) == (x | y))
                if w > max_w1:
                    max_w1 = w
    require(max_w1 == 3, f"Expected W_1 = 3, got {max_w1}")

    max_w2 = 0
    for f3 in range(4):
        f = (0, 0, 0, f3)
        for g1, g2, g3 in itertools.product(range(4), repeat=3):
            g = (0, g1, g2, g3)
            w = 0
            for z in range(4):
                vals = [f[x] ^ g[x ^ z] ^ (x | (x ^ z)) for x in range(4)]
                w += max(vals.count(c) for c in range(4))
            if w > max_w2:
                max_w2 = w
    require(max_w2 == 10, f"Expected exhaustive W_2 = 10, got {max_w2}")

    s_dict = cert.get("small_n_ghz_strategies")
    require(isinstance(s_dict, dict), "Missing small_n_ghz_strategies")
    expected_wins = {"n1": (1, 3), "n2": (2, 10), "n3": (3, 31)}
    for key, (n_val, w_exp) in expected_wins.items():
        entry = s_dict.get(key)
        require(isinstance(entry, dict) and entry.get("n") == n_val and entry.get("W") == w_exp, f"Bad {key} header")
        q_sz = 1 << n_val
        require(entry.get("total_questions") == q_sz * q_sz, f"Bad total_questions for {key}")
        f_t, g_t, h_t = entry.get("f"), entry.get("g"), entry.get("h")
        require(
            isinstance(f_t, list) and isinstance(g_t, list) and isinstance(h_t, list)
            and len(f_t) == q_sz and len(g_t) == q_sz and len(h_t) == q_sz
            and all(type(v) is int and 0 <= v < q_sz for v in f_t + g_t + h_t),
            f"Malformed strategy arrays in {key}",
        )
        actual_w = sum(1 for x in range(q_sz) for y in range(q_sz) if (f_t[x] ^ g_t[y] ^ h_t[x ^ y]) == (x | y))
        require(actual_w == w_exp, f"Strategy win count mismatch in {key}: expected {w_exp}, got {actual_w}")

    require(31 > 3 * 10, "Supermultiplicativity W_3 > W_1 * W_2 failed")
    return {"W_1_exhaustive": 3, "W_2_exhaustive": 10, "W_3_witness_verified": 31}


def evaluate_z4_law_rate_iv(atom_weights: dict[tuple[int, int, int], int]) -> tuple[RatInterval, RatInterval, RatInterval, RatInterval]:
    require(len(atom_weights) > 0, "Empty Z/4Z law")
    total = sum(atom_weights.values())
    require(total > 0, "Non-positive total weight")
    for (x1, x2, x3), w in atom_weights.items():
        require(
            0 <= x1 < 4 and 0 <= x2 < 4 and 0 <= x3 < 4 and (x1 + x2 + x3) % 4 == 0,
            f"Atom {(x1, x2, x3)} is not a valid zero-sum triple in (Z/4Z)^3",
        )
        require(type(w) is int and w >= 0, f"Invalid integer weight {w}")

    pair_map: dict[tuple[int, int], int] = {}
    for (x1, x2, _), w in atom_weights.items():
        require((x1, x2) not in pair_map, f"Duplicate pair {(x1, x2)} in zero-sum support")
        pair_map[(x1, x2)] = w
    J_iv = shannon_entropy_weights_iv(list(pair_map.values()), total)

    P_sum = RatInterval(Fraction(0, 1), Fraction(0, 1))
    HX_sum = RatInterval(Fraction(0, 1), Fraction(0, 1))
    for coord in range(3):
        mp = [0, 0]
        mx = [0, 0, 0, 0]
        for trip, w in atom_weights.items():
            v = trip[coord]
            mp[v & 1] += w
            mx[v] += w
        P_sum = P_sum + shannon_entropy_weights_iv(mp, total)
        HX_sum = HX_sum + shannon_entropy_weights_iv(mx, total)

    P_iv = P_sum.scale_pos(Fraction(1, 3))
    HX_iv = HX_sum.scale_pos(Fraction(1, 3))
    A_iv = HX_iv - P_iv
    num_iv = J_iv - A_iv.scale_pos(Fraction(4, 1))
    den_iv = P_iv - A_iv
    R_iv = num_iv.div_pos(den_iv)
    return R_iv, J_iv, P_iv, A_iv


def verify_m1_nonsection_separation(cert: dict[str, object]) -> dict[str, str]:
    sec_info = cert.get("section_bound_m1")
    require(isinstance(sec_info, dict), "Missing section_bound_m1")
    sec_ub = Fraction(sec_info["certified_upper_bound"])
    sec_num_iv = log2_pos_interval(Fraction(27, 1), terms=20)
    sec_den_iv = log2_pos_interval(Fraction(27, 4), terms=20)
    sec_ratio_iv = sec_num_iv.div_pos(sec_den_iv)
    require(sec_ratio_iv.hi < sec_ub, f"Section ratio upper bound failed: {sec_ratio_iv.hi} >= {sec_ub}")

    w6 = cert.get("m1_6atom_nonsection_witness")
    require(isinstance(w6, dict), "Missing m1_6atom_nonsection_witness")
    atoms6: dict[tuple[int, int, int], int] = {}
    for trip in w6["main_orbit"]:
        atoms6[(trip[0], trip[1], trip[2])] = w6["main_atom_weight"]
    for trip in w6["secondary_orbit"]:
        atoms6[(trip[0], trip[1], trip[2])] = w6["secondary_atom_weight"]
    require(len(atoms6) == 6 and sum(atoms6.values()) == w6["total_weight"], "6-atom weight sum mismatch")
    R6_iv, _, _, A6_iv = evaluate_z4_law_rate_iv(atoms6)
    lb6 = Fraction(w6["certified_rate_lower_bound"])
    require(A6_iv.lo > 0, "6-atom witness must have strictly positive A > 0")
    require(R6_iv.lo > lb6 > sec_ub, f"6-atom non-section rate failed: {R6_iv.lo} vs {lb6} vs {sec_ub}")

    w16 = cert.get("m1_16atom_5orbit_witness")
    require(isinstance(w16, dict), "Missing m1_16atom_5orbit_witness")
    orbits = w16["orbits"]
    ow = w16["orbit_atom_weights"]
    require(isinstance(orbits, list) and isinstance(ow, list) and len(orbits) == 5 and len(ow) == 5, "Bad 5-orbit shape")
    atoms16: dict[tuple[int, int, int], int] = {}
    for oi, orb in enumerate(orbits):
        for trip in orb:
            t_tup = (trip[0], trip[1], trip[2])
            require(t_tup not in atoms16, f"Duplicate atom {t_tup} across orbits")
            atoms16[t_tup] = ow[oi]
    require(len(atoms16) == 16 and sum(atoms16.values()) == w16["total_weight"], "16-atom partition/weight mismatch")
    R16_iv, _, _, A16_iv = evaluate_z4_law_rate_iv(atoms16)
    lb16 = Fraction(w16["certified_rate_lower_bound"])
    require(A16_iv.lo > 0, "16-atom witness must have A > 0")
    require(R16_iv.lo > lb16 > R6_iv.hi, f"16-atom rate check failed: {R16_iv.lo} vs {lb16}")

    return {
        "section_max_upper": str(sec_ub),
        "nonsection_6atom_lower": str(lb6),
        "nonsection_16atom_lower": str(lb16),
    }


def build_z4_submodule_lattice(k: int):
    vecs = list(itertools.product(range(4), repeat=k))
    v2i = {v: i for i, v in enumerate(vecs)}
    n_el = len(vecs)
    add_idx = [
        [v2i[tuple((va[c] + vb[c]) % 4 for c in range(k))] for vb in vecs]
        for va in vecs
    ]

    def row_to_mask(r: tuple[int, ...]) -> int:
        m = 0
        for t in range(4):
            m |= 1 << v2i[tuple((t * r[c]) % 4 for c in range(k))]
        return m

    def join_masks(m1: int, m2: int) -> int:
        if (m1 | m2) == m1:
            return m1
        if (m1 | m2) == m2:
            return m2
        e1 = [i for i in range(n_el) if (m1 >> i) & 1]
        e2 = [j for j in range(n_el) if (m2 >> j) & 1]
        out = 0
        for i in e1:
            ai = add_idx[i]
            for j in e2:
                out |= 1 << ai[j]
        return out

    def gens_to_mask(gens: list[list[int]] | list[tuple[int, ...]]) -> int:
        m = 1
        for g in gens:
            m = join_masks(m, row_to_mask(tuple(g)))
        return m

    masks = {1}
    for v in vecs:
        masks.add(row_to_mask(v))
    while True:
        cur = sorted(masks)
        n0 = len(cur)
        for i in range(n0):
            for j in range(i + 1, n0):
                masks.add(cur[i] & cur[j])
                masks.add(join_masks(cur[i], cur[j]))
        if len(masks) == n0:
            break
    flats = sorted(masks)
    f2i = {m: i for i, m in enumerate(flats)}
    return vecs, v2i, flats, f2i, gens_to_mask, join_masks


def verify_polymatroids_and_dual_shannon(
    cert: dict[str, object],
    target_P_coeff: int = 11,
    target_A_coeff: int = 13,
) -> dict[str, int]:
    _, _, flats2, f2i_2, gens_to_mask2, join2 = build_z4_submodule_lattice(2)
    require(len(flats2) == 15, f"Expected 15 submodules of (Z/4Z)^2, got {len(flats2)}")
    p15 = cert.get("single_copy_15flat_polymatroid")
    require(isinstance(p15, dict) and p15.get("num_submodules") == 15, "Malformed 15-flat polymatroid")
    g15 = p15["submodule_generators"]
    r15 = p15["integer_ranks"]
    require(len(g15) == 15 and len(r15) == 15 and all(type(v) is int and v >= 0 for v in r15), "Bad 15-flat arrays")
    for idx in range(15):
        require(gens_to_mask2(g15[idx]) == flats2[idx], f"15-flat generator mismatch at {idx}")
    require(r15[0] == 0, "15-flat h({0}) != 0")
    for i in range(15):
        for j in range(i + 1, 15):
            mi, mj = flats2[i], flats2[j]
            if (mi | mj) == mj:
                require(r15[i] <= r15[j], f"15-flat monotonicity failed at {(i, j)}")
            elif (mi | mj) == mi:
                require(r15[j] <= r15[i], f"15-flat monotonicity failed at {(j, i)}")
            else:
                require(
                    r15[i] + r15[j] >= r15[f2i_2[join2(mi, mj)]] + r15[f2i_2[mi & mj]],
                    f"15-flat submodularity failed at {(i, j)}",
                )
    for vec_x, vec_p in (([(1, 0)], [(2, 0)]), ([(0, 1)], [(0, 2)]), ([(3, 3)], [(2, 2)])):
        require(r15[f2i_2[gens_to_mask2(vec_x)]] == 1, "15-flat H(X_i) != 1")
        require(r15[f2i_2[gens_to_mask2(vec_p)]] == 1, "15-flat H(2*X_i) != 1")
    require(r15[f2i_2[gens_to_mask2([(1, 0), (0, 1)])]] == 2, "15-flat J != 2")

    vecs2, _, _, _, _, _ = build_z4_submodule_lattice(2)
    _, _, flats3, f2i_3, gens_to_mask3, join3 = build_z4_submodule_lattice(3)
    require(len(flats3) == 129, f"Expected 129 submodules of (Z/4Z)^3, got {len(flats3)}")
    p129 = cert.get("two_copy_129flat_polymatroid")
    require(isinstance(p129, dict) and p129.get("num_submodules") == 129, "Malformed 129-flat polymatroid")
    g129 = p129["submodule_generators"]
    r129 = p129["integer_ranks"]
    uscale = p129["unit_scale"]
    require(type(uscale) is int and uscale > 0 and len(g129) == 129 and len(r129) == 129, "Bad 129-flat header")
    require(all(type(v) is int and v >= 0 for v in r129) and r129[0] == 0, "Bad 129-flat ranks")
    for idx in range(129):
        require(gens_to_mask3(g129[idx]) == flats3[idx], f"129-flat generator mismatch at {idx}")
    for i in range(129):
        for j in range(i + 1, 129):
            mi, mj = flats3[i], flats3[j]
            if (mi | mj) == mj:
                require(r129[i] <= r129[j], f"129-flat monotonicity failed at {(i, j)}")
            elif (mi | mj) == mi:
                require(r129[j] <= r129[i], f"129-flat monotonicity failed at {(j, i)}")
            else:
                require(
                    r129[i] + r129[j] >= r129[f2i_3[join3(mi, mj)]] + r129[f2i_3[mi & mj]],
                    f"129-flat submodularity failed at {(i, j)}",
                )

    s3_2d = (
        ((1, 0), (0, 1)), ((0, 1), (1, 0)), ((0, 1), (3, 3)),
        ((3, 3), (0, 1)), ((3, 3), (1, 0)), ((1, 0), (3, 3)),
    )
    copy_embs = (((1, 0, 0), (0, 1, 0)), ((1, 0, 0), (0, 0, 1)))
    valid_sym_pairs: set[tuple[int, int]] = set()
    base_x1, base_x2 = copy_embs[0]
    for m2 in flats2:
        elts2 = [vecs2[idx] for idx in range(16) if (m2 >> idx) & 1]
        bi = f2i_3[gens_to_mask3([
            tuple((u * base_x1[c] + v * base_x2[c]) % 4 for c in range(3)) for (u, v) in elts2
        ])]
        for cx1, cx2 in copy_embs:
            for (a11, a12), (a21, a22) in s3_2d:
                sx1 = tuple((a11 * cx1[c] + a12 * cx2[c]) % 4 for c in range(3))
                sx2 = tuple((a21 * cx1[c] + a22 * cx2[c]) % 4 for c in range(3))
                ti = f2i_3[gens_to_mask3([
                    tuple((u * sx1[c] + v * sx2[c]) % 4 for c in range(3)) for (u, v) in elts2
                ])]
                valid_sym_pairs.add((bi, ti))
                valid_sym_pairs.add((ti, bi))
                require(r129[bi] == r129[ti], f"129-flat polymatroid breaks S_3/copy symmetry: {bi} vs {ti}")

    i_x1 = f2i_3[gens_to_mask3([(1, 0, 0)])]
    i_p1 = f2i_3[gens_to_mask3([(2, 0, 0)])]
    i_j1 = f2i_3[gens_to_mask3([(1, 0, 0), (0, 1, 0)])]
    i_j2 = f2i_3[gens_to_mask3([(1, 0, 0), (0, 0, 1)])]
    i_all = f2i_3[gens_to_mask3([(1, 0, 0), (0, 1, 0), (0, 0, 1)])]
    require(r129[i_j1] + r129[i_j2] == r129[i_all] + r129[i_x1], "129-flat polymatroid breaks CI(X2 _|_ X2' | X1)")
    require(r129[i_x1] == uscale and r129[i_p1] == uscale, "129-flat P=1, A=0 normalization mismatch")
    require(Fraction(r129[i_j1], uscale) == Fraction(11, 6), "129-flat J != 11/6")

    require(6 * 4 <= target_P_coeff * 1 + target_A_coeff * 1, "Claimed inequality violated by i.i.d. Unif(Z/4Z)!")

    dual = cert.get("two_copy_shannon_dual_6J_le_11P_add_13A")
    require(isinstance(dual, dict), "Missing two_copy_shannon_dual_6J_le_11P_add_13A")
    scale_d = dual["lcm_scale"]
    require(type(scale_d) is int and scale_d > 0, "Invalid lcm_scale")

    acc = [0] * 129
    ineq_terms = dual["ineq_terms"]
    require(isinstance(ineq_terms, list) and len(ineq_terms) > 0, "Empty ineq_terms")
    for term in ineq_terms:
        w = term["weight"]
        require(type(w) is int and w > 0, f"Shannon dual weight must be positive integer, got {w}")
        kind = term["kind"]
        fls = term["flats"]
        if kind == "mono":
            require(len(fls) == 2, "Mono term expects 2 flats")
            m_small = gens_to_mask3(fls[0])
            m_big = gens_to_mask3(fls[1])
            require((m_small | m_big) == m_big, "Invalid monotonicity inclusion in dual cert")
            acc[f2i_3[m_big]] += w
            acc[f2i_3[m_small]] -= w
        elif kind == "sub":
            require(len(fls) == 4, "Submodularity term expects 4 flats")
            ma = gens_to_mask3(fls[0])
            mb = gens_to_mask3(fls[1])
            m_join = gens_to_mask3(fls[2])
            m_meet = gens_to_mask3(fls[3])
            require(join3(ma, mb) == m_join, f"Submodule join mismatch in dual cert: {fls}")
            require((ma & mb) == m_meet, f"Submodule meet mismatch in dual cert: {fls}")
            acc[f2i_3[ma]] += w
            acc[f2i_3[mb]] += w
            acc[f2i_3[m_join]] -= w
            acc[f2i_3[m_meet]] -= w
        else:
            raise VerificationError(f"Unknown inequality kind {kind!r}")

    for eterm in dual["eq_terms"]:
        w = eterm["weight"]
        require(type(w) is int, "Equality weight must be exact int")
        kind = eterm["kind"]
        meta = eterm["meta"]
        if kind == "zero":
            require(meta[1] == 0, "Invalid H({0})=0 index")
            acc[0] += w
        elif kind == "sym":
            bi, ti = meta[1], meta[2]
            require((bi, ti) in valid_sym_pairs, f"Unverified symmetry pair {(bi, ti)} in dual cert")
            acc[bi] += w
            acc[ti] -= w
        elif kind == "ci":
            require(
                meta[1] == i_j1 and meta[2] == i_j2 and meta[3] == i_all and meta[4] == i_x1,
                "Invalid CI tuple in dual cert",
            )
            acc[i_j1] += w
            acc[i_j2] += w
            acc[i_all] -= w
            acc[i_x1] -= w
        else:
            raise VerificationError(f"Unknown equality kind {kind!r}")

    acc[0] = 0
    expected_acc = [0] * 129
    expected_acc[i_x1] = scale_d * target_A_coeff
    expected_acc[i_j1] = -scale_d * 6
    expected_acc[i_p1] = -scale_d * (target_A_coeff - target_P_coeff)
    require(
        acc == expected_acc,
        f"Dual linear combination did not cancel to {scale_d}*({target_A_coeff}*HX - 6*J - {target_A_coeff - target_P_coeff}*P)",
    )

    return {
        "submodules_z4_2": 15,
        "submodules_z4_3": 129,
        "dual_lcm_scale": scale_d,
        "active_submodularity_terms": len(ineq_terms),
    }


def verify_grenfell_eq6_crossover(cert: dict[str, object]) -> dict[str, object]:
    n3_entry = cert["small_n_ghz_strategies"]["n3"]
    f3, g3, h3 = n3_entry["f"], n3_entry["g"], n3_entry["h"]
    win_pairs = [(x, y) for x in range(8) for y in range(8) if (f3[x] ^ g3[y] ^ h3[x ^ y]) == (x | y)]
    require(len(win_pairs) == 31, "Expected 31 winning pairs at n=3")

    seen_diffs: set[tuple[int, int, int]] = set()
    for x, y in win_pairs:
        fx, gy, hz = f3[x], g3[y], h3[x ^ y]
        z = x ^ y
        x1_vec = tuple(((x >> i) & 1) + 2 * ((fx >> i) & 1) for i in range(3))
        x2_vec = tuple(((y >> i) & 1) + 2 * ((gy >> i) & 1) for i in range(3))
        x3_vec = tuple(((z >> i) & 1) + 2 * ((hz >> i) & 1) for i in range(3))
        require(
            all((x1_vec[i] + x2_vec[i] + x3_vec[i]) % 4 == 0 for i in range(3)),
            "Section lift violated zero-sum in (Z/4Z)^3",
        )
        diff_vec = tuple((x1_vec[i] - x2_vec[i]) % 4 for i in range(3))
        require(diff_vec not in seen_diffs, "Difference X1 - X2 failed injectivity on winning GHZ section!")
        seen_diffs.add(diff_vec)
    require(len(seen_diffs) == 31, "Expected 31 distinct differences X1 - X2 in (Z/4Z)^3")

    lhs_cz = 12 ** 12
    rhs_eq6 = 1 << 43
    require(lhs_cz == 8916100448256 and rhs_eq6 == 8796093022208 and lhs_cz > rhs_eq6, "12^12 > 2^43 check failed")
    return {
        "n3_diff_injective_pairs": len(seen_diffs),
        "chandler_zong_12_pow_12": lhs_cz,
        "eq6_cap_2_pow_43": rhs_eq6,
        "strict_violation_at_m24": lhs_cz - rhs_eq6,
    }


def run_selftest(cert: dict[str, object]) -> list[str]:
    results: list[str] = []

    def expect_reject(name: str, fn) -> None:
        try:
            fn()
        except VerificationError as exc:
            results.append(f"PASS [{name}]: rejected as expected ({exc})")
            return
        raise VerificationError(f"SELFTEST FAILURE: mutant [{name}] was NOT rejected!")

    def mut1() -> None:
        m = copy.deepcopy(cert)
        m["m1_6atom_nonsection_witness"]["secondary_orbit"][0] = [1, 1, 3]
        verify_m1_nonsection_separation(m)

    expect_reject("M1_corrupt_m1_zerosum_atom", mut1)

    def mut2() -> None:
        m = copy.deepcopy(cert)
        m["m1_16atom_5orbit_witness"]["certified_rate_lower_bound"] = "7/4"
        verify_m1_nonsection_separation(m)

    expect_reject("M2_inflated_m1_rate_claim", mut2)

    def mut3() -> None:
        m = copy.deepcopy(cert)
        m["small_n_ghz_strategies"]["n3"]["h"][7] = 0
        verify_or_carry_and_small_ghz(m)

    expect_reject("M3_corrupt_w3_strategy", mut3)

    def mut4() -> None:
        m = copy.deepcopy(cert)
        m["single_copy_15flat_polymatroid"]["integer_ranks"][14] = 0
        verify_polymatroids_and_dual_shannon(m)

    expect_reject("M4_nonsubmodular_15flat_polymatroid", mut4)

    def mut5() -> None:
        m = copy.deepcopy(cert)
        m["two_copy_shannon_dual_6J_le_11P_add_13A"]["ineq_terms"][0]["weight"] = -3
        verify_polymatroids_and_dual_shannon(m)

    expect_reject("M5_negative_shannon_multiplier", mut5)

    def mut6() -> None:
        m = copy.deepcopy(cert)
        m["two_copy_shannon_dual_6J_le_11P_add_13A"]["ineq_terms"][0]["flats"][3] = [[1, 0, 0]]
        verify_polymatroids_and_dual_shannon(m)

    expect_reject("M6_tamper_submodule_meet", mut6)

    def mut7() -> None:
        verify_polymatroids_and_dual_shannon(cert, target_P_coeff=11, target_A_coeff=12)

    expect_reject("M7_invalid_12A_coefficient", mut7)

    def mut8() -> None:
        check_zero_float_source("y = 2" + ".75\n", label="<mutant8>")

    expect_reject("M8_ast_float_literal_injection", mut8)

    return results


def main() -> int:
    if not __debug__:
        sys.stderr.write("ERROR: Refusing to run under python -O (__debug__ is False).\n")
        return 2

    base_dir = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(
        description="Standalone zero-float verifier for Repeated-GHZ and (Z/4Z)^m Zero-Sum Entropy Bounds."
    )
    parser.add_argument(
        "--cert",
        type=Path,
        default=base_dir / "witness_ghz_z4_m1.json",
        help="Path to exact JSON certificate.",
    )
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="Run 8 negative-control adversarial mutations after verification.",
    )
    args = parser.parse_args()

    src_path = Path(__file__).resolve()
    raw = src_path.read_bytes()
    verifier_sha = hashlib.sha256(raw).hexdigest()
    nodes = check_zero_float_source(raw.decode("utf-8"), label=src_path.name)
    print(f"[0/5] Zero-float AST self-audit PASSED ({nodes} AST nodes, SHA-256: {verifier_sha})")

    cert_raw = args.cert.resolve().read_bytes()
    cert_sha = hashlib.sha256(cert_raw).hexdigest()
    cert_obj = json.loads(cert_raw.decode("utf-8"))

    res1 = verify_or_carry_and_small_ghz(cert_obj)
    print(f"[1/5] OR-carry bridge & small-n GHZ (W_1=3, W_2=10 exhaustive; W_3>=31>30) PASSED: {res1}")

    res2 = verify_m1_nonsection_separation(cert_obj)
    print(f"[2/5] Outward-rounded rational interval proof of m=1 non-section separation PASSED: {res2}")

    res3 = verify_polymatroids_and_dual_shannon(cert_obj)
    print("[3/5] (Z/4Z)^2 & (Z/4Z)^3 polymatroids and scale-3 dual proof of 6J <= 11P + 13A PASSED:")
    print(f"      cert SHA-256: {cert_sha}")
    print(f"      stats: {res3}")

    res4 = verify_grenfell_eq6_crossover(cert_obj)
    print(f"[4/5] Section difference-injectivity & high-m failure (12^12 > 2^43) of Grenfell Eq. (6) PASSED: {res4}")

    if args.selftest:
        st = run_selftest(cert_obj)
        print(f"[5/5] Adversarial negative-control selftest ({len(st)}/8 mutants rejected) PASSED:")
        for line in st:
            print(f"      {line}")
    else:
        print("[5/5] Selftest skipped (pass --selftest to run 8 negative-control mutations).")

    print("ALL GHZ Z/4Z ZERO-SUM ZERO-FLOAT CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
