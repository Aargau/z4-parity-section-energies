import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Repeated-GHZ Winning Rates and `(ℤ/4ℤ)^m` Zero-Sum Entropy Bounds

Machine-checked Lean 4 formalization of the structural theorems for Frontier B2
(analyzing Grenfell's December 28, 2026 `(ℤ/4ℤ)^m` zero-sum entropy framework
`hexagon:2612.10449v1`):

1. **Exact `(ℤ/4ℤ)^m` OR-Carry Equivalence (`z4Encode_decode`,
   `z4_zero_sum_iff_parity_xor_and_carry_or`, `z4_vec_zero_sum_iff_ghz_winning`):**
   Every `x : ZMod 4` decomposes uniquely as `z4Encode p b = p + 2 * b` (`p, b : Bool`), and
   `z4Encode p₁ b₁ + z4Encode p₂ b₂ + z4Encode p₃ b₃ = 0` holds iff
   `xor (xor p₁ p₂) p₃ = false` and `xor (xor b₁ b₂) b₃ = (p₁ || p₂)`.
2. **Repeated-GHZ Affine + `𝔽₂`-Linear Gauge Symmetry & Small-`n` Witnesses
   (`ghz_linear_gauge_invariance`, `ghz_w1_eq_3_and_upper`, `ghz_w2_ge_10_and_w3_ge_31`):**
   Invariance of every winning question pair `(x, y)` under arbitrary affine shifts and `𝔽₂`-linear
   endomorphisms `L`, exhaustive proof of `W₁ = 3`, and certified strategies achieving `W₂ ≥ 10`
   and `W₃ ≥ 31 > 30 = W₁ * W₂`.
3. **Single-Copy `(ℤ/4ℤ)²` Subgroup Polymatroid Collapse to `θ = 2`
   (`z4_single_copy_polymatroid_collapses_to_two`):**
   Explicit normalized, monotone, submodular, `S₃`-invariant integer polymatroid `z4Rank15` on
   `AddSubgroup (ZMod 4 × ZMod 4)` achieving `J = 2, P = 1, A = 0`.
4. **Sharp Two-Copy `(ℤ/4ℤ)^m` Subgroup Entropy Bound `6 * J ≤ 11 * P + 13 * A`
   (`z4_two_copy_six_J_le_eleven_P_add_thirteen_A`,
   `z4_uniform_attains_six_J_eq_eleven_P_add_thirteen_A`):**
   Scale-3 pure-integer 27-term submodularity proof over `AddSubgroup (ZMod 4 × ZMod 4 × ZMod 4)`
   proving `6 * J + 2 * P ≤ 13 * HX` (`6 * J ≤ 11 * P + 13 * A`) from a single conditional copy
   `(X₁, X₂')` over `X₁`, with exact equality `6 * 4 = 11 * 1 + 13 * 1` on i.i.d. `Unif(ℤ/4ℤ)`.
5. **Section Difference-Injectivity & High-Dimension Failure of Grenfell's Inequality `(6)`
   (`z4_section_diff_injective`, `grenfell_eq6_high_m_failure`):**
   Formalizes Grenfell Proposition 9 (`(x, y) ↦ X₁(x) - X₂(y)` is injective on the winning set
   of any GHZ strategy in `(Fin m → ZMod 4)`) and proves via `2^43 < 12^12` that
   `19 * H(X, Y) + 5 * H(X - Y) ≤ 16 * H(X) + 16 * H(Y) + 11 * H(X + Y)` fails on `(ℤ/4ℤ)^m`
   at any dimension `m` admitting a winning set of size `W` with `2^(43 * m) < W^24` (in
   particular `m = 24, W ≥ 12^12`).
6. **All-`k` Babenko-Beckner GHZ Hölder Tangency (`k = 3` Uniqueness) & Gaussian-vs-Cube Phase
   Transition (`beckner_ghz_holder_unique_k3`, `beckner_gaussian_vs_cube_phase_transition`):**
   Zero-calculus integer proofs across all `k ≥ 1` that `(k + 1) * (3 * (k + 1)) ^ k ≤ 4 * (4 * k) ^ k`
   holds with equality iff `k = 3` (explaining why Grenfell's December 29, 2026 cubic energy `E₃`,
   `hexagon:2612.11464v1`, is the unique `L^k` difference-energy test whose Babenko-Beckner floor
   does not strictly exceed `ρ = √3 / 2`), and that the discrete-Gaussian base exceeds the flat
   Boolean cube `E_k({0, 1}) = 2^k + 2` for `k ∈ {2, 3, 4}` (`(2^k + 2)^2 * (k + 1)^(k + 1) < 2^(2k + 4) * k^k`)
   before reversing strictly for every `k ≥ 5`.
7. **Sheared Parity-Section Difference Injectivity & Scale-19 `66/19` `Q7` Telescoping
   (`z4_sheared_section_diff_injective`, `sheared_q7_cubic_66_19_telescoping`):**
   Proves for every `n : ℕ` and every full parity section `S_f` (`ghzSectionX1 f`) that Grenfell's
   sheared difference map `(x, y) ↦ 2 * X₁(x) - Y₁(y)` is injective on `(Fin n → Bool)²`, and
   verifies the `60`-flat, `24`-submodularity, `29`-equality scale-`19` pure-Shannon telescoping
   identity `57 * H(U, V) - 38 * H(V) ≤ 39 * H(U) + 27 * H(U + V)` (`3 * H(U, V) - 2 * H(V) ≤ (66 / 19) * n`)
   alongside the exact rational comparisons `66 / 19 - 80 / 23 = -2 / 437 < 0`,
   `66 / 19 - 150361211623757 / 43229550853458 = -3712664523155 / 821361466215702 < 0`,
   and GHZ Hölder rate exponent `((66 / 19) - 4) / 3 = -10 / 57`.

Zero `sorry`, zero `native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Dec2026Bounds.GhzZ4ZeroSum

/-! ## Section 1: `(ℤ/4ℤ)^m` OR-Carry Decomposition and Zero-Sum Equivalence -/

/-- Canonical `2`-adic encoding `(p, b) ↦ p + 2b` from `Bool × Bool` into `ZMod 4`. -/
def z4Encode (p b : Bool) : ZMod 4 :=
  (if p then (1 : ZMod 4) else 0) + 2 * (if b then (1 : ZMod 4) else 0)

/-- Mod-`2` parity bit (`false` on `(0, 2)`, `true` on `(1, 3)`). -/
def z4Parity (x : ZMod 4) : Bool :=
  decide (x = 1 ∨ x = 3)

/-- `2`-adic carry bit (`false` on `(0, 1)`, `true` on `(2, 3)`). -/
def z4CarryBit (x : ZMod 4) : Bool :=
  decide (x = 2 ∨ x = 3)

/-- `z4Encode` and `(z4Parity, z4CarryBit)` form an explicit bijection `Bool × Bool ≃ ZMod 4`. -/
theorem z4Encode_decode (x : ZMod 4) :
    z4Encode (z4Parity x) (z4CarryBit x) = x ∧
    (∀ p b : Bool, z4Parity (z4Encode p b) = p ∧ z4CarryBit (z4Encode p b) = b) := by
  refine ⟨?_, ?_⟩
  · revert x; decide
  · decide

/-- Exact scalar OR-carry equivalence on `ZMod 4`:
`X₁ + X₂ + X₃ = 0` iff parities XOR to `false` and carry bits XOR to `p₁ || p₂`. -/
theorem z4_zero_sum_iff_parity_xor_and_carry_or (p₁ b₁ p₂ b₂ p₃ b₃ : Bool) :
    z4Encode p₁ b₁ + z4Encode p₂ b₂ + z4Encode p₃ b₃ = 0 ↔
      (xor (xor p₁ p₂) p₃ = false ∧ xor (xor b₁ b₂) b₃ = (p₁ || p₂)) := by
  revert p₁ b₁ p₂ b₂ p₃ b₃
  decide

/-- Coordinatewise lift of the OR-carry characterization to `(Fin m → ZMod 4)` for all `m : ℕ`. -/
theorem z4_vec_zero_sum_iff_ghz_winning {m : ℕ} (p₁ b₁ p₂ b₂ p₃ b₃ : Fin m → Bool) :
    (∀ i : Fin m, z4Encode (p₁ i) (b₁ i) + z4Encode (p₂ i) (b₂ i) + z4Encode (p₃ i) (b₃ i) = 0) ↔
      (∀ i : Fin m,
        xor (xor (p₁ i) (p₂ i)) (p₃ i) = false ∧
        xor (xor (b₁ i) (b₂ i)) (b₃ i) = (p₁ i || p₂ i)) := by
  constructor
  · intro h i
    exact (z4_zero_sum_iff_parity_xor_and_carry_or _ _ _ _ _ _).mp (h i)
  · intro h i
    exact (z4_zero_sum_iff_parity_xor_and_carry_or _ _ _ _ _ _).mpr (h i)

/-! ## Section 2: Repeated-GHZ Affine + `𝔽₂`-Linear Gauge Symmetry and Small-`n` Witnesses -/

/-- Winning predicate for the `n`-fold parallel-repeated binary OR-GHZ game on `Fin n → Bool`. -/
def ghzWins {n : ℕ} (f g h : (Fin n → Bool) → (Fin n → Bool)) (x y : Fin n → Bool) : Prop :=
  ∀ i : Fin n, xor (xor (f x i) (g y i)) (h (fun j => xor (x j) (y j)) i) = (x i || y i)

private lemma bool_xor_gauge_cancel (a b c c₁ c₂ lx ly : Bool) :
    xor (xor (xor (xor a c₁) lx) (xor (xor b c₂) ly))
      (xor (xor (xor c c₁) c₂) (xor lx ly)) = xor (xor a b) c := by
  revert a b c c₁ c₂ lx ly
  decide

/-- Affine + `𝔽₂`-linear gauge invariance of `n`-fold repeated GHZ for all `n : ℕ`. -/
theorem ghz_linear_gauge_invariance {n : ℕ}
    (f g h : (Fin n → Bool) → (Fin n → Bool))
    (c₁ c₂ : Fin n → Bool)
    (L : (Fin n → Bool) → (Fin n → Bool))
    (hL : ∀ x y : Fin n → Bool, ∀ i : Fin n,
      L (fun j => xor (x j) (y j)) i = xor (L x i) (L y i))
    (x y : Fin n → Bool) :
    ghzWins
      (fun u i => xor (xor (f u i) (c₁ i)) (L u i))
      (fun v i => xor (xor (g v i) (c₂ i)) (L v i))
      (fun w i => xor (xor (xor (h w i) (c₁ i)) (c₂ i)) (L w i))
      x y ↔ ghzWins f g h x y := by
  unfold ghzWins
  constructor
  · intro hwin i
    have hi := hwin i
    dsimp only at hi
    rw [hL x y i, bool_xor_gauge_cancel] at hi
    exact hi
  · intro hwin i
    dsimp only
    rw [hL x y i, bool_xor_gauge_cancel]
    exact hwin i

/-- Computable list-based winning pair count for `n`-fold GHZ strategies on `Fin (2^n)`. -/
def ghzBitWinCount (n : ℕ) (f g h : Fin (2 ^ n) → Fin (2 ^ n)) : ℕ :=
  (List.finRange (2 ^ n)).foldl (fun acc x =>
    (List.finRange (2 ^ n)).foldl (fun acc2 y =>
      if ((f x).val ^^^ (g y).val ^^^
          (h ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩).val) ==
          (x.val ||| y.val) then
        acc2 + 1
      else acc2) acc) 0

private def f1Witness (x : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩
private def g1Witness (x : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩
private def h1Witness (x : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | _ => ⟨1, by decide⟩

/-- Exhaustive proof that `W₁ = 3` (`3 / 4` winning pairs) for `1`-fold GHZ. -/
theorem ghz_w1_eq_3_and_upper :
    (∃ f g h : Fin 2 → Fin 2, ghzBitWinCount 1 f g h = 3) ∧
    (∀ f g h : Fin 2 → Fin 2, ghzBitWinCount 1 f g h ≤ 3) := by
  refine ⟨⟨f1Witness, g1Witness, h1Witness, by decide⟩, ?_⟩
  intro f g h
  have hf : ghzBitWinCount 1 f g h =
      ghzBitWinCount 1
        (fun x => if x.val == 0 then f 0 else f 1)
        (fun y => if y.val == 0 then g 0 else g 1)
        (fun z => if z.val == 0 then h 0 else h 1) := by
    unfold ghzBitWinCount
    have hx0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hx1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    simp [List.finRange_succ, hx0, hx1]
  have hbound : ∀ f0 f1 g0 g1 h0 h1 : Fin 2,
      ghzBitWinCount 1
        (fun x => if x.val == 0 then f0 else f1)
        (fun y => if y.val == 0 then g0 else g1)
        (fun z => if z.val == 0 then h0 else h1) ≤ 3 := by
    decide
  rw [hf]
  exact hbound (f 0) (f 1) (g 0) (g 1) (h 0) (h 1)

private def f2Witness (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩
private def g2Witness (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨0, by decide⟩
  | _ => ⟨1, by decide⟩
private def h2Witness (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | _ => ⟨3, by decide⟩

private def f3Witness (x : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨0, by decide⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨0, by decide⟩
  | 6 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩
private def g3Witness (x : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨0, by decide⟩
  | 6 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩
private def h3Witness (x : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨7, by decide⟩
  | 2 => ⟨7, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨4, by decide⟩
  | 5 => ⟨5, by decide⟩
  | 6 => ⟨6, by decide⟩
  | _ => ⟨7, by decide⟩

/-- Kernel-verified `2`-fold (`W₂ ≥ 10`) and `3`-fold (`W₃ ≥ 31 > 30 = W₁ * W₂`) GHZ witnesses. -/
theorem ghz_w2_ge_10_and_w3_ge_31 :
    ghzBitWinCount 2 f2Witness g2Witness h2Witness = 10 ∧
    ghzBitWinCount 3 f3Witness g3Witness h3Witness = 31 ∧
    3 * 10 < 31 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## Section 3: Single-Copy `(ℤ/4ℤ)²` Subgroup Polymatroid Collapse to `θ = 2` -/

abbrev V2 := ZMod 4 × ZMod 4

/-- `ℤ/4ℤ`-cyclic generator homomorphism `c ↦ c • g` on `V2 = ZMod 4 × ZMod 4`. -/
def linComb1 (g : V2) : ZMod 4 →+ V2 where
  toFun c := c • g
  map_zero' := by simp
  map_add' a b := add_smul a b g

/-- Cyclic subgroup of `ZMod 4 × ZMod 4` generated by `g`. -/
def z4Line2 (g : V2) : AddSubgroup V2 :=
  (linComb1 g).range

private lemma zero_smul_v2 (g : V2) : (0 : ZMod 4) • g = 0 := zero_smul _ _
private lemma one_smul_v2 (g : V2) : (1 : ZMod 4) • g = g := one_smul _ _
private lemma two_smul_v2 (g : V2) : (2 : ZMod 4) • g = g + g := by revert g; decide
private lemma three_smul_v2 (g : V2) : (3 : ZMod 4) • g = -g := by revert g; decide
private lemma neg_three_smul_v2 (g : V2) : -((3 : ZMod 4) • g) = g := by revert g; decide

private lemma zmod4_smul_mem_v2 (K : AddSubgroup V2) {g : V2} (hg : g ∈ K) (c : ZMod 4) :
    c • g ∈ K := by
  fin_cases c
  · change (0 : ZMod 4) • g ∈ K; rw [zero_smul_v2]; exact K.zero_mem
  · change (1 : ZMod 4) • g ∈ K; rw [one_smul_v2]; exact hg
  · change (2 : ZMod 4) • g ∈ K; rw [two_smul_v2]; exact K.add_mem hg hg
  · change (3 : ZMod 4) • g ∈ K; rw [three_smul_v2]; exact K.neg_mem hg

/-- Explicit integer polymatroid rank on the 15-subgroup lattice `AddSubgroup (ZMod 4 × ZMod 4)`:
`0` on `⊥`, `1` on nontrivial subgroups of `⟨(1, 0)⟩`, `⟨(0, 1)⟩`, or `⟨(3, 3)⟩`, and `2` elsewhere. -/
noncomputable def z4Rank15 (K : AddSubgroup V2) : ℕ :=
  by
    classical
    exact
      if K = ⊥ then 0
      else if K ≤ z4Line2 (1, 0) ∨ K ≤ z4Line2 (0, 1) ∨ K ≤ z4Line2 (3, 3) then 1
      else 2

private lemma z4Line2_chain {g : V2} {A B : AddSubgroup V2}
    (hA : A ≤ z4Line2 g) (hB : B ≤ z4Line2 g) :
    A ≤ B ∨ B ≤ A := by
  classical
  by_cases hA1 : g ∈ A
  · right
    intro x hxB
    rcases hB hxB with ⟨c, rfl⟩
    exact zmod4_smul_mem_v2 A hA1 c
  · by_cases hB1 : g ∈ B
    · left
      intro x hxA
      rcases hA hxA with ⟨c, rfl⟩
      exact zmod4_smul_mem_v2 B hB1 c
    · have hsub2 : ∀ K : AddSubgroup V2, K ≤ z4Line2 g → g ∉ K →
          ∀ x ∈ K, x = 0 ∨ x = (2 : ZMod 4) • g := by
        intro K hK hgNot x hxK
        rcases hK hxK with ⟨c, rfl⟩
        change c • g = 0 ∨ c • g = (2 : ZMod 4) • g
        fin_cases c
        · left; exact zero_smul_v2 g
        · exfalso
          have h1 : (1 : ZMod 4) • g ∈ K := hxK
          rw [one_smul_v2] at h1
          exact hgNot h1
        · right; rfl
        · exfalso
          have h3 : (3 : ZMod 4) • g ∈ K := hxK
          have hneg : -((3 : ZMod 4) • g) ∈ K := K.neg_mem h3
          rw [neg_three_smul_v2] at hneg
          exact hgNot hneg
      by_cases hA2 : (2 : ZMod 4) • g ∈ A
      · right
        intro x hxB
        rcases hsub2 B hB hB1 x hxB with rfl | rfl
        · exact A.zero_mem
        · exact hA2
      · left
        intro x hxA
        rcases hsub2 A hA hA1 x hxA with rfl | h2eq
        · exact B.zero_mem
        · exact (hA2 (h2eq ▸ hxA)).elim

private lemma z4Line2_disjoint_pairs :
    z4Line2 (1, 0) ⊓ z4Line2 (0, 1) = ⊥ ∧
    z4Line2 (1, 0) ⊓ z4Line2 (3, 3) = ⊥ ∧
    z4Line2 (0, 1) ⊓ z4Line2 (3, 3) = ⊥ := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩
    change c1 • _ = x at h1
    change c2 • _ = x at h2
    rw [AddSubgroup.mem_bot]
    revert x c1 c2 h1 h2
    decide

private lemma z4Rank15_bot : z4Rank15 ⊥ = 0 := by
  unfold z4Rank15; simp

private lemma z4Rank15_le_two (K : AddSubgroup V2) : z4Rank15 K ≤ 2 := by
  unfold z4Rank15; split_ifs <;> omega

private lemma z4Rank15_mono (A B : AddSubgroup V2) (hAB : A ≤ B) :
    z4Rank15 A ≤ z4Rank15 B := by
  classical
  by_cases hA0 : A = ⊥
  · rw [hA0, z4Rank15_bot]; exact Nat.zero_le _
  · have hB0 : B ≠ ⊥ := fun h => hA0 (le_bot_iff.mp (hAB.trans (le_bot_iff.mpr h)))
    by_cases hB1 : B ≤ z4Line2 (1, 0) ∨ B ≤ z4Line2 (0, 1) ∨ B ≤ z4Line2 (3, 3)
    · have hA1 : A ≤ z4Line2 (1, 0) ∨ A ≤ z4Line2 (0, 1) ∨ A ≤ z4Line2 (3, 3) := by
        rcases hB1 with h1 | h2 | h3
        · exact Or.inl (hAB.trans h1)
        · exact Or.inr (Or.inl (hAB.trans h2))
        · exact Or.inr (Or.inr (hAB.trans h3))
      have hrA : z4Rank15 A = 1 := by unfold z4Rank15; simp [hA0, hA1]
      have hrB : z4Rank15 B = 1 := by unfold z4Rank15; simp [hB0, hB1]
      omega
    · have hrB : z4Rank15 B = 2 := by unfold z4Rank15; simp [hB0, hB1]
      have hrA := z4Rank15_le_two A
      omega

/--
**Theorem B2-IIIa (`z4_single_copy_polymatroid_collapses_to_two`):**
On `AddSubgroup (ZMod 4 × ZMod 4)`, `z4Rank15` is a normalized (`z4Rank15 ⊥ = 0`), monotone,
submodular integer polymatroid assigning `1` to all single-variable and parity subgroups
`⟨Xᵢ⟩, ⟨2 Xᵢ⟩` (`P = 1, A = 1 - 1 = 0`) and `2` to `⊤ = ⟨X₁, X₂⟩` (`J = 2`), proving that
single-copy `(ℤ/4ℤ)`-subgroup Shannon LPs collapse to `J / P = 2`.
-/
theorem z4_single_copy_polymatroid_collapses_to_two :
    z4Rank15 ⊥ = 0 ∧
    (∀ A B : AddSubgroup V2, A ≤ B → z4Rank15 A ≤ z4Rank15 B) ∧
    (∀ A B : AddSubgroup V2, z4Rank15 (A ⊔ B) + z4Rank15 (A ⊓ B) ≤ z4Rank15 A + z4Rank15 B) ∧
    z4Rank15 (z4Line2 (1, 0)) = 1 ∧
    z4Rank15 (z4Line2 (2, 0)) = 1 ∧
    z4Rank15 (z4Line2 (0, 1)) = 1 ∧
    z4Rank15 (z4Line2 (0, 2)) = 1 ∧
    z4Rank15 (z4Line2 (3, 3)) = 1 ∧
    z4Rank15 (z4Line2 (2, 2)) = 1 ∧
    z4Rank15 ⊤ = 2 := by
  classical
  refine ⟨z4Rank15_bot, z4Rank15_mono, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Submodularity on AddSubgroup V2
    intro A B
    by_cases hAB : A ≤ B
    · rw [sup_eq_right.mpr hAB, inf_eq_left.mpr hAB]; omega
    · by_cases hBA : B ≤ A
      · rw [sup_eq_left.mpr hBA, inf_eq_right.mpr hBA]
      · have hA_ne : A ≠ ⊥ := fun h => hAB (h ▸ bot_le)
        have hB_ne : B ≠ ⊥ := fun h => hBA (h ▸ bot_le)
        have hsup_le2 := z4Rank15_le_two (A ⊔ B)
        have hinf_A := z4Rank15_mono (A ⊓ B) A inf_le_left
        have hinf_B := z4Rank15_mono (A ⊓ B) B inf_le_right
        by_cases hA1 : A ≤ z4Line2 (1, 0) ∨ A ≤ z4Line2 (0, 1) ∨ A ≤ z4Line2 (3, 3)
        · have hrA : z4Rank15 A = 1 := by unfold z4Rank15; simp [hA_ne, hA1]
          by_cases hB1 : B ≤ z4Line2 (1, 0) ∨ B ≤ z4Line2 (0, 1) ∨ B ≤ z4Line2 (3, 3)
          · have hrB : z4Rank15 B = 1 := by unfold z4Rank15; simp [hB_ne, hB1]
            have ⟨hd12, hd13, hd23⟩ := z4Line2_disjoint_pairs
            have hbot : A ⊓ B = ⊥ := by
              rcases hA1 with hA_1 | hA_2 | hA_3 <;> rcases hB1 with hB_1 | hB_2 | hB_3
              · cases z4Line2_chain hA_1 hB_1 with
                | inl h => exact (hAB h).elim
                | inr h => exact (hBA h).elim
              · exact le_bot_iff.mp ((inf_le_inf hA_1 hB_2).trans (le_of_eq hd12))
              · exact le_bot_iff.mp ((inf_le_inf hA_1 hB_3).trans (le_of_eq hd13))
              · exact le_bot_iff.mp ((inf_le_inf hA_2 hB_1).trans (by rw [inf_comm]; exact le_of_eq hd12))
              · cases z4Line2_chain hA_2 hB_2 with
                | inl h => exact (hAB h).elim
                | inr h => exact (hBA h).elim
              · exact le_bot_iff.mp ((inf_le_inf hA_2 hB_3).trans (le_of_eq hd23))
              · exact le_bot_iff.mp ((inf_le_inf hA_3 hB_1).trans (by rw [inf_comm]; exact le_of_eq hd13))
              · exact le_bot_iff.mp ((inf_le_inf hA_3 hB_2).trans (by rw [inf_comm]; exact le_of_eq hd23))
              · cases z4Line2_chain hA_3 hB_3 with
                | inl h => exact (hAB h).elim
                | inr h => exact (hBA h).elim
            have hr_inf : z4Rank15 (A ⊓ B) = 0 := by rw [hbot, z4Rank15_bot]
            omega
          · have hrB : z4Rank15 B = 2 := by unfold z4Rank15; simp [hB_ne, hB1]
            omega
        · have hrA : z4Rank15 A = 2 := by unfold z4Rank15; simp [hA_ne, hA1]
          by_cases hB1 : B ≤ z4Line2 (1, 0) ∨ B ≤ z4Line2 (0, 1) ∨ B ≤ z4Line2 (3, 3)
          · have hrB : z4Rank15 B = 1 := by unfold z4Rank15; simp [hB_ne, hB1]
            omega
          · have hrB : z4Rank15 B = 2 := by unfold z4Rank15; simp [hB_ne, hB1]
            omega
  · have hne : z4Line2 (1, 0) ≠ ⊥ := by
      intro h; have hm : ((1 : ZMod 4), (0 : ZMod 4)) ∈ z4Line2 (1, 0) := ⟨1, by decide⟩
      rw [h, AddSubgroup.mem_bot] at hm; revert hm; decide
    unfold z4Rank15; simp [hne]
  · have hne : z4Line2 (2, 0) ≠ ⊥ := by
      intro h; have hm : ((2 : ZMod 4), (0 : ZMod 4)) ∈ z4Line2 (2, 0) := ⟨1, by decide⟩
      rw [h, AddSubgroup.mem_bot] at hm; revert hm; decide
    have hle : z4Line2 (2, 0) ≤ z4Line2 (1, 0) := by
      rintro _ ⟨c, rfl⟩; refine ⟨2 * c, ?_⟩; change (2 * c) • ((1 : ZMod 4), (0 : ZMod 4)) = c • (2, 0)
      revert c; decide
    unfold z4Rank15; simp [hne, hle]
  · have hne : z4Line2 (0, 1) ≠ ⊥ := by
      intro h; have hm : ((0 : ZMod 4), (1 : ZMod 4)) ∈ z4Line2 (0, 1) := ⟨1, by decide⟩
      rw [h, AddSubgroup.mem_bot] at hm; revert hm; decide
    unfold z4Rank15; simp [hne]
  · have hne : z4Line2 (0, 2) ≠ ⊥ := by
      intro h; have hm : ((0 : ZMod 4), (2 : ZMod 4)) ∈ z4Line2 (0, 2) := ⟨1, by decide⟩
      rw [h, AddSubgroup.mem_bot] at hm; revert hm; decide
    have hle : z4Line2 (0, 2) ≤ z4Line2 (0, 1) := by
      rintro _ ⟨c, rfl⟩; refine ⟨2 * c, ?_⟩; change (2 * c) • ((0 : ZMod 4), (1 : ZMod 4)) = c • (0, 2)
      revert c; decide
    unfold z4Rank15; simp [hne, hle]
  · have hne : z4Line2 (3, 3) ≠ ⊥ := by
      intro h; have hm : ((3 : ZMod 4), (3 : ZMod 4)) ∈ z4Line2 (3, 3) := ⟨1, by decide⟩
      rw [h, AddSubgroup.mem_bot] at hm; revert hm; decide
    unfold z4Rank15; simp [hne]
  · have hne : z4Line2 (2, 2) ≠ ⊥ := by
      intro h; have hm : ((2 : ZMod 4), (2 : ZMod 4)) ∈ z4Line2 (2, 2) := ⟨1, by decide⟩
      rw [h, AddSubgroup.mem_bot] at hm; revert hm; decide
    have hle : z4Line2 (2, 2) ≤ z4Line2 (3, 3) := by
      rintro _ ⟨c, rfl⟩; refine ⟨2 * c, ?_⟩; change (2 * c) • ((3 : ZMod 4), (3 : ZMod 4)) = c • (2, 2)
      revert c; decide
    unfold z4Rank15; simp [hne, hle]
  · have hne : (⊤ : AddSubgroup V2) ≠ ⊥ := by
      intro h; have hm : ((1 : ZMod 4), (0 : ZMod 4)) ∈ (⊤ : AddSubgroup V2) := trivial
      rw [h, AddSubgroup.mem_bot] at hm; revert hm; decide
    have hnot1 : ¬((⊤ : AddSubgroup V2) ≤ z4Line2 (1, 0)) := by
      intro h; rcases h (trivial : ((0 : ZMod 4), (1 : ZMod 4)) ∈ ⊤) with ⟨c, hc⟩
      change c • ((1 : ZMod 4), (0 : ZMod 4)) = (0, 1) at hc; revert c hc; decide
    have hnot2 : ¬((⊤ : AddSubgroup V2) ≤ z4Line2 (0, 1)) := by
      intro h; rcases h (trivial : ((1 : ZMod 4), (0 : ZMod 4)) ∈ ⊤) with ⟨c, hc⟩
      change c • ((0 : ZMod 4), (1 : ZMod 4)) = (1, 0) at hc; revert c hc; decide
    have hnot3 : ¬((⊤ : AddSubgroup V2) ≤ z4Line2 (3, 3)) := by
      intro h; rcases h (trivial : ((1 : ZMod 4), (0 : ZMod 4)) ∈ ⊤) with ⟨c, hc⟩
      change c • ((3 : ZMod 4), (3 : ZMod 4)) = (1, 0) at hc; revert c hc; decide
    unfold z4Rank15; simp [hne, hnot1, hnot2, hnot3]

/-! ## Section 4: Scale-3 Two-Copy `(ℤ/4ℤ)³` Subgroup Proof of `6 * J ≤ 11 * P + 13 * A` -/

abbrev V3 := ZMod 4 × ZMod 4 × ZMod 4

private lemma zero_smul_v3 (g : V3) : (0 : ZMod 4) • g = 0 := zero_smul _ _
private lemma one_smul_v3 (g : V3) : (1 : ZMod 4) • g = g := one_smul _ _
private lemma two_smul_v3 (g : V3) : (2 : ZMod 4) • g = g + g := by revert g; decide
private lemma three_smul_v3 (g : V3) : (3 : ZMod 4) • g = -g := by revert g; decide

/-- `ℤ/4ℤ`-linear combination homomorphism `(a, b, c) ↦ a • g₁ + b • g₂ + c • g₃` on `V3`. -/
def linComb3 (g₁ g₂ g₃ : V3) : V3 →+ V3 where
  toFun p := p.1 • g₁ + p.2.1 • g₂ + p.2.2 • g₃
  map_zero' := by simp
  map_add' p q := by
    change (p.1 + q.1) • g₁ + (p.2.1 + q.2.1) • g₂ + (p.2.2 + q.2.2) • g₃ = _
    simp only [add_smul]
    abel

/-- Subgroup of `V3 = (ZMod 4)³` generated by `(g₁, g₂, g₃)`. -/
def span3 (g₁ g₂ g₃ : V3) : AddSubgroup V3 :=
  (linComb3 g₁ g₂ g₃).range

private lemma zmod4_smul_mem_subgroup (K : AddSubgroup V3) {g : V3} (hg : g ∈ K) (c : ZMod 4) :
    c • g ∈ K := by
  fin_cases c
  · change (0 : ZMod 4) • g ∈ K; rw [zero_smul_v3]; exact K.zero_mem
  · change (1 : ZMod 4) • g ∈ K; rw [one_smul_v3]; exact hg
  · change (2 : ZMod 4) • g ∈ K; rw [two_smul_v3]; exact K.add_mem hg hg
  · change (3 : ZMod 4) • g ∈ K; rw [three_smul_v3]; exact K.neg_mem hg

private lemma span3_le_of_gens_mem {g₁ g₂ g₃ : V3} {K : AddSubgroup V3}
    (h1 : g₁ ∈ K) (h2 : g₂ ∈ K) (h3 : g₃ ∈ K) :
    span3 g₁ g₂ g₃ ≤ K := by
  rintro _ ⟨⟨a, b, c⟩, rfl⟩
  change a • g₁ + b • g₂ + c • g₃ ∈ K
  exact K.add_mem
    (K.add_mem (zmod4_smul_mem_subgroup K h1 a) (zmod4_smul_mem_subgroup K h2 b))
    (zmod4_smul_mem_subgroup K h3 c)

private lemma span3_sup_eq {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : V3}
    (pa₁ pa₂ pa₃ pb₁ pb₂ pb₃ sc₁a sc₁b sc₂a sc₂b sc₃a sc₃b : V3)
    (ha1 : linComb3 c₁ c₂ c₃ pa₁ = a₁)
    (ha2 : linComb3 c₁ c₂ c₃ pa₂ = a₂)
    (ha3 : linComb3 c₁ c₂ c₃ pa₃ = a₃)
    (hb1 : linComb3 c₁ c₂ c₃ pb₁ = b₁)
    (hb2 : linComb3 c₁ c₂ c₃ pb₂ = b₂)
    (hb3 : linComb3 c₁ c₂ c₃ pb₃ = b₃)
    (hc1 : linComb3 a₁ a₂ a₃ sc₁a + linComb3 b₁ b₂ b₃ sc₁b = c₁)
    (hc2 : linComb3 a₁ a₂ a₃ sc₂a + linComb3 b₁ b₂ b₃ sc₂b = c₂)
    (hc3 : linComb3 a₁ a₂ a₃ sc₃a + linComb3 b₁ b₂ b₃ sc₃b = c₃) :
    span3 a₁ a₂ a₃ ⊔ span3 b₁ b₂ b₃ = span3 c₁ c₂ c₃ := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · exact span3_le_of_gens_mem ⟨pa₁, ha1⟩ ⟨pa₂, ha2⟩ ⟨pa₃, ha3⟩
  · exact span3_le_of_gens_mem ⟨pb₁, hb1⟩ ⟨pb₂, hb2⟩ ⟨pb₃, hb3⟩
  · refine span3_le_of_gens_mem ?_ ?_ ?_
    · rw [← hc1]; exact AddSubgroup.add_mem_sup ⟨sc₁a, rfl⟩ ⟨sc₁b, rfl⟩
    · rw [← hc2]; exact AddSubgroup.add_mem_sup ⟨sc₂a, rfl⟩ ⟨sc₂b, rfl⟩
    · rw [← hc3]; exact AddSubgroup.add_mem_sup ⟨sc₃a, rfl⟩ ⟨sc₃b, rfl⟩

private def dot3 (r x : V3) : ZMod 4 :=
  r.1 * x.1 + r.2.1 * x.2.1 + r.2.2 * x.2.2

private def dualCheck3 (r₁ r₂ r₃ x : V3) : Bool :=
  (dot3 r₁ x == 0) && (dot3 r₂ x == 0) && (dot3 r₃ x == 0)

private def zmod4List : List (ZMod 4) := [0, 1, 2, 3]

private def allV3List : List V3 :=
  zmod4List.flatMap (fun a =>
    zmod4List.flatMap (fun b =>
      zmod4List.map (fun c => (a, b, c))))

private lemma mem_allV3List (x : V3) : x ∈ allV3List := by
  revert x; decide

private def checkKerInfLeSpan2 (rA₁ rA₂ rA₃ rB₁ rB₂ rB₃ d₁ d₂ : V3) : Bool :=
  allV3List.all (fun x =>
    !(dualCheck3 rA₁ rA₂ rA₃ x && dualCheck3 rB₁ rB₂ rB₃ x) ||
    zmod4List.any (fun u => zmod4List.any (fun v => (u • d₁ + v • d₂) == x)))

private lemma dot3_add_right (r x y : V3) : dot3 r (x + y) = dot3 r x + dot3 r y := by
  unfold dot3
  change r.1 * (x.1 + y.1) + r.2.1 * (x.2.1 + y.2.1) + r.2.2 * (x.2.2 + y.2.2) = _
  ring

private lemma dot3_smul_right (r x : V3) (c : ZMod 4) : dot3 r (c • x) = c * dot3 r x := by
  unfold dot3
  change r.1 * (c * x.1) + r.2.1 * (c * x.2.1) + r.2.2 * (c * x.2.2) = _
  ring

private lemma dualCheck3_of_mem_span3 {g₁ g₂ g₃ r₁ r₂ r₃ : V3}
    (hg : dualCheck3 r₁ r₂ r₃ g₁ = true ∧ dualCheck3 r₁ r₂ r₃ g₂ = true ∧ dualCheck3 r₁ r₂ r₃ g₃ = true)
    {x : V3} (hx : x ∈ span3 g₁ g₂ g₃) :
    dualCheck3 r₁ r₂ r₃ x = true := by
  rcases hx with ⟨⟨a, b, c⟩, rfl⟩
  change dualCheck3 r₁ r₂ r₃ (a • g₁ + b • g₂ + c • g₃) = true
  unfold dualCheck3 at hg ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hg ⊢
  rcases hg with ⟨⟨⟨h11, h12⟩, h13⟩, ⟨⟨h21, h22⟩, h23⟩, ⟨⟨h31, h32⟩, h33⟩⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
  · rw [dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right, dot3_smul_right]
    simp [h11, h12, h13, h21, h22, h23, h31, h32, h33]

private lemma span3_inf_eq2 {a₁ a₂ a₃ b₁ b₂ b₃ d₁ d₂ : V3}
    (rA₁ rA₂ rA₃ rB₁ rB₂ rB₃ pdA₁ pdA₂ pdB₁ pdB₂ : V3)
    (hAnn : (dualCheck3 rA₁ rA₂ rA₃ a₁ && dualCheck3 rA₁ rA₂ rA₃ a₂ && dualCheck3 rA₁ rA₂ rA₃ a₃ &&
             dualCheck3 rB₁ rB₂ rB₃ b₁ && dualCheck3 rB₁ rB₂ rB₃ b₂ && dualCheck3 rB₁ rB₂ rB₃ b₃) = true)
    (hSub : (linComb3 a₁ a₂ a₃ pdA₁ == d₁ && linComb3 a₁ a₂ a₃ pdA₂ == d₂ &&
             linComb3 b₁ b₂ b₃ pdB₁ == d₁ && linComb3 b₁ b₂ b₃ pdB₂ == d₂) = true)
    (hKer : checkKerInfLeSpan2 rA₁ rA₂ rA₃ rB₁ rB₂ rB₃ d₁ d₂ = true) :
    span3 a₁ a₂ a₃ ⊓ span3 b₁ b₂ b₃ = span3 d₁ d₂ (0, 0, 0) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hAnn hSub
  rcases hAnn with ⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, hb1⟩, hb2⟩, hb3⟩
  rcases hSub with ⟨⟨⟨hda1, hda2⟩, hdb1⟩, hdb2⟩
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · intro x ⟨hxA, hxB⟩
    have hcA := dualCheck3_of_mem_span3 ⟨ha1, ha2, ha3⟩ hxA
    have hcB := dualCheck3_of_mem_span3 ⟨hb1, hb2, hb3⟩ hxB
    unfold checkKerInfLeSpan2 at hKer
    have hxAll := (List.all_eq_true.mp hKer) x (mem_allV3List x)
    simp only [hcA, hcB, Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hxAll
    rcases hxAll with ⟨u, _, v, _, huv⟩
    refine ⟨(u, v, 0), ?_⟩
    change u • d₁ + v • d₂ + (0 : ZMod 4) • ((0, 0, 0) : V3) = x
    rw [zero_smul, add_zero]
    exact huv
  · exact span3_le_of_gens_mem ⟨pdA₁, hda1⟩ ⟨pdA₂, hda2⟩ ⟨0, (linComb3 a₁ a₂ a₃).map_zero⟩
  · exact span3_le_of_gens_mem ⟨pdB₁, hdb1⟩ ⟨pdB₂, hdb2⟩ ⟨0, (linComb3 b₁ b₂ b₃).map_zero⟩

private def F0 : AddSubgroup V3 := span3 (0, 0, 0) (0, 0, 0) (0, 0, 0)
private def F1 : AddSubgroup V3 := span3 (0, 0, 2) (0, 0, 0) (0, 0, 0)
private def F2 : AddSubgroup V3 := span3 (0, 0, 1) (0, 0, 0) (0, 0, 0)
private def F3 : AddSubgroup V3 := span3 (0, 2, 0) (0, 0, 0) (0, 0, 0)
private def F4 : AddSubgroup V3 := span3 (0, 2, 2) (0, 0, 0) (0, 0, 0)
private def F8 : AddSubgroup V3 := span3 (0, 1, 0) (0, 0, 0) (0, 0, 0)
private def F9 : AddSubgroup V3 := span3 (0, 1, 3) (0, 0, 0) (0, 0, 0)
private def F12 : AddSubgroup V3 := span3 (0, 1, 1) (0, 0, 0) (0, 0, 0)
private def F14 : AddSubgroup V3 := span3 (0, 0, 1) (0, 1, 0) (0, 0, 0)
private def F15 : AddSubgroup V3 := span3 (2, 0, 0) (0, 0, 0) (0, 0, 0)
private def F16 : AddSubgroup V3 := span3 (2, 0, 2) (0, 0, 0) (0, 0, 0)
private def F19 : AddSubgroup V3 := span3 (0, 0, 1) (2, 0, 0) (0, 0, 0)
private def F20 : AddSubgroup V3 := span3 (2, 2, 0) (0, 0, 0) (0, 0, 0)
private def F23 : AddSubgroup V3 := span3 (2, 2, 2) (0, 0, 0) (0, 0, 0)
private def F32 : AddSubgroup V3 := span3 (0, 0, 1) (2, 2, 0) (0, 0, 0)
private def F35 : AddSubgroup V3 := span3 (0, 1, 0) (2, 0, 0) (0, 0, 0)
private def F42 : AddSubgroup V3 := span3 (0, 1, 0) (2, 0, 2) (0, 0, 0)
private def F54 : AddSubgroup V3 := span3 (1, 0, 0) (0, 0, 0) (0, 0, 0)
private def F57 : AddSubgroup V3 := span3 (0, 0, 2) (1, 0, 0) (0, 0, 0)
private def F58 : AddSubgroup V3 := span3 (1, 0, 1) (0, 0, 0) (0, 0, 0)
private def F60 : AddSubgroup V3 := span3 (0, 0, 1) (1, 0, 0) (0, 0, 0)
private def F73 : AddSubgroup V3 := span3 (0, 2, 2) (1, 0, 1) (0, 0, 0)
private def F88 : AddSubgroup V3 := span3 (1, 1, 0) (0, 0, 0) (0, 0, 0)
private def F90 : AddSubgroup V3 := span3 (0, 2, 2) (1, 1, 0) (0, 0, 0)
private def F91 : AddSubgroup V3 := span3 (0, 1, 0) (1, 0, 0) (0, 0, 0)
private def F92 : AddSubgroup V3 := span3 (0, 1, 3) (1, 0, 1) (0, 0, 0)
private def F95 : AddSubgroup V3 := span3 (1, 1, 3) (0, 0, 0) (0, 0, 0)
private def F96 : AddSubgroup V3 := span3 (0, 2, 0) (1, 1, 3) (0, 0, 0)
private def F97 : AddSubgroup V3 := span3 (0, 2, 2) (1, 1, 3) (0, 0, 0)
private def F99 : AddSubgroup V3 := span3 (0, 1, 0) (1, 0, 3) (0, 0, 0)
private def F100 : AddSubgroup V3 := span3 (0, 1, 3) (1, 0, 0) (0, 0, 0)
private def F101 : AddSubgroup V3 := span3 (0, 1, 2) (1, 0, 1) (0, 0, 0)
private def F102 : AddSubgroup V3 := span3 (1, 1, 2) (0, 0, 0) (0, 0, 0)
private def F106 : AddSubgroup V3 := span3 (0, 1, 1) (1, 0, 1) (0, 0, 0)
private def F109 : AddSubgroup V3 := span3 (0, 0, 2) (1, 1, 0) (0, 0, 0)
private def F112 : AddSubgroup V3 := span3 (0, 0, 2) (0, 1, 0) (1, 0, 0)
private def F114 : AddSubgroup V3 := span3 (1, 1, 1) (0, 0, 0) (0, 0, 0)
private def F119 : AddSubgroup V3 := span3 (0, 1, 1) (1, 0, 0) (0, 0, 0)
private def F120 : AddSubgroup V3 := span3 (0, 1, 0) (1, 0, 1) (0, 0, 0)
private def F124 : AddSubgroup V3 := span3 (0, 0, 2) (0, 1, 1) (1, 0, 0)
private def F125 : AddSubgroup V3 := span3 (0, 0, 2) (0, 1, 0) (1, 0, 1)
private def F126 : AddSubgroup V3 := span3 (0, 0, 1) (1, 1, 0) (0, 0, 0)
private def F127 : AddSubgroup V3 := span3 (0, 0, 1) (0, 2, 0) (1, 1, 0)
private def F128 : AddSubgroup V3 := span3 (0, 0, 1) (0, 1, 0) (1, 0, 0)

private lemma F0_eq_bot : F0 = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨a, b, c⟩, rfl⟩
  change a • (0 : V3) + b • (0 : V3) + c • (0 : V3) ∈ (⊥ : AddSubgroup V3)
  simp

private lemma sub_step_0 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (3 : ℝ) * (H F2 + H F8 - H F14 - H F0) := by
  have hjoin : F2 ⊔ F8 = F14 :=
    span3_sup_eq
      (1, 0, 0) (0, 0, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (1, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F2 ⊓ F8 = F0 :=
    span3_inf_eq2
      (0, 1, 0) (1, 0, 0) (0, 0, 0)
      (0, 0, 1) (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F2 F8
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_1 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F2 + H F23 - H F32 - H F0) := by
  have hjoin : F2 ⊔ F23 = F32 :=
    span3_sup_eq
      (1, 0, 0) (0, 0, 0) (0, 0, 0)
      (2, 1, 0) (0, 0, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (2, 0, 0) (1, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F2 ⊓ F23 = F0 :=
    span3_inf_eq2
      (0, 1, 0) (1, 0, 0) (0, 0, 0)
      (0, 0, 2) (0, 1, 1) (1, 0, 1)
      (0, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F2 F23
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_2 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (2 : ℝ) * (H F2 + H F88 - H F126 - H F0) := by
  have hjoin : F2 ⊔ F88 = F126 :=
    span3_sup_eq
      (1, 0, 0) (0, 0, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (1, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F2 ⊓ F88 = F0 :=
    span3_inf_eq2
      (0, 1, 0) (1, 0, 0) (0, 0, 0)
      (0, 0, 1) (1, 3, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F2 F88
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_3 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F2 + H F109 - H F126 - H F1) := by
  have hjoin : F2 ⊔ F109 = F126 :=
    span3_sup_eq
      (1, 0, 0) (0, 0, 0) (0, 0, 0)
      (2, 0, 0) (0, 1, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 1, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F2 ⊓ F109 = F1 :=
    span3_inf_eq2
      (0, 1, 0) (1, 0, 0) (0, 0, 0)
      (0, 0, 2) (1, 3, 0) (0, 0, 0)
      (2, 0, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F2 F109
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_4 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (2 : ℝ) * (H F4 + H F88 - H F90 - H F0) := by
  have hjoin : F4 ⊔ F88 = F90 :=
    span3_sup_eq
      (1, 0, 0) (0, 0, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (1, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F4 ⊓ F88 = F0 :=
    span3_inf_eq2
      (0, 0, 2) (0, 1, 1) (1, 0, 0)
      (0, 0, 1) (1, 3, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F4 F88
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_5 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (3 : ℝ) * (H F8 + H F58 - H F120 - H F0) := by
  have hjoin : F8 ⊔ F58 = F120 :=
    span3_sup_eq
      (1, 0, 0) (0, 0, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (1, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F8 ⊓ F58 = F0 :=
    span3_inf_eq2
      (0, 0, 1) (1, 0, 0) (0, 0, 0)
      (0, 1, 0) (1, 0, 3) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F8 F58
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_6 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F8 + H F101 - H F125 - H F3) := by
  have hjoin : F8 ⊔ F101 = F125 :=
    span3_sup_eq
      (0, 1, 0) (0, 0, 0) (0, 0, 0)
      (1, 1, 0) (0, 0, 1) (0, 0, 0)
      (3, 0, 0) (1, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 1, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F8 ⊓ F101 = F3 :=
    span3_inf_eq2
      (0, 0, 1) (1, 0, 0) (0, 0, 0)
      (1, 2, 3) (0, 0, 0) (0, 0, 0)
      (2, 0, 0) (0, 0, 0)
      (2, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F8 F101
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_7 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F9 + H F54 - H F100 - H F0) := by
  have hjoin : F9 ⊔ F54 = F100 :=
    span3_sup_eq
      (1, 0, 0) (0, 0, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (1, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F9 ⊓ F54 = F0 :=
    span3_inf_eq2
      (0, 1, 1) (1, 0, 0) (0, 0, 0)
      (0, 0, 1) (0, 1, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F9 F54
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_8 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F9 + H F119 - H F124 - H F4) := by
  have hjoin : F9 ⊔ F119 = F124 :=
    span3_sup_eq
      (1, 1, 0) (0, 0, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 1) (0, 0, 0)
      (3, 0, 0) (1, 0, 0)
      (0, 0, 0) (1, 0, 0)
      (0, 0, 0) (0, 1, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F9 ⊓ F119 = F4 :=
    span3_inf_eq2
      (0, 1, 1) (1, 0, 0) (0, 0, 0)
      (0, 1, 3) (0, 0, 0) (0, 0, 0)
      (2, 0, 0) (0, 0, 0)
      (2, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F9 F119
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_9 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F12 + H F73 - H F106 - H F4) := by
  have hjoin : F12 ⊔ F73 = F106 :=
    span3_sup_eq
      (1, 0, 0) (0, 0, 0) (0, 0, 0)
      (2, 0, 0) (0, 1, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 1, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F12 ⊓ F73 = F4 :=
    span3_inf_eq2
      (0, 1, 3) (1, 0, 0) (0, 0, 0)
      (0, 2, 0) (1, 1, 3) (0, 0, 0)
      (2, 0, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F12 F73
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_10 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (2 : ℝ) * (H F14 + H F92 - H F128 - H F9) := by
  have hjoin : F14 ⊔ F92 = F128 :=
    span3_sup_eq
      (1, 0, 0) (0, 1, 0) (0, 0, 0)
      (3, 1, 0) (1, 0, 1) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 0)
      (3, 0, 0) (0, 1, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F14 ⊓ F92 = F9 :=
    span3_inf_eq2
      (1, 0, 0) (0, 0, 0) (0, 0, 0)
      (1, 3, 3) (0, 0, 0) (0, 0, 0)
      (3, 1, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F14 F92
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_11 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F14 + H F119 - H F128 - H F12) := by
  have hjoin : F14 ⊔ F119 = F128 :=
    span3_sup_eq
      (1, 0, 0) (0, 1, 0) (0, 0, 0)
      (1, 1, 0) (0, 0, 1) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 0)
      (0, 0, 0) (0, 1, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F14 ⊓ F119 = F12 :=
    span3_inf_eq2
      (1, 0, 0) (0, 0, 0) (0, 0, 0)
      (0, 1, 3) (0, 0, 0) (0, 0, 0)
      (1, 1, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F14 F119
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_12 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F20 + H F58 - H F73 - H F0) := by
  have hjoin : F20 ⊔ F58 = F73 :=
    span3_sup_eq
      (1, 2, 0) (0, 0, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 0) (0, 0, 0)
      (1, 0, 0) (2, 0, 0)
      (0, 0, 0) (1, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F20 ⊓ F58 = F0 :=
    span3_inf_eq2
      (0, 0, 1) (0, 2, 0) (1, 1, 0)
      (0, 1, 0) (1, 0, 3) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F20 F58
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_13 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F32 + H F88 - H F126 - H F20) := by
  have hjoin : F32 ⊔ F88 = F126 :=
    span3_sup_eq
      (1, 0, 0) (0, 2, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (1, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F32 ⊓ F88 = F20 :=
    span3_inf_eq2
      (0, 2, 0) (1, 1, 0) (0, 0, 0)
      (0, 0, 1) (1, 3, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 0)
      (2, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F32 F88
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_14 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F42 + H F95 - H F99 - H F23) := by
  have hjoin : F42 ⊔ F95 = F99 :=
    span3_sup_eq
      (1, 0, 0) (0, 2, 0) (0, 0, 0)
      (1, 1, 0) (0, 0, 0) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (3, 0, 0) (1, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F42 ⊓ F95 = F23 :=
    span3_inf_eq2
      (0, 0, 2) (1, 0, 1) (0, 0, 0)
      (0, 1, 1) (1, 0, 1) (0, 0, 0)
      (2, 1, 0) (0, 0, 0)
      (2, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F42 F95
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_15 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (2 : ℝ) * (H F54 + H F114 - H F119 - H F0) := by
  have hjoin : F54 ⊔ F114 = F119 :=
    span3_sup_eq
      (0, 1, 0) (0, 0, 0) (0, 0, 0)
      (1, 1, 0) (0, 0, 0) (0, 0, 0)
      (3, 0, 0) (1, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F54 ⊓ F114 = F0 :=
    span3_inf_eq2
      (0, 0, 1) (0, 1, 0) (0, 0, 0)
      (0, 1, 3) (1, 0, 3) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F54 F114
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_16 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F57 + H F91 - H F112 - H F54) := by
  have hjoin : F57 ⊔ F91 = F112 :=
    span3_sup_eq
      (1, 0, 0) (0, 0, 1) (0, 0, 0)
      (0, 1, 0) (0, 0, 1) (0, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (1, 0, 0)
      (0, 1, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F57 ⊓ F91 = F54 :=
    span3_inf_eq2
      (0, 0, 2) (0, 1, 0) (0, 0, 0)
      (0, 0, 1) (0, 0, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F57 F91
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_17 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (2 : ℝ) * (H F58 + H F90 - H F92 - H F16) := by
  have hjoin : F58 ⊔ F90 = F92 :=
    span3_sup_eq
      (0, 1, 0) (0, 0, 0) (0, 0, 0)
      (2, 0, 0) (1, 1, 0) (0, 0, 0)
      (3, 0, 0) (0, 1, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F58 ⊓ F90 = F16 :=
    span3_inf_eq2
      (0, 1, 0) (1, 0, 3) (0, 0, 0)
      (0, 0, 2) (1, 3, 1) (0, 0, 0)
      (2, 0, 0) (0, 0, 0)
      (1, 2, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F58 F90
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_18 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F58 + H F96 - H F101 - H F16) := by
  have hjoin : F58 ⊔ F96 = F101 :=
    span3_sup_eq
      (0, 1, 0) (0, 0, 0) (0, 0, 0)
      (2, 0, 0) (1, 1, 0) (0, 0, 0)
      (3, 0, 0) (0, 1, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F58 ⊓ F96 = F16 :=
    span3_inf_eq2
      (0, 1, 0) (1, 0, 3) (0, 0, 0)
      (0, 2, 2) (1, 0, 1) (0, 0, 0)
      (2, 0, 0) (0, 0, 0)
      (1, 2, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F58 F96
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_19 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F60 + H F127 - H F128 - H F19) := by
  have hjoin : F60 ⊔ F127 = F128 :=
    span3_sup_eq
      (1, 0, 0) (0, 0, 1) (0, 0, 0)
      (1, 0, 0) (0, 2, 0) (0, 1, 1)
      (1, 0, 0) (0, 0, 0)
      (0, 3, 0) (0, 0, 1)
      (0, 1, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F60 ⊓ F127 = F19 :=
    span3_inf_eq2
      (0, 1, 0) (0, 0, 0) (0, 0, 0)
      (2, 2, 0) (0, 0, 0) (0, 0, 0)
      (1, 0, 0) (0, 2, 0)
      (1, 0, 0) (0, 1, 2)
      (by decide) (by decide) (by decide)
  have h0 := hSub F60 F127
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_20 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F88 + H F102 - H F109 - H F20) := by
  have hjoin : F88 ⊔ F102 = F109 :=
    span3_sup_eq
      (0, 1, 0) (0, 0, 0) (0, 0, 0)
      (1, 1, 0) (0, 0, 0) (0, 0, 0)
      (3, 0, 0) (1, 0, 0)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F88 ⊓ F102 = F20 :=
    span3_inf_eq2
      (0, 0, 1) (1, 3, 0) (0, 0, 0)
      (0, 0, 2) (0, 2, 1) (1, 1, 1)
      (2, 0, 0) (0, 0, 0)
      (2, 0, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F88 F102
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_21 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F97 + H F126 - H F127 - H F95) := by
  have hjoin : F97 ⊔ F126 = F127 :=
    span3_sup_eq
      (2, 1, 0) (3, 0, 1) (0, 0, 0)
      (1, 0, 0) (0, 0, 1) (0, 0, 0)
      (0, 3, 0) (0, 1, 0)
      (1, 2, 0) (0, 2, 0)
      (0, 0, 0) (0, 1, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F97 ⊓ F126 = F95 :=
    span3_inf_eq2
      (0, 1, 1) (2, 0, 2) (0, 0, 0)
      (1, 3, 0) (0, 0, 0) (0, 0, 0)
      (0, 1, 0) (0, 0, 0)
      (3, 1, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F97 F126
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_22 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F99 + H F124 - H F128 - H F96) := by
  have hjoin : F99 ⊔ F124 = F128 :=
    span3_sup_eq
      (0, 1, 0) (3, 0, 1) (0, 0, 0)
      (2, 0, 0) (1, 1, 0) (0, 0, 1)
      (0, 3, 0) (0, 0, 1)
      (1, 0, 0) (0, 0, 0)
      (0, 0, 0) (0, 0, 1)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F99 ⊓ F124 = F96 :=
    span3_inf_eq2
      (1, 0, 1) (0, 0, 0) (0, 0, 0)
      (0, 2, 2) (0, 0, 0) (0, 0, 0)
      (2, 0, 0) (1, 1, 0)
      (1, 2, 0) (1, 1, 1)
      (by decide) (by decide) (by decide)
  have h0 := hSub F99 F124
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_23 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F100 + H F125 - H F128 - H F97) := by
  have hjoin : F100 ⊔ F125 = F128 :=
    span3_sup_eq
      (3, 1, 0) (0, 0, 1) (0, 0, 0)
      (2, 0, 0) (0, 1, 0) (1, 0, 1)
      (0, 3, 0) (0, 0, 1)
      (1, 3, 0) (0, 0, 1)
      (0, 1, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F100 ⊓ F125 = F97 :=
    span3_inf_eq2
      (0, 1, 1) (0, 0, 0) (0, 0, 0)
      (2, 0, 2) (0, 0, 0) (0, 0, 0)
      (2, 0, 0) (1, 1, 0)
      (1, 2, 0) (1, 1, 1)
      (by decide) (by decide) (by decide)
  have h0 := hSub F100 F125
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_24 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F106 + H F126 - H F128 - H F102) := by
  have hjoin : F106 ⊔ F126 = F128 :=
    span3_sup_eq
      (1, 1, 0) (1, 0, 1) (0, 0, 0)
      (1, 0, 0) (0, 1, 1) (0, 0, 0)
      (0, 0, 0) (1, 0, 0)
      (0, 3, 0) (1, 1, 0)
      (3, 0, 0) (1, 1, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F106 ⊓ F126 = F102 :=
    span3_inf_eq2
      (1, 1, 3) (0, 0, 0) (0, 0, 0)
      (1, 3, 0) (0, 0, 0) (0, 0, 0)
      (1, 1, 0) (0, 0, 0)
      (2, 1, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F106 F126
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_25 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (1 : ℝ) * (H F112 + H F120 - H F128 - H F42) := by
  have hjoin : F112 ⊔ F120 = F128 :=
    span3_sup_eq
      (2, 0, 0) (0, 1, 0) (0, 0, 1)
      (0, 1, 0) (1, 0, 1) (0, 0, 0)
      (0, 0, 3) (0, 1, 0)
      (0, 1, 0) (0, 0, 0)
      (0, 0, 1) (0, 0, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F112 ⊓ F120 = F42 :=
    span3_inf_eq2
      (0, 0, 2) (0, 0, 0) (0, 0, 0)
      (1, 0, 3) (0, 0, 0) (0, 0, 0)
      (0, 1, 0) (1, 0, 2)
      (1, 0, 0) (0, 2, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F112 F120
  rw [hjoin, hmeet] at h0
  linarith

private lemma sub_step_26 (H : AddSubgroup V3 → ℝ)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) :
    0 ≤ (2 : ℝ) * (H F120 + H F126 - H F128 - H F114) := by
  have hjoin : F120 ⊔ F126 = F128 :=
    span3_sup_eq
      (0, 1, 0) (1, 0, 1) (0, 0, 0)
      (1, 0, 0) (0, 1, 1) (0, 0, 0)
      (1, 1, 0) (0, 3, 0)
      (1, 0, 0) (0, 0, 0)
      (3, 0, 0) (0, 1, 0)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmeet : F120 ⊓ F126 = F114 :=
    span3_inf_eq2
      (1, 0, 3) (0, 0, 0) (0, 0, 0)
      (1, 3, 0) (0, 0, 0) (0, 0, 0)
      (1, 1, 0) (0, 0, 0)
      (1, 1, 0) (0, 0, 0)
      (by decide) (by decide) (by decide)
  have h0 := hSub F120 F126
  rw [hjoin, hmeet] at h0
  linarith

/--
**Theorem B2-IIIb (`z4_two_copy_six_J_le_eleven_P_add_thirteen_A`):**
Let `H : AddSubgroup ((ZMod 4)³) → ℝ` be ANY normalized (`H ⊥ = 0`), submodular
(`H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B`) subgroup-entropy functional on two conditionally
independent copies `(X₁, X₂)` and `(X₁, X₂')` over `X₁` (`X₁ = (1,0,0)`, `X₂ = (0,1,0)`,
`X₂' = (0,0,1)`, `-X₃ = (1,1,0)`, `-X₃' = (1,0,1)`) satisfying:
1. Single-marginal equality: `H ⟨X₂⟩ = H ⟨X₁⟩`, `H ⟨X₃⟩ = H ⟨X₁⟩`, `H ⟨X₂'⟩ = H ⟨X₁⟩`, `H ⟨X₃'⟩ = H ⟨X₁⟩`,
2. Parity-marginal equality: `H ⟨2X₂⟩ = H ⟨2X₁⟩`, `H ⟨2X₃⟩ = H ⟨2X₁⟩`, `H ⟨2X₂'⟩ = H ⟨2X₁⟩`, `H ⟨2X₃'⟩ = H ⟨2X₁⟩`,
3. Copy pair equality & conditional independence: `H ⟨X₁, X₂'⟩ = H ⟨X₁, X₂⟩` and
   `H ⟨X₁, X₂⟩ + H ⟨X₁, X₂'⟩ = H ⟨X₁, X₂, X₂'⟩ + H ⟨X₁⟩`,
4. One pair-parity symmetry: `H ⟨X₂', 2X₁⟩ = H ⟨X₁, 2X₂'⟩`.
Then letting `J := H ⟨X₁, X₂⟩`, `P := H ⟨2X₁⟩`, `HX := H ⟨X₁⟩`, and `A := HX - P`, we have
`6 * J + 2 * P ≤ 13 * HX` and `6 * J ≤ 11 * P + 13 * A`.
-/
theorem z4_two_copy_six_J_le_eleven_P_add_thirteen_A
    (H : AddSubgroup V3 → ℝ)
    (hZero : H ⊥ = 0)
    (hSub : ∀ A B : AddSubgroup V3, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B)
    (hX2 : H (span3 (0, 1, 0) (0, 0, 0) (0, 0, 0)) = H (span3 (1, 0, 0) (0, 0, 0) (0, 0, 0)))
    (hX3 : H (span3 (1, 1, 0) (0, 0, 0) (0, 0, 0)) = H (span3 (1, 0, 0) (0, 0, 0) (0, 0, 0)))
    (hX2p : H (span3 (0, 0, 1) (0, 0, 0) (0, 0, 0)) = H (span3 (1, 0, 0) (0, 0, 0) (0, 0, 0)))
    (hX3p : H (span3 (1, 0, 1) (0, 0, 0) (0, 0, 0)) = H (span3 (1, 0, 0) (0, 0, 0) (0, 0, 0)))
    (hP2 : H (span3 (0, 2, 0) (0, 0, 0) (0, 0, 0)) = H (span3 (2, 0, 0) (0, 0, 0) (0, 0, 0)))
    (hP3 : H (span3 (2, 2, 0) (0, 0, 0) (0, 0, 0)) = H (span3 (2, 0, 0) (0, 0, 0) (0, 0, 0)))
    (hP2p : H (span3 (0, 0, 2) (0, 0, 0) (0, 0, 0)) = H (span3 (2, 0, 0) (0, 0, 0) (0, 0, 0)))
    (hP3p : H (span3 (2, 0, 2) (0, 0, 0) (0, 0, 0)) = H (span3 (2, 0, 0) (0, 0, 0) (0, 0, 0)))
    (hCopyJ : H (span3 (0, 0, 1) (1, 0, 0) (0, 0, 0)) = H (span3 (0, 1, 0) (1, 0, 0) (0, 0, 0)))
    (hCI : H (span3 (0, 1, 0) (1, 0, 0) (0, 0, 0)) + H (span3 (0, 0, 1) (1, 0, 0) (0, 0, 0)) =
      H (span3 (0, 0, 1) (0, 1, 0) (1, 0, 0)) + H (span3 (1, 0, 0) (0, 0, 0) (0, 0, 0)))
    (hPairParity : H (span3 (0, 0, 1) (2, 0, 0) (0, 0, 0)) =
      H (span3 (0, 0, 2) (1, 0, 0) (0, 0, 0))) :
    let J := H (span3 (0, 1, 0) (1, 0, 0) (0, 0, 0))
    let P := H (span3 (2, 0, 0) (0, 0, 0) (0, 0, 0))
    let HX := H (span3 (1, 0, 0) (0, 0, 0) (0, 0, 0))
    let A := HX - P
    6 * J + 2 * P ≤ 13 * HX ∧ 6 * J ≤ 11 * P + 13 * A := by
  intro J P HX A
  have hF0 : H F0 = 0 := by rw [F0_eq_bot, hZero]
  have hF91 : H F91 = J := rfl
  have hF54 : H F54 = HX := rfl
  change H F8 = HX at hX2
  change H F88 = HX at hX3
  change H F2 = HX at hX2p
  change H F58 = HX at hX3p
  change H F3 = P at hP2
  change H F20 = P at hP3
  change H F1 = P at hP2p
  change H F16 = P at hP3p
  change H F60 = J at hCopyJ
  change H F91 + H F60 = H F128 + H F54 at hCI
  change H F19 = H F57 at hPairParity
  have h128 : H F128 = 2 * J - HX := by
    rw [hF91, hCopyJ, hF54] at hCI
    linarith [hCI]
  have hs0 := sub_step_0 H hSub
  have hs1 := sub_step_1 H hSub
  have hs2 := sub_step_2 H hSub
  have hs3 := sub_step_3 H hSub
  have hs4 := sub_step_4 H hSub
  have hs5 := sub_step_5 H hSub
  have hs6 := sub_step_6 H hSub
  have hs7 := sub_step_7 H hSub
  have hs8 := sub_step_8 H hSub
  have hs9 := sub_step_9 H hSub
  have hs10 := sub_step_10 H hSub
  have hs11 := sub_step_11 H hSub
  have hs12 := sub_step_12 H hSub
  have hs13 := sub_step_13 H hSub
  have hs14 := sub_step_14 H hSub
  have hs15 := sub_step_15 H hSub
  have hs16 := sub_step_16 H hSub
  have hs17 := sub_step_17 H hSub
  have hs18 := sub_step_18 H hSub
  have hs19 := sub_step_19 H hSub
  have hs20 := sub_step_20 H hSub
  have hs21 := sub_step_21 H hSub
  have hs22 := sub_step_22 H hSub
  have hs23 := sub_step_23 H hSub
  have hs24 := sub_step_24 H hSub
  have hs25 := sub_step_25 H hSub
  have hs26 := sub_step_26 H hSub
  have hSumNonneg : (0 : ℝ) ≤ (3 : ℝ) * (H F2 + H F8 - H F14 - H F0) + (1 : ℝ) * (H F2 + H F23 - H F32 - H F0) + (2 : ℝ) * (H F2 + H F88 - H F126 - H F0) + (1 : ℝ) * (H F2 + H F109 - H F126 - H F1) + (2 : ℝ) * (H F4 + H F88 - H F90 - H F0) + (3 : ℝ) * (H F8 + H F58 - H F120 - H F0) + (1 : ℝ) * (H F8 + H F101 - H F125 - H F3) + (1 : ℝ) * (H F9 + H F54 - H F100 - H F0) + (1 : ℝ) * (H F9 + H F119 - H F124 - H F4) + (1 : ℝ) * (H F12 + H F73 - H F106 - H F4) + (2 : ℝ) * (H F14 + H F92 - H F128 - H F9) + (1 : ℝ) * (H F14 + H F119 - H F128 - H F12) + (1 : ℝ) * (H F20 + H F58 - H F73 - H F0) + (1 : ℝ) * (H F32 + H F88 - H F126 - H F20) + (1 : ℝ) * (H F42 + H F95 - H F99 - H F23) + (2 : ℝ) * (H F54 + H F114 - H F119 - H F0) + (1 : ℝ) * (H F57 + H F91 - H F112 - H F54) + (2 : ℝ) * (H F58 + H F90 - H F92 - H F16) + (1 : ℝ) * (H F58 + H F96 - H F101 - H F16) + (1 : ℝ) * (H F60 + H F127 - H F128 - H F19) + (1 : ℝ) * (H F88 + H F102 - H F109 - H F20) + (1 : ℝ) * (H F97 + H F126 - H F127 - H F95) + (1 : ℝ) * (H F99 + H F124 - H F128 - H F96) + (1 : ℝ) * (H F100 + H F125 - H F128 - H F97) + (1 : ℝ) * (H F106 + H F126 - H F128 - H F102) + (1 : ℝ) * (H F112 + H F120 - H F128 - H F42) + (2 : ℝ) * (H F120 + H F126 - H F128 - H F114) := by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hs0) hs1) hs2) hs3) hs4) hs5) hs6) hs7) hs8) hs9) hs10) hs11) hs12) hs13) hs14) hs15) hs16) hs17) hs18) hs19) hs20) hs21) hs22) hs23) hs24) hs25) hs26
  have hRing :
      ((3 : ℝ) * (H F2 + H F8 - H F14 - H F0) + (1 : ℝ) * (H F2 + H F23 - H F32 - H F0) + (2 : ℝ) * (H F2 + H F88 - H F126 - H F0) + (1 : ℝ) * (H F2 + H F109 - H F126 - H F1) + (2 : ℝ) * (H F4 + H F88 - H F90 - H F0) + (3 : ℝ) * (H F8 + H F58 - H F120 - H F0) + (1 : ℝ) * (H F8 + H F101 - H F125 - H F3) + (1 : ℝ) * (H F9 + H F54 - H F100 - H F0) + (1 : ℝ) * (H F9 + H F119 - H F124 - H F4) + (1 : ℝ) * (H F12 + H F73 - H F106 - H F4) + (2 : ℝ) * (H F14 + H F92 - H F128 - H F9) + (1 : ℝ) * (H F14 + H F119 - H F128 - H F12) + (1 : ℝ) * (H F20 + H F58 - H F73 - H F0) + (1 : ℝ) * (H F32 + H F88 - H F126 - H F20) + (1 : ℝ) * (H F42 + H F95 - H F99 - H F23) + (2 : ℝ) * (H F54 + H F114 - H F119 - H F0) + (1 : ℝ) * (H F57 + H F91 - H F112 - H F54) + (2 : ℝ) * (H F58 + H F90 - H F92 - H F16) + (1 : ℝ) * (H F58 + H F96 - H F101 - H F16) + (1 : ℝ) * (H F60 + H F127 - H F128 - H F19) + (1 : ℝ) * (H F88 + H F102 - H F109 - H F20) + (1 : ℝ) * (H F97 + H F126 - H F127 - H F95) + (1 : ℝ) * (H F99 + H F124 - H F128 - H F96) + (1 : ℝ) * (H F100 + H F125 - H F128 - H F97) + (1 : ℝ) * (H F106 + H F126 - H F128 - H F102) + (1 : ℝ) * (H F112 + H F120 - H F128 - H F42) + (2 : ℝ) * (H F120 + H F126 - H F128 - H F114)) =
      3 * (13 * HX - 6 * J - 2 * P) := by
    simp only [hF0, hF91, hF54, hX2, hX3, hX2p, hX3p, hP2, hP3, hP2p, hP3p, hCopyJ, h128, hPairParity]
    ring
  rw [hRing] at hSumNonneg
  refine ⟨by linarith [hSumNonneg], by dsimp only [A]; linarith [hSumNonneg]⟩

/-- Sharpness of the coefficient `13` of `A` on i.i.d. uniform `(X₁, X₂) ~ Unif((ℤ/4ℤ)^m)`:
`(J, P, A) = (4m, m, m)` satisfies `6 * J = 11 * P + 13 * A = 24 * m` with exact equality,
whereas `11 * P + 12 * A = 23 * m < 6 * J` for every `m ≥ 1`. -/
theorem z4_uniform_attains_six_J_eq_eleven_P_add_thirteen_A (m : ℕ) (hm : 1 ≤ m) :
    let J : ℕ := 4 * m
    let P : ℕ := m
    let A : ℕ := m
    6 * J = 11 * P + 13 * A ∧ 11 * P + 12 * A < 6 * J := by
  dsimp only
  omega

/-! ## Section 5: Section Difference-Injectivity and High-Dimension Failure of Grenfell's `(6)` -/

/-- Lift a deterministic `m`-fold GHZ strategy `(f, g, h)` to three sections
`X₁(x), X₂(y), X₃(x ⊕ y) : Fin m → ZMod 4`. -/
def ghzSectionX1 {m : ℕ} (f : (Fin m → Bool) → (Fin m → Bool))
    (x : Fin m → Bool) (i : Fin m) : ZMod 4 :=
  z4Encode (x i) (f x i)

def ghzSectionX2 {m : ℕ} (g : (Fin m → Bool) → (Fin m → Bool))
    (y : Fin m → Bool) (i : Fin m) : ZMod 4 :=
  z4Encode (y i) (g y i)

def ghzSectionX3 {m : ℕ} (h : (Fin m → Bool) → (Fin m → Bool))
    (x y : Fin m → Bool) (i : Fin m) : ZMod 4 :=
  z4Encode (xor (x i) (y i)) (h (fun j => xor (x j) (y j)) i)

private lemma z4Encode_sub_parity_and_double (p₁ b₁ p₂ b₂ p₁' b₁' p₂' b₂' : Bool)
    (hsub : z4Encode p₁ b₁ - z4Encode p₂ b₂ = z4Encode p₁' b₁' - z4Encode p₂' b₂') :
    xor p₁ p₂ = xor p₁' p₂' := by
  revert p₁ b₁ p₂ b₂ p₁' b₁' p₂' b₂'
  decide

private lemma z4Encode_eq_of_sum_and_sub_eq (p₁ b₁ p₂ b₂ p₁' b₁' p₂' b₂' : Bool)
    (hsum : z4Encode p₁ b₁ + z4Encode p₂ b₂ = z4Encode p₁' b₁' + z4Encode p₂' b₂')
    (hsub : z4Encode p₁ b₁ - z4Encode p₂ b₂ = z4Encode p₁' b₁' - z4Encode p₂' b₂') :
    p₁ = p₁' ∧ p₂ = p₂' := by
  revert p₁ b₁ p₂ b₂ p₁' b₁' p₂' b₂'
  decide

/--
**Theorem B2-IVa (`z4_section_diff_injective`, formalizing Grenfell Proposition 9):**
For EVERY dimension `m : ℕ` and EVERY deterministic GHZ strategy `(f, g, h)` on `Fin m → Bool`:
1. On every winning question pair `(x, y)` (`ghzWins f g h x y`), the section lift satisfies
   `ghzSectionX1 f x + ghzSectionX2 g y + ghzSectionX3 h x y = 0` in `Fin m → ZMod 4`.
2. Across all winning question pairs `(x, y)` and `(x', y')`, the difference map
   `(x, y) ↦ ghzSectionX1 f x - ghzSectionX2 g y` is **injective**:
   `ghzSectionX1 f x - ghzSectionX2 g y = ghzSectionX1 f x' - ghzSectionX2 g y' → (x, y) = (x', y')`.
-/
theorem z4_section_diff_injective {m : ℕ}
    (f g h : (Fin m → Bool) → (Fin m → Bool)) :
    (∀ x y : Fin m → Bool, ghzWins f g h x y →
      ghzSectionX1 f x + ghzSectionX2 g y + ghzSectionX3 h x y = 0) ∧
    (∀ x y x' y' : Fin m → Bool,
      ghzWins f g h x y → ghzWins f g h x' y' →
      ghzSectionX1 f x - ghzSectionX2 g y = ghzSectionX1 f x' - ghzSectionX2 g y' →
      (x, y) = (x', y')) := by
  refine ⟨?_, ?_⟩
  · intro x y hwin
    funext i
    change z4Encode (x i) (f x i) + z4Encode (y i) (g y i) +
      z4Encode (xor (x i) (y i)) (h (fun j => xor (x j) (y j)) i) = 0
    rw [z4_zero_sum_iff_parity_xor_and_carry_or]
    refine ⟨?_, hwin i⟩
    cases x i <;> cases y i <;> rfl
  · intro x y x' y' hwin hwin' hdiff
    have hxor_eq : (fun j => xor (x j) (y j)) = (fun j => xor (x' j) (y' j)) := by
      funext i
      have hi : z4Encode (x i) (f x i) - z4Encode (y i) (g y i) =
          z4Encode (x' i) (f x' i) - z4Encode (y' i) (g y' i) :=
        congrFun hdiff i
      exact z4Encode_sub_parity_and_double _ _ _ _ _ _ _ _ hi
    have hx3_eq : ghzSectionX3 h x y = ghzSectionX3 h x' y' := by
      funext i
      unfold ghzSectionX3
      have hxi : xor (x i) (y i) = xor (x' i) (y' i) := congrFun hxor_eq i
      rw [hxi, hxor_eq]
    have hzero1 : ∀ i, z4Encode (x i) (f x i) + z4Encode (y i) (g y i) + ghzSectionX3 h x y i = 0 := by
      intro i
      unfold ghzSectionX3
      rw [z4_zero_sum_iff_parity_xor_and_carry_or]
      exact ⟨by cases x i <;> cases y i <;> rfl, hwin i⟩
    have hzero2 : ∀ i, z4Encode (x' i) (f x' i) + z4Encode (y' i) (g y' i) + ghzSectionX3 h x' y' i = 0 := by
      intro i
      unfold ghzSectionX3
      rw [z4_zero_sum_iff_parity_xor_and_carry_or]
      exact ⟨by cases x' i <;> cases y' i <;> rfl, hwin' i⟩
    have hpair : ∀ i, x i = x' i ∧ y i = y' i := by
      intro i
      have hs1 := hzero1 i
      have hs2 := hzero2 i
      rw [← congrFun hx3_eq i] at hs2
      have hsum_i : z4Encode (x i) (f x i) + z4Encode (y i) (g y i) =
          z4Encode (x' i) (f x' i) + z4Encode (y' i) (g y' i) :=
        add_right_cancel (hs1.trans hs2.symm)
      exact z4Encode_eq_of_sum_and_sub_eq _ _ _ _ _ _ _ _ hsum_i (congrFun hdiff i)
    exact Prod.ext (funext fun i => (hpair i).1) (funext fun i => (hpair i).2)

/--
**Theorem B2-IVb (`grenfell_eq6_high_m_failure`):**
1. Exact cleared-power separation `2 ^ 43 < 12 ^ 12` (`8,796,093,022,208 < 8,916,100,448,256`),
   proving `43 / 24 < log₄ 12`.
2. For any dimension `m : ℕ` and any uniform section distribution over a GHZ winning set of
   log-size `L` bits (`J = D = L` by `z4_section_diff_injective`, with single-marginal and sum
   entropies `H₁, H₂, S_sum ≤ m`), if `43 * (m : ℝ) < 24 * L` (which holds whenever `W_m^24 > 2^(43m)`,
   e.g. `m = 24` and `L ≥ 12 * log₂ 12 > 43`), then Grenfell's `(19, 5; 16, 16, 11)` inequality fails:
   `16 * H₁ + 16 * H₂ + 11 * S_sum < 19 * L + 5 * L`.
-/
theorem grenfell_eq6_high_m_failure (m : ℕ) (L H₁ H₂ S_sum : ℝ)
    (hH1 : H₁ ≤ (m : ℝ)) (hH2 : H₂ ≤ (m : ℝ)) (hSum : S_sum ≤ (m : ℝ))
    (hRate : 43 * (m : ℝ) < 24 * L) :
    (2 : ℕ) ^ 43 < 12 ^ 12 ∧
    16 * H₁ + 16 * H₂ + 11 * S_sum < 19 * L + 5 * L := by
  refine ⟨by norm_num, ?_⟩
  linarith

/-! ## Section 6: All-`k` Babenko-Beckner GHZ Hölder Tangency (`k = 3` Uniqueness) & Cube Phase Transition -/

private lemma beckner_ghz_holder_step {k : ℕ} (hk : 6 ≤ k)
    (ih : (k + 1) * (3 * (k + 1)) ^ k < 4 * (4 * k) ^ k) :
    (k + 2) * (3 * (k + 2)) ^ (k + 1) < 4 * (4 * (k + 1)) ^ (k + 1) := by
  have hquad1 : k * (k + 2) ≤ (k + 1) * (k + 1) := by
    have : (k + 1) * (k + 1) = k * (k + 2) + 1 := by ring
    omega
  have hpow1 : k ^ k * (k + 2) ^ k ≤ (k + 1) ^ k * (k + 1) ^ k := by
    have hp := Nat.pow_le_pow_left hquad1 k
    rwa [mul_pow, mul_pow] at hp
  have hquad2 : 3 * (k + 2) * (k + 2) ≤ 4 * (k + 1) * (k + 1) := by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 6 := ⟨k - 6, by omega⟩
    have hdiff : 4 * (n + 6 + 1) * (n + 6 + 1) =
        3 * (n + 6 + 2) * (n + 6 + 2) + (n * n + 8 * n + 4) := by ring
    have hnn : 0 ≤ n * n + 8 * n + 4 := Nat.zero_le _
    omega
  have hstep :
      (3 * (k + 2) * (k + 2)) * (k ^ k * (k + 2) ^ k) ≤
        (4 * (k + 1) * (k + 1)) * ((k + 1) ^ k * (k + 1) ^ k) :=
    Nat.mul_le_mul hquad2 hpow1
  have hpos : 0 < (3 * (k + 2) * (k + 2)) * (k + 2) ^ k :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by omega))
  have hmul1 :
      ((k + 1) * (3 * (k + 1)) ^ k) * ((3 * (k + 2) * (k + 2)) * (k + 2) ^ k) <
        (4 * (4 * k) ^ k) * ((3 * (k + 2) * (k + 2)) * (k + 2) ^ k) :=
    Nat.mul_lt_mul_of_pos_right ih hpos
  have hlhs :
      ((k + 1) * (3 * (k + 1)) ^ k) * ((3 * (k + 2) * (k + 2)) * (k + 2) ^ k) =
        ((k + 1) * (k + 1) ^ k) * ((k + 2) * (3 * (k + 2)) ^ (k + 1)) := by
    rw [pow_succ (3 * (k + 2)) k, mul_pow (3 : ℕ) (k + 1) k, mul_pow (3 : ℕ) (k + 2) k]
    ring
  have hrhs1 :
      (4 * (4 * k) ^ k) * ((3 * (k + 2) * (k + 2)) * (k + 2) ^ k) =
        (4 * 4 ^ k) * ((3 * (k + 2) * (k + 2)) * (k ^ k * (k + 2) ^ k)) := by
    rw [mul_pow (4 : ℕ) k k]
    ring
  have hrhs2 :
      (4 * 4 ^ k) * ((4 * (k + 1) * (k + 1)) * ((k + 1) ^ k * (k + 1) ^ k)) =
        ((k + 1) * (k + 1) ^ k) * (4 * (4 * (k + 1)) ^ (k + 1)) := by
    rw [pow_succ (4 * (k + 1)) k, mul_pow (4 : ℕ) (k + 1) k]
    ring
  have hle_rhs :
      (4 * (4 * k) ^ k) * ((3 * (k + 2) * (k + 2)) * (k + 2) ^ k) ≤
        ((k + 1) * (k + 1) ^ k) * (4 * (4 * (k + 1)) ^ (k + 1)) := by
    rw [hrhs1, ← hrhs2]
    exact Nat.mul_le_mul_left (4 * 4 ^ k) hstep
  rw [hlhs] at hmul1
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hmul1 hle_rhs)

private lemma beckner_ghz_holder_strict_ge_six :
    ∀ k : ℕ, 6 ≤ k → (k + 1) * (3 * (k + 1)) ^ k < 4 * (4 * k) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm6 : 6 ≤ m
    · exact beckner_ghz_holder_step hm6 (ih hm6)
    · have hm_eq : m = 5 := by omega
      subst hm_eq
      norm_num

/--
**Theorem B2-VIa (`beckner_ghz_holder_unique_k3`):**
Cleared-power integer form of the all-`k` Babenko-Beckner discrete-Gaussian GHZ Hölder bound
`ρ_Beckner(k) = ((4 / (k + 1)) * (k / (k + 1)) ^ k) ^ (1 / (2 * k)) ≥ √3 / 2`:
For every `k ≥ 1`, `(k + 1) * (3 * (k + 1)) ^ k ≤ 4 * (4 * k) ^ k`, with equality **if and only if `k = 3`**
(`4 * 12^3 = 6912 = 4 * 12^3`). In particular, `k = 2` (`3 * 9^2 = 243 < 256 = 4 * 8^2`) and every `k ≥ 4`
have strict inequality `ρ_Beckner(k) > √3 / 2`.
-/
theorem beckner_ghz_holder_unique_k3 (k : ℕ) (hk : 1 ≤ k) :
    (k + 1) * (3 * (k + 1)) ^ k ≤ 4 * (4 * k) ^ k ∧
    ((k + 1) * (3 * (k + 1)) ^ k = 4 * (4 * k) ^ k ↔ k = 3) := by
  by_cases hk6 : 6 ≤ k
  · have hlt := beckner_ghz_holder_strict_ge_six k hk6
    refine ⟨le_of_lt hlt, ⟨fun heq => (ne_of_lt hlt heq).elim, fun h3 => by omega⟩⟩
  · have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> norm_num

/--
**Theorem B2-VIb (`beckner_gaussian_vs_cube_phase_transition`):**
Exact cleared-square comparison between the prime-hashed discrete-Gaussian `L^k` difference-energy
base `(b_k^Gauss)^2 = 2^(2k + 4) * k^k / (k + 1)^(k + 1)` and the flat Boolean cube `{0, 1}` base
`(E_k({0, 1}))^2 = (2^k + 2)^2` across all `k ≥ 2`:
1. For `k ∈ {2, 3, 4}`, the Gaussian strictly exceeds the cube:
   `(2 ^ k + 2) ^ 2 * (k + 1) ^ (k + 1) < 2 ^ (2 * k + 4) * k ^ k`.
2. For every `k ≥ 5`, the flat Boolean cube strictly overtakes the Gaussian:
   `2 ^ (2 * k + 4) * k ^ k < (2 ^ k + 2) ^ 2 * (k + 1) ^ (k + 1)`.
-/
theorem beckner_gaussian_vs_cube_phase_transition :
    (∀ k : ℕ, k ∈ ([2, 3, 4] : List ℕ) →
      (2 ^ k + 2) ^ 2 * (k + 1) ^ (k + 1) < 2 ^ (2 * k + 4) * k ^ k) ∧
    (∀ k : ℕ, 5 ≤ k →
      2 ^ (2 * k + 4) * k ^ k < (2 ^ k + 2) ^ 2 * (k + 1) ^ (k + 1)) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num
  · intro k hk
    by_cases hk15 : 15 ≤ k
    · have hm16 : 16 ≤ k + 1 := by omega
      have hpow_m : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
      have h16m : 16 * k ^ k ≤ (k + 1) ^ (k + 1) := by
        rw [pow_succ' (k + 1) k]
        exact Nat.mul_le_mul hm16 hpow_m
      have h2pos : 0 < (k + 1) ^ (k + 1) := Nat.pow_pos (by omega)
      have h2pow : 2 ^ (2 * k + 4) = (2 ^ k) ^ 2 * 16 := by
        have hsplit : 2 * k + 4 = k + k + 4 := by omega
        rw [hsplit, pow_add, pow_add]
        ring
      have hsq_lt : (2 ^ k) ^ 2 < (2 ^ k + 2) ^ 2 := by
        have hp : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
        have hexp : (2 ^ k + 2) ^ 2 = (2 ^ k) ^ 2 + (4 * 2 ^ k + 4) := by ring
        omega
      calc
        2 ^ (2 * k + 4) * k ^ k = (2 ^ k) ^ 2 * (16 * k ^ k) := by rw [h2pow]; ring
        _ ≤ (2 ^ k) ^ 2 * (k + 1) ^ (k + 1) := Nat.mul_le_mul_left _ h16m
        _ < (2 ^ k + 2) ^ 2 * (k + 1) ^ (k + 1) := Nat.mul_lt_mul_of_pos_right hsq_lt h2pos
    · have hcases :
          k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
          k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-! ## Section 7: Sheared Parity-Section Difference Injectivity & Scale-19 `66/19` `Q7` Telescoping -/

private lemma z4Encode_sheared_step1_y (p₁ b₁ p₂ b₂ p₁' b₁' p₂' b₂' : Bool)
    (h : 2 * z4Encode p₁ b₁ - z4Encode p₂ b₂ = 2 * z4Encode p₁' b₁' - z4Encode p₂' b₂') :
    p₂ = p₂' := by
  revert p₁ b₁ p₂ b₂ p₁' b₁' p₂' b₂'
  decide

private lemma z4Encode_double_inj_x (p₁ b₁ p₁' b₁' : Bool)
    (h : 2 * z4Encode p₁ b₁ = 2 * z4Encode p₁' b₁') :
    p₁ = p₁' := by
  revert p₁ b₁ p₁' b₁'
  decide

/--
**Corollary 3.6(i) (`z4_sheared_section_diff_injective`):**
For every dimension `n : ℕ` and every deterministic map `f : (Fin n → Bool) → (Fin n → Bool)`
with full parity section `S_f` (`ghzSectionX1 f`), Grenfell's sheared difference map
`(x, y) ↦ U - V = 2 * ghzSectionX1 f x - ghzSectionX1 f y` (where `U = X₁(x)` and `V = Y₁(y) - X₁(x)`)
is **injective** on `(Fin n → Bool) × (Fin n → Bool)`.
-/
theorem z4_sheared_section_diff_injective {n : ℕ}
    (f : (Fin n → Bool) → (Fin n → Bool))
    (x y x' y' : Fin n → Bool)
    (hdiff : 2 * ghzSectionX1 f x - ghzSectionX1 f y = 2 * ghzSectionX1 f x' - ghzSectionX1 f y') :
    (x, y) = (x', y') := by
  have hy : y = y' := by
    funext i
    have hi : 2 * z4Encode (x i) (f x i) - z4Encode (y i) (f y i) =
        2 * z4Encode (x' i) (f x' i) - z4Encode (y' i) (f y' i) := by
      simpa [ghzSectionX1] using congrFun hdiff i
    exact z4Encode_sheared_step1_y _ _ _ _ _ _ _ _ hi
  subst hy
  have h2x : 2 * ghzSectionX1 f x = 2 * ghzSectionX1 f x' := by
    simpa [sub_add_cancel] using congrArg (· + ghzSectionX1 f y) hdiff
  have hx : x = x' := by
    funext i
    have hi : 2 * z4Encode (x i) (f x i) = 2 * z4Encode (x' i) (f x' i) := by
      simpa [ghzSectionX1] using congrFun h2x i
    exact z4Encode_double_inj_x _ _ _ _ hi
  exact Prod.ext hx rfl

/-- `60`-flat submodularity & symmetry hypotheses of `cert_q7_k3_sheared_66_19.json`
(`0 = ⊥`, `9 = ⟨V⟩`, `29 = ⟨U⟩`, `38 = ⟨U, V⟩`, `55 = ⟨U + V⟩`). -/
structure ShearedQ7Cert6619Hyp (h : ℕ → ℝ) : Prop where
  h0 : h 0 = 0
  hs0 : h 49 + h 0 ≤ h 1 + h 48
  hs1 : h 11 + h 0 ≤ h 2 + h 9
  hs2 : h 13 + h 0 ≤ h 4 + h 9
  hs3 : h 20 + h 0 ≤ h 4 + h 19
  hs4 : h 32 + h 0 ≤ h 6 + h 45
  hs5 : h 57 + h 0 ≤ h 8 + h 58
  hs6 : h 12 + h 0 ≤ h 9 + h 22
  hs7 : h 21 + h 0 ≤ h 19 + h 25
  hs8 : h 20 + h 28 ≤ h 24 + h 26
  hs9 : h 53 + h 0 ≤ h 28 + h 52
  hs10 : h 35 + h 0 ≤ h 29 + h 51
  hs11 : h 50 + h 59 ≤ h 52 + h 54
  hs12 : h 47 + h 0 ≤ h 59 + h 46
  hs13 : h 15 + h 1 ≤ h 5 + h 11
  hs14 : h 18 + h 6 ≤ h 7 + h 23
  hs15 : h 42 + h 3 ≤ h 12 + h 34
  hs16 : h 14 + h 24 ≤ h 17 + h 20
  hs17 : h 43 + h 27 ≤ h 17 + h 53
  hs18 : h 42 + h 6 ≤ h 35 + h 15
  hs19 : h 33 + h 52 ≤ h 37 + h 49
  hs20 : h 42 + h 10 ≤ h 16 + h 39
  hs21 : h 34 + h 31 ≤ h 32 + h 33
  hs22 : h 41 + h 30 ≤ h 33 + h 39
  hs23 : h 42 + h 7 ≤ h 36 + h 15
  he0 : 2 * h 38 = h 40 + h 29
  he1 : 2 * h 40 = h 41 + h 13
  he2 : 2 * h 41 = h 42 + h 56
  he3 : h 1 = h 29
  he4 : h 2 = h 3
  he5 : h 4 = h 9
  he6 : h 8 = h 19
  he7 : h 8 = h 48
  he8 : h 19 = h 22
  he9 : h 19 = h 55
  he10 : h 24 = h 25
  he11 : h 24 = h 58
  he12 : h 26 = h 27
  he13 : h 29 = h 45
  he14 : h 48 = h 51
  he15 : h 5 = h 31
  he16 : h 10 = h 38
  he17 : h 17 = h 20
  he18 : h 21 = h 23
  he19 : h 30 = h 46
  he20 : h 37 = h 49
  he21 : h 54 = h 57
  he22 : h 14 = h 40
  he23 : h 16 = h 18
  he24 : h 33 = h 39
  he25 : h 36 = h 47
  he26 : h 43 = h 44
  he27 : h 43 = h 50
  he28 : h 44 = h 56

/--
**Corollary 3.6(ii) (`sheared_q7_cubic_66_19_telescoping`):**
1. Any `60`-flat sheared `Q7` entropy vector `h : ℕ → ℝ` satisfying `ShearedQ7Cert6619Hyp h`
   (`24` submodularities, `3` conditional-independence equalities, and `26` `Q7` symmetry equalities
   from `cert_q7_k3_sheared_66_19.json`) obeys the scale-`19` pure-Shannon inequality
   `57 * h 38 - 38 * h 9 ≤ 39 * h 29 + 27 * h 55` (exact difference-cancellation slope `38 / 57 = 2 / 3`),
   and whenever `h 29 ≤ n` and `h 55 ≤ n` (`U = X₁ ∈ S_f`, `U + V = Y₁ ∈ S_f`),
   `3 * h 38 - 2 * h 9 ≤ (66 / 19 : ℝ) * n`.
2. Exact rational benchmark comparisons and GHZ Hölder rate exponent:
   `66 / 19 - 80 / 23 = -2 / 437 < 0`,
   `66 / 19 - 150361211623757 / 43229550853458 = -3712664523155 / 821361466215702 < 0`, and
   `((66 / 19) - 4) / 3 = -10 / 57`.
-/
theorem sheared_q7_cubic_66_19_telescoping (h : ℕ → ℝ) (n : ℝ)
    (c : ShearedQ7Cert6619Hyp h) (hCapU : h 29 ≤ n) (hCapUpV : h 55 ≤ n) :
    57 * h 38 - 38 * h 9 ≤ 39 * h 29 + 27 * h 55 ∧
    3 * h 38 - 2 * h 9 ≤ (66 / 19 : ℝ) * n ∧
    ((66 : ℚ) / 19 - 80 / 23 = -2 / 437 ∧ (66 : ℚ) / 19 < 80 / 23) ∧
    ((66 : ℚ) / 19 - 150361211623757 / 43229550853458 = -3712664523155 / 821361466215702 ∧
      (66 : ℚ) / 19 < 150361211623757 / 43229550853458) ∧
    (((66 : ℚ) / 19 - 4) / 3 = -10 / 57) := by
  have hp0 : (0 : ℝ) ≤ (10 : ℝ) * (h 1 + h 48 - h 49 - h 0) := by linarith [c.hs0]
  have hp1 : (0 : ℝ) ≤ (2 : ℝ) * (h 2 + h 9 - h 11 - h 0) := by linarith [c.hs1]
  have hp2 : (0 : ℝ) ≤ (11 : ℝ) * (h 4 + h 9 - h 13 - h 0) := by linarith [c.hs2]
  have hp3 : (0 : ℝ) ≤ (12 : ℝ) * (h 4 + h 19 - h 20 - h 0) := by linarith [c.hs3]
  have hp4 : (0 : ℝ) ≤ (2 : ℝ) * (h 6 + h 45 - h 32 - h 0) := by linarith [c.hs4]
  have hp5 : (0 : ℝ) ≤ (1 : ℝ) * (h 8 + h 58 - h 57 - h 0) := by linarith [c.hs5]
  have hp6 : (0 : ℝ) ≤ (2 : ℝ) * (h 9 + h 22 - h 12 - h 0) := by linarith [c.hs6]
  have hp7 : (0 : ℝ) ≤ (1 : ℝ) * (h 19 + h 25 - h 21 - h 0) := by linarith [c.hs7]
  have hp8 : (0 : ℝ) ≤ (4 : ℝ) * (h 24 + h 26 - h 20 - h 28) := by linarith [c.hs8]
  have hp9 : (0 : ℝ) ≤ (4 : ℝ) * (h 28 + h 52 - h 53 - h 0) := by linarith [c.hs9]
  have hp10 : (0 : ℝ) ≤ (1 : ℝ) * (h 29 + h 51 - h 35 - h 0) := by linarith [c.hs10]
  have hp11 : (0 : ℝ) ≤ (1 : ℝ) * (h 52 + h 54 - h 50 - h 59) := by linarith [c.hs11]
  have hp12 : (0 : ℝ) ≤ (1 : ℝ) * (h 59 + h 46 - h 47 - h 0) := by linarith [c.hs12]
  have hp13 : (0 : ℝ) ≤ (2 : ℝ) * (h 5 + h 11 - h 15 - h 1) := by linarith [c.hs13]
  have hp14 : (0 : ℝ) ≤ (1 : ℝ) * (h 7 + h 23 - h 18 - h 6) := by linarith [c.hs14]
  have hp15 : (0 : ℝ) ≤ (2 : ℝ) * (h 12 + h 34 - h 42 - h 3) := by linarith [c.hs15]
  have hp16 : (0 : ℝ) ≤ (6 : ℝ) * (h 17 + h 20 - h 14 - h 24) := by linarith [c.hs16]
  have hp17 : (0 : ℝ) ≤ (4 : ℝ) * (h 17 + h 53 - h 43 - h 27) := by linarith [c.hs17]
  have hp18 : (0 : ℝ) ≤ (1 : ℝ) * (h 35 + h 15 - h 42 - h 6) := by linarith [c.hs18]
  have hp19 : (0 : ℝ) ≤ (5 : ℝ) * (h 37 + h 49 - h 33 - h 52) := by linarith [c.hs19]
  have hp20 : (0 : ℝ) ≤ (1 : ℝ) * (h 16 + h 39 - h 42 - h 10) := by linarith [c.hs20]
  have hp21 : (0 : ℝ) ≤ (2 : ℝ) * (h 32 + h 33 - h 34 - h 31) := by linarith [c.hs21]
  have hp22 : (0 : ℝ) ≤ (1 : ℝ) * (h 33 + h 39 - h 41 - h 30) := by linarith [c.hs22]
  have hp23 : (0 : ℝ) ≤ (1 : ℝ) * (h 36 + h 15 - h 42 - h 7) := by linarith [c.hs23]
  have hz0 : (28 : ℝ) * (2 * h 38 - h 40 - h 29) = 0 := by linarith [c.he0]
  have hz1 : (11 : ℝ) * (2 * h 40 - h 41 - h 13) = 0 := by linarith [c.he1]
  have hz2 : (5 : ℝ) * (2 * h 41 - h 42 - h 56) = 0 := by linarith [c.he2]
  have hz3 : (8 : ℝ) * (h 1 - h 29) = 0 := by linarith [c.he3]
  have hz4 : (2 : ℝ) * (h 2 - h 3) = 0 := by linarith [c.he4]
  have hz5 : (23 : ℝ) * (h 4 - h 9) = 0 := by linarith [c.he5]
  have hz6 : (12 : ℝ) * (h 8 - h 19) = 0 := by linarith [c.he6]
  have hz7 : (-11 : ℝ) * (h 8 - h 48) = 0 := by linarith [c.he7]
  have hz8 : (-2 : ℝ) * (h 19 - h 22) = 0 := by linarith [c.he8]
  have hz9 : (27 : ℝ) * (h 19 - h 55) = 0 := by linarith [c.he9]
  have hz10 : (-1 : ℝ) * (h 24 - h 25) = 0 := by linarith [c.he10]
  have hz11 : (-1 : ℝ) * (h 24 - h 58) = 0 := by linarith [c.he11]
  have hz12 : (4 : ℝ) * (h 26 - h 27) = 0 := by linarith [c.he12]
  have hz13 : (-2 : ℝ) * (h 29 - h 45) = 0 := by linarith [c.he13]
  have hz14 : (-1 : ℝ) * (h 48 - h 51) = 0 := by linarith [c.he14]
  have hz15 : (2 : ℝ) * (h 5 - h 31) = 0 := by linarith [c.he15]
  have hz16 : (-1 : ℝ) * (h 10 - h 38) = 0 := by linarith [c.he16]
  have hz17 : (10 : ℝ) * (h 17 - h 20) = 0 := by linarith [c.he17]
  have hz18 : (-1 : ℝ) * (h 21 - h 23) = 0 := by linarith [c.he18]
  have hz19 : (-1 : ℝ) * (h 30 - h 46) = 0 := by linarith [c.he19]
  have hz20 : (5 : ℝ) * (h 37 - h 49) = 0 := by linarith [c.he20]
  have hz21 : (1 : ℝ) * (h 54 - h 57) = 0 := by linarith [c.he21]
  have hz22 : (-6 : ℝ) * (h 14 - h 40) = 0 := by linarith [c.he22]
  have hz23 : (1 : ℝ) * (h 16 - h 18) = 0 := by linarith [c.he23]
  have hz24 : (-2 : ℝ) * (h 33 - h 39) = 0 := by linarith [c.he24]
  have hz25 : (1 : ℝ) * (h 36 - h 47) = 0 := by linarith [c.he25]
  have hz26 : (-5 : ℝ) * (h 43 - h 44) = 0 := by linarith [c.he26]
  have hz27 : (1 : ℝ) * (h 43 - h 50) = 0 := by linarith [c.he27]
  have hz28 : (-5 : ℝ) * (h 44 - h 56) = 0 := by linarith [c.he28]
  have hSubSum : (0 : ℝ) ≤ (10 : ℝ) * (h 1 + h 48 - h 49 - h 0) + (2 : ℝ) * (h 2 + h 9 - h 11 - h 0) + (11 : ℝ) * (h 4 + h 9 - h 13 - h 0) + (12 : ℝ) * (h 4 + h 19 - h 20 - h 0) + (2 : ℝ) * (h 6 + h 45 - h 32 - h 0) + (1 : ℝ) * (h 8 + h 58 - h 57 - h 0) + (2 : ℝ) * (h 9 + h 22 - h 12 - h 0) + (1 : ℝ) * (h 19 + h 25 - h 21 - h 0) + (4 : ℝ) * (h 24 + h 26 - h 20 - h 28) + (4 : ℝ) * (h 28 + h 52 - h 53 - h 0) + (1 : ℝ) * (h 29 + h 51 - h 35 - h 0) + (1 : ℝ) * (h 52 + h 54 - h 50 - h 59) + (1 : ℝ) * (h 59 + h 46 - h 47 - h 0) + (2 : ℝ) * (h 5 + h 11 - h 15 - h 1) + (1 : ℝ) * (h 7 + h 23 - h 18 - h 6) + (2 : ℝ) * (h 12 + h 34 - h 42 - h 3) + (6 : ℝ) * (h 17 + h 20 - h 14 - h 24) + (4 : ℝ) * (h 17 + h 53 - h 43 - h 27) + (1 : ℝ) * (h 35 + h 15 - h 42 - h 6) + (5 : ℝ) * (h 37 + h 49 - h 33 - h 52) + (1 : ℝ) * (h 16 + h 39 - h 42 - h 10) + (2 : ℝ) * (h 32 + h 33 - h 34 - h 31) + (1 : ℝ) * (h 33 + h 39 - h 41 - h 30) + (1 : ℝ) * (h 36 + h 15 - h 42 - h 7) := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hp0) hp1) hp2) hp3) hp4) hp5) hp6) hp7) hp8) hp9) hp10) hp11) hp12) hp13) hp14) hp15) hp16) hp17) hp18) hp19) hp20) hp21) hp22) hp23
  have hEqSum : (28 : ℝ) * (2 * h 38 - h 40 - h 29) + (11 : ℝ) * (2 * h 40 - h 41 - h 13) + (5 : ℝ) * (2 * h 41 - h 42 - h 56) + (8 : ℝ) * (h 1 - h 29) + (2 : ℝ) * (h 2 - h 3) + (23 : ℝ) * (h 4 - h 9) + (12 : ℝ) * (h 8 - h 19) + (-11 : ℝ) * (h 8 - h 48) + (-2 : ℝ) * (h 19 - h 22) + (27 : ℝ) * (h 19 - h 55) + (-1 : ℝ) * (h 24 - h 25) + (-1 : ℝ) * (h 24 - h 58) + (4 : ℝ) * (h 26 - h 27) + (-2 : ℝ) * (h 29 - h 45) + (-1 : ℝ) * (h 48 - h 51) + (2 : ℝ) * (h 5 - h 31) + (-1 : ℝ) * (h 10 - h 38) + (10 : ℝ) * (h 17 - h 20) + (-1 : ℝ) * (h 21 - h 23) + (-1 : ℝ) * (h 30 - h 46) + (5 : ℝ) * (h 37 - h 49) + (1 : ℝ) * (h 54 - h 57) + (-6 : ℝ) * (h 14 - h 40) + (1 : ℝ) * (h 16 - h 18) + (-2 : ℝ) * (h 33 - h 39) + (1 : ℝ) * (h 36 - h 47) + (-5 : ℝ) * (h 43 - h 44) + (1 : ℝ) * (h 43 - h 50) + (-5 : ℝ) * (h 44 - h 56) = 0 := by
    rw [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz11, hz12, hz13, hz14, hz15, hz16, hz17, hz18, hz19, hz20, hz21, hz22, hz23, hz24, hz25, hz26, hz27, hz28]; ring
  have hId :
      ((10 : ℝ) * (h 1 + h 48 - h 49 - h 0) + (2 : ℝ) * (h 2 + h 9 - h 11 - h 0) + (11 : ℝ) * (h 4 + h 9 - h 13 - h 0) + (12 : ℝ) * (h 4 + h 19 - h 20 - h 0) + (2 : ℝ) * (h 6 + h 45 - h 32 - h 0) + (1 : ℝ) * (h 8 + h 58 - h 57 - h 0) + (2 : ℝ) * (h 9 + h 22 - h 12 - h 0) + (1 : ℝ) * (h 19 + h 25 - h 21 - h 0) + (4 : ℝ) * (h 24 + h 26 - h 20 - h 28) + (4 : ℝ) * (h 28 + h 52 - h 53 - h 0) + (1 : ℝ) * (h 29 + h 51 - h 35 - h 0) + (1 : ℝ) * (h 52 + h 54 - h 50 - h 59) + (1 : ℝ) * (h 59 + h 46 - h 47 - h 0) + (2 : ℝ) * (h 5 + h 11 - h 15 - h 1) + (1 : ℝ) * (h 7 + h 23 - h 18 - h 6) + (2 : ℝ) * (h 12 + h 34 - h 42 - h 3) + (6 : ℝ) * (h 17 + h 20 - h 14 - h 24) + (4 : ℝ) * (h 17 + h 53 - h 43 - h 27) + (1 : ℝ) * (h 35 + h 15 - h 42 - h 6) + (5 : ℝ) * (h 37 + h 49 - h 33 - h 52) + (1 : ℝ) * (h 16 + h 39 - h 42 - h 10) + (2 : ℝ) * (h 32 + h 33 - h 34 - h 31) + (1 : ℝ) * (h 33 + h 39 - h 41 - h 30) + (1 : ℝ) * (h 36 + h 15 - h 42 - h 7)) - ((28 : ℝ) * (2 * h 38 - h 40 - h 29) + (11 : ℝ) * (2 * h 40 - h 41 - h 13) + (5 : ℝ) * (2 * h 41 - h 42 - h 56) + (8 : ℝ) * (h 1 - h 29) + (2 : ℝ) * (h 2 - h 3) + (23 : ℝ) * (h 4 - h 9) + (12 : ℝ) * (h 8 - h 19) + (-11 : ℝ) * (h 8 - h 48) + (-2 : ℝ) * (h 19 - h 22) + (27 : ℝ) * (h 19 - h 55) + (-1 : ℝ) * (h 24 - h 25) + (-1 : ℝ) * (h 24 - h 58) + (4 : ℝ) * (h 26 - h 27) + (-2 : ℝ) * (h 29 - h 45) + (-1 : ℝ) * (h 48 - h 51) + (2 : ℝ) * (h 5 - h 31) + (-1 : ℝ) * (h 10 - h 38) + (10 : ℝ) * (h 17 - h 20) + (-1 : ℝ) * (h 21 - h 23) + (-1 : ℝ) * (h 30 - h 46) + (5 : ℝ) * (h 37 - h 49) + (1 : ℝ) * (h 54 - h 57) + (-6 : ℝ) * (h 14 - h 40) + (1 : ℝ) * (h 16 - h 18) + (-2 : ℝ) * (h 33 - h 39) + (1 : ℝ) * (h 36 - h 47) + (-5 : ℝ) * (h 43 - h 44) + (1 : ℝ) * (h 43 - h 50) + (-5 : ℝ) * (h 44 - h 56)) + 47 * h 0 =
      39 * h 29 + 27 * h 55 - (57 * h 38 - 38 * h 9) := by ring
  have hMain : 57 * h 38 - 38 * h 9 ≤ 39 * h 29 + 27 * h 55 := by
    linarith [hSubSum, hEqSum, hId, c.h0]
  have hScaled : 3 * h 38 - 2 * h 9 ≤ (66 / 19 : ℝ) * n := by
    linarith [hMain, hCapU, hCapUpV]
  refine ⟨hMain, hScaled, ?_, ?_, ?_⟩ <;> norm_num

end Dec2026Bounds.GhzZ4ZeroSum
