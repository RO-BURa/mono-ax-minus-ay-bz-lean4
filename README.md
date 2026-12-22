**English** | [한국어](README.ko.md)

# a(x − y) = bz: the exact minimum for a ≥ 3b + 3 — Lean 4 formalisation

This repository formalises in Lean 4 + Mathlib the exact value of the minimum number of monochromatic solutions of a x − a y = b z in a 2-colouring of {1, …, n}, for coprime a, b with a ≥ 3b + 3 and **every** n. The case b = 1 is the equation ax − ay = z, settled here for every a ≥ 6.

**Result.** For b ≥ 1, a ≥ 3b + 3 and gcd(a, b) = 1, and every n,

  M(a, b, n) = L*(a, b, n) = Σ_{s=1}^{⌊n/a²⌋} (⌊n/a⌋ − b s),

and the minimum is attained by colouring the multiples of a red and everything else blue. L* ≈ (2a − b) n² / (2a⁴). There are no assumptions and no `sorry`.

## What is proved

M(a, b, n) is the minimum over all 2-colourings of {1, …, n}; the objects counted are the monochromatic ordered solutions (x, y, z) ∈ [1, n]³ of a x = a y + b z.

```lean
/-- the main theorem: b ≥ 1, a ≥ 3b + 3, gcd(a, b) = 1, every n -/
theorem MonoDiff.Mmin_eq {a b n : ℕ} (hb : 1 ≤ b) (hab : 3 * b + 3 ≤ a) (hcop : Nat.Coprime a b) :
    Mmin a b n = Lstar a b n

/-- ax − ay = z: every a ≥ 6 and every n -/
theorem MonoDiff.Mmin_eq_b1 {a n : ℕ} (ha : 6 ≤ a) : Mmin a 1 n = Lstar a 1 n

/-- lower bound for every colouring -/
theorem MonoDiff.lower_bound {a b n : ℕ} (hb : 1 ≤ b) (hab : 3 * b + 3 ≤ a) (hcop : Nat.Coprime a b)
    (col : ℕ → Bool) : Lstar a b n ≤ monoTriples a b n col

/-- the multiples colouring attains L* (only gcd(a, b) = 1 is needed) -/
theorem MonoDiff.monoTriples_colMul {a b n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b) :
    monoTriples a b n (colMul a) = Lstar a b n
```

**The definitions are these.** Whether the theorems state the problem correctly can be checked by reading `MonoDiff/Defs.lean` alone:

```lean
def monoTriples (a b n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => a * t.1 = a * t.2.1 + b * t.2.2 ∧ col t.1 = col t.2.1 ∧ col t.2.1 = col t.2.2)).card
def Mmin (a b n : ℕ) : ℕ := sInf {m | ∃ col : ℕ → Bool, monoTriples a b n col = m}
def Lstar (a b n : ℕ) : ℕ := ∑ s ∈ Icc 1 (n / a / a), (n / a - b * s)
def colMul (a : ℕ) : ℕ → Bool := fun x => decide (a ∣ x)
```

**Verification status.** There is no `sorry`. The only axioms used are Lean's three standard axioms (propext, Classical.choice, Quot.sound); see `#print axioms` in `MonoDiff/Check.lean`. The whole project was compiled from scratch.

**Context.** The equation is the case c = a of Thanatipanonda–Wong's ax + by = cz family (their conjecture for ax + by = az). For b = 1 the value was previously proved only for 3 ≤ a ≤ 7, with computer-assisted bounds (arXiv 2410.21651). The present result gives b = 1 for every a ≥ 6, so together the case ax − ay = z is settled for every a ≥ 3.

## Structure of the proof

Write T = ⌊n/a⌋, E = ⌊T/a⌋ = ⌊n/a²⌋, R the number of red points, and S_R(g), S_B(g) the numbers of red and blue pairs (y, y + g) in [1, n].

1. **Solutions as (t, y)** (`monoTriples_eq_sum`). If gcd(a, b) = 1 then a ∣ z; with z = a t, x = y + b t. So M = Σ_{t=1}^{T} S_{col(at)}(b t).
2. **Colour swap.** Swapping the colours does not change M (`monoTriples_not`), so we may assume 2R ≤ n. Put D = n − 2R ≥ 0.
3. **Two-colour cancellation** (`pairs_diff`). S_R(g) − S_B(g) = R₁ + R₂ − (n − g), where R₁, R₂ are red counts of two windows, each between R − g and R. Hence S_B(g) − S_R(g) ≥ n − g − 2R (`blue_minus_red`) and 2 min(S_R, S_B) ≥ S_R + S_B − D − g (`two_pmin`).
4. **Multiples** (`mult_bound`). Restricting to the gaps b a u and the pairs (a s, a(s + b u)) gives Σ_t S_R(b t) ≥ L* − 2kE, where k is the number of blue points among a, 2a, …, Ta.
5. **Case B** (D ≥ bT + 2E). Each blue a t costs at least n − bt − 2R ≥ 2E extra pairs, so M ≥ Σ_t S_R(bt) + 2kE ≥ L*.
6. **Case A** (D < bT + 2E). M ≥ Σ_t min(S_R, S_B)(bt). With σ = ±1 on [1, n] and 0 outside, expanding 0 ≤ Σ_m (σ(m) + σ(m + b) + … + σ(m + bT))² gives the Fejér bound (`fejer`) 2 Σ_t (T + 1 − t)(n − bt) − (T + 1)n ≤ 4 Σ_t (T + 1 − t)(S_R + S_B)(bt). Combined with step 3 and the weights T + 1 − t ≤ T + 1 this gives 8M ≥ nT − n − 2DT − bT(T + 2). The arithmetic lemma `arith` (this is where a ≥ 3b + 3 is used) turns this into M ≥ L*, using the closed form 2L* = 2ET − bE(E + 1) (`Lstar_two`).
7. **Upper bound** (`monoTriples_colMul`). For the multiples colouring, the pairs at gap b t are red pairs of multiples, which exist only when a ∣ t; their count is ⌊n/a⌋ − b u for t = a u.

## Differences from the document

- The write-up's Fejér version of case A has the asymptotic condition a³ − 3ba² − 12a + 4b > 0 for n ≥ n₀. The Lean proof uses an integer form of the same bound that holds for every n and needs a ≥ 3b + 3. This covers b = 1, a = 6 for every n. The earlier version of this repository used the simpler triangle bound (`triangle`, still in `Pairs.lean`) and needed a ≥ 5b + 2.
- The write-up's observation for a = 2 (a colouring below 3n²/32) is a numerical finding and is not formalised.

## Files

| File | Contents |
|---|---|
| `MonoDiff/Defs.lean` | Definitions `monoTriples`, `Mmin`, `Lstar`, `colMul`, `pairs`, `redCount`, `pmin` |
| `MonoDiff/Decomp.lean` | Solutions as (t, y) `monoTriples_eq_sum`, the colour swap `monoTriples_not`, `redCount_not` |
| `MonoDiff/Pairs.lean` | Two-colour cancellation `pairs_diff`, `blue_minus_red`, `two_pmin`, the triangle bound `triangle` |
| `MonoDiff/Multiples.lean` | Pairs of red multiples, `mult_bound`, `sum_Icc_id_two` |
| `MonoDiff/Fejer.lean` | Signed colour `sgn`, correlation `corr`, `corr_nat`, the Fejér bound `fejer` |
| `MonoDiff/Main.lean` | `arith`, `sum_W`, `sum_Wt`, `Lstar_two`, cases A and B `lower_of_half`, `lower_bound`, the upper bound `monoTriples_colMul`, `Mmin_eq`, `Mmin_eq_b1` |
| `MonoDiff/Check.lean` | `#check` and `#print axioms` |

## Build

```
lake exe cache get
lake build
lake env lean MonoDiff/Check.lean
```

- Uses Lean `v4.37.0-rc2` and Mathlib `f5b7d335` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), the same versions as `mono-axay-z-asymptotic-lean4`.
- A full compile on top of a cached Mathlib takes under a minute (7 files, about 930 lines).
- Other versions may turn deprecation warnings into errors, so keep the versions pinned.

**AI assistance.** This formalisation was developed with substantial help from an AI Assistant.
