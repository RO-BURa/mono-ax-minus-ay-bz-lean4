/-
  MonoDiff.Defs — the discrete problem for  a x − a y = b z.

    monoTriples a b n col = #{(x, y, z) ∈ [1, n]³ : a x = a y + b z, x, y, z of one colour}
    Mmin a b n            = min over all 2-colourings of [1, n]
    Lstar a b n           = Σ_{s = 1}^{⌊n/a²⌋} (⌊n/a⌋ − b s)    (value of `colMul a`)

  For gcd(a, b) = 1 every solution has z = a t and x = y + b t with 1 ≤ t ≤ T := ⌊n/a⌋
  (`monoTriples_eq_sum`), so the count is a sum over t of pairs at gap b t whose colour
  is the colour of a t.
-/
import Mathlib

open Finset

noncomputable section

namespace MonoDiff

/-- ordered monochromatic solutions `(x, y, z) ∈ [1, n]³` of `a x − a y = b z` -/
def monoTriples (a b n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => a * t.1 = a * t.2.1 + b * t.2.2 ∧ col t.1 = col t.2.1 ∧ col t.2.1 = col t.2.2)).card

/-- the minimum over all 2-colourings -/
def Mmin (a b n : ℕ) : ℕ := sInf {m | ∃ col : ℕ → Bool, monoTriples a b n col = m}

/-- the conjectured (and, for `a ≥ 5b + 2`, proved) minimum -/
def Lstar (a b n : ℕ) : ℕ := ∑ s ∈ Icc 1 (n / a / a), (n / a - b * s)

/-- the extremal colouring: multiples of `a` red (`true`), everything else blue -/
def colMul (a : ℕ) : ℕ → Bool := fun x => decide (a ∣ x)

/-- pairs `(y, y + g)` in `[1, n]` with both ends of colour `c` -/
def pairs (n g : ℕ) (col : ℕ → Bool) (c : Bool) : ℕ :=
  ((Icc 1 (n - g)).filter (fun y => col y = c ∧ col (y + g) = c)).card

/-- number of red (`true`) points in `[1, n]` -/
def redCount (n : ℕ) (col : ℕ → Bool) : ℕ := ((Icc 1 n).filter (fun y => col y = true)).card

/-- the gap-`g` minimum `min(S_R(g), S_B(g))` as an integer -/
def pmin (n g : ℕ) (col : ℕ → Bool) : ℤ := min (pairs n g col true : ℤ) (pairs n g col false)

end MonoDiff
