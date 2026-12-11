/-
  MonoDiff.Multiples — the pairs that the multiples-of-`a` colouring keeps.

  With `T = ⌊n/a⌋`, `E = ⌊T/a⌋` and `k` the number of blue points among `a, 2a, …, Ta`:
        ∑_{t=1}^{T} S_R(b t) ≥ L* − 2 k E                (`mult_bound`).
  Only the gaps `b t` with `t = a u` (`1 ≤ u ≤ E`) are used, and only the pairs
  `(a s, a (s + b u))` inside them.
-/
import MonoDiff.Pairs

open Finset

noncomputable section

namespace MonoDiff

/-- number of blue points among `a, 2a, …, (n / a) a` -/
def blueMult (a n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((Icc 1 (n / a)).filter (fun t => col (a * t) = false)).card

lemma sum_Icc_id_two (E : ℕ) : 2 * ∑ s ∈ Icc 1 E, (s : ℤ) = (E : ℤ) * (E + 1) := by
  induction E with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih]; push_cast; ring

/-- pairs of red multiples sit inside the red pairs at gap `b (a u)` -/
lemma mult_pairs_le {a b n u : ℕ} (ha : 0 < a) (col : ℕ → Bool) :
    ((Icc 1 (n / a - b * u)).filter
        (fun s => col (a * s) = true ∧ col (a * (s + b * u)) = true)).card
      ≤ pairs n (b * (a * u)) col true := by
  unfold pairs
  apply card_le_card_of_injOn (fun s => a * s)
  · intro s hs
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at hs ⊢
    have h1 : a * (n / a) ≤ n := Nat.mul_div_le n a
    have h2 : a * s ≤ a * (n / a - b * u) := Nat.mul_le_mul_left _ hs.1.2
    have h3 : a * (n / a - b * u) = a * (n / a) - a * (b * u) := Nat.mul_sub _ _ _
    have h4 : b * (a * u) = a * (b * u) := by ring
    have h5 : 1 ≤ a * s := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have h6 : a * (s + b * u) = a * s + b * (a * u) := by ring
    refine ⟨⟨h5, by omega⟩, hs.2.1, ?_⟩
    rw [← h6]; exact hs.2.2
  · intro s1 _ s2 _ h
    exact Nat.eq_of_mul_eq_mul_left ha h

/-- for one `u`: at least `(T − b u) − 2k` pairs of red multiples -/
lemma mult_pairs_ge {a b n u : ℕ} (hu : b * u ≤ n / a) (col : ℕ → Bool) :
    ((n / a - b * u : ℕ) : ℤ) - 2 * blueMult a n col
      ≤ ((Icc 1 (n / a - b * u)).filter
          (fun s => col (a * s) = true ∧ col (a * (s + b * u)) = true)).card := by
  set S := Icc 1 (n / a - b * u) with hS
  have hcard : (S.card : ℤ) = ((n / a - b * u : ℕ) : ℤ) := by rw [hS, Nat.card_Icc]; simp
  -- blue among the left ends
  have hL : (S.filter (fun s => col (a * s) = false)).card ≤ blueMult a n col := by
    unfold blueMult
    apply card_le_card; apply monotone_filter_left
    intro s hs; simp only [hS, mem_Icc] at hs ⊢; omega
  -- blue among the right ends
  have hR : (S.filter (fun s => col (a * (s + b * u)) = false)).card ≤ blueMult a n col := by
    unfold blueMult
    apply card_le_card_of_injOn (fun s => s + b * u)
    · intro s hs
      simp only [hS, coe_filter, Set.mem_ofPred_eq, mem_Icc] at hs ⊢
      exact ⟨⟨by omega, by omega⟩, hs.2⟩
    · intro s1 _ s2 _ h; simpa using h
  have hL' : ((S.filter (fun s => col (a * s) = false)).card : ℤ) ≤ blueMult a n col := by
    exact_mod_cast hL
  have hR' : ((S.filter (fun s => col (a * (s + b * u)) = false)).card : ℤ) ≤ blueMult a n col := by
    exact_mod_cast hR
  rw [card_filter_int] at hL' hR' ⊢
  rw [← hcard, card_eq_sum_ones, Nat.cast_sum]
  have hpt : ∀ s ∈ S, ((1 : ℕ) : ℤ) - (if col (a * s) = false then (1 : ℤ) else 0)
      - (if col (a * (s + b * u)) = false then (1 : ℤ) else 0)
      ≤ if col (a * s) = true ∧ col (a * (s + b * u)) = true then (1 : ℤ) else 0 := by
    intro s _
    cases col (a * s) <;> cases col (a * (s + b * u)) <;> simp
  have := sum_le_sum hpt
  rw [sum_sub_distrib, sum_sub_distrib] at this
  linarith

/-- `L* − 2 k E ≤ ∑_{t ≤ T} S_R(b t)` -/
theorem mult_bound {a b n : ℕ} (ha : 0 < a) (hab : b ≤ a) (col : ℕ → Bool) :
    (Lstar a b n : ℤ) - 2 * ((n / a / a : ℕ) : ℤ) * blueMult a n col
      ≤ ∑ t ∈ Icc 1 (n / a), (pairs n (b * t) col true : ℤ) := by
  -- restrict to `t = a u`
  have hsub : ∑ u ∈ Icc 1 (n / a / a), (pairs n (b * (a * u)) col true : ℤ)
      ≤ ∑ t ∈ Icc 1 (n / a), (pairs n (b * t) col true : ℤ) := by
    rw [← sum_image (s := Icc 1 (n / a / a)) (g := fun u => a * u)
      (f := fun t => (pairs n (b * t) col true : ℤ))]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        simp only [mem_image, mem_Icc] at ht ⊢
        obtain ⟨u, hu, rfl⟩ := ht
        have := (Nat.le_div_iff_mul_le ha).1 hu.2
        have h1 : 1 ≤ a * u := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
        constructor
        · exact h1
        · rw [mul_comm]; exact this
      · intro t _ _; positivity
    · intro u1 _ u2 _ h; exact Nat.eq_of_mul_eq_mul_left ha h
  -- each `u` contributes at least `(T − b u) − 2k`
  have hterm : ∀ u ∈ Icc 1 (n / a / a),
      ((n / a - b * u : ℕ) : ℤ) - 2 * blueMult a n col ≤ (pairs n (b * (a * u)) col true : ℤ) := by
    intro u hu
    simp only [mem_Icc] at hu
    have hau : a * u ≤ n / a := by
      have := (Nat.le_div_iff_mul_le ha).1 hu.2; rw [mul_comm]; exact this
    have hbu : b * u ≤ n / a := le_trans (Nat.mul_le_mul_right _ hab) hau
    have h1 := mult_pairs_ge (a := a) (n := n) hbu col
    have h2 : (((Icc 1 (n / a - b * u)).filter
        (fun s => col (a * s) = true ∧ col (a * (s + b * u)) = true)).card : ℤ)
          ≤ pairs n (b * (a * u)) col true := by exact_mod_cast mult_pairs_le ha col
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
  have hL : (Lstar a b n : ℤ) = ∑ u ∈ Icc 1 (n / a / a), ((n / a - b * u : ℕ) : ℤ) := by
    unfold Lstar; push_cast; rfl
  rw [hL]
  have : ((n / a / a + 1 - 1 : ℕ) : ℤ) = ((n / a / a : ℕ) : ℤ) := by simp
  rw [this] at hsum
  linarith

end MonoDiff
