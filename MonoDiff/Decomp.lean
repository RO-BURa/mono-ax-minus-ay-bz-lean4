/-
  MonoDiff.Decomp — solutions as (t, y) and the colour swap.

  If gcd(a, b) = 1 and a x = a y + b z, then a ∣ z; writing z = a t gives x = y + b t, and
  1 ≤ t ≤ ⌊n/a⌋.  Hence (`monoTriples_eq_sum`)
        monoTriples a b n col = Σ_{t = 1}^{⌊n/a⌋} pairs n (b t) col (col (a t)).
-/
import MonoDiff.Defs

open Finset

noncomputable section

namespace MonoDiff

theorem monoTriples_eq_sum {a b n : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b) (col : ℕ → Bool) :
    monoTriples a b n col = ∑ t ∈ Icc 1 (n / a), pairs n (b * t) col (col (a * t)) := by
  unfold monoTriples
  rw [card_eq_sum_card_fiberwise (f := fun x => x.2.2 / a) (t := Icc 1 (n / a))]
  · apply sum_congr rfl
    intro t ht
    rw [mem_Icc] at ht
    have hat : a * t ≤ n := by
      have := (Nat.le_div_iff_mul_le ha).1 ht.2
      linarith [mul_comm a t]
    have hat1 : 1 ≤ a * t := Nat.mul_pos ha ht.1
    unfold pairs
    symm
    apply card_bij (fun y _ => (y + b * t, y, a * t))
    · intro y hy
      simp only [mem_filter, mem_Icc, mem_product] at hy ⊢
      obtain ⟨⟨hy1, hy2⟩, hc1, hc2⟩ := hy
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨hy1, by omega⟩, ⟨hat1, hat⟩⟩, by ring,
        hc2.trans hc1.symm, hc1⟩, Nat.mul_div_cancel_left t ha⟩
    · intro y1 _ y2 _ h
      simp only [Prod.mk.injEq] at h
      exact h.2.1
    · intro x hx
      simp only [mem_filter, mem_Icc, mem_product] at hx
      obtain ⟨⟨⟨⟨hx1, hx1'⟩, ⟨hx2, hx2'⟩, ⟨hx3, hx3'⟩⟩, heq, hc1, hc2⟩, hft⟩ := hx
      have hdvd : a ∣ x.2.2 := by
        have : a ∣ b * x.2.2 := ⟨x.1 - x.2.1, by rw [Nat.mul_sub, heq]; omega⟩
        exact hab.dvd_of_dvd_mul_left this
      obtain ⟨c, hc⟩ := hdvd
      have hct : c = t := by rw [← hft, hc, Nat.mul_div_cancel_left c ha]
      subst hct
      have hx1eq : x.1 = x.2.1 + b * c := by
        apply Nat.eq_of_mul_eq_mul_left ha
        rw [heq, hc]; ring
      refine ⟨x.2.1, ?_, ?_⟩
      · simp only [mem_filter, mem_Icc]
        refine ⟨⟨hx2, by omega⟩, ?_, ?_⟩
        · rw [← hc]; exact hc2
        · rw [← hx1eq, ← hc]; exact hc1.trans hc2
      · ext
        · exact hx1eq.symm
        · rfl
        · exact hc.symm
  · intro x hx
    have hx' := mem_filter.1 hx
    simp only [mem_Icc, mem_product] at hx' ⊢
    obtain ⟨⟨⟨hx1, hx1'⟩, ⟨hx2, hx2'⟩, ⟨hx3, hx3'⟩⟩, heq, _, _⟩ := hx'
    have hdvd : a ∣ x.2.2 := by
      have : a ∣ b * x.2.2 := ⟨x.1 - x.2.1, by rw [Nat.mul_sub, heq]; omega⟩
      exact hab.dvd_of_dvd_mul_left this
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, Nat.mul_div_cancel_left c ha, Finset.mem_coe, mem_Icc]
    constructor
    · rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; omega
      · exact h0
    · rw [Nat.le_div_iff_mul_le ha]; linarith [mul_comm a c]

/-- swapping the two colours does not change the count -/
theorem monoTriples_not (a b n : ℕ) (col : ℕ → Bool) :
    monoTriples a b n (fun x => !col x) = monoTriples a b n col := by
  unfold monoTriples
  congr 1
  apply filter_congr
  intro x _
  cases h1 : col x.1 <;> cases h2 : col x.2.1 <;> cases h3 : col x.2.2 <;> simp [h1, h2, h3]

theorem redCount_not (n : ℕ) (col : ℕ → Bool) :
    redCount n (fun x => !col x) + redCount n col = n := by
  unfold redCount
  have h := card_filter_add_card_filter_not (s := Icc 1 n) (fun y => col y = true)
  rw [Nat.card_Icc] at h
  have e : (Icc 1 n).filter (fun y => (!col y) = true) = (Icc 1 n).filter (fun y => ¬ col y = true) := by
    apply filter_congr; intro y _; cases col y <;> simp
  rw [e]; omega

end MonoDiff
