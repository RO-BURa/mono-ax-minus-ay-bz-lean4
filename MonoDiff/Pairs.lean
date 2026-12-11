/-
  MonoDiff.Pairs — counting monochromatic pairs at a fixed gap g.

  2-colour cancellation (`pairs_diff`): for g ≤ n,
        S_R(g) − S_B(g) = R₁ + R₂ − (n − g),
  where R₁ = #red in [1, n − g], R₂ = #red in [g + 1, n]; both lie in [R − g, R] (`R1_*`, `R2_*`).
  Consequences: S_B − S_R ≥ (n − g) − 2R (`blue_minus_red`) and, when 2R ≤ n,
        2 min(S_R, S_B) ≥ S_R + S_B − (n − 2R) − g        (`two_pmin`).
  Triangle bound (`triangle`): for 2g ≤ n,
        n − 2g ≤ 2 (S_R(g) + S_B(g)) + (S_R(2g) + S_B(2g)).
-/
import MonoDiff.Decomp

open Finset

noncomputable section

namespace MonoDiff

/-- red points in `[1, n − g]` -/
def R1 (n g : ℕ) (col : ℕ → Bool) : ℕ := ((Icc 1 (n - g)).filter (fun y => col y = true)).card
/-- red points in `[g + 1, n]`, indexed by `y ↦ y + g` -/
def R2 (n g : ℕ) (col : ℕ → Bool) : ℕ := ((Icc 1 (n - g)).filter (fun y => col (y + g) = true)).card

lemma card_filter_int {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ((s.filter p).card : ℤ) = ∑ x ∈ s, if p x then (1 : ℤ) else 0 := by
  rw [card_filter]; push_cast; rfl

theorem pairs_diff {n g : ℕ} (hg : g ≤ n) (col : ℕ → Bool) :
    (pairs n g col true : ℤ) - pairs n g col false = R1 n g col + R2 n g col - (n - g) := by
  unfold pairs R1 R2
  simp only [card_filter_int]
  have hc : ((Icc 1 (n - g)).card : ℤ) = (n : ℤ) - g := by
    rw [Nat.card_Icc]; push_cast; omega
  rw [← hc, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  cases col y <;> cases col (y + g) <;> simp

lemma R1_le (n g : ℕ) (col : ℕ → Bool) : R1 n g col ≤ redCount n col := by
  unfold R1 redCount
  apply card_le_card
  apply monotone_filter_left
  intro y hy; simp only [mem_Icc] at hy ⊢; omega

lemma R2_le (n g : ℕ) (col : ℕ → Bool) : R2 n g col ≤ redCount n col := by
  unfold R2 redCount
  apply card_le_card_of_injOn (fun y => y + g)
  · intro y hy
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at hy ⊢
    exact ⟨⟨by omega, by omega⟩, hy.2⟩
  · intro y1 _ y2 _ h; simpa using h

lemma R1_ge (n g : ℕ) (col : ℕ → Bool) : redCount n col ≤ R1 n g col + g := by
  unfold R1 redCount
  have hsub : (Icc 1 n).filter (fun y => col y = true)
      ⊆ (Icc 1 (n - g)).filter (fun y => col y = true) ∪ Icc (n - g + 1) n := by
    intro y hy
    simp only [mem_filter, mem_Icc, mem_union] at hy ⊢
    by_cases h : y ≤ n - g
    · left; exact ⟨⟨hy.1.1, h⟩, hy.2⟩
    · right; omega
  have := card_le_card hsub
  have h2 := card_union_le ((Icc 1 (n - g)).filter (fun y => col y = true)) (Icc (n - g + 1) n)
  rw [Nat.card_Icc] at h2
  omega

lemma R2_ge (n g : ℕ) (col : ℕ → Bool) : redCount n col ≤ R2 n g col + g := by
  unfold R2 redCount
  have hsub : (Icc 1 n).filter (fun y => col y = true)
      ⊆ ((Icc 1 (n - g)).filter (fun y => col (y + g) = true)).image (fun y => y + g) ∪ Icc 1 g := by
    intro y hy
    simp only [mem_filter, mem_Icc, mem_union, mem_image] at hy ⊢
    by_cases h : g < y
    · left
      refine ⟨y - g, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rw [Nat.sub_add_cancel (by omega)]; exact hy.2
    · right; omega
  have := card_le_card hsub
  have h2 := card_union_le
    (((Icc 1 (n - g)).filter (fun y => col (y + g) = true)).image (fun y => y + g)) (Icc 1 g)
  have h3 := card_image_le (s := (Icc 1 (n - g)).filter (fun y => col (y + g) = true))
    (f := fun y => y + g)
  rw [Nat.card_Icc] at h2
  omega

/-- `S_B(g) − S_R(g) ≥ (n − g) − 2R` -/
theorem blue_minus_red {n g : ℕ} (hg : g ≤ n) (col : ℕ → Bool) :
    (n : ℤ) - g - 2 * redCount n col ≤ (pairs n g col false : ℤ) - pairs n g col true := by
  have h := pairs_diff hg col
  have h1 := R1_le n g col
  have h2 := R2_le n g col
  have : (R1 n g col : ℤ) ≤ redCount n col := by exact_mod_cast h1
  have : (R2 n g col : ℤ) ≤ redCount n col := by exact_mod_cast h2
  linarith

/-- `2 min(S_R, S_B) ≥ S_R + S_B − (n − 2R) − g` when `2R ≤ n` -/
theorem two_pmin {n g : ℕ} (hg : g ≤ n) (col : ℕ → Bool) (hR : 2 * redCount n col ≤ n) :
    (pairs n g col true : ℤ) + pairs n g col false - (n - 2 * redCount n col) - g
      ≤ 2 * pmin n g col := by
  have h := pairs_diff hg col
  have h1 : (R1 n g col : ℤ) ≤ redCount n col := by exact_mod_cast R1_le n g col
  have h2 : (R2 n g col : ℤ) ≤ redCount n col := by exact_mod_cast R2_le n g col
  have h3 : (redCount n col : ℤ) ≤ R1 n g col + g := by exact_mod_cast R1_ge n g col
  have h4 : (redCount n col : ℤ) ≤ R2 n g col + g := by exact_mod_cast R2_ge n g col
  have hR' : 2 * (redCount n col : ℤ) ≤ n := by exact_mod_cast hR
  unfold pmin
  rcases le_total (pairs n g col true : ℤ) (pairs n g col false) with hle | hle
  · rw [min_eq_left hle]; linarith
  · rw [min_eq_right hle]; linarith

lemma pmin_nonneg (n g : ℕ) (col : ℕ → Bool) : 0 ≤ pmin n g col := by
  unfold pmin; exact le_min (by positivity) (by positivity)

lemma pmin_le (n g : ℕ) (col : ℕ → Bool) (c : Bool) : pmin n g col ≤ pairs n g col c := by
  unfold pmin; cases c
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- agreements at gap `g`: `S_R(g) + S_B(g)` -/
lemma agree_eq (n g : ℕ) (col : ℕ → Bool) :
    (pairs n g col true : ℤ) + pairs n g col false
      = ∑ y ∈ Icc 1 (n - g), if col y = col (y + g) then (1 : ℤ) else 0 := by
  unfold pairs
  simp only [card_filter_int, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  cases col y <;> cases col (y + g) <;> simp

/-- the triangle bound: among `y, y + g, y + 2g` two points share a colour -/
theorem triangle {n g : ℕ} (hg : 2 * g ≤ n) (col : ℕ → Bool) :
    (n : ℤ) - 2 * g ≤ 2 * ((pairs n g col true : ℤ) + pairs n g col false)
      + ((pairs n (2 * g) col true : ℤ) + pairs n (2 * g) col false) := by
  rw [agree_eq, agree_eq]
  set s := Icc 1 (n - 2 * g) with hs
  have hcard : (s.card : ℤ) = (n : ℤ) - 2 * g := by
    rw [hs, Nat.card_Icc]; push_cast; omega
  -- pointwise pigeonhole
  have hpt : ∀ y ∈ s, (1 : ℤ) ≤ (if col y = col (y + g) then (1 : ℤ) else 0)
      + (if col (y + g) = col (y + g + g) then (1 : ℤ) else 0)
      + (if col y = col (y + 2 * g) then (1 : ℤ) else 0) := by
    intro y _
    have e : y + 2 * g = y + g + g := by ring
    rw [e]
    cases col y <;> cases col (y + g) <;> cases col (y + g + g) <;> simp
  have hsum := sum_le_sum hpt
  rw [sum_const, nsmul_eq_mul, mul_one, hcard, sum_add_distrib, sum_add_distrib] at hsum
  -- first sum ≤ agreements at gap g
  have hA1 : ∑ y ∈ s, (if col y = col (y + g) then (1 : ℤ) else 0)
      ≤ ∑ y ∈ Icc 1 (n - g), if col y = col (y + g) then (1 : ℤ) else 0 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro y hy; simp only [hs, mem_Icc] at hy ⊢; omega
    · intro y _ _; split_ifs <;> norm_num
  -- second sum: shift by g
  have hA2 : ∑ y ∈ s, (if col (y + g) = col (y + g + g) then (1 : ℤ) else 0)
      ≤ ∑ y ∈ Icc 1 (n - g), if col y = col (y + g) then (1 : ℤ) else 0 := by
    have himg : ∑ y ∈ s, (if col (y + g) = col (y + g + g) then (1 : ℤ) else 0)
        = ∑ y ∈ s.image (fun y => y + g), if col y = col (y + g) then (1 : ℤ) else 0 := by
      rw [sum_image]; intro y1 _ y2 _ h; simpa using h
    rw [himg]
    apply sum_le_sum_of_subset_of_nonneg
    · intro y hy
      simp only [hs, mem_image, mem_Icc] at hy ⊢
      obtain ⟨z, hz, rfl⟩ := hy; omega
    · intro y _ _; split_ifs <;> norm_num
  linarith

end MonoDiff
