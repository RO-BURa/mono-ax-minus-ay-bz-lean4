/-
  MonoDiff.Fejer — a Fejér-type lower bound for agreements along an arithmetic progression.

  With σ(y) = ±1 on [1, n] (red / blue) and 0 outside, and windows {m, m + b, …, m + bT},
        0 ≤ Σ_m (Σ_{j=0}^{T} σ(m + b j))²  = (T + 1) n + 2 Σ_{t=1}^{T} (T + 1 − t) C(b t),
  where C(g) = Σ_y σ(y) σ(y + g) = 2 (S_R(g) + S_B(g)) − (n − g).  Hence (`fejer`)
        2 Σ_{t=1}^{T} (T + 1 − t) (n − b t) − (T + 1) n ≤ 4 Σ_{t=1}^{T} (T + 1 − t) (S_R + S_B)(b t).
-/
import MonoDiff.Pairs

open Finset

noncomputable section

namespace MonoDiff

/-- signed colour on `ℤ`: `+1` red, `−1` blue inside `[1, n]`, `0` outside -/
def sgn (n : ℕ) (col : ℕ → Bool) (y : ℤ) : ℤ :=
  if 1 ≤ y ∧ y ≤ n then (if col y.toNat then 1 else -1) else 0

lemma sgn_out {n : ℕ} {col : ℕ → Bool} {y : ℤ} (h : ¬ (1 ≤ y ∧ y ≤ (n : ℤ))) :
    sgn n col y = 0 := by
  simp [sgn, h]

/-- correlation `C(g) = Σ_{y ∈ [1, n]} σ(y) σ(y + g)` -/
def corr (n : ℕ) (col : ℕ → Bool) (g : ℤ) : ℤ :=
  ∑ y ∈ Icc (1 : ℤ) n, sgn n col y * sgn n col (y + g)

/-- two index sets that both contain the support give the same sum -/
lemma sum_eq_of_support (s₁ s₂ : Finset ℤ) (f : ℤ → ℤ) (h : ∀ y, f y ≠ 0 → y ∈ s₁ ∧ y ∈ s₂) :
    ∑ y ∈ s₁, f y = ∑ y ∈ s₂, f y := by
  have h1 : ∑ y ∈ s₁ ∩ s₂, f y = ∑ y ∈ s₁, f y :=
    sum_subset inter_subset_left (fun y hy hn => by
      by_contra hne; exact hn (mem_inter.2 ⟨hy, (h y hne).2⟩))
  have h2 : ∑ y ∈ s₁ ∩ s₂, f y = ∑ y ∈ s₂, f y :=
    sum_subset inter_subset_right (fun y hy hn => by
      by_contra hne; exact hn (mem_inter.2 ⟨(h y hne).1, hy⟩))
  rw [← h1, h2]

/-- the product `σ(y) σ(y + g)` vanishes unless `y` and `y + g` lie in `[1, n]` -/
lemma sgn_prod_ne {n : ℕ} {col : ℕ → Bool} {y g : ℤ} (h : sgn n col y * sgn n col (y + g) ≠ 0) :
    (1 ≤ y ∧ y ≤ (n : ℤ)) ∧ (1 ≤ y + g ∧ y + g ≤ (n : ℤ)) := by
  constructor
  · by_contra h1; exact h (by rw [sgn_out h1, zero_mul])
  · by_contra h1; exact h (by rw [sgn_out h1, mul_zero])

/-- shifting the summation variable -/
lemma sum_Icc_shift (f : ℤ → ℤ) (lo hi c : ℤ) :
    ∑ m ∈ Icc lo hi, f (m + c) = ∑ y ∈ Icc (lo + c) (hi + c), f y := by
  apply sum_nbij' (fun m => m + c) (fun y => y - c)
  · intro m hm; simp only [mem_Icc] at hm ⊢; omega
  · intro y hy; simp only [mem_Icc] at hy ⊢; omega
  · intro m _; ring
  · intro y _; ring
  · intro m _; rfl

lemma corr_neg {n : ℕ} (col : ℕ → Bool) (g : ℤ) : corr n col (-g) = corr n col g := by
  have h1 : corr n col (-g)
      = ∑ y ∈ Icc (1 : ℤ) n, (fun z => sgn n col z * sgn n col (z + g)) (y + -g) := by
    unfold corr; apply sum_congr rfl; intro y _
    simp only; rw [mul_comm]; congr 2; ring
  rw [h1, sum_Icc_shift (fun z => sgn n col z * sgn n col (z + g))]
  unfold corr
  apply sum_eq_of_support
  intro y hy
  have := sgn_prod_ne hy
  simp only [mem_Icc]; omega

/-- one pair of window positions `j, k ≤ T` contributes the correlation at `b (k − j)` -/
lemma window_pair {n : ℕ} (col : ℕ → Bool) (b T j k : ℤ) (hj0 : 0 ≤ b * j) (hjT : b * j ≤ b * T) :
    ∑ m ∈ Icc (1 - b * T) (n : ℤ), sgn n col (m + b * j) * sgn n col (m + b * k)
      = corr n col (b * k - b * j) := by
  have e : ∀ m : ℤ, sgn n col (m + b * j) * sgn n col (m + b * k)
      = (fun y => sgn n col y * sgn n col (y + (b * k - b * j))) (m + b * j) := by
    intro m; simp only; congr 2; ring
  simp only [e]
  rw [sum_Icc_shift (fun y => sgn n col y * sgn n col (y + (b * k - b * j)))]
  unfold corr
  apply sum_eq_of_support
  intro y hy
  have := sgn_prod_ne hy
  simp only [mem_Icc]; omega

/-- the sum of squares of window sums, expanded -/
lemma window_sq {n : ℕ} (col : ℕ → Bool) (b T : ℕ) :
    ∑ m ∈ Icc (1 - (b : ℤ) * T) (n : ℤ), (∑ j ∈ range (T + 1), sgn n col (m + b * (j : ℤ))) ^ 2
      = ∑ j ∈ range (T + 1), ∑ k ∈ range (T + 1), corr n col (b * (k : ℤ) - b * (j : ℤ)) := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  have hjT : j ≤ T := by simp only [mem_range] at hj; omega
  apply window_pair col (b : ℤ) T j k (by positivity)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hjT) (by positivity)

/-- reflection `j ↦ N − j` -/
lemma sum_range_reflect_Icc (g : ℤ → ℤ) (N : ℕ) :
    ∑ j ∈ range N, g ((N : ℤ) - j) = ∑ t ∈ Icc 1 N, g (t : ℤ) := by
  apply sum_nbij' (fun j => N - j) (fun t => N - t)
  · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
  · intro t ht; simp only [mem_range, mem_Icc] at ht ⊢; omega
  · intro j hj; simp only [mem_range] at hj; omega
  · intro t ht; simp only [mem_Icc] at ht; omega
  · intro j hj
    simp only [mem_range] at hj
    rw [Nat.cast_sub hj.le]

/-- `Σ_{j,k ≤ T} f(k − j) = (T + 1) f(0) + 2 Σ_{t=1}^{T} (T + 1 − t) f(t)` for even `f` -/
lemma double_sum (f : ℤ → ℤ) (hf : ∀ x, f (-x) = f x) (T : ℕ) :
    ∑ j ∈ range (T + 1), ∑ k ∈ range (T + 1), f ((k : ℤ) - j)
      = ((T : ℤ) + 1) * f 0 + 2 * ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t) * f t := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hrow : ∀ j ∈ range (T + 1), ∑ k ∈ range (T + 1 + 1), f ((k : ℤ) - j)
        = ∑ k ∈ range (T + 1), f ((k : ℤ) - j) + f (((T + 1 : ℕ) : ℤ) - j) := by
      intro j _; rw [sum_range_succ]
    rw [sum_range_succ, sum_congr rfl hrow, sum_add_distrib, ih,
      sum_range_succ (fun k : ℕ => f ((k : ℤ) - ((T + 1 : ℕ) : ℤ))) (T + 1)]
    have hA : ∑ j ∈ range (T + 1), f (((T + 1 : ℕ) : ℤ) - j) = ∑ t ∈ Icc 1 (T + 1), f (t : ℤ) :=
      sum_range_reflect_Icc f (T + 1)
    have hB : ∑ k ∈ range (T + 1), f ((k : ℤ) - ((T + 1 : ℕ) : ℤ))
        = ∑ t ∈ Icc 1 (T + 1), f (t : ℤ) := by
      rw [← hA]; apply sum_congr rfl; intro k _; rw [← hf]; congr 1; ring
    have hC : ∑ t ∈ Icc 1 (T + 1), (((T + 1 : ℕ) : ℤ) + 1 - t) * f t
        = ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t) * f t + ∑ t ∈ Icc 1 (T + 1), f (t : ℤ) := by
      have h1 : ∑ t ∈ Icc 1 (T + 1), (((T + 1 : ℕ) : ℤ) + 1 - t) * f t
          = ∑ t ∈ Icc 1 (T + 1), (((T : ℤ) + 1 - t) * f t + f t) := by
        apply sum_congr rfl; intro t _; push_cast; ring
      rw [h1, sum_add_distrib, sum_Icc_succ_top (by omega)]
      push_cast; ring
    rw [hA, hB, hC]
    simp only [sub_self]
    push_cast; ring

/-- at a gap `0 ≤ g ≤ n` the correlation is `2 (S_R + S_B)(g) − (n − g)` -/
lemma corr_nat {n g : ℕ} (hg : g ≤ n) (col : ℕ → Bool) :
    corr n col (g : ℤ) = 2 * ((pairs n g col true : ℤ) + pairs n g col false) - ((n : ℤ) - g) := by
  rw [agree_eq]
  have hsupp : corr n col g = ∑ y ∈ Icc (1 : ℤ) ((n : ℤ) - g), sgn n col y * sgn n col (y + g) := by
    unfold corr; apply sum_eq_of_support; intro y hy
    have := sgn_prod_ne hy; simp only [mem_Icc]; omega
  have hcast : ∑ y ∈ Icc (1 : ℤ) ((n : ℤ) - g), sgn n col y * sgn n col (y + g)
      = ∑ y ∈ Icc 1 (n - g), sgn n col (y : ℤ) * sgn n col ((y : ℤ) + g) := by
    apply sum_nbij' (fun y : ℤ => y.toNat) (fun y : ℕ => (y : ℤ))
    · intro y hy; simp only [mem_Icc] at hy ⊢; omega
    · intro y hy; simp only [mem_Icc] at hy ⊢; omega
    · intro y hy; simp only [mem_Icc] at hy; omega
    · intro y _; simp
    · intro y hy; simp only [mem_Icc] at hy; rw [Int.toNat_of_nonneg (by omega)]
  have hpt : ∀ y ∈ Icc 1 (n - g), sgn n col (y : ℤ) * sgn n col ((y : ℤ) + g)
      = 2 * (if col y = col (y + g) then (1 : ℤ) else 0) - 1 := by
    intro y hy
    simp only [mem_Icc] at hy
    have h1 : sgn n col (y : ℤ) = if col y then 1 else -1 := by
      unfold sgn; rw [ite_eq_left (by omega)]; simp
    have h2 : sgn n col ((y : ℤ) + g) = if col (y + g) then 1 else -1 := by
      have ht : ((y : ℤ) + g).toNat = y + g := by omega
      unfold sgn; rw [ite_eq_left (by omega), ht]
    rw [h1, h2]; cases col y <;> cases col (y + g) <;> norm_num
  rw [hsupp, hcast, sum_congr rfl hpt, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc,
    nsmul_eq_mul, mul_one]
  have : ((n - g + 1 - 1 : ℕ) : ℤ) = (n : ℤ) - g := by omega
  rw [this]

lemma corr_zero (n : ℕ) (col : ℕ → Bool) : corr n col 0 = n := by
  have h := corr_nat (Nat.zero_le n) col
  rw [agree_eq] at h
  simp only [Nat.cast_zero, Nat.sub_zero, add_zero, ite_true, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one, sub_zero] at h
  rw [h]; ring

/-- **Fejér bound.** For `b T ≤ n`, with weights `W_t = T + 1 − t`:
    `2 Σ W_t (n − b t) − (T + 1) n ≤ 4 Σ W_t (S_R + S_B)(b t)`. -/
theorem fejer {n b T : ℕ} (hbT : b * T ≤ n) (col : ℕ → Bool) :
    2 * ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t) * ((n : ℤ) - b * t) - ((T : ℤ) + 1) * n
      ≤ 4 * ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t)
          * ((pairs n (b * t) col true : ℤ) + pairs n (b * t) col false) := by
  have h0 : 0 ≤ ∑ m ∈ Icc (1 - (b : ℤ) * T) (n : ℤ),
      (∑ j ∈ range (T + 1), sgn n col (m + b * (j : ℤ))) ^ 2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  rw [window_sq] at h0
  have e : ∑ j ∈ range (T + 1), ∑ k ∈ range (T + 1), corr n col (b * (k : ℤ) - b * (j : ℤ))
      = ∑ j ∈ range (T + 1), ∑ k ∈ range (T + 1),
          (fun x : ℤ => corr n col (b * x)) ((k : ℤ) - j) := by
    apply sum_congr rfl; intro j _; apply sum_congr rfl; intro k _
    simp only; congr 1; ring
  rw [e, double_sum (fun x : ℤ => corr n col (b * x))
    (by intro x; show corr n col (b * -x) = corr n col (b * x); rw [show (b : ℤ) * -x = -(b * x) by ring, corr_neg]) T] at h0
  rw [mul_zero, corr_zero] at h0
  have hW : ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t) * corr n col (b * (t : ℤ))
      = 2 * ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t)
          * ((pairs n (b * t) col true : ℤ) + pairs n (b * t) col false)
        - ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t) * ((n : ℤ) - b * t) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t ht
    simp only [mem_Icc] at ht
    have hbt : b * t ≤ n := le_trans (Nat.mul_le_mul_left _ ht.2) hbT
    have := corr_nat hbt col
    push_cast at this
    rw [this]; ring
  rw [hW] at h0
  linarith

end MonoDiff
