/-
  MonoDiff.Main — the main theorem.

  For `b ≥ 1`, `a ≥ 5b + 2`, `gcd(a, b) = 1` and every `n`:
        min over 2-colourings of [1, n] of #monochromatic (x, y, z) with a(x − y) = b z  =  L*,
  attained by colouring the multiples of `a` red (`Mmin_eq`).
  Corollary (`Mmin_eq_b1`): the case `b = 1`, i.e. `ax − ay = z`, for every `a ≥ 7`.

  Lower bound, after swapping colours so that `2R ≤ n` (`D = n − 2R ≥ 0`):
  * case B (`D ≥ bT + 2E`): every blue `a t` costs at least `2E` extra pairs, so
    `M ≥ ∑ S_R(b t) + 2E k ≥ L*` by `mult_bound`;
  * case A (`D < bT + 2E`): `M ≥ ∑ pmin(b t)`, and `two_pmin` + `triangle` over the
    gaps `b h`, `2 b h` (`h ≤ H = ⌊T/2⌋`) give `6M ≥ H(n − 3D) − 3bH(H+1)`;
    `arith` closes the gap to `L*`.
-/
import MonoDiff.Multiples

open Finset

noncomputable section

namespace MonoDiff

/-- the arithmetic step of case A -/
lemma arith (a b T E H n D : ℤ) (hb : 1 ≤ b) (hab : 5 * b + 2 ≤ a) (hE : 1 ≤ E) (hET : a * E ≤ T)
    (hH : 2 * H ≤ T) (hH' : T ≤ 2 * H + 1) (hn : a * T ≤ n) (hD0 : 0 ≤ D)
    (hD : D + 1 ≤ b * T + 2 * E) :
    12 * E * T - 6 * b * E * (E + 1) ≤ 2 * (H * (n - 3 * D) - 3 * b * H * (H + 1)) := by
  have hH0 : 0 ≤ H := by nlinarith
  have h1 : H * (a * T) ≤ H * n := mul_le_mul_of_nonneg_left hn hH0
  have h2 : H * D ≤ H * (b * T + 2 * E - 1) := mul_le_mul_of_nonneg_left (by linarith) hH0
  have h3 : H * ((5 * b + 2) * T) ≤ H * (a * T) := mul_le_mul_of_nonneg_left (by nlinarith) hH0
  nlinarith [mul_nonneg hH0 (sub_nonneg.2 hH), mul_nonneg (sub_nonneg.2 hH') (sub_nonneg.2 hH),
    mul_nonneg (sub_nonneg.2 hE) (sub_nonneg.2 hb), mul_nonneg (sub_nonneg.2 hET) (sub_nonneg.2 hb),
    mul_nonneg (sub_nonneg.2 hET) (sub_nonneg.2 hE), mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hE),
    mul_nonneg (sub_nonneg.2 hH') hH0, mul_nonneg (sub_nonneg.2 hH') (sub_nonneg.2 hb)]

/-- closed form: `2 L* = 2 E T − b E (E + 1)` -/
lemma Lstar_two {a b n : ℕ} (ha : 0 < a) (hab : b ≤ a) :
    2 * (Lstar a b n : ℤ) = 2 * ((n / a / a : ℕ) : ℤ) * ((n / a : ℕ) : ℤ)
      - b * ((n / a / a : ℕ) : ℤ) * ((n / a / a : ℕ) + 1) := by
  have hL : (Lstar a b n : ℤ)
      = ∑ u ∈ Icc 1 (n / a / a), (((n / a : ℕ) : ℤ) - b * (u : ℤ)) := by
    unfold Lstar; push_cast
    apply sum_congr rfl
    intro u hu
    simp only [mem_Icc] at hu
    have hau : u * a ≤ n / a := (Nat.le_div_iff_mul_le ha).1 hu.2
    have : b * u ≤ n / a := le_trans (by nlinarith) hau
    push_cast [this]; ring
  rw [hL, sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_sum, mul_sub,
    show (2 : ℤ) * (b * ∑ u ∈ Icc 1 (n / a / a), (u : ℤ)) = b * (2 * ∑ u ∈ Icc 1 (n / a / a), (u : ℤ))
      by ring, sum_Icc_id_two]
  push_cast; ring

/-- the lower bound when red is the smaller colour -/
theorem lower_of_half {a b n : ℕ} (hb : 1 ≤ b) (hab : 5 * b + 2 ≤ a) (hcop : Nat.Coprime a b)
    (col : ℕ → Bool) (hR : 2 * redCount n col ≤ n) : Lstar a b n ≤ monoTriples a b n col := by
  have ha : 0 < a := by omega
  have hba : b ≤ a := by omega
  -- trivial when E = 0
  rcases Nat.eq_zero_or_pos (n / a / a) with hE0 | hE0
  · have : Lstar a b n = 0 := by unfold Lstar; rw [hE0]; simp
    rw [this]; exact Nat.zero_le _
  rw [monoTriples_eq_sum ha hcop]
  -- integer names
  set T : ℕ := n / a with hT
  set E : ℕ := n / a / a with hE
  set R : ℕ := redCount n col with hRdef
  have hET : a * E ≤ T := Nat.mul_div_le T a
  have hTn : a * T ≤ n := Nat.mul_div_le n a
  have hbT : b * T ≤ n := le_trans (Nat.mul_le_mul_right _ hba) hTn
  have hcast : ((∑ t ∈ Icc 1 T, pairs n (b * t) col (col (a * t)) : ℕ) : ℤ)
      = ∑ t ∈ Icc 1 T, (pairs n (b * t) col (col (a * t)) : ℤ) := by push_cast; rfl
  have h2L := Lstar_two (b := b) (n := n) ha hba
  rw [← hT, ← hE] at h2L
  suffices hZ : (Lstar a b n : ℤ) ≤ ∑ t ∈ Icc 1 T, (pairs n (b * t) col (col (a * t)) : ℤ) by
    rw [← hcast] at hZ; exact_mod_cast hZ
  by_cases hcase : (b : ℤ) * T + 2 * E ≤ (n : ℤ) - 2 * R
  · -- case B
    have hpt : ∀ t ∈ Icc 1 T, (pairs n (b * t) col true : ℤ)
        + 2 * (E : ℤ) * (if col (a * t) = false then (1 : ℤ) else 0)
        ≤ (pairs n (b * t) col (col (a * t)) : ℤ) := by
      intro t ht
      simp only [mem_Icc] at ht
      have hbt : b * t ≤ b * T := Nat.mul_le_mul_left _ ht.2
      have hbt' : ((b * t : ℕ) : ℤ) ≤ (b : ℤ) * T := by exact_mod_cast hbt
      cases hc : col (a * t)
      · have := blue_minus_red (le_trans hbt hbT) col
        simp only [ite_true]
        push_cast at hbt' this ⊢
        linarith
      · simp
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum, ← card_filter_int] at hsum
    have hm := mult_bound (n := n) ha hba col
    unfold blueMult at hm
    rw [← hT, ← hE] at hm
    linarith
  · -- case A
    rw [not_le] at hcase
    set H : ℕ := T / 2 with hH
    set D : ℤ := (n : ℤ) - 2 * R with hD
    have hR' : (2 * R : ℤ) ≤ n := by exact_mod_cast hR
    -- per gap h
    have hpt : ∀ h ∈ Icc 1 H, (n : ℤ) - 3 * D - 6 * (b * (h : ℤ))
        ≤ 4 * pmin n (b * h) col + 2 * pmin n (b * (2 * h)) col := by
      intro h hh
      simp only [mem_Icc] at hh
      have h2 : b * (2 * h) ≤ b * T := Nat.mul_le_mul_left _ (by omega)
      have hg2 : 2 * (b * h) ≤ n := by
        have : 2 * (b * h) = b * (2 * h) := by ring
        omega
      have e : b * (2 * h) = 2 * (b * h) := by ring
      have t1 := two_pmin (g := b * h) (by omega) col hR
      have t2 := two_pmin (g := 2 * (b * h)) hg2 col hR
      have t3 := triangle hg2 col
      rw [e]
      push_cast at t1 t2 t3 ⊢
      rw [← hRdef] at t1 t2
      linarith
    have hsum := sum_le_sum hpt
    -- the left side
    have hleft : ∑ h ∈ Icc 1 H, ((n : ℤ) - 3 * D - 6 * (b * (h : ℤ)))
        = (H : ℤ) * (n - 3 * D) - 3 * b * H * (H + 1) := by
      rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_sum, ← mul_sum,
        show (6 : ℤ) * (b * ∑ h ∈ Icc 1 H, (h : ℤ)) = 3 * b * (2 * ∑ h ∈ Icc 1 H, (h : ℤ)) by ring,
        sum_Icc_id_two]
      push_cast; ring
    -- the right side is at most 6 ∑ pmin
    have hP1 : ∑ h ∈ Icc 1 H, pmin n (b * h) col ≤ ∑ t ∈ Icc 1 T, pmin n (b * t) col := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro h hh; simp only [mem_Icc] at hh ⊢; omega
      · intro t _ _; exact pmin_nonneg _ _ _
    have hP2 : ∑ h ∈ Icc 1 H, pmin n (b * (2 * h)) col ≤ ∑ t ∈ Icc 1 T, pmin n (b * t) col := by
      rw [← sum_image (s := Icc 1 H) (g := fun h => 2 * h) (f := fun t => pmin n (b * t) col)]
      · apply sum_le_sum_of_subset_of_nonneg
        · intro t ht
          simp only [mem_image, mem_Icc] at ht ⊢
          obtain ⟨h, hh, rfl⟩ := ht; omega
        · intro t _ _; exact pmin_nonneg _ _ _
      · intro h1 _ h2 _ e; simpa using e
    have hP : ∑ t ∈ Icc 1 T, pmin n (b * t) col
        ≤ ∑ t ∈ Icc 1 T, (pairs n (b * t) col (col (a * t)) : ℤ) :=
      sum_le_sum (fun t _ => pmin_le _ _ _ _)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
    have hAr := arith a b T E H n D (by exact_mod_cast hb) (by exact_mod_cast hab)
      (by exact_mod_cast hE0) (by exact_mod_cast hET) (by omega) (by omega)
      (by exact_mod_cast hTn) (by linarith) (by linarith)
    nlinarith

/-- the lower bound for every colouring -/
theorem lower_bound {a b n : ℕ} (hb : 1 ≤ b) (hab : 5 * b + 2 ≤ a) (hcop : Nat.Coprime a b)
    (col : ℕ → Bool) : Lstar a b n ≤ monoTriples a b n col := by
  by_cases hR : 2 * redCount n col ≤ n
  · exact lower_of_half hb hab hcop col hR
  · have h1 := redCount_not n col
    rw [← monoTriples_not]
    exact lower_of_half hb hab hcop (fun x => !col x) (by omega)

/-- the red pairs of the multiples colouring at gap `b t` -/
lemma pairs_colMul {a b n t : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b) :
    pairs n (b * t) (colMul a) true = if a ∣ t then n / a - b * (t / a) else 0 := by
  unfold pairs colMul
  split_ifs with ht
  · obtain ⟨u, rfl⟩ := ht
    rw [Nat.mul_div_cancel_left u ha]
    have hf : (Icc 1 (n - b * (a * u))).filter
        (fun y => decide (a ∣ y) = true ∧ decide (a ∣ y + b * (a * u)) = true)
          = (Ioc 0 (n - b * (a * u))).filter (fun y => a ∣ y) := by
      ext y
      simp only [mem_filter, mem_Icc, mem_Ioc, decide_eq_true_eq]
      have : a ∣ b * (a * u) := ⟨b * u, by ring⟩
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, _⟩; exact ⟨⟨by omega, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3, dvd_add h3 this⟩
    rw [hf, Nat.Ioc_filter_dvd_card_eq_div, show b * (a * u) = a * (b * u) by ring]
    rcases le_or_gt (a * (b * u)) n with hle | hlt
    · rw [Nat.sub_mul_div n a (b * u)]
    · have h1 : n - a * (b * u) = 0 := by omega
      have h2 : n / a < b * u := by
        rw [Nat.div_lt_iff_lt_mul ha]; nlinarith
      rw [h1]; simp; omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro y _ ⟨h1, h2⟩
    simp only [decide_eq_true_eq] at h1 h2
    have : a ∣ b * t := (Nat.dvd_add_right h1).1 h2
    exact ht (hcop.dvd_of_dvd_mul_left this)

/-- the multiples colouring has exactly `L*` monochromatic solutions -/
theorem monoTriples_colMul {a b n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b) :
    monoTriples a b n (colMul a) = Lstar a b n := by
  rw [monoTriples_eq_sum ha hcop]
  have hc : ∀ t, colMul a (a * t) = true := fun t => by simp [colMul]
  simp only [hc, pairs_colMul ha hcop]
  rw [← sum_filter]
  unfold Lstar
  have himg : (Icc 1 (n / a)).filter (fun t => a ∣ t) = (Icc 1 (n / a / a)).image (fun u => a * u) := by
    ext t
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨u, rfl⟩⟩
      refine ⟨u, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos u with h | h
        · subst h; simp at h1
        · exact h
      · rw [Nat.le_div_iff_mul_le ha, mul_comm]; exact h2
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩, dvd_mul_right a u⟩
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha).1 h2
  rw [himg, sum_image (fun u1 _ u2 _ h => Nat.eq_of_mul_eq_mul_left ha h)]
  apply sum_congr rfl
  intro u _
  rw [Nat.mul_div_cancel_left u ha]

/-- **Main theorem.** For `b ≥ 1`, `a ≥ 5b + 2` and `gcd(a, b) = 1`, every `n`:
    the minimum number of monochromatic solutions of `a(x − y) = b z` in a 2-colouring
    of `[1, n]` is `L* = ∑_{s=1}^{⌊n/a²⌋} (⌊n/a⌋ − b s)`. -/
theorem Mmin_eq {a b n : ℕ} (hb : 1 ≤ b) (hab : 5 * b + 2 ≤ a) (hcop : Nat.Coprime a b) :
    Mmin a b n = Lstar a b n := by
  have ha : 0 < a := by omega
  apply le_antisymm
  · unfold Mmin
    calc sInf {m | ∃ col : ℕ → Bool, monoTriples a b n col = m}
        ≤ monoTriples a b n (colMul a) := Nat.sInf_le ⟨colMul a, rfl⟩
      _ = Lstar a b n := monoTriples_colMul ha hcop
  · unfold Mmin
    apply le_csInf (⟨_, colMul a, rfl⟩ : Set.Nonempty {m | ∃ col : ℕ → Bool, monoTriples a b n col = m})
    rintro m ⟨col, rfl⟩
    exact lower_bound hb hab hcop col

/-- **Corollary** (`b = 1`): for `a ≥ 7` and every `n`, the minimum number of monochromatic
    solutions of `ax − ay = z` in a 2-colouring of `[1, n]` is `∑_{s=1}^{⌊n/a²⌋} (⌊n/a⌋ − s)`. -/
theorem Mmin_eq_b1 {a n : ℕ} (ha : 7 ≤ a) : Mmin a 1 n = Lstar a 1 n :=
  Mmin_eq le_rfl (by omega) (Nat.coprime_one_right a)

end MonoDiff
