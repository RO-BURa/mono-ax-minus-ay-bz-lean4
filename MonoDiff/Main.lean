/-
  MonoDiff.Main — the main theorem.

  For `b ≥ 1`, `a ≥ 3b + 3`, `gcd(a, b) = 1` and every `n`:
        min over 2-colourings of [1, n] of #monochromatic (x, y, z) with a(x − y) = b z  =  L*,
  attained by colouring the multiples of `a` red (`Mmin_eq`).
  Corollary (`Mmin_eq_b1`): the case `b = 1`, i.e. `ax − ay = z`, for every `a ≥ 6`.

  Lower bound, after swapping colours so that `2R ≤ n` (`D = n − 2R ≥ 0`):
  * case B (`D ≥ bT + 2E`): every blue `a t` costs at least `2E` extra pairs, so
    `M ≥ ∑ S_R(b t) + 2E k ≥ L*` by `mult_bound`;
  * case A (`D < bT + 2E`): `M ≥ ∑ pmin(b t)`; `two_pmin` with the Fejér weights
    `T + 1 − t` and `fejer` give `8M ≥ nT − n − 2DT − bT(T + 2)`;
    `arith` (this is where `a ≥ 3b + 3` is used) closes the gap to `L*`.
-/
import MonoDiff.Multiples
import MonoDiff.Fejer

open Finset

noncomputable section

namespace MonoDiff

/-- the arithmetic step of case A: with `n ≥ aT`, `aE ≤ T`, `D ≤ bT + 2E − 1` and `a ≥ 3b + 3`,
    `8 L* ≤ nT − n − bT(T + 2) − 2DT` -/
lemma arith (a b T E n D : ℤ) (hb : 1 ≤ b) (hab : 3 * b + 3 ≤ a) (hE : 1 ≤ E) (hET : a * E ≤ T)
    (hn : a * T ≤ n) (hD : D + 1 ≤ b * T + 2 * E) :
    4 * (2 * E * T - b * E * (E + 1)) ≤ n * T - n - b * T * (T + 2) - 2 * D * T := by
  have ha : 6 ≤ a := by linarith
  have hT : 6 ≤ T := by nlinarith
  have h1 : a * T * (T - 1) ≤ n * (T - 1) := mul_le_mul_of_nonneg_right hn (by linarith)
  have h2 : 2 * D * T ≤ 2 * (b * T + 2 * E - 1) * T := by nlinarith
  -- the bound is increasing in T for T ≥ aE ...
  have haT : a ≤ T := by nlinarith
  have h6E : 6 * E ≤ a * E := by nlinarith
  have h3 : 3 * (T + a * E) ≤ (a - 3 * b) * (T + a * E) :=
    mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
  have hbr : 0 ≤ (a - 3 * b) * (T + a * E) - a - 2 * b - 12 * E + 2 := by nlinarith
  have hmono := mul_nonneg (sub_nonneg.2 hET) hbr
  -- ... and nonnegative at T = aE
  have hP : 0 ≤ a ^ 3 - 3 * b * a ^ 2 - 12 * a + 4 * b := by nlinarith
  have hPQ : 0 ≤ a ^ 3 - (3 * b + 1) * a ^ 2 - (2 * b + 10) * a + 8 * b := by nlinarith
  have hfa : 0 ≤ E * ((E - 1) * (a ^ 3 - 3 * b * a ^ 2 - 12 * a + 4 * b)
      + (a ^ 3 - (3 * b + 1) * a ^ 2 - (2 * b + 10) * a + 8 * b)) := by
    apply mul_nonneg (by linarith)
    have := mul_nonneg (sub_nonneg.2 hE) hP
    linarith
  nlinarith

/-- `6 Σ_{t=1}^{T} t² = T (T + 1) (2T + 1)` -/
lemma sum_Icc_sq_six (T : ℕ) : 6 * ∑ t ∈ Icc 1 T, (t : ℤ) ^ 2 = (T : ℤ) * (T + 1) * (2 * T + 1) := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; push_cast; ring

/-- `2 Σ_{t=1}^{T} (T + 1 − t) = T (T + 1)` -/
lemma sum_W (T : ℕ) : 2 * ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t) = (T : ℤ) * (T + 1) := by
  have h := sum_Icc_id_two T
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
  push_cast; linarith

/-- `6 Σ_{t=1}^{T} (T + 1 − t) t = T (T + 1) (T + 2)` -/
lemma sum_Wt (T : ℕ) : 6 * ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t) * t = (T : ℤ) * (T + 1) * (T + 2) := by
  have h1 := sum_Icc_id_two T
  have h2 := sum_Icc_sq_six T
  have e : ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t) * t
      = ((T : ℤ) + 1) * ∑ t ∈ Icc 1 T, (t : ℤ) - ∑ t ∈ Icc 1 T, (t : ℤ) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro t _; ring
  rw [e]; nlinarith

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
theorem lower_of_half {a b n : ℕ} (hb : 1 ≤ b) (hab : 3 * b + 3 ≤ a) (hcop : Nat.Coprime a b)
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
  · -- case A: D = n − 2R < bT + 2E; average `2 min(S_R, S_B) ≥ (S_R + S_B) − D − g` with
    -- Fejér weights `T + 1 − t` and use `fejer`
    rw [not_le] at hcase
    set D : ℤ := (n : ℤ) - 2 * R with hD
    have hR' : (2 * R : ℤ) ≤ n := by exact_mod_cast hR
    have hpt : ∀ t ∈ Icc 1 T, ((T : ℤ) + 1 - t)
          * (((pairs n (b * t) col true : ℤ) + pairs n (b * t) col false) - D - b * t)
        ≤ ((T : ℤ) + 1) * (2 * pmin n (b * t) col) := by
      intro t ht
      simp only [mem_Icc] at ht
      have hbt : b * t ≤ n := le_trans (Nat.mul_le_mul_left _ ht.2) hbT
      have t1 := two_pmin hbt col hR
      have hp := pmin_nonneg n (b * t) col
      have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht.1
      have ht2 : (t : ℤ) ≤ T := by exact_mod_cast ht.2
      push_cast at t1
      rw [← hRdef] at t1
      calc ((T : ℤ) + 1 - t) * (((pairs n (b * t) col true : ℤ) + pairs n (b * t) col false) - D - b * t)
          ≤ ((T : ℤ) + 1 - t) * (2 * pmin n (b * t) col) :=
            mul_le_mul_of_nonneg_left (by rw [hD]; linarith) (by linarith)
        _ ≤ ((T : ℤ) + 1) * (2 * pmin n (b * t) col) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hsum := sum_le_sum hpt
    have hF := fejer hbT col
    -- expand the sums
    set SA : ℤ := ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t)
      * ((pairs n (b * t) col true : ℤ) + pairs n (b * t) col false) with hSA
    set SW : ℤ := ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t) with hSW
    set SWt : ℤ := ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t) * t with hSWt
    set SP : ℤ := ∑ t ∈ Icc 1 T, pmin n (b * t) col with hSP
    have e1 : ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t)
          * (((pairs n (b * t) col true : ℤ) + pairs n (b * t) col false) - D - b * t)
        = SA - D * SW - b * SWt := by
      rw [hSA, hSW, hSWt, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl; intro t _; ring
    have e2 : ∑ t ∈ Icc 1 T, ((T : ℤ) + 1) * (2 * pmin n (b * t) col) = 2 * ((T : ℤ) + 1) * SP := by
      rw [hSP, mul_sum]; apply sum_congr rfl; intro t _; ring
    have e3 : ∑ t ∈ Icc 1 T, ((T : ℤ) + 1 - t) * ((n : ℤ) - b * t) = n * SW - b * SWt := by
      rw [hSW, hSWt, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro t _; ring
    rw [e1, e2] at hsum
    rw [e3] at hF
    have hW := sum_W T
    have hWt := sum_Wt T
    rw [← hSW] at hW
    rw [← hSWt] at hWt
    have hP : SP ≤ ∑ t ∈ Icc 1 T, (pairs n (b * t) col (col (a * t)) : ℤ) :=
      sum_le_sum (fun t _ => pmin_le _ _ _ _)
    have hAr := arith a b T E n D (by exact_mod_cast hb) (by exact_mod_cast hab)
      (by exact_mod_cast hE0) (by exact_mod_cast hET) (by exact_mod_cast hTn) (by linarith)
    have hT1 : (0 : ℤ) < (T : ℤ) + 1 := by positivity
    -- 8 (T + 1) SP ≥ (T + 1) (nT − n − bT(T + 2) − 2DT) ≥ (T + 1) 8 L*
    have key : ((T : ℤ) + 1) * (8 * (Lstar a b n : ℤ)) ≤ ((T : ℤ) + 1) * (8 * SP) := by
      have hDW : 2 * (D * SW) = D * ((T : ℤ) * (T + 1)) := by rw [← hW]; ring
      have hbW : 6 * (b * SWt) = b * ((T : ℤ) * (T + 1) * (T + 2)) := by rw [← hWt]; ring
      have hnW : 2 * (n * SW) = n * ((T : ℤ) * (T + 1)) := by rw [← hW]; ring
      have hA' := mul_le_mul_of_nonneg_left hAr hT1.le
      nlinarith
    have := le_of_mul_le_mul_left key hT1
    linarith

/-- the lower bound for every colouring -/
theorem lower_bound {a b n : ℕ} (hb : 1 ≤ b) (hab : 3 * b + 3 ≤ a) (hcop : Nat.Coprime a b)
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

/-- **Main theorem.** For `b ≥ 1`, `a ≥ 3b + 3` and `gcd(a, b) = 1`, every `n`:
    the minimum number of monochromatic solutions of `a(x − y) = b z` in a 2-colouring
    of `[1, n]` is `L* = ∑_{s=1}^{⌊n/a²⌋} (⌊n/a⌋ − b s)`. -/
theorem Mmin_eq {a b n : ℕ} (hb : 1 ≤ b) (hab : 3 * b + 3 ≤ a) (hcop : Nat.Coprime a b) :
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

/-- **Corollary** (`b = 1`): for `a ≥ 6` and every `n`, the minimum number of monochromatic
    solutions of `ax − ay = z` in a 2-colouring of `[1, n]` is `∑_{s=1}^{⌊n/a²⌋} (⌊n/a⌋ − s)`. -/
theorem Mmin_eq_b1 {a n : ℕ} (ha : 6 ≤ a) : Mmin a 1 n = Lstar a 1 n :=
  Mmin_eq le_rfl (by omega) (Nat.coprime_one_right a)

end MonoDiff
