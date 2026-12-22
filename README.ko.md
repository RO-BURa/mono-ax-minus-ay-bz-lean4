[English](README.md) | **한국어**

# a(x − y) = bz: a ≥ 3b + 3에서 정확한 최솟값 — Lean 4 형식화

이 저장소는 {1, …, n}을 두 색으로 칠할 때 a x − a y = b z의 단색 해 개수의 최솟값을 Lean 4 + Mathlib으로 형식화합니다. 조건은 a, b가 서로소이고 a ≥ 3b + 3이며, n은 **모든** 값입니다. b = 1이면 방정식 ax − ay = z이고, 여기서는 모든 a ≥ 6에서 풀립니다.

**결과.** b ≥ 1, a ≥ 3b + 3, gcd(a, b) = 1이면 모든 n에서

  M(a, b, n) = L*(a, b, n) = Σ_{s=1}^{⌊n/a²⌋} (⌊n/a⌋ − b s)

이고, 최솟값은 a의 배수를 빨강, 나머지를 파랑으로 칠한 색칠에서 나옵니다. L* ≈ (2a − b) n² / (2a⁴)입니다. 가정도 `sorry`도 없습니다.

## 증명된 것

M(a, b, n)은 {1, …, n}의 모든 2-색칠에 대한 최솟값이고, 세는 대상은 a x = a y + b z의 단색 순서해 (x, y, z) ∈ [1, n]³입니다.

```lean
/-- 주정리: b ≥ 1, a ≥ 3b + 3, gcd(a, b) = 1, 모든 n -/
theorem MonoDiff.Mmin_eq {a b n : ℕ} (hb : 1 ≤ b) (hab : 3 * b + 3 ≤ a) (hcop : Nat.Coprime a b) :
    Mmin a b n = Lstar a b n

/-- ax − ay = z: 모든 a ≥ 6, 모든 n -/
theorem MonoDiff.Mmin_eq_b1 {a n : ℕ} (ha : 6 ≤ a) : Mmin a 1 n = Lstar a 1 n

/-- 모든 색칠의 하한 -/
theorem MonoDiff.lower_bound {a b n : ℕ} (hb : 1 ≤ b) (hab : 3 * b + 3 ≤ a) (hcop : Nat.Coprime a b)
    (col : ℕ → Bool) : Lstar a b n ≤ monoTriples a b n col

/-- 배수 색칠이 L*를 줍니다 (gcd(a, b) = 1만 필요) -/
theorem MonoDiff.monoTriples_colMul {a b n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b) :
    monoTriples a b n (colMul a) = Lstar a b n
```

**정의는 다음뿐입니다.** 정리가 문제를 바르게 말하는지는 `MonoDiff/Defs.lean`만 읽으면 확인할 수 있어요.

```lean
def monoTriples (a b n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => a * t.1 = a * t.2.1 + b * t.2.2 ∧ col t.1 = col t.2.1 ∧ col t.2.1 = col t.2.2)).card
def Mmin (a b n : ℕ) : ℕ := sInf {m | ∃ col : ℕ → Bool, monoTriples a b n col = m}
def Lstar (a b n : ℕ) : ℕ := ∑ s ∈ Icc 1 (n / a / a), (n / a - b * s)
def colMul (a : ℕ) : ℕ → Bool := fun x => decide (a ∣ x)
```

**검증 상태.** sorry가 없습니다. 쓰는 공리는 Lean 표준 공리 셋(propext, Classical.choice, Quot.sound)뿐입니다(`MonoDiff/Check.lean`의 `#print axioms`). 전체를 처음부터 컴파일해서 확인했습니다.

**배경.** 이 방정식은 Thanatipanonda–Wong의 ax + by = cz 족에서 c = a인 경우입니다(ax + by = az에 대한 그들의 추측). b = 1의 값은 지금까지 3 ≤ a ≤ 7에서만 컴퓨터 보조 계산으로 증명돼 있었습니다(arXiv 2410.21651). 이 결과는 b = 1을 모든 a ≥ 6에서 주므로, 합치면 ax − ay = z는 모든 a ≥ 3에서 풀립니다.

## 증명의 구성

T = ⌊n/a⌋, E = ⌊T/a⌋ = ⌊n/a²⌋, R은 빨강 점의 수, S_R(g)와 S_B(g)는 [1, n] 안의 빨강 쌍과 파랑 쌍 (y, y + g)의 수입니다.

1. **해를 (t, y)로** (`monoTriples_eq_sum`). gcd(a, b) = 1이면 a ∣ z이고, z = a t로 쓰면 x = y + b t입니다. 그래서 M = Σ_{t=1}^{T} S_{col(at)}(b t)입니다.
2. **색 바꾸기.** 두 색을 바꿔도 M은 그대로라(`monoTriples_not`) 2R ≤ n이라고 둘 수 있습니다. D = n − 2R ≥ 0으로 둡니다.
3. **두 색 상쇄** (`pairs_diff`). S_R(g) − S_B(g) = R₁ + R₂ − (n − g)이고, R₁, R₂는 두 구간의 빨강 개수로 각각 R − g와 R 사이입니다. 그래서 S_B(g) − S_R(g) ≥ n − g − 2R(`blue_minus_red`), 2 min(S_R, S_B) ≥ S_R + S_B − D − g(`two_pmin`)입니다.
4. **배수** (`mult_bound`). 간격 b a u와 쌍 (a s, a(s + b u))만 보면 Σ_t S_R(b t) ≥ L* − 2kE입니다. k는 a, 2a, …, Ta 중 파랑의 수입니다.
5. **경우 B** (D ≥ bT + 2E). 파랑인 a t마다 쌍이 n − bt − 2R ≥ 2E개 이상 더 생기므로 M ≥ Σ_t S_R(bt) + 2kE ≥ L*입니다.
6. **경우 A** (D < bT + 2E). M ≥ Σ_t min(S_R, S_B)(bt)입니다. [1, n]에서 σ = ±1, 밖에서 0으로 두고 0 ≤ Σ_m (σ(m) + σ(m + b) + … + σ(m + bT))²를 전개하면 페예르 부등식(`fejer`) 2 Σ_t (T + 1 − t)(n − bt) − (T + 1)n ≤ 4 Σ_t (T + 1 − t)(S_R + S_B)(bt)를 얻습니다. 3단계와 가중치 T + 1 − t ≤ T + 1을 합치면 8M ≥ nT − n − 2DT − bT(T + 2)입니다. 산술 보조정리 `arith`(a ≥ 3b + 3을 쓰는 곳)가 닫힌 꼴 2L* = 2ET − bE(E + 1)(`Lstar_two`)로 이것을 M ≥ L*로 바꿉니다.
7. **상한** (`monoTriples_colMul`). 배수 색칠에서 간격 b t의 쌍은 배수끼리의 빨강 쌍이고, a ∣ t일 때만 생깁니다. t = a u이면 그 수는 ⌊n/a⌋ − b u입니다.

## 문서와 다른 점

- 글의 페예르 판 경우 A는 n ≥ n₀에서 a³ − 3ba² − 12a + 4b > 0이라는 점근 조건입니다. Lean 증명은 같은 부등식의 정수 판을 써서 모든 n에서 성립하고, a ≥ 3b + 3이 필요합니다. 그래서 b = 1, a = 6도 모든 n에서 됩니다. 이 저장소의 이전 판은 더 단순한 삼각 부등식(`triangle`, `Pairs.lean`에 남아 있음)을 썼고 a ≥ 5b + 2가 필요했습니다.
- 글의 a = 2 관찰(3n²/32보다 작은 색칠)은 수치 결과이고 형식화하지 않았습니다.

## 파일

| 파일 | 내용 |
|---|---|
| `MonoDiff/Defs.lean` | 정의 `monoTriples`, `Mmin`, `Lstar`, `colMul`, `pairs`, `redCount`, `pmin` |
| `MonoDiff/Decomp.lean` | 해를 (t, y)로 `monoTriples_eq_sum`, 색 바꾸기 `monoTriples_not`, `redCount_not` |
| `MonoDiff/Pairs.lean` | 두 색 상쇄 `pairs_diff`, `blue_minus_red`, `two_pmin`, 삼각 부등식 `triangle` |
| `MonoDiff/Multiples.lean` | 빨강 배수 쌍, `mult_bound`, `sum_Icc_id_two` |
| `MonoDiff/Fejer.lean` | 부호 색 `sgn`, 상관 `corr`, `corr_nat`, 페예르 부등식 `fejer` |
| `MonoDiff/Main.lean` | `arith`, `sum_W`, `sum_Wt`, `Lstar_two`, 경우 A와 B `lower_of_half`, `lower_bound`, 상한 `monoTriples_colMul`, `Mmin_eq`, `Mmin_eq_b1` |
| `MonoDiff/Check.lean` | `#check`와 `#print axioms` |

## 빌드

```
lake exe cache get
lake build
lake env lean MonoDiff/Check.lean
```

- Lean `v4.37.0-rc2`와 Mathlib `f5b7d335`를 씁니다(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`). `mono-axay-z-asymptotic-lean4`와 같은 버전입니다.
- 캐시된 Mathlib 위에서 전체 컴파일은 1분이 안 걸립니다(7개 파일, 약 930줄).
- 버전을 바꾸면 deprecated 경고가 오류로 바뀔 수 있으니 버전을 고정해서 쓰세요.

**AI 사용.** 이 형식화는 AI Assistant의 도움을 크게 받아 만들었습니다.
