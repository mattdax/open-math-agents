import OMAReductions.R_GoldbachConjecture_goldbach_R3_H1_R2
import Mathlib

/-!
# A counterexample to the uniform n/100 error in the R3 Goldbach reduction

At n = 100326534, the full von Mangoldt convolution T(n) is at most
352219687. The product model S(n) is at least 3.5208630176 using only
3, 7 and 11. These inequalities contradict T(n) ≥ n(S(n)-1/100).

There are two upper estimates. For any side that is a power of a prime
p ≤ 10016, enumerate p^k with k ≤ 26. A nontrivial coprime factorization
of the reflected argument makes that term zero. Otherwise charge the full
upper bound on log(p) log(n). Overlapping charges are harmless.

The remaining terms are pairs of primes larger than 10016. Their residue
classes must be 1 and 5 modulo 6, in either order. For x = 6i+1, sieve
both x and n-x in windows of 262144 positions. Only an implication is
required. A bit removed by the sieve cannot represent a large prime pair.
For the retained positions the cost is bounded using 1024-slot groups,
bitwise population counts and upper logarithms from 2048th powers.

This refutes an intermediate estimate. It does not refute binary Goldbach.
The proof adapts the sieve and population counts of DavidHallgren, caa1982
and Neal Patel, a progression lemma of Genbox, and the LTS Erdos552 lemma
on coprime factors. Source lines and the original licence appear below.
-/

namespace GoldbachWitness
open Finset ArithmeticFunction Real

/- A single certified upper bound on each logarithm. -/
/-- Locate the leading bit by bisecting a range of 2^k positions. -/
def findBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x =>
    let q := x >>> (2^k)
    if q == 0 then findBits k x else 2^k + findBits k q

theorem bracket (k x : ℕ) (hx : 0 < x) (hu : x < 2^(2^k)) :
    2^(findBits k x) ≤ x ∧ x < 2^(findBits k x + 1) := by
  induction k generalizing x with
  | zero => simp only [findBits, pow_zero, Nat.zero_add]; exact ⟨hx, hu⟩
  | succ k ih =>
    have hd : 0 < (2:ℕ)^(2^k) := by positivity
    rw [pow_succ, mul_two, pow_add] at hu
    rw [findBits, Nat.shiftRight_eq_div_pow]
    simp only [beq_iff_eq]
    split_ifs with h
    · exact ih _ hx ((Nat.div_eq_zero_iff.mp h).resolve_left hd.ne')
    · have hlo := Nat.pos_of_ne_zero h
      have hh := (Nat.div_lt_iff_lt_mul hd).mpr hu
      obtain ⟨h₁,h₂⟩ := ih _ hlo hh
      rw [Nat.add_assoc, pow_add, pow_add]
      exact ⟨by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h₁,
        by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp h₂⟩

def scale : ℕ := 2048000000
def upper (n : ℕ) := 693148 * (findBits 16 (n^2048) + 1)

lemma log_upper {n : ℕ} (hn : 0 < n) (hn' : n ≤ 100400000) :
    (scale:ℝ) * Real.log n ≤ upper n := by
  have h : n < 2^32 := by omega
  have bound : n^2048 < 2^(2^16) :=
    lt_of_lt_of_eq (Nat.pow_lt_pow_left h (show 2048 ≠ 0 by decide)) (pow_mul 2 32 2048).symm
  have hhi := (bracket 16 (n^2048) (by positivity) bound).2
  set u := findBits 16 (n^2048)
  have h2 := log_le_log (by positivity : 0 < (n:ℝ)^2048)
    (show (n:ℝ)^2048 ≤ 2^(u+1) by exact_mod_cast hhi.le)
  rw [log_pow, log_pow] at h2
  have u2 : Real.log 2 ≤ (693148:ℝ)/1000000 := by linarith [log_two_lt_d9]
  have h4 := mul_le_mul_of_nonneg_left u2 (Nat.cast_nonneg (α := ℝ) (u+1))
  unfold upper scale
  rw [← show findBits 16 (n^2048) = u from rfl] at h2 h4
  push_cast at h2 h4 ⊢
  linarith only [h2,h4]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos552.erdos_552.parts.ii.R2.H2.R1.lean#L165-L181 (via LTS Wiki)
private theorem notPrimePowerOfCoprime {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (cop : a.Coprime b) : ¬ IsPrimePow (a * b) := by
  intro power
  obtain ⟨p, e, hp, _, eq⟩ := (isPrimePow_nat_iff _).mp power
  have divides {t : ℕ} (ht : 1 < t) (h : t ∣ a * b) : p ∣ t := by
    rw [← eq] at h
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp h
    have nz : j ≠ 0 := by
      intro zero
      simp [zero] at hj
      omega
    rw [hj]
    exact dvd_pow_self _ nz
  have common := Nat.dvd_gcd (divides ha (dvd_mul_right a b))
    (divides hb (dvd_mul_left b a))
  rw [cop.gcd_eq_one] at common
  exact hp.not_dvd_one common

/-- A divisor witness discards the reflected term by certifying that it has
two coprime nontrivial factors. Zero denotes no witness. -/
def blocked (y d : ℕ) : Bool :=
  decide (1 < d) && decide (1 < y/d) && decide (d ∣ y) && (Nat.gcd d (y/d) == 1)

lemma live {y : ℕ} (h : IsPrimePow y) (d : ℕ) : blocked y d = false := by
  by_contra hn
  have ht : blocked y d = true := Bool.eq_true_of_not_eq_false hn
  simp only [blocked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨⟨⟨h₁,h₂⟩,hd⟩,hc⟩ := ht
  have hf := notPrimePowerOfCoprime h₁ h₂ (Nat.coprime_iff_gcd_eq_one.mpr hc)
  rw [Nat.mul_div_cancel' hd] at hf
  exact hf h

abbrev Row := ℕ × List ℕ

def pay (n : ℕ) (r : Row) (k : ℕ) : Bool :=
  let x := r.1^k
  decide (x < n) && !(blocked (n-x) (r.2[k-1]?.getD 0))

def allowance (n : ℕ) (r : Row) : ℕ :=
  (∑ k ∈ Icc 1 26, if pay n r k then 1 else 0) * (upper r.1 * upper n)

def budget (n : ℕ) (rs : List Row) : ℕ :=
  (rs.map (allowance n)).sum

def fee (n : ℕ) (rs : List Row) (x : ℕ) : ℕ :=
  ∑ r ∈ rs.toFinset, ∑ k ∈ Icc 1 26,
    if pay n r k then (if r.1^k=x then upper r.1 * upper n else 0) else 0

lemma fee_sum (n : ℕ) (rs : List Row) (h : rs.Nodup) :
    (∑ x ∈ Icc 1 (n-1), fee n rs x) ≤ budget n rs := by
  unfold fee budget
  rw [sum_comm, ← List.sum_toFinset _ h]
  refine sum_le_sum fun r _ => ?_
  rw [sum_comm, allowance, sum_mul]
  refine sum_le_sum fun k _ => ?_
  by_cases hp : pay n r k
  · simp only [if_pos hp, sum_ite_eq, one_mul]
    split <;> omega
  · simp [hp]

def Covers (rs : List Row) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 10016 → ∃ w, (p,w) ∈ rs

lemma fee_least {rs : List Row} (h : Covers rs) {n p k : ℕ} (hp : p.Prime)
    (hs : p ≤ 10016) (hk : 0 < k) (hx : p^k < n) (hn : n ≤ 100326534)
    (hy : IsPrimePow (n-p^k)) : upper p * upper n ≤ fee n rs (p^k) := by
  obtain ⟨w,hw⟩ := h p hp hs
  have h26 : k ≤ 26 := by
    by_contra hc
    have ge : (2:ℕ)^27 ≤ p^k :=
      (Nat.pow_le_pow_left hp.two_le 27).trans (Nat.pow_le_pow_right hp.pos (by omega))
    omega
  have hpay : pay n (p,w) k = true := by simp [pay, hx, live hy]
  have hk' : k ∈ Icc 1 26 := mem_Icc.mpr ⟨hk,h26⟩
  have hr : (p,w) ∈ rs.toFinset := List.mem_toFinset.mpr hw
  unfold fee
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hr)
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hk')
  simp [hpay]

end GoldbachWitness

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H2.lean (via LTS Wiki)
/-
The window sieve and population-count correctness proofs are adapted from upstream PR #12751
for A262999, which credits Neal Patel’s A262995Refutation.lean (commit
e0c9810910fd2faa896326257d0a7b95216756cc). The divisor basis, window width, and
certificates in the source have been adapted to the present range.

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

-/

namespace GoldbachWitness

/- ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/- ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/- ## Population count by SWAR -/

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

/-- `(q ^ L - 1) / (q - 1) = 1 + q + ... + q ^ (L - 1)`. -/
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    linear_combination (q : ℤ) * hs
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

/-- The mask selecting the low `w` bits of each of `L` consecutive `2 * w`-bit fields,
in closed form. -/
def evenMask (w L : ℕ) : ℕ := (2 ^ w - 1) * (((2 ^ (2 * w)) ^ L - 1) / (2 ^ (2 * w) - 1))

theorem evenMask_succ (w L : ℕ) :
    evenMask w (L + 1) = 2 ^ (2 * w) * evenMask w L + (2 ^ w - 1) := by
  have hq : 2 ≤ 2 ^ (2 * w) ∨ w = 0 := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inr h
    · left
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases hq with hq | rfl
  · rw [evenMask, evenMask, geo_succ hq]
    ring
  · simp [evenMask]

/-- One SWAR step: add adjacent `w`-bit fields into `2 * w`-bit fields. -/
def swar (w L x : ℕ) : ℕ := (x &&& evenMask w L) + ((x >>> w) &&& evenMask w L)

theorem land_evenMask_succ (w L x : ℕ) :
    x &&& evenMask w (L + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& evenMask w L) + x % 2 ^ w := by
  have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.one_le_two_pow (n := w); omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, evenMask_succ, Nat.testBit_two_pow_mul_add _ h1,
    Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hj
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

theorem swar_succ (w L x : ℕ) :
    swar w (L + 1) x =
      2 ^ (2 * w) * swar w L (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have hshift : x >>> w / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [swar, swar, land_evenMask_succ, land_evenMask_succ, hshift, Nat.shiftRight_eq_div_pow x w]
  ring

theorem dsum_swar {w : ℕ} (hw : 0 < w) (L : ℕ) :
    ∀ x : ℕ, dsum (2 * w) L (swar w L x) = dsum w (2 * L) x := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    have hd0 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hd1 : x / 2 ^ w % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by omega
    have hdiv : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
    rw [swar_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by ring, dsum, dsum, dsum,
      Nat.add_comm (2 ^ (2 * w) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add, ih, hdiv, add_assoc]

theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

/- ## Certified tables of prime counts -/

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

def makeMasks : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, w => evenMask w (2 ^ k) :: makeMasks k (2 * w)

def swarFold : ℕ → List ℕ → ℕ → ℕ
  | _, [], x => x
  | w, m :: ms, x => swarFold (2 * w) ms ((x &&& m) + ((x >>> w) &&& m))

theorem swarFold_eq : ∀ k w x, 0 < w →
    dsum (w * 2 ^ k) 1 (swarFold w (makeMasks k w) x) = dsum w (2 ^ k) x
  | 0, w, x, _ => by simp [makeMasks, swarFold]
  | k + 1, w, x, hw => by
    simp only [makeMasks, swarFold]
    have h1 : w * 2 ^ (k + 1) = (2 * w) * 2 ^ k := by ring
    rw [h1, swarFold_eq k (2 * w) _ (by omega)]
    change dsum (2 * w) (2 ^ k) (swar w (2 ^ k) x) = dsum w (2 ^ (k + 1)) x
    rw [dsum_swar hw, show 2 ^ (k + 1) = 2 * 2 ^ k by ring]

def pcM (k : ℕ) (ms : List ℕ) (x : ℕ) : ℕ := swarFold 1 ms x % 2 ^ (2 ^ k)

theorem pcM_eq (k x : ℕ) : pcM k (makeMasks k 1) x = dsum 1 (2 ^ k) x := by
  have h : pcM k (makeMasks k 1) x = dsum (1 * 2 ^ k) 1 (swarFold 1 (makeMasks k 1) x) := by
    rw [pcM, one_mul, dsum, dsum, add_zero]
  rw [h, swarFold_eq k 1 x (by norm_num)]

/-- The count in a subinterval of a larger prime mask. -/
def pop (b i w : ℕ) := pcM 10 (makeMasks 10 1) ((b >>> i) % 2^w)

theorem pop_eq (b i w : ℕ) (hw : w ≤ 1024) :
    pop b i w = Nat.count (fun t => b.testBit (i+t) = true) w := by
  unfold pop
  rw [pcM_eq, dsum_one_eq_count, ← count_lt_and _ (show w ≤ 2^10 by omega)]
  congr 1
  funext t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]

/- ## The sieving primes: the primes below `10017` -/

/-- The prime bitmask of `[0, 10017)`, sieved by `2, ..., 100`. -/
def smallSieve : ℕ := sieveW 0 10017 (List.range' 2 99)

theorem testBit_smallSieve {i : ℕ} (hi : i < 10017) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 99, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 10017 → p ∈ List.range' 2 99 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 99, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 10017) _ hall h2, zero_add]

end GoldbachWitness

namespace GoldbachWitness

private def part0 : List Row :=
  [(2,[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
   (3,[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]),
   (5,[23, 31, 829, 19, 17, 0, 0, 31, 0, 0, 31]),
   (7,[7, 5, 7, 7, 7, 5, 7, 7, 7]),
   (11,[11, 11, 11, 11, 11, 11, 11]),
   (13,[491, 5, 0, 43, 37, 25, 41]),
   (17,[19, 5, 0, 13, 103, 5]),
   (19,[5, 0, 25, 169, 5, 0]),
   (23,[3767, 5, 1061, 347, 19]),
   (29,[5, 13, 5, 0, 5]),
   (31,[17, 0, 179, 3301, 43]),
   (37,[4801, 5, 29, 31, 0]),
   (41,[1451, 151, 1237, 79]),
   (43,[59, 5, 0, 13]),
   (47,[1399, 25, 0, 7589]),
   (53,[131, 25, 0, 97]),
   (59,[25, 67, 5, 13]),
   (61,[13, 131, 17, 13]),
   (67,[41, 5, 79, 151]),
   (71,[0, 0, 67, 13]),
   (73,[8837, 5, 373, 43]),
   (79,[5, 0, 5, 0]),
   (83,[0, 5, 373, 0]),
   (89,[5, 19, 5, 131]),
   (97,[529, 125, 997, 13]),
   (101,[1483, 13, 59]),
   (103,[101, 25, 0]),
   (107,[1187, 5, 317]),
   (109,[25, 0, 5]),
   (113,[13, 5, 53]),
   (127,[89, 5, 101]),
   (131,[19, 73, 0]),
   (137,[0, 5, 0]),
   (139,[5, 19, 5]),
   (149,[5, 2311, 5]),
   (151,[487, 503, 0]),
   (157,[811, 5, 23]),
   (163,[0, 5, 17]),
   (167,[17, 5, 239]),
   (173,[0, 5, 307]),
   (179,[5, 13, 5]),
   (181,[43, 31, 523]),
   (191,[169, 31, 4289]),
   (193,[29, 5, 1831]),
   (197,[71, 25, 17]),
   (199,[5, 281, 5]),
   (211,[31, 13, 29]),
   (223,[919, 5, 0]),
   (227,[0, 5, 47]),
   (229,[5, 7573, 5]),
   (233,[9239, 5, 2203]),
   (239,[5, 1741, 5]),
   (241,[0, 19, 0]),
   (251,[29, 0, 0]),
   (257,[37, 5, 71]),
   (263,[0, 5, 307]),
   (269,[5, 5413, 25]),
   (271,[9049, 103, 839]),
   (277,[0, 5, 79]),
   (281,[23, 2999, 0]),
   (283,[19, 5, 719]),
   (293,[0, 5, 0]),
   (307,[97, 5, 1847]),
   (311,[103, 0, 83]),
   (313,[41, 5, 0]),
   (317,[0, 5, 67]),
   (331,[37, 0, 6043]),
   (337,[17, 5, 59]),
   (347,[13, 125, 4217]),
   (349,[5, 0, 5]),
   (353,[43, 25, 0]),
   (359,[25, 0, 5]),
   (367,[29, 5, 17]),
   (373,[13, 5, 0]),
   (379,[5, 349, 5]),
   (383,[61, 5, 79]),
   (389,[5, 0, 5]),
   (397,[19, 25, 1901]),
   (401,[0, 0, 17]),
   (409,[125, 4409, 5])]

private def part1 : List Row :=
  [(419,[5, 13, 25]),
   (421,[0, 0, 0]),
   (431,[0, 19, 53]),
   (433,[0, 5, 23]),
   (439,[5, 13, 5]),
   (443,[2549, 5, 29]),
   (449,[5, 227, 5]),
   (457,[467, 5, 0]),
   (461,[3329, 67, 0]),
   (463,[479, 5, 0]),
   (467,[6221, 5]),
   (479,[5, 599]),
   (487,[283, 5]),
   (491,[0, 13]),
   (499,[5, 0]),
   (503,[13, 25]),
   (509,[25, 0]),
   (521,[31, 179]),
   (523,[163, 5]),
   (541,[17, 0]),
   (547,[173, 25]),
   (557,[23, 5]),
   (563,[79, 5]),
   (569,[5, 13]),
   (571,[983, 0]),
   (577,[131, 5]),
   (587,[19, 5]),
   (593,[3529, 5]),
   (599,[5, 43]),
   (601,[1259, 13]),
   (607,[13, 5]),
   (613,[0, 5]),
   (617,[0, 5]),
   (619,[5, 0]),
   (631,[2099, 53]),
   (641,[41, 53]),
   (643,[17, 5]),
   (647,[0, 25]),
   (653,[0, 125]),
   (659,[125, 19]),
   (661,[53, 3061]),
   (673,[257, 5]),
   (677,[17, 5]),
   (683,[827, 5]),
   (691,[0, 43]),
   (701,[19, 7213]),
   (709,[25, 19]),
   (719,[5, 599]),
   (727,[113, 5]),
   (733,[311, 5]),
   (739,[5, 31]),
   (743,[1583, 5]),
   (751,[59, 13]),
   (757,[47, 5]),
   (761,[3253, 281]),
   (769,[5, 0]),
   (773,[29, 5]),
   (787,[23, 5]),
   (797,[0, 25]),
   (809,[25, 13]),
   (811,[149, 19]),
   (821,[0, 0]),
   (823,[281, 5]),
   (827,[0, 5]),
   (829,[5, 13]),
   (839,[5, 6719]),
   (853,[19, 25]),
   (857,[0, 5]),
   (859,[25, 347]),
   (863,[109, 5]),
   (877,[0, 5]),
   (881,[17, 13]),
   (883,[199, 5]),
   (887,[41, 5]),
   (907,[71, 5]),
   (911,[101, 113]),
   (919,[5, 5981]),
   (929,[5, 9461]),
   (937,[3457, 5]),
   (941,[2797, 0])]

private def part2 : List Row :=
  [(947,[29, 25]),
   (953,[113, 25]),
   (967,[19, 5]),
   (971,[13, 109]),
   (977,[0, 5]),
   (983,[17, 5]),
   (991,[0, 169]),
   (997,[13, 25]),
   (1009,[25, 146689]),
   (1013,[523, 5]),
   (1019,[5, 0]),
   (1021,[0, 0]),
   (1031,[83, 449]),
   (1033,[659, 5]),
   (1039,[5, 19]),
   (1049,[5, 961]),
   (1051,[289, 361]),
   (1061,[397, 0]),
   (1063,[23, 5]),
   (1069,[5, 13]),
   (1087,[107, 5]),
   (1091,[0, 0]),
   (1093,[0, 5]),
   (1097,[373, 625]),
   (1103,[2671, 25]),
   (1109,[25, 131]),
   (1117,[167, 5]),
   (1123,[0, 5]),
   (1129,[5, 1553]),
   (1151,[179, 1217]),
   (1153,[13, 125]),
   (1163,[3257, 5]),
   (1171,[1907, 53]),
   (1181,[1553, 0]),
   (1187,[17, 5]),
   (1193,[0, 5]),
   (1201,[23, 43]),
   (1213,[43, 5]),
   (1217,[0, 5]),
   (1223,[59, 5]),
   (1229,[5, 19]),
   (1231,[13, 2657]),
   (1237,[29, 5]),
   (1249,[5, 131]),
   (1259,[25, 0]),
   (1277,[97, 5]),
   (1279,[5, 19]),
   (1283,[13, 5]),
   (1289,[5, 383]),
   (1291,[0, 0]),
   (1297,[41, 25]),
   (1301,[107, 103]),
   (1303,[5011, 25]),
   (1307,[0, 5]),
   (1319,[5, 1109]),
   (1321,[47, 79]),
   (1327,[31, 5]),
   (1361,[13, 0]),
   (1367,[37, 5]),
   (1373,[89, 5]),
   (1381,[0, 13]),
   (1399,[5, 67]),
   (1409,[125, 0]),
   (1423,[19, 5]),
   (1427,[331, 5]),
   (1429,[5, 0]),
   (1433,[9173, 5]),
   (1439,[5, 2797]),
   (1447,[1091, 25]),
   (1451,[31, 97]),
   (1453,[0, 25]),
   (1459,[25, 13]),
   (1471,[43, 3863]),
   (1481,[61, 7151]),
   (1483,[0, 5]),
   (1487,[127, 5]),
   (1489,[5, 53]),
   (1493,[17, 5]),
   (1499,[5, 137]),
   (1511,[79, 13])]

private def part3 : List Row :=
  [(1523,[23, 5]),
   (1531,[0, 13]),
   (1543,[169, 5]),
   (1549,[5, 67]),
   (1553,[0, 25]),
   (1559,[25, 3119]),
   (1567,[0, 5]),
   (1571,[137, 19]),
   (1579,[5, 1439]),
   (1583,[251, 5]),
   (1597,[0, 125]),
   (1601,[0, 8581]),
   (1607,[0, 5]),
   (1609,[25, 13]),
   (1613,[19, 5]),
   (1619,[5, 269]),
   (1621,[13, 19]),
   (1627,[233, 5]),
   (1637,[31, 5]),
   (1657,[1063, 5]),
   (1663,[17, 5]),
   (1667,[2129, 5]),
   (1669,[5, 31]),
   (1693,[3271, 5]),
   (1697,[17, 25]),
   (1699,[5, 163]),
   (1709,[25, 0]),
   (1721,[53, 0]),
   (1723,[197, 5]),
   (1733,[223, 5]),
   (1741,[127, 31]),
   (1747,[0, 25]),
   (1753,[23, 25]),
   (1759,[25, 3089]),
   (1777,[13, 5]),
   (1783,[829, 5]),
   (1787,[9437, 5]),
   (1789,[5, 103]),
   (1801,[0, 67]),
   (1811,[37, 19]),
   (1823,[31, 5]),
   (1831,[73, 313]),
   (1847,[61, 125]),
   (1861,[83, 503]),
   (1867,[17, 5]),
   (1871,[41, 0]),
   (1873,[4489, 5]),
   (1877,[0, 5]),
   (1879,[5, 0]),
   (1889,[5, 43]),
   (1901,[17, 13]),
   (1907,[13, 5]),
   (1913,[0, 5]),
   (1931,[59, 6553]),
   (1933,[13, 5]),
   (1949,[5, 0]),
   (1951,[631, 19]),
   (1973,[0, 5]),
   (1979,[5, 13]),
   (1987,[43, 5]),
   (1993,[19, 5]),
   (1997,[0, 25]),
   (1999,[5, 13]),
   (2003,[17, 25]),
   (2011,[13, 0]),
   (2017,[0, 5]),
   (2027,[6889, 5]),
   (2029,[5, 73]),
   (2039,[5, 19]),
   (2053,[97, 25]),
   (2063,[13, 5]),
   (2069,[5, 67]),
   (2081,[757, 109]),
   (2083,[113, 5]),
   (2087,[0, 5]),
   (2089,[5, 0]),
   (2099,[5, 0]),
   (2111,[739, 79]),
   (2113,[1481, 5]),
   (2129,[5, 13])]

private def part4 : List Row :=
  [(2131,[0, 9181]),
   (2137,[3137, 5]),
   (2141,[13, 19]),
   (2143,[79, 5]),
   (2153,[163, 125]),
   (2161,[569, 13]),
   (2179,[5, 19]),
   (2203,[3371, 25]),
   (2207,[289, 5]),
   (2213,[529, 5]),
   (2221,[19, 53]),
   (2237,[0, 5]),
   (2239,[5, 13]),
   (2243,[0, 5]),
   (2251,[53, 0]),
   (2267,[389, 5]),
   (2269,[5, 79]),
   (2273,[2003, 5]),
   (2281,[29, 0]),
   (2287,[1297, 5]),
   (2293,[0, 5]),
   (2297,[13, 25]),
   (2309,[25, 0]),
   (2311,[139, 13]),
   (2333,[0, 5]),
   (2339,[5, 0]),
   (2341,[613, 5417]),
   (2347,[0, 625]),
   (2351,[23, 31]),
   (2357,[53, 5]),
   (2371,[103, 0]),
   (2377,[17, 5]),
   (2381,[31, 19]),
   (2383,[6397, 5]),
   (2389,[5, 169]),
   (2393,[137, 5]),
   (2399,[5, 0]),
   (2411,[17, 43]),
   (2417,[43, 5]),
   (2423,[449, 5]),
   (2437,[0, 5]),
   (2441,[89, 13]),
   (2447,[191, 25]),
   (2459,[25, 373]),
   (2467,[0, 5]),
   (2473,[1783, 5]),
   (2477,[37, 5]),
   (2503,[43, 25]),
   (2521,[59, 19]),
   (2531,[13, 0]),
   (2539,[5, 53]),
   (2543,[47, 5]),
   (2549,[5, 53]),
   (2551,[37, 13]),
   (2557,[169, 5]),
   (2579,[5, 7109]),
   (2591,[0, 1171]),
   (2593,[1097, 5]),
   (2609,[25, 19]),
   (2617,[79, 5]),
   (2621,[1223, 67]),
   (2633,[2689, 5]),
   (2647,[0, 25]),
   (2657,[2609, 5]),
   (2659,[125, 1871]),
   (2663,[0, 5]),
   (2671,[0, 31]),
   (2677,[19, 5]),
   (2683,[17, 5]),
   (2687,[13, 5]),
   (2689,[5, 0]),
   (2693,[6803, 5]),
   (2699,[5, 983]),
   (2707,[73, 5]),
   (2711,[0, 19]),
   (2713,[13, 5]),
   (2719,[5, 113]),
   (2729,[5, 227]),
   (2731,[47, 0]),
   (2741,[0, 233])]

private def part5 : List Row :=
  [(2749,[5, 19]),
   (2753,[19, 25]),
   (2767,[0, 5]),
   (2777,[5153, 5]),
   (2789,[5, 73]),
   (2791,[13, 0]),
   (2797,[89, 25]),
   (2801,[0, 0]),
   (2803,[841, 25]),
   (2819,[5, 103]),
   (2833,[0, 5]),
   (2837,[0, 5]),
   (2843,[13, 5]),
   (2851,[1153, 233]),
   (2857,[23, 5]),
   (2861,[29, 0]),
   (2879,[5, 9343]),
   (2887,[17, 5]),
   (2897,[149, 25]),
   (2903,[23, 125]),
   (2909,[125, 13]),
   (2917,[0, 5]),
   (2927,[1019, 5]),
   (2939,[5, 19]),
   (2953,[541, 25]),
   (2957,[0, 5]),
   (2963,[0, 5]),
   (2969,[5, 787]),
   (2971,[2017, 961]),
   (2999,[5, 733]),
   (3001,[31, 1987]),
   (3011,[127, 97]),
   (3019,[5, 169]),
   (3023,[17, 5]),
   (3037,[71, 5]),
   (3041,[23, 0]),
   (3049,[5, 1283]),
   (3061,[0, 151]),
   (3067,[61, 5]),
   (3079,[5, 53]),
   (3083,[499, 5]),
   (3089,[5, 0]),
   (3109,[25, 3931]),
   (3119,[5, 443]),
   (3121,[167, 769]),
   (3137,[0, 5]),
   (3163,[0, 5]),
   (3167,[0, 5]),
   (3169,[5, 13]),
   (3181,[13, 0]),
   (3187,[31, 5]),
   (3191,[43, 163]),
   (3203,[227, 25]),
   (3209,[25, 0]),
   (3217,[37, 5]),
   (3221,[311, 13]),
   (3229,[5, 31]),
   (3251,[0, 8443]),
   (3253,[269, 25]),
   (3257,[0, 5]),
   (3259,[25, 0]),
   (3271,[529, 43]),
   (3299,[5, 13]),
   (3301,[6197, 389]),
   (3307,[0, 5]),
   (3313,[0, 5]),
   (3319,[5, 19]),
   (3323,[19, 5]),
   (3329,[5, 163]),
   (3331,[89, 13]),
   (3343,[263, 5]),
   (3347,[41, 125]),
   (3359,[25, 0]),
   (3361,[19, 103]),
   (3371,[0, 0]),
   (3373,[31, 5]),
   (3389,[5, 109]),
   (3391,[0, 97]),
   (3407,[79, 5]),
   (3413,[331, 5])]

private def part6 : List Row :=
  [(3433,[61, 5]),
   (3449,[5, 379]),
   (3457,[163, 5]),
   (3461,[313, 13]),
   (3463,[71, 5]),
   (3467,[13, 5]),
   (3469,[5, 937]),
   (3491,[233, 263]),
   (3499,[5, 0]),
   (3511,[41, 0]),
   (3517,[223, 5]),
   (3527,[3701, 5]),
   (3529,[5, 31]),
   (3533,[17, 5]),
   (3539,[5, 13]),
   (3541,[0, 7867]),
   (3547,[23, 25]),
   (3557,[29, 5]),
   (3559,[25, 13]),
   (3571,[169, 281]),
   (3581,[353, 0]),
   (3583,[59, 5]),
   (3593,[23, 5]),
   (3607,[103, 5]),
   (3613,[0, 5]),
   (3617,[0, 5]),
   (3623,[13, 5]),
   (3631,[0, 1319]),
   (3637,[1433, 5]),
   (3643,[0, 5]),
   (3659,[125, 0]),
   (3671,[47, 5231]),
   (3673,[29, 5]),
   (3677,[61, 5]),
   (3691,[157, 79]),
   (3697,[109, 25]),
   (3701,[13, 43]),
   (3709,[25, 313]),
   (3719,[5, 593]),
   (3727,[13, 5]),
   (3733,[0, 5]),
   (3739,[5, 283]),
   (3761,[7333, 269]),
   (3767,[0, 5]),
   (3769,[5, 0]),
   (3779,[5, 97]),
   (3793,[43, 5]),
   (3797,[5861, 25]),
   (3803,[0, 25]),
   (3821,[6949, 53]),
   (3823,[23, 5]),
   (3833,[0, 5]),
   (3847,[29, 125]),
   (3851,[2909, 13]),
   (3853,[83, 25]),
   (3863,[0, 5]),
   (3877,[0, 5]),
   (3881,[79, 661]),
   (3889,[5, 19]),
   (3907,[17, 5]),
   (3911,[0, 31]),
   (3917,[0, 5]),
   (3919,[5, 0]),
   (3923,[0, 5]),
   (3929,[5, 13]),
   (3931,[19, 2239]),
   (3943,[0, 5]),
   (3947,[53, 25]),
   (3967,[7019, 5]),
   (3989,[5, 0]),
   (4001,[6379, 13]),
   (4003,[41, 25]),
   (4007,[19, 5]),
   (4013,[13, 5]),
   (4019,[5, 829]),
   (4021,[29, 0]),
   (4027,[127, 5]),
   (4049,[5, 0]),
   (4051,[43, 79]),
   (4057,[0, 5])]

private def part7 : List Row :=
  [(4073,[0, 5]),
   (4079,[5, 169]),
   (4091,[13, 19]),
   (4093,[251, 5]),
   (4099,[5, 0]),
   (4111,[17, 13]),
   (4127,[1181, 5]),
   (4129,[5, 19]),
   (4133,[109, 5]),
   (4139,[5, 53]),
   (4153,[229, 125]),
   (4157,[463, 5]),
   (4159,[125, 31]),
   (4177,[0, 5]),
   (4201,[9883, 0]),
   (4211,[0, 31]),
   (4217,[599, 5]),
   (4219,[5, 73]),
   (4229,[5, 67]),
   (4231,[271, 19]),
   (4241,[31, 13]),
   (4243,[0, 5]),
   (4253,[29, 25]),
   (4259,[25, 1381]),
   (4261,[0, 13]),
   (4271,[257, 829]),
   (4273,[13, 5]),
   (4283,[23, 5]),
   (4289,[5, 0]),
   (4297,[107, 25]),
   (4327,[37, 5]),
   (4337,[521, 5]),
   (4339,[5, 13]),
   (4349,[5, 0]),
   (4357,[191, 5]),
   (4363,[3613, 5]),
   (4373,[179, 5]),
   (4391,[0, 13]),
   (4397,[0, 25]),
   (4409,[125, 881]),
   (4421,[23, 19]),
   (4423,[47, 5]),
   (4441,[0, 167]),
   (4447,[0, 25]),
   (4451,[17, 0]),
   (4457,[71, 5]),
   (4463,[19, 5]),
   (4481,[13, 67]),
   (4483,[0, 5]),
   (4493,[1229, 5]),
   (4507,[13, 5]),
   (4513,[23, 5]),
   (4517,[47, 5]),
   (4519,[5, 0]),
   (4523,[457, 5]),
   (4547,[101, 25]),
   (4549,[5, 3371]),
   (4561,[0, 43]),
   (4567,[43, 5]),
   (4583,[53, 5]),
   (4591,[1597, 613]),
   (4597,[1237, 125]),
   (4603,[0, 25]),
   (4621,[17, 6869]),
   (4637,[13, 5]),
   (4639,[5, 79]),
   (4643,[0, 5]),
   (4649,[5, 19]),
   (4651,[23, 13]),
   (4657,[8069, 5]),
   (4663,[13, 5]),
   (4673,[1033, 5]),
   (4679,[5, 3119]),
   (4691,[19, 181]),
   (4703,[0, 25]),
   (4721,[0, 181]),
   (4723,[17, 5]),
   (4729,[5, 13]),
   (4733,[3229, 5]),
   (4751,[73, 283])]

private def part8 : List Row :=
  [(4759,[25, 0]),
   (4783,[859, 5]),
   (4787,[109, 5]),
   (4789,[5, 2393]),
   (4793,[13, 5]),
   (4799,[5, 0]),
   (4801,[0, 19]),
   (4813,[139, 5]),
   (4817,[0, 5]),
   (4831,[0, 31]),
   (4861,[961, 0]),
   (4871,[13, 53]),
   (4877,[0, 5]),
   (4889,[5, 19]),
   (4903,[0, 125]),
   (4909,[125, 1721]),
   (4919,[5, 0]),
   (4931,[181, 0]),
   (4933,[89, 5]),
   (4937,[439, 5]),
   (4943,[0, 5]),
   (4951,[101, 97]),
   (4957,[19, 5]),
   (4967,[0, 5]),
   (4969,[5, 13]),
   (4973,[23, 5]),
   (4987,[41, 5]),
   (4993,[37, 5]),
   (4999,[5, 79]),
   (5003,[151, 25]),
   (5009,[25, 103]),
   (5011,[0, 0]),
   (5021,[113, 13]),
   (5023,[811, 5]),
   (5039,[5, 131]),
   (5051,[0, 0]),
   (5059,[25, 0]),
   (5077,[0, 5]),
   (5081,[47, 1811]),
   (5087,[163, 5]),
   (5099,[5, 13]),
   (5101,[769, 0]),
   (5107,[211, 5]),
   (5113,[53, 5]),
   (5119,[5, 13]),
   (5147,[19, 25]),
   (5153,[101, 625]),
   (5167,[71, 5]),
   (5171,[31, 13]),
   (5179,[5, 131]),
   (5189,[5, 53]),
   (5197,[433, 25]),
   (5209,[25, 1777]),
   (5227,[317, 5]),
   (5231,[0, 19]),
   (5233,[17, 5]),
   (5237,[0, 5]),
   (5261,[169, 0]),
   (5273,[0, 5]),
   (5279,[5, 587]),
   (5281,[149, 13]),
   (5297,[29, 25]),
   (5303,[79, 25]),
   (5309,[25, 0]),
   (5323,[0, 5]),
   (5333,[0, 5]),
   (5347,[83, 125]),
   (5351,[97, 109]),
   (5381,[307, 223]),
   (5387,[529, 5]),
   (5393,[0, 5]),
   (5399,[5, 31]),
   (5407,[137, 5]),
   (5413,[19, 5]),
   (5417,[13, 5]),
   (5419,[5, 67]),
   (5431,[53, 169]),
   (5437,[17, 5]),
   (5441,[109, 131]),
   (5443,[13, 5])]

private def part9 : List Row :=
  [(5449,[5, 0]),
   (5471,[17, 0]),
   (5477,[3793, 5]),
   (5479,[5, 0]),
   (5483,[0, 5]),
   (5501,[3169, 43]),
   (5503,[191, 25]),
   (5507,[61, 5]),
   (5519,[5, 2731]),
   (5521,[13, 449]),
   (5527,[19, 5]),
   (5531,[0, 0]),
   (5557,[101, 5]),
   (5563,[0, 5]),
   (5569,[5, 67]),
   (5573,[13, 5]),
   (5581,[107, 0]),
   (5591,[0, 1607]),
   (5623,[727, 5]),
   (5639,[5, 13]),
   (5641,[17, 3301]),
   (5647,[139, 25]),
   (5651,[13, 0]),
   (5653,[4157, 125]),
   (5657,[1949, 5]),
   (5659,[125, 0]),
   (5669,[5, 0]),
   (5683,[0, 5]),
   (5689,[5, 0]),
   (5693,[0, 5]),
   (5701,[751, 0]),
   (5711,[347, 0]),
   (5717,[361, 5]),
   (5737,[173, 5]),
   (5741,[0, 241]),
   (5743,[17, 5]),
   (5749,[5, 13]),
   (5779,[5, 151]),
   (5783,[419, 5]),
   (5791,[31, 0]),
   (5801,[23, 13]),
   (5807,[13, 5]),
   (5813,[257, 5]),
   (5821,[233, 13]),
   (5827,[0, 5]),
   (5839,[5, 19]),
   (5843,[3301, 5]),
   (5849,[5, 0]),
   (5851,[0, 43]),
   (5857,[43, 5]),
   (5861,[317, 0]),
   (5867,[6737, 5]),
   (5869,[5, 113]),
   (5879,[5, 13]),
   (5881,[37, 0]),
   (5897,[0, 25]),
   (5903,[661, 125]),
   (5923,[0, 5]),
   (5927,[47, 5]),
   (5939,[5, 0]),
   (5953,[0, 25]),
   (5981,[17, 5407]),
   (5987,[0, 5]),
   (6007,[0, 5]),
   (6011,[83, 2789]),
   (6029,[5, 13]),
   (6037,[5701, 5]),
   (6043,[0, 5]),
   (6047,[0, 25]),
   (6053,[41, 25]),
   (6067,[13, 5]),
   (6073,[4547, 5]),
   (6079,[5, 947]),
   (6089,[5, 67]),
   (6091,[6113, 593]),
   (6101,[31, 419]),
   (6113,[8293, 5]),
   (6121,[0, 263]),
   (6131,[0, 19]),
   (6133,[0, 5])]

private def part10 : List Row :=
  [(6143,[0, 5]),
   (6151,[17, 1217]),
   (6163,[31, 5]),
   (6173,[19, 5]),
   (6197,[13, 25]),
   (6199,[5, 463]),
   (6203,[139, 25]),
   (6211,[19, 13]),
   (6217,[41, 5]),
   (6221,[0, 0]),
   (6229,[5, 0]),
   (6247,[0, 25]),
   (6257,[6317, 5]),
   (6263,[1637, 5]),
   (6269,[5, 13]),
   (6271,[0, 0]),
   (6277,[0, 5]),
   (6287,[17, 5]),
   (6299,[5, 647]),
   (6301,[13, 97]),
   (6311,[6353, 1249]),
   (6317,[643, 5]),
   (6323,[0, 5]),
   (6329,[5, 31]),
   (6337,[0, 5]),
   (6343,[83, 5]),
   (6353,[13, 25]),
   (6359,[25, 19]),
   (6361,[61, 43]),
   (6367,[0, 5]),
   (6373,[43, 5]),
   (6379,[5, 3331]),
   (6389,[5, 4127]),
   (6397,[47, 25]),
   (6421,[521, 79]),
   (6427,[0, 5]),
   (6449,[5, 283]),
   (6451,[197, 13]),
   (6469,[5, 233]),
   (6473,[31, 5]),
   (6481,[139, 379]),
   (6491,[17, 67]),
   (6521,[179, 0]),
   (6529,[5, 13]),
   (6547,[37, 25]),
   (6551,[1381, 0]),
   (6553,[19, 25]),
   (6563,[67, 5]),
   (6569,[5, 283]),
   (6571,[0, 0]),
   (6577,[0, 5]),
   (6581,[0, 13]),
   (6599,[5, 19]),
   (6607,[0, 5]),
   (6619,[5, 43]),
   (6637,[0, 5]),
   (6653,[617, 125]),
   (6659,[125, 13]),
   (6661,[17, 223]),
   (6673,[0, 5]),
   (6679,[5, 13]),
   (6689,[5, 97]),
   (6691,[13, 31]),
   (6701,[5867, 19]),
   (6703,[53, 25]),
   (6709,[25, 599]),
   (6719,[5, 223]),
   (6733,[3547, 5]),
   (6737,[0, 5]),
   (6761,[0, 0]),
   (6763,[17, 5]),
   (6779,[5, 53]),
   (6781,[19, 331]),
   (6791,[41, 43]),
   (6793,[0, 5]),
   (6803,[43, 25]),
   (6823,[0, 5]),
   (6827,[0, 5]),
   (6829,[5, 0]),
   (6833,[349, 5])]

private def part11 : List Row :=
  [(6841,[83, 13]),
   (6857,[19, 5]),
   (6863,[29, 5]),
   (6869,[5, 2801]),
   (6871,[71, 0]),
   (6883,[79, 5]),
   (6899,[5, 997]),
   (6907,[31, 5]),
   (6911,[0, 0]),
   (6917,[37, 5]),
   (6947,[0, 25]),
   (6949,[5, 31]),
   (6959,[25, 1847]),
   (6961,[47, 0]),
   (6967,[17, 5]),
   (6971,[19, 13]),
   (6977,[13, 5]),
   (6983,[0, 5]),
   (6991,[37, 13]),
   (6997,[23, 25]),
   (7001,[17, 31]),
   (7013,[71, 5]),
   (7019,[5, 2683]),
   (7027,[0, 5]),
   (7039,[5, 0]),
   (7043,[23, 5]),
   (7057,[4513, 5]),
   (7069,[5, 13]),
   (7079,[5, 0]),
   (7103,[17, 25]),
   (7109,[25, 0]),
   (7121,[173, 169]),
   (7127,[53, 5]),
   (7129,[5, 4789]),
   (7151,[241, 0]),
   (7159,[625, 0]),
   (7177,[0, 5]),
   (7187,[1571, 5]),
   (7193,[0, 5]),
   (7207,[0, 5]),
   (7211,[13, 79]),
   (7213,[37, 5]),
   (7219,[5, 757]),
   (7229,[5, 1877]),
   (7237,[13, 5]),
   (7243,[47, 5]),
   (7247,[89, 25]),
   (7253,[563, 25]),
   (7283,[41, 5]),
   (7297,[71, 25]),
   (7307,[17, 5]),
   (7309,[25, 13]),
   (7321,[0, 19]),
   (7331,[8369, 0]),
   (7333,[0, 5]),
   (7349,[5, 0]),
   (7351,[19, 103]),
   (7369,[5, 79]),
   (7393,[13, 5]),
   (7411,[23, 211]),
   (7417,[743, 5]),
   (7433,[0, 5]),
   (7451,[367, 113]),
   (7457,[23, 5]),
   (7459,[25, 169]),
   (7477,[17, 5]),
   (7481,[1283, 103]),
   (7487,[0, 5]),
   (7489,[5, 601]),
   (7499,[5, 19]),
   (7507,[107, 5]),
   (7517,[1049, 5]),
   (7523,[13, 5]),
   (7529,[5, 0]),
   (7537,[7901, 5]),
   (7541,[19, 461]),
   (7547,[0, 25]),
   (7549,[5, 361]),
   (7559,[25, 31]),
   (7561,[9871, 0])]

private def part12 : List Row :=
  [(7573,[0, 5]),
   (7577,[43, 5]),
   (7583,[1369, 5]),
   (7589,[5, 13]),
   (7591,[0, 151]),
   (7603,[89, 25]),
   (7607,[251, 5]),
   (7621,[109, 13]),
   (7639,[5, 563]),
   (7643,[193, 5]),
   (7649,[5, 0]),
   (7669,[5, 241]),
   (7673,[79, 5]),
   (7681,[17, 179]),
   (7687,[23, 5]),
   (7691,[0, 113]),
   (7699,[5, 13]),
   (7703,[61, 25]),
   (7717,[5869, 5]),
   (7723,[71, 5]),
   (7727,[103, 5]),
   (7741,[0, 0]),
   (7753,[2557, 25]),
   (7757,[13, 5]),
   (7759,[25, 0]),
   (7789,[5, 0]),
   (7793,[347, 5]),
   (7817,[17, 5]),
   (7823,[0, 5]),
   (7829,[5, 13]),
   (7841,[0, 19]),
   (7853,[8039, 25]),
   (7867,[0, 5]),
   (7873,[97, 5]),
   (7877,[0, 5]),
   (7879,[5, 19]),
   (7883,[361, 5]),
   (7901,[47, 13]),
   (7907,[29, 5]),
   (7919,[5, 0]),
   (7927,[1579, 5]),
   (7933,[103, 5]),
   (7937,[277, 5]),
   (7949,[5, 181]),
   (7951,[1669, 0]),
   (7963,[23, 5]),
   (7993,[1091, 5]),
   (8009,[25, 0]),
   (8011,[2689, 13]),
   (8017,[13, 5]),
   (8039,[5, 179]),
   (8053,[6257, 25]),
   (8059,[25, 0]),
   (8069,[5, 19]),
   (8081,[29, 19]),
   (8087,[157, 5]),
   (8089,[5, 169]),
   (8093,[43, 5]),
   (8101,[23, 0]),
   (8111,[19, 0]),
   (8117,[6199, 5]),
   (8123,[17, 5]),
   (8147,[13, 25]),
   (8161,[0, 13]),
   (8167,[0, 5]),
   (8171,[67, 1907]),
   (8179,[5, 31]),
   (8191,[17, 73]),
   (8209,[25, 0]),
   (8219,[5, 13]),
   (8221,[7487, 19]),
   (8231,[3121, 281]),
   (8233,[509, 5]),
   (8237,[0, 5]),
   (8243,[2963, 5]),
   (8263,[19, 5]),
   (8269,[5, 613]),
   (8273,[0, 5]),
   (8287,[3863, 5]),
   (8291,[71, 13])]

private def part13 : List Row :=
  [(8293,[17, 5]),
   (8297,[419, 25]),
   (8311,[179, 181]),
   (8317,[0, 5]),
   (8329,[5, 0]),
   (8353,[0, 25]),
   (8363,[107, 5]),
   (8369,[5, 13]),
   (8377,[19, 5]),
   (8387,[0, 5]),
   (8389,[5, 0]),
   (8419,[5, 0]),
   (8423,[23, 5]),
   (8429,[5, 179]),
   (8431,[41, 43]),
   (8443,[0, 5]),
   (8447,[5437, 25]),
   (8461,[0, 19]),
   (8467,[0, 5]),
   (8501,[83, 67]),
   (8513,[41, 5]),
   (8521,[0, 0]),
   (8527,[701, 5]),
   (8537,[13, 5]),
   (8539,[5, 0]),
   (8543,[0, 5]),
   (8563,[13, 5]),
   (8573,[67, 5]),
   (8581,[31, 53]),
   (8597,[241, 625]),
   (8599,[5, 73]),
   (8609,[25, 13]),
   (8623,[5051, 5]),
   (8627,[151, 5]),
   (8629,[5, 13]),
   (8641,[169, 2707]),
   (8647,[1549, 25]),
   (8663,[0, 5]),
   (8669,[5, 383]),
   (8677,[41, 5]),
   (8681,[19, 13]),
   (8689,[5, 19]),
   (8693,[13, 5]),
   (8699,[5, 0]),
   (8707,[67, 5]),
   (8713,[2347, 5]),
   (8719,[5, 241]),
   (8731,[7307, 373]),
   (8737,[577, 5]),
   (8741,[443, 0]),
   (8747,[47, 25]),
   (8753,[0, 25]),
   (8761,[1567, 0]),
   (8779,[5, 3217]),
   (8783,[0, 5]),
   (8803,[17, 25]),
   (8807,[0, 5]),
   (8819,[5, 109]),
   (8821,[587, 113]),
   (8831,[0, 97]),
   (8837,[17, 5]),
   (8839,[5, 109]),
   (8849,[5, 0]),
   (8861,[0, 31]),
   (8863,[113, 5]),
   (8867,[43, 5]),
   (8887,[733, 5]),
   (8893,[29, 5]),
   (8923,[41, 5]),
   (8929,[5, 0]),
   (8933,[0, 5]),
   (8941,[191, 13]),
   (8951,[29, 617]),
   (8963,[103, 5]),
   (8969,[5, 131]),
   (8971,[0, 491]),
   (8999,[5, 13]),
   (9001,[71, 0]),
   (9007,[17, 5]),
   (9011,[59, 0])]

private def part14 : List Row :=
  [(9013,[0, 5]),
   (9029,[5, 0]),
   (9041,[17, 2579]),
   (9043,[0, 5]),
   (9049,[5, 3673]),
   (9059,[25, 163]),
   (9067,[23, 5]),
   (9091,[0, 937]),
   (9103,[0, 25]),
   (9109,[25, 31]),
   (9127,[1871, 5]),
   (9133,[167, 5]),
   (9137,[19, 5]),
   (9151,[977, 269]),
   (9157,[0, 5]),
   (9161,[13, 0]),
   (9173,[0, 5]),
   (9181,[347, 13]),
   (9187,[13, 5]),
   (9199,[5, 43]),
   (9203,[1031, 25]),
   (9209,[25, 19]),
   (9221,[0, 19]),
   (9227,[691, 5]),
   (9239,[5, 653]),
   (9241,[29, 0]),
   (9257,[571, 5]),
   (9277,[73, 5]),
   (9281,[0, 0]),
   (9283,[6917, 5]),
   (9293,[0, 5]),
   (9311,[47, 13]),
   (9319,[5, 0]),
   (9323,[191, 5]),
   (9337,[0, 5]),
   (9341,[0, 0]),
   (9343,[13, 5]),
   (9349,[5, 0]),
   (9371,[331, 43]),
   (9377,[67, 5]),
   (9391,[239, 521]),
   (9397,[0, 25]),
   (9403,[19, 125]),
   (9413,[919, 5]),
   (9419,[5, 31]),
   (9421,[13, 0]),
   (9431,[0, 0]),
   (9433,[37, 5]),
   (9437,[0, 5]),
   (9439,[5, 53]),
   (9461,[4001, 13]),
   (9463,[2927, 5]),
   (9467,[167, 5]),
   (9473,[13, 5]),
   (9479,[5, 0]),
   (9491,[5119, 31]),
   (9497,[1681, 25]),
   (9511,[31, 2437]),
   (9521,[0, 211]),
   (9533,[61, 5]),
   (9539,[5, 13]),
   (9547,[521, 25]),
   (9551,[13, 19]),
   (9587,[0, 5]),
   (9601,[59, 19]),
   (9613,[907, 5]),
   (9619,[5, 0]),
   (9623,[4421, 5]),
   (9629,[5, 43]),
   (9631,[19, 0]),
   (9643,[1163, 5]),
   (9649,[5, 13]),
   (9661,[41, 0]),
   (9677,[9767, 5]),
   (9679,[5, 269]),
   (9689,[5, 269]),
   (9697,[31, 25]),
   (9719,[5, 137]),
   (9721,[289, 13]),
   (9733,[13, 5])]

private def part15 : List Row :=
  [(9739,[5, 31]),
   (9743,[41, 5]),
   (9749,[5, 1889]),
   (9767,[113, 5]),
   (9769,[5, 331]),
   (9781,[47, 1283]),
   (9787,[103, 5]),
   (9791,[137, 19]),
   (9803,[23, 25]),
   (9811,[13, 0]),
   (9817,[139, 5]),
   (9829,[5, 19]),
   (9833,[491, 5]),
   (9839,[5, 0]),
   (9851,[0, 13]),
   (9857,[17, 5]),
   (9859,[25, 0]),
   (9871,[0, 1031]),
   (9883,[31, 5]),
   (9887,[0, 5]),
   (9901,[1093, 0]),
   (9907,[41, 5]),
   (9923,[0, 5]),
   (9929,[5, 13]),
   (9931,[0, 19]),
   (9941,[13, 0]),
   (9949,[5, 1033]),
   (9967,[13, 5]),
   (9973,[19, 5]),
   (10007,[31, 5]),
   (10009,[25, 137])]

/-- One entry for each possible small prime base. In the k-th slot, a
divisor d shows that the reflection of p^k is not a prime power whenever
it has a nontrivial factor coprime to the complementary factor. A zero
entry pays the full upper price. No witness is assumed to be valid. -/
def roster : List Row :=
  part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15

def sievers := (List.range 10017).filter (fun d => smallSieve.testBit d)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sieve_eq : roster.map Prod.fst = sievers := by decide +kernel

theorem roster_ok : Covers roster := by
  intro p hp hs
  have hm : p ∈ roster.map Prod.fst := by
    rw [sieve_eq]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      (testBit_smallSieve (by omega : p < 10017)).mpr hp⟩
  obtain ⟨⟨r,w⟩,hr,h⟩ := List.mem_map.mp hm
  change r = p at h
  subst r
  exact ⟨w,hr⟩

theorem roster_distinct : roster.Nodup := by
  have h : (roster.map Prod.fst).Nodup := by
    rw [sieve_eq]
    exact List.Nodup.filter _ List.nodup_range
  exact List.Nodup.of_map _ h

lemma budget_append (n : ℕ) (xs ys : List Row) :
    budget n (xs++ys) = budget n xs + budget n ys := by
  simp only [budget, List.map_append, List.sum_append]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay0 : PLift (budget 100326534 part0 = 17828359962776937263488) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay1 : PLift (budget 100326534 part1 = 13334313688227791067792) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay2 : PLift (budget 100326534 part2 = 12595815718710953248464) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay3 : PLift (budget 100326534 part3 = 12759699706421411733232) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay4 : PLift (budget 100326534 part4 = 13867472815179226786272) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay5 : PLift (budget 100326534 part5 = 16763114042658957112496) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay6 : PLift (budget 100326534 part6 = 15915891889147166225632) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay7 : PLift (budget 100326534 part7 = 13610792723351834579200) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay8 : PLift (budget 100326534 part8 = 17787271270677810184080) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay9 : PLift (budget 100326534 part9 = 23424843831642000406432) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay10 : PLift (budget 100326534 part10 = 18997831495889838745760) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay11 : PLift (budget 100326534 part11 = 16470183838005727774896) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay12 : PLift (budget 100326534 part12 = 15955149767467210621680) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay13 : PLift (budget 100326534 part13 = 19615495755987219463328) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay14 : PLift (budget 100326534 part14 = 20483824576923577856928) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def pay15 : PLift (budget 100326534 part15 = 7108343733148984737584) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
theorem budget_eq : budget 100326534 roster = 256518404816216647807264 := by
  simp only [roster, budget_append, pay0.down, pay1.down, pay2.down, pay3.down, pay4.down, pay5.down, pay6.down, pay7.down, pay8.down, pay9.down, pay10.down, pay11.down, pay12.down, pay13.down, pay14.down, pay15.down]

end GoldbachWitness

namespace GoldbachWitness

open Finset ArithmeticFunction

noncomputable def mass (n x : ℕ) : ℝ := Λ x * Λ (n-x)

def Big (x : ℕ) := x.Prime ∧ 10016 < x

instance (x : ℕ) : Decidable (Big x) := by unfold Big; infer_instance

noncomputable def principal (n x : ℕ) :=
  if Big x ∧ Big (n-x) then mass n x else 0

lemma principal_nn (n x : ℕ) : 0 ≤ principal n x := by
  unfold principal mass
  split
  · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  · exact le_rfl

lemma flip {x n : ℕ} (hx : x ≤ n) : mass n (n-x) = mass n x := by
  unfold mass
  rw [Nat.sub_sub_self hx, mul_comm]

lemma flip_big {x n : ℕ} (hx : x ≤ n) : principal n (n-x) = principal n x := by
  unfold principal
  simp only [Nat.sub_sub_self hx, flip hx, and_comm]

lemma pay_or_big {x n : ℕ} {rs : List Row} (hr : Covers rs)
    (hx : x < n) (hn : n ≤ 100326534)
    (hp : IsPrimePow x) (hq : IsPrimePow (n-x)) :
    Big x ∨ (scale:ℝ)^2 * mass n x ≤ fee n rs x := by
  obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff x).mp hp
  by_cases hs : p ≤ 10016
  · right
    have h₁ := fee_least hr hp' hs hk hx hn hq
    have h₂ : (scale:ℝ)*Λ (p^k) ≤ upper p := by
      rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp']
      exact log_upper hp'.pos (by omega)
    have h₃ : (scale:ℝ)*Λ (n-p^k) ≤ upper n := by
      refine le_trans ?_ (log_upper (by omega) (by omega))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
      · exact_mod_cast hq.pos
      · exact_mod_cast Nat.sub_le n (p^k)
    calc
      _ = (scale:ℝ)*Λ (p^k) * ((scale:ℝ)*Λ (n-p^k)) := by unfold mass; ring
      _ ≤ (upper p : ℝ) * upper n :=
        mul_le_mul h₂ h₃ (mul_nonneg (by positivity) vonMangoldt_nonneg) (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast h₁
  · have hk' : k = 1 := by
      by_contra h
      have hpow : (10017:ℕ)^2 ≤ p^k :=
        (Nat.pow_le_pow_left (by omega : 10017 ≤ p) 2).trans
          (Nat.pow_le_pow_right hp'.pos (by omega))
      omega
    rw [hk',pow_one]
    exact Or.inl ⟨hp',by omega⟩

lemma term_le {x n : ℕ} {rs : List Row} (hr : Covers rs)
    (hx : x < n) (hn : n ≤ 100326534) :
    (scale:ℝ)^2 * mass n x ≤
      (scale:ℝ)^2 * principal n x + fee n rs x + fee n rs (n-x) := by
  have ha := mul_nonneg (sq_nonneg (scale:ℝ)) (principal_nn n x)
  have hb := Nat.cast_nonneg (α:=ℝ) (fee n rs x)
  have hc := Nat.cast_nonneg (α:=ℝ) (fee n rs (n-x))
  by_cases hp : IsPrimePow x
  · by_cases hq : IsPrimePow (n-x)
    · rcases pay_or_big hr hx hn hp hq with hp'|hp'
      · have hx' : n-(n-x) = x := Nat.sub_sub_self hx.le
        rcases pay_or_big hr (show n-x<n by have := hp.pos; omega) hn hq (hx'.symm ▸ hp)
          with hq'|hq'
        · rw [principal, if_pos ⟨hp',hq'⟩]
          linarith
        · rw [flip hx.le] at hq'
          linarith
      · linarith
    · have hz : Λ (n-x) = 0 := by rw [vonMangoldt_apply, if_neg hq]
      rw [mass, hz, mul_zero, mul_zero]
      exact add_nonneg (add_nonneg ha hb) hc
  · have hz : Λ x = 0 := by rw [vonMangoldt_apply, if_neg hp]
    rw [mass, hz, zero_mul, mul_zero]
    exact add_nonneg (add_nonneg ha hb) hc

lemma reverse_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ Icc 1 (n-1), f (n-x) = ∑ x ∈ Icc 1 (n-1), f x := by
  refine sum_bij' (fun x _ => n-x) (fun x _ => n-x) ?_ ?_ ?_ ?_ ?_
  all_goals intro x hx; have := mem_Icc.mp hx
  · exact mem_Icc.mpr ⟨by omega,by omega⟩
  · exact mem_Icc.mpr ⟨by omega,by omega⟩
  · exact Nat.sub_sub_self (by omega)
  · exact Nat.sub_sub_self (by omega)
  · rfl

theorem split_upper {n : ℕ} (hn : n ≤ 100326534) (rs : List Row)
    (hr : Covers rs) (hd : rs.Nodup) :
    (scale:ℝ)^2 * ∑ x ∈ Icc 1 (n-1), mass n x ≤
      (scale:ℝ)^2 * ∑ x ∈ Icc 1 (n-1), principal n x + 2 * budget n rs := by
  have en : (∑ x ∈ Icc 1 (n-1), (fee n rs x : ℝ)) ≤ budget n rs := by
    exact_mod_cast fee_sum n rs hd
  have ht := sum_le_sum (s := Icc 1 (n-1)) (fun x hx => term_le hr
    (show x < n by have := mem_Icc.mp hx; omega) hn)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    reverse_sum n (fun x => (fee n rs x : ℝ))] at ht
  linarith only [ht,en]

end GoldbachWitness

namespace GoldbachWitness

open Finset

lemma class_of_prime {p : ℕ} (hp : p.Prime) (h₁ : 5 ≤ p) : p%6=1 ∨ p%6=5 := by
  have h2 : ¬2 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd _ h with h'|h' <;> omega
  have h3 : ¬3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd _ h with h'|h' <;> omega
  have := Nat.mod_lt p (by decide : 0 < 6)
  interval_cases h : p%6 <;> omega

noncomputable def sequence (n j : ℕ) := principal n (6*j+1)

/-- For a multiple of six, every large prime pair has one argument 1 mod 6
and the other 5 mod 6. Count both orders by doubling the former. -/
theorem project {n m : ℕ} (he : n = 6*m) :
    ∑ x ∈ Icc 1 (n-1), principal n x = 2 * ∑ j ∈ range m, sequence n j := by
  let f (j : ℕ) := 6*j+1
  let g (j : ℕ) := n-f j
  have hf : Set.InjOn f (range m : Finset ℕ) := by
    intro j _ k _ hjk
    unfold f at hjk
    omega
  have hg : Set.InjOn g (range m : Finset ℕ) := by
    intro j hj k hk hjk
    have := mem_range.mp hj
    have := mem_range.mp hk
    unfold g f at hjk
    omega
  have hd : Disjoint ((range m).image f) ((range m).image g) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨k,hk,eq⟩ := mem_image.mp hx'
    have := mem_range.mp hk
    unfold g f at eq
    omega
  have sub : (range m).image f ∪ (range m).image g ⊆ Icc 1 (n-1) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have := mem_range.mp hj
      unfold f
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have := mem_range.mp hj
      unfold g f
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  have all (x) (hx : x ∈ Icc 1 (n-1))
      (h : x ∉ (range m).image f ∪ (range m).image g) : principal n x = 0 := by
    apply if_neg
    rintro ⟨⟨hp,hl⟩,_⟩
    have := mem_Icc.mp hx
    apply h
    rw [mem_union]
    rcases class_of_prime hp (by omega) with e|e
    · left
      exact mem_image.mpr ⟨x/6,mem_range.mpr (by omega),by unfold f; omega⟩
    · right
      exact mem_image.mpr ⟨(n-x)/6,mem_range.mpr (by omega),by unfold g f; omega⟩
  rw [← sum_subset sub all, sum_union hd, sum_image hf, sum_image hg, two_mul]
  apply congrArg ((∑ j ∈ range m, sequence n j) + ·)
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  exact flip_big (by unfold f; omega : f j ≤ n)

end GoldbachWitness

namespace GoldbachWitness
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a085264.R1.H3.lean#L952-L988 (via LTS Wiki)
def firstMultiple (start square : ℕ) : ℕ := (square - start % square) % square

theorem firstMultiple_iff {square start i : ℕ} (positive : 0 < square) :
    square ∣ start+i ↔ ∃ q, i = firstMultiple start square + square*q := by
  have below : firstMultiple start square < square := Nat.mod_lt _ positive
  have startBelow := Nat.mod_lt start positive
  have divides : square ∣ start + firstMultiple start square := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    unfold firstMultiple
    by_cases z : start % square = 0
    · simp [z]
    · have offsetLt : square - start % square < square := by omega
      have total : start % square + (square - start % square) = square := by omega
      rw [Nat.mod_mod, Nat.mod_eq_of_lt offsetLt, total, Nat.mod_self]
  constructor
  · intro h
    have eq := Nat.ModEq.add_left_cancel' start
      ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr divides).symm)
    change i%square = firstMultiple start square % square at eq
    rw [Nat.mod_eq_of_lt below] at eq
    exact ⟨i/square, by simpa only [eq] using (Nat.mod_add_div i square).symm⟩
  · rintro ⟨q, eq⟩
    rw [eq, ← Nat.add_assoc]
    exact dvd_add divides (dvd_mul_right square q)

lemma first_sum (a : ℕ) {d : ℕ} (hd : 0 < d) : d ∣ a + firstMultiple a d :=
  (firstMultiple_iff hd).mpr ⟨0,by simp⟩

/-- The mask for one divisor can only remove actual multiples. The
height affects efficiency but needs no mathematical lower bound. -/
def marked (d u h a : ℕ) :=
  multMask d h <<< firstMultiple (a*u) d

lemma factor {d u h a i : ℕ} (hd : 0 < d) (hu : ∃ t, u*6 = 1+d*t)
    (hm : (marked d u h a).testBit i = true) : d ∣ a + 6*i := by
  rw [marked, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff,
      testBit_multMask hd] at hm
  obtain ⟨hl,hdiv,_⟩ := hm
  have hw := dvd_add (first_sum (a*u) hd) hdiv
  rw [add_assoc, Nat.add_sub_of_le hl] at hw
  obtain ⟨t,ht⟩ := hu
  apply (Nat.dvd_add_iff_left (dvd_mul_right d (a*t))).mpr
  rw [show a+6*i+d*(a*t) = (a*u+i)*6 by
    rw [add_mul, mul_assoc, ht]; ring]
  exact dvd_mul_of_dvd_left hw 6

abbrev Key := ℕ × ℕ × ℕ

def validKey (r : Key) : Bool :=
  let d := r.1
  let u := r.2.1
  decide (2 ≤ d ∧ d ≤ 10016 ∧ (u*6 = 1 + d ∨ u*6 = 1+d*5))

/-- Test both a+6i and n-(a+6i). For the latter add the complement of n-a
modulo d to 6i, so both progressions use the same mask routine. -/
def excluded (n a : ℕ) : List Key → ℕ
  | [] => 0
  | (d,u,h) :: rs =>
    (marked d u h a ||| marked d u h (firstMultiple (n-a) d)) ||| excluded n a rs

lemma excluded_false {n a i : ℕ} (ha : Big (a+6*i)) (hc : Big (n-(a+6*i)))
    (rs : List Key) (hr : rs.all validKey = true) :
    (excluded n a rs).testBit i = false := by
  induction rs with
  | nil => simp [excluded]
  | cons r rs ih =>
    obtain ⟨d,u,h⟩ := r
    rw [List.all_cons, Bool.and_eq_true] at hr
    obtain ⟨hd,hr⟩ := hr
    simp only [validKey, decide_eq_true_eq] at hd
    obtain ⟨hl,hu,he⟩ := hd
    have he' : ∃ t, u*6 = 1+d*t := by
      rcases he with e|e
      · exact ⟨1,by simpa using e⟩
      · exact ⟨5,e⟩
    have hp : 0 < d := by omega
    rw [excluded,Nat.testBit_lor, ih hr, Bool.or_false, Nat.testBit_lor]
    by_contra hx
    have ht := Bool.eq_true_of_not_eq_false hx
    rw [Bool.or_eq_true] at ht
    rcases ht with ht|ht
    · have hdiv := factor hp he' ht
      obtain ⟨hpr,hb⟩ := ha
      rcases hpr.eq_one_or_self_of_dvd d hdiv with e|e <;> omega
    · have hdiv := factor hp he' ht
      have hm := Nat.dvd_sub (first_sum (n-a) hp) hdiv
      rw [show n-a+firstMultiple (n-a) d-(firstMultiple (n-a) d+6*i) = n-(a+6*i)
        by omega] at hm
      obtain ⟨hpr,hb⟩ := hc
      rcases hpr.eq_one_or_self_of_dvd d hm with e|e <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Divisors, inverses of six, and mask heights. -/
def keys : List Key :=
  [(5,1,16), (7,6,16), (11,2,15), (13,11,15), (17,3,14), (19,16,14), (23,4,14), (29,5,14),
   (31,26,14), (37,31,13), (41,7,13), (43,36,13), (47,8,13), (53,9,13), (59,10,13), (61,51,13),
   (67,56,12), (71,12,12), (73,61,12), (79,66,12), (83,14,12), (89,15,12), (97,81,12), (101,17,12),
   (103,86,12), (107,18,12), (109,91,12), (113,19,12), (127,106,12), (131,22,11), (137,23,11), (139,116,11),
   (149,25,11), (151,126,11), (157,131,11), (163,136,11), (167,28,11), (173,29,11), (179,30,11), (181,151,11),
   (191,32,11), (193,161,11), (197,33,11), (199,166,11), (211,176,11), (223,186,11), (227,38,11), (229,191,11),
   (233,39,11), (239,40,11), (241,201,11), (251,42,11), (257,43,10), (263,44,10), (269,45,10), (271,226,10),
   (277,231,10), (281,47,10), (283,236,10), (293,49,10), (307,256,10), (311,52,10), (313,261,10), (317,53,10),
   (331,276,10), (337,281,10), (347,58,10), (349,291,10), (353,59,10), (359,60,10), (367,306,10), (373,311,10),
   (379,316,10), (383,64,10), (389,65,10), (397,331,10), (401,67,10), (409,341,10), (419,70,10), (421,351,10),
   (431,72,10), (433,361,10), (439,366,10), (443,74,10), (449,75,10), (457,381,10), (461,77,10), (463,386,10),
   (467,78,10), (479,80,10), (487,406,10), (491,82,10), (499,416,10), (503,84,10), (509,85,10), (521,87,9),
   (523,436,9), (541,451,9), (547,456,9), (557,93,9), (563,94,9), (569,95,9), (571,476,9), (577,481,9),
   (587,98,9), (593,99,9), (599,100,9), (601,501,9), (607,506,9), (613,511,9), (617,103,9), (619,516,9),
   (631,526,9), (641,107,9), (643,536,9), (647,108,9), (653,109,9), (659,110,9), (661,551,9), (673,561,9),
   (677,113,9), (683,114,9), (691,576,9), (701,117,9), (709,591,9), (719,120,9), (727,606,9), (733,611,9),
   (739,616,9), (743,124,9), (751,626,9), (757,631,9), (761,127,9), (769,641,9), (773,129,9), (787,656,9),
   (797,133,9), (809,135,9), (811,676,9), (821,137,9), (823,686,9), (827,138,9), (829,691,9), (839,140,9),
   (853,711,9), (857,143,9), (859,716,9), (863,144,9), (877,731,9), (881,147,9), (883,736,9), (887,148,9),
   (907,756,9), (911,152,9), (919,766,9), (929,155,9), (937,781,9), (941,157,9), (947,158,9), (953,159,9),
   (967,806,9), (971,162,9), (977,163,9), (983,164,9), (991,826,9), (997,831,9), (1009,841,9), (1013,169,9),
   (1019,170,9), (1021,851,9), (1031,172,8), (1033,861,8), (1039,866,8), (1049,175,8), (1051,876,8), (1061,177,8),
   (1063,886,8), (1069,891,8), (1087,906,8), (1091,182,8), (1093,911,8), (1097,183,8), (1103,184,8), (1109,185,8),
   (1117,931,8), (1123,936,8), (1129,941,8), (1151,192,8), (1153,961,8), (1163,194,8), (1171,976,8), (1181,197,8),
   (1187,198,8), (1193,199,8), (1201,1001,8), (1213,1011,8), (1217,203,8), (1223,204,8), (1229,205,8), (1231,1026,8),
   (1237,1031,8), (1249,1041,8), (1259,210,8), (1277,213,8), (1279,1066,8), (1283,214,8), (1289,215,8), (1291,1076,8),
   (1297,1081,8), (1301,217,8), (1303,1086,8), (1307,218,8), (1319,220,8), (1321,1101,8), (1327,1106,8), (1361,227,8),
   (1367,228,8), (1373,229,8), (1381,1151,8), (1399,1166,8), (1409,235,8), (1423,1186,8), (1427,238,8), (1429,1191,8),
   (1433,239,8), (1439,240,8), (1447,1206,8), (1451,242,8), (1453,1211,8), (1459,1216,8), (1471,1226,8), (1481,247,8),
   (1483,1236,8), (1487,248,8), (1489,1241,8), (1493,249,8), (1499,250,8), (1511,252,8), (1523,254,8), (1531,1276,8),
   (1543,1286,8), (1549,1291,8), (1553,259,8), (1559,260,8), (1567,1306,8), (1571,262,8), (1579,1316,8), (1583,264,8),
   (1597,1331,8), (1601,267,8), (1607,268,8), (1609,1341,8), (1613,269,8), (1619,270,8), (1621,1351,8), (1627,1356,8),
   (1637,273,8), (1657,1381,8), (1663,1386,8), (1667,278,8), (1669,1391,8), (1693,1411,8), (1697,283,8), (1699,1416,8),
   (1709,285,8), (1721,287,8), (1723,1436,8), (1733,289,8), (1741,1451,8), (1747,1456,8), (1753,1461,8), (1759,1466,8),
   (1777,1481,8), (1783,1486,8), (1787,298,8), (1789,1491,8), (1801,1501,8), (1811,302,8), (1823,304,8), (1831,1526,8),
   (1847,308,8), (1861,1551,8), (1867,1556,8), (1871,312,8), (1873,1561,8), (1877,313,8), (1879,1566,8), (1889,315,8),
   (1901,317,8), (1907,318,8), (1913,319,8), (1931,322,8), (1933,1611,8), (1949,325,8), (1951,1626,8), (1973,329,8),
   (1979,330,8), (1987,1656,8), (1993,1661,8), (1997,333,8), (1999,1666,8), (2003,334,8), (2011,1676,8), (2017,1681,8),
   (2027,338,8), (2029,1691,8), (2039,340,8), (2053,1711,7), (2063,344,7), (2069,345,7), (2081,347,7), (2083,1736,7),
   (2087,348,7), (2089,1741,7), (2099,350,7), (2111,352,7), (2113,1761,7), (2129,355,7), (2131,1776,7), (2137,1781,7),
   (2141,357,7), (2143,1786,7), (2153,359,7), (2161,1801,7), (2179,1816,7), (2203,1836,7), (2207,368,7), (2213,369,7),
   (2221,1851,7), (2237,373,7), (2239,1866,7), (2243,374,7), (2251,1876,7), (2267,378,7), (2269,1891,7), (2273,379,7),
   (2281,1901,7), (2287,1906,7), (2293,1911,7), (2297,383,7), (2309,385,7), (2311,1926,7), (2333,389,7), (2339,390,7),
   (2341,1951,7), (2347,1956,7), (2351,392,7), (2357,393,7), (2371,1976,7), (2377,1981,7), (2381,397,7), (2383,1986,7),
   (2389,1991,7), (2393,399,7), (2399,400,7), (2411,402,7), (2417,403,7), (2423,404,7), (2437,2031,7), (2441,407,7),
   (2447,408,7), (2459,410,7), (2467,2056,7), (2473,2061,7), (2477,413,7), (2503,2086,7), (2521,2101,7), (2531,422,7),
   (2539,2116,7), (2543,424,7), (2549,425,7), (2551,2126,7), (2557,2131,7), (2579,430,7), (2591,432,7), (2593,2161,7),
   (2609,435,7), (2617,2181,7), (2621,437,7), (2633,439,7), (2647,2206,7), (2657,443,7), (2659,2216,7), (2663,444,7),
   (2671,2226,7), (2677,2231,7), (2683,2236,7), (2687,448,7), (2689,2241,7), (2693,449,7), (2699,450,7), (2707,2256,7),
   (2711,452,7), (2713,2261,7), (2719,2266,7), (2729,455,7), (2731,2276,7), (2741,457,7), (2749,2291,7), (2753,459,7),
   (2767,2306,7), (2777,463,7), (2789,465,7), (2791,2326,7), (2797,2331,7), (2801,467,7), (2803,2336,7), (2819,470,7),
   (2833,2361,7), (2837,473,7), (2843,474,7), (2851,2376,7), (2857,2381,7), (2861,477,7), (2879,480,7), (2887,2406,7),
   (2897,483,7), (2903,484,7), (2909,485,7), (2917,2431,7), (2927,488,7), (2939,490,7), (2953,2461,7), (2957,493,7),
   (2963,494,7), (2969,495,7), (2971,2476,7), (2999,500,7), (3001,2501,7), (3011,502,7), (3019,2516,7), (3023,504,7),
   (3037,2531,7), (3041,507,7), (3049,2541,7), (3061,2551,7), (3067,2556,7), (3079,2566,7), (3083,514,7), (3089,515,7),
   (3109,2591,7), (3119,520,7), (3121,2601,7), (3137,523,7), (3163,2636,7), (3167,528,7), (3169,2641,7), (3181,2651,7),
   (3187,2656,7), (3191,532,7), (3203,534,7), (3209,535,7), (3217,2681,7), (3221,537,7), (3229,2691,7), (3251,542,7),
   (3253,2711,7), (3257,543,7), (3259,2716,7), (3271,2726,7), (3299,550,7), (3301,2751,7), (3307,2756,7), (3313,2761,7),
   (3319,2766,7), (3323,554,7), (3329,555,7), (3331,2776,7), (3343,2786,7), (3347,558,7), (3359,560,7), (3361,2801,7),
   (3371,562,7), (3373,2811,7), (3389,565,7), (3391,2826,7), (3407,568,7), (3413,569,7), (3433,2861,7), (3449,575,7),
   (3457,2881,7), (3461,577,7), (3463,2886,7), (3467,578,7), (3469,2891,7), (3491,582,7), (3499,2916,7), (3511,2926,7),
   (3517,2931,7), (3527,588,7), (3529,2941,7), (3533,589,7), (3539,590,7), (3541,2951,7), (3547,2956,7), (3557,593,7),
   (3559,2966,7), (3571,2976,7), (3581,597,7), (3583,2986,7), (3593,599,7), (3607,3006,7), (3613,3011,7), (3617,603,7),
   (3623,604,7), (3631,3026,7), (3637,3031,7), (3643,3036,7), (3659,610,7), (3671,612,7), (3673,3061,7), (3677,613,7),
   (3691,3076,7), (3697,3081,7), (3701,617,7), (3709,3091,7), (3719,620,7), (3727,3106,7), (3733,3111,7), (3739,3116,7),
   (3761,627,7), (3767,628,7), (3769,3141,7), (3779,630,7), (3793,3161,7), (3797,633,7), (3803,634,7), (3821,637,7),
   (3823,3186,7), (3833,639,7), (3847,3206,7), (3851,642,7), (3853,3211,7), (3863,644,7), (3877,3231,7), (3881,647,7),
   (3889,3241,7), (3907,3256,7), (3911,652,7), (3917,653,7), (3919,3266,7), (3923,654,7), (3929,655,7), (3931,3276,7),
   (3943,3286,7), (3947,658,7), (3967,3306,7), (3989,665,7), (4001,667,7), (4003,3336,7), (4007,668,7), (4013,669,7),
   (4019,670,7), (4021,3351,7), (4027,3356,7), (4049,675,7), (4051,3376,7), (4057,3381,7), (4073,679,7), (4079,680,7),
   (4091,682,7), (4093,3411,7), (4099,3416,6), (4111,3426,6), (4127,688,6), (4129,3441,6), (4133,689,6), (4139,690,6),
   (4153,3461,6), (4157,693,6), (4159,3466,6), (4177,3481,6), (4201,3501,6), (4211,702,6), (4217,703,6), (4219,3516,6),
   (4229,705,6), (4231,3526,6), (4241,707,6), (4243,3536,6), (4253,709,6), (4259,710,6), (4261,3551,6), (4271,712,6),
   (4273,3561,6), (4283,714,6), (4289,715,6), (4297,3581,6), (4327,3606,6), (4337,723,6), (4339,3616,6), (4349,725,6),
   (4357,3631,6), (4363,3636,6), (4373,729,6), (4391,732,6), (4397,733,6), (4409,735,6), (4421,737,6), (4423,3686,6),
   (4441,3701,6), (4447,3706,6), (4451,742,6), (4457,743,6), (4463,744,6), (4481,747,6), (4483,3736,6), (4493,749,6),
   (4507,3756,6), (4513,3761,6), (4517,753,6), (4519,3766,6), (4523,754,6), (4547,758,6), (4549,3791,6), (4561,3801,6),
   (4567,3806,6), (4583,764,6), (4591,3826,6), (4597,3831,6), (4603,3836,6), (4621,3851,6), (4637,773,6), (4639,3866,6),
   (4643,774,6), (4649,775,6), (4651,3876,6), (4657,3881,6), (4663,3886,6), (4673,779,6), (4679,780,6), (4691,782,6),
   (4703,784,6), (4721,787,6), (4723,3936,6), (4729,3941,6), (4733,789,6), (4751,792,6), (4759,3966,6), (4783,3986,6),
   (4787,798,6), (4789,3991,6), (4793,799,6), (4799,800,6), (4801,4001,6), (4813,4011,6), (4817,803,6), (4831,4026,6),
   (4861,4051,6), (4871,812,6), (4877,813,6), (4889,815,6), (4903,4086,6), (4909,4091,6), (4919,820,6), (4931,822,6),
   (4933,4111,6), (4937,823,6), (4943,824,6), (4951,4126,6), (4957,4131,6), (4967,828,6), (4969,4141,6), (4973,829,6),
   (4987,4156,6), (4993,4161,6), (4999,4166,6), (5003,834,6), (5009,835,6), (5011,4176,6), (5021,837,6), (5023,4186,6),
   (5039,840,6), (5051,842,6), (5059,4216,6), (5077,4231,6), (5081,847,6), (5087,848,6), (5099,850,6), (5101,4251,6),
   (5107,4256,6), (5113,4261,6), (5119,4266,6), (5147,858,6), (5153,859,6), (5167,4306,6), (5171,862,6), (5179,4316,6),
   (5189,865,6), (5197,4331,6), (5209,4341,6), (5227,4356,6), (5231,872,6), (5233,4361,6), (5237,873,6), (5261,877,6),
   (5273,879,6), (5279,880,6), (5281,4401,6), (5297,883,6), (5303,884,6), (5309,885,6), (5323,4436,6), (5333,889,6),
   (5347,4456,6), (5351,892,6), (5381,897,6), (5387,898,6), (5393,899,6), (5399,900,6), (5407,4506,6), (5413,4511,6),
   (5417,903,6), (5419,4516,6), (5431,4526,6), (5437,4531,6), (5441,907,6), (5443,4536,6), (5449,4541,6), (5471,912,6),
   (5477,913,6), (5479,4566,6), (5483,914,6), (5501,917,6), (5503,4586,6), (5507,918,6), (5519,920,6), (5521,4601,6),
   (5527,4606,6), (5531,922,6), (5557,4631,6), (5563,4636,6), (5569,4641,6), (5573,929,6), (5581,4651,6), (5591,932,6),
   (5623,4686,6), (5639,940,6), (5641,4701,6), (5647,4706,6), (5651,942,6), (5653,4711,6), (5657,943,6), (5659,4716,6),
   (5669,945,6), (5683,4736,6), (5689,4741,6), (5693,949,6), (5701,4751,6), (5711,952,6), (5717,953,6), (5737,4781,6),
   (5741,957,6), (5743,4786,6), (5749,4791,6), (5779,4816,6), (5783,964,6), (5791,4826,6), (5801,967,6), (5807,968,6),
   (5813,969,6), (5821,4851,6), (5827,4856,6), (5839,4866,6), (5843,974,6), (5849,975,6), (5851,4876,6), (5857,4881,6),
   (5861,977,6), (5867,978,6), (5869,4891,6), (5879,980,6), (5881,4901,6), (5897,983,6), (5903,984,6), (5923,4936,6),
   (5927,988,6), (5939,990,6), (5953,4961,6), (5981,997,6), (5987,998,6), (6007,5006,6), (6011,1002,6), (6029,1005,6),
   (6037,5031,6), (6043,5036,6), (6047,1008,6), (6053,1009,6), (6067,5056,6), (6073,5061,6), (6079,5066,6), (6089,1015,6),
   (6091,5076,6), (6101,1017,6), (6113,1019,6), (6121,5101,6), (6131,1022,6), (6133,5111,6), (6143,1024,6), (6151,5126,6),
   (6163,5136,6), (6173,1029,6), (6197,1033,6), (6199,5166,6), (6203,1034,6), (6211,5176,6), (6217,5181,6), (6221,1037,6),
   (6229,5191,6), (6247,5206,6), (6257,1043,6), (6263,1044,6), (6269,1045,6), (6271,5226,6), (6277,5231,6), (6287,1048,6),
   (6299,1050,6), (6301,5251,6), (6311,1052,6), (6317,1053,6), (6323,1054,6), (6329,1055,6), (6337,5281,6), (6343,5286,6),
   (6353,1059,6), (6359,1060,6), (6361,5301,6), (6367,5306,6), (6373,5311,6), (6379,5316,6), (6389,1065,6), (6397,5331,6),
   (6421,5351,6), (6427,5356,6), (6449,1075,6), (6451,5376,6), (6469,5391,6), (6473,1079,6), (6481,5401,6), (6491,1082,6),
   (6521,1087,6), (6529,5441,6), (6547,5456,6), (6551,1092,6), (6553,5461,6), (6563,1094,6), (6569,1095,6), (6571,5476,6),
   (6577,5481,6), (6581,1097,6), (6599,1100,6), (6607,5506,6), (6619,5516,6), (6637,5531,6), (6653,1109,6), (6659,1110,6),
   (6661,5551,6), (6673,5561,6), (6679,5566,6), (6689,1115,6), (6691,5576,6), (6701,1117,6), (6703,5586,6), (6709,5591,6),
   (6719,1120,6), (6733,5611,6), (6737,1123,6), (6761,1127,6), (6763,5636,6), (6779,1130,6), (6781,5651,6), (6791,1132,6),
   (6793,5661,6), (6803,1134,6), (6823,5686,6), (6827,1138,6), (6829,5691,6), (6833,1139,6), (6841,5701,6), (6857,1143,6),
   (6863,1144,6), (6869,1145,6), (6871,5726,6), (6883,5736,6), (6899,1150,6), (6907,5756,6), (6911,1152,6), (6917,1153,6),
   (6947,1158,6), (6949,5791,6), (6959,1160,6), (6961,5801,6), (6967,5806,6), (6971,1162,6), (6977,1163,6), (6983,1164,6),
   (6991,5826,6), (6997,5831,6), (7001,1167,6), (7013,1169,6), (7019,1170,6), (7027,5856,6), (7039,5866,6), (7043,1174,6),
   (7057,5881,6), (7069,5891,6), (7079,1180,6), (7103,1184,6), (7109,1185,6), (7121,1187,6), (7127,1188,6), (7129,5941,6),
   (7151,1192,6), (7159,5966,6), (7177,5981,6), (7187,1198,6), (7193,1199,6), (7207,6006,6), (7211,1202,6), (7213,6011,6),
   (7219,6016,6), (7229,1205,6), (7237,6031,6), (7243,6036,6), (7247,1208,6), (7253,1209,6), (7283,1214,6), (7297,6081,6),
   (7307,1218,6), (7309,6091,6), (7321,6101,6), (7331,1222,6), (7333,6111,6), (7349,1225,6), (7351,6126,6), (7369,6141,6),
   (7393,6161,6), (7411,6176,6), (7417,6181,6), (7433,1239,6), (7451,1242,6), (7457,1243,6), (7459,6216,6), (7477,6231,6),
   (7481,1247,6), (7487,1248,6), (7489,6241,6), (7499,1250,6), (7507,6256,6), (7517,1253,6), (7523,1254,6), (7529,1255,6),
   (7537,6281,6), (7541,1257,6), (7547,1258,6), (7549,6291,6), (7559,1260,6), (7561,6301,6), (7573,6311,6), (7577,1263,6),
   (7583,1264,6), (7589,1265,6), (7591,6326,6), (7603,6336,6), (7607,1268,6), (7621,6351,6), (7639,6366,6), (7643,1274,6),
   (7649,1275,6), (7669,6391,6), (7673,1279,6), (7681,6401,6), (7687,6406,6), (7691,1282,6), (7699,6416,6), (7703,1284,6),
   (7717,6431,6), (7723,6436,6), (7727,1288,6), (7741,6451,6), (7753,6461,6), (7757,1293,6), (7759,6466,6), (7789,6491,6),
   (7793,1299,6), (7817,1303,6), (7823,1304,6), (7829,1305,6), (7841,1307,6), (7853,1309,6), (7867,6556,6), (7873,6561,6),
   (7877,1313,6), (7879,6566,6), (7883,1314,6), (7901,1317,6), (7907,1318,6), (7919,1320,6), (7927,6606,6), (7933,6611,6),
   (7937,1323,6), (7949,1325,6), (7951,6626,6), (7963,6636,6), (7993,6661,6), (8009,1335,6), (8011,6676,6), (8017,6681,6),
   (8039,1340,6), (8053,6711,6), (8059,6716,6), (8069,1345,6), (8081,1347,6), (8087,1348,6), (8089,6741,6), (8093,1349,6),
   (8101,6751,6), (8111,1352,6), (8117,1353,6), (8123,1354,6), (8147,1358,6), (8161,6801,6), (8167,6806,6), (8171,1362,6),
   (8179,6816,6), (8191,6826,6), (8209,6841,5), (8219,1370,5), (8221,6851,5), (8231,1372,5), (8233,6861,5), (8237,1373,5),
   (8243,1374,5), (8263,6886,5), (8269,6891,5), (8273,1379,5), (8287,6906,5), (8291,1382,5), (8293,6911,5), (8297,1383,5),
   (8311,6926,5), (8317,6931,5), (8329,6941,5), (8353,6961,5), (8363,1394,5), (8369,1395,5), (8377,6981,5), (8387,1398,5),
   (8389,6991,5), (8419,7016,5), (8423,1404,5), (8429,1405,5), (8431,7026,5), (8443,7036,5), (8447,1408,5), (8461,7051,5),
   (8467,7056,5), (8501,1417,5), (8513,1419,5), (8521,7101,5), (8527,7106,5), (8537,1423,5), (8539,7116,5), (8543,1424,5),
   (8563,7136,5), (8573,1429,5), (8581,7151,5), (8597,1433,5), (8599,7166,5), (8609,1435,5), (8623,7186,5), (8627,1438,5),
   (8629,7191,5), (8641,7201,5), (8647,7206,5), (8663,1444,5), (8669,1445,5), (8677,7231,5), (8681,1447,5), (8689,7241,5),
   (8693,1449,5), (8699,1450,5), (8707,7256,5), (8713,7261,5), (8719,7266,5), (8731,7276,5), (8737,7281,5), (8741,1457,5),
   (8747,1458,5), (8753,1459,5), (8761,7301,5), (8779,7316,5), (8783,1464,5), (8803,7336,5), (8807,1468,5), (8819,1470,5),
   (8821,7351,5), (8831,1472,5), (8837,1473,5), (8839,7366,5), (8849,1475,5), (8861,1477,5), (8863,7386,5), (8867,1478,5),
   (8887,7406,5), (8893,7411,5), (8923,7436,5), (8929,7441,5), (8933,1489,5), (8941,7451,5), (8951,1492,5), (8963,1494,5),
   (8969,1495,5), (8971,7476,5), (8999,1500,5), (9001,7501,5), (9007,7506,5), (9011,1502,5), (9013,7511,5), (9029,1505,5),
   (9041,1507,5), (9043,7536,5), (9049,7541,5), (9059,1510,5), (9067,7556,5), (9091,7576,5), (9103,7586,5), (9109,7591,5),
   (9127,7606,5), (9133,7611,5), (9137,1523,5), (9151,7626,5), (9157,7631,5), (9161,1527,5), (9173,1529,5), (9181,7651,5),
   (9187,7656,5), (9199,7666,5), (9203,1534,5), (9209,1535,5), (9221,1537,5), (9227,1538,5), (9239,1540,5), (9241,7701,5),
   (9257,1543,5), (9277,7731,5), (9281,1547,5), (9283,7736,5), (9293,1549,5), (9311,1552,5), (9319,7766,5), (9323,1554,5),
   (9337,7781,5), (9341,1557,5), (9343,7786,5), (9349,7791,5), (9371,1562,5), (9377,1563,5), (9391,7826,5), (9397,7831,5),
   (9403,7836,5), (9413,1569,5), (9419,1570,5), (9421,7851,5), (9431,1572,5), (9433,7861,5), (9437,1573,5), (9439,7866,5),
   (9461,1577,5), (9463,7886,5), (9467,1578,5), (9473,1579,5), (9479,1580,5), (9491,1582,5), (9497,1583,5), (9511,7926,5),
   (9521,1587,5), (9533,1589,5), (9539,1590,5), (9547,7956,5), (9551,1592,5), (9587,1598,5), (9601,8001,5), (9613,8011,5),
   (9619,8016,5), (9623,1604,5), (9629,1605,5), (9631,8026,5), (9643,8036,5), (9649,8041,5), (9661,8051,5), (9677,1613,5),
   (9679,8066,5), (9689,1615,5), (9697,8081,5), (9719,1620,5), (9721,8101,5), (9733,8111,5), (9739,8116,5), (9743,1624,5),
   (9749,1625,5), (9767,1628,5), (9769,8141,5), (9781,8151,5), (9787,8156,5), (9791,1632,5), (9803,1634,5), (9811,8176,5),
   (9817,8181,5), (9829,8191,5), (9833,1639,5), (9839,1640,5), (9851,1642,5), (9857,1643,5), (9859,8216,5), (9871,8226,5),
   (9883,8236,5), (9887,1648,5), (9901,8251,5), (9907,8256,5), (9923,1654,5), (9929,1655,5), (9931,8276,5), (9941,1657,5),
   (9949,8291,5), (9967,8306,5), (9973,8311,5), (10007,1668,5), (10009,8341,5)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem keys_ok : keys.all validKey = true := by decide +kernel

def mask (n b : ℕ) : ℕ :=
  clear ((1 <<< min 262144 (n/6-b))-1) (excluded n (6*b+1) keys)

theorem hit {n b i : ℕ} (hn : 6 ∣ n) (hi : i < 262144)
    (ha : Big (6*(b+i)+1)) (hc : Big (n-(6*(b+i)+1))) :
    (mask n b).testBit i = true := by
  have e : 6*(b+i)+1 = 6*b+1+6*i := by omega
  rw [e] at ha hc
  have hlow := hc.2
  have h := excluded_false ha hc keys keys_ok
  rw [mask, testBit_clear, h, Bool.not_false, Bool.and_true]
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

end GoldbachWitness

namespace GoldbachWitness
open Finset ArithmeticFunction

/-- An upper estimate valid on a window of 1024 potential pairs.
The sieve need only retain all genuine pairs. -/
def charge (n b bits i : ℕ) : ℕ :=
  let a := 6*(b+i)+1
  pop bits i 1024 * upper (a+6*1023) * upper (n-a)

def Bound (n b w s : ℕ) : Prop :=
  (scale:ℝ)^2 * (∑ i ∈ range w, sequence n (b+i)) ≤ s

lemma bound_join {n b w v s t : ℕ} (h : Bound n b w s) (h' : Bound n (b+w) v t) :
    Bound n b (w+v) (s+t) := by
  unfold Bound at *
  rw [sum_range_add, mul_add, Nat.cast_add]
  simp only [← Nat.add_assoc]
  exact add_le_add h h'

lemma logBound {x A : ℕ} (hp : Big x) (hx : x ≤ A) (hu : A ≤ 100400000) :
    (scale:ℝ) * Λ x ≤ upper A := by
  have h₀ := hp.1.pos
  rw [vonMangoldt_apply_prime hp.1]
  refine le_trans ?_ (log_upper (by omega) hu)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast h₀)
    (Nat.cast_le.mpr hx)) (Nat.cast_nonneg _)

lemma charge_upper {n b i bits : ℕ} (hn : n ≤ 100326534) (h6 : 6 ∣ n)
    (hi : i+1024 ≤ 262144) (hb : bits = mask n b) :
    Bound n (b+i) 1024 (charge n b bits i) := by
  let a := 6*(b+i)+1
  let u := upper (a+6*1023)
  let v := upper (n-a)
  have hc : pop bits i 1024 = ((range 1024).filter (fun j =>
      bits.testBit (i+j) = true)).card := by
    rw [pop_eq _ _ _ (by decide), Nat.count_eq_card_filter_range]
  unfold Bound
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range 1024, if bits.testBit (i+j) then (u:ℝ)*v else 0 := by
      refine sum_le_sum ?_
      intro j hj
      have hj' := mem_range.mp hj
      let x := 6*(b+i+j)+1
      by_cases h : Big x ∧ Big (n-x)
      · have hh : bits.testBit (i+j) = true := by
          rw [hb]
          apply hit h6 (by omega)
          · rw [← Nat.add_assoc]
            exact h.1
          · rw [← Nat.add_assoc]
            exact h.2
        have hx := h.2.2
        have hl : x = a+6*j := by unfold x a; omega
        have h₁ := logBound h.1 (by omega : x ≤ a+6*1023) (by omega)
        have h₂ := logBound h.2 (by omega : n-x ≤ n-a) (by omega)
        rw [if_pos hh]
        change (scale:ℝ)^2 * principal n x ≤ _
        rw [principal, if_pos h, mass]
        calc
          _ = (scale:ℝ)*Λ x * ((scale:ℝ)*Λ (n-x)) := by ring
          _ ≤ _ := mul_le_mul h₁ h₂ (mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg)
            (Nat.cast_nonneg _)
      · change (scale:ℝ)^2 * principal n x ≤ _
        rw [principal, if_neg h, mul_zero]
        split
        · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · exact le_rfl
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, charge, hc,
        Nat.cast_mul, Nat.cast_mul, mul_assoc]

def cost (n b bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cost n b bits k + charge n b bits (k*1024)

theorem cost_upper {n b bits : ℕ} (hn : n ≤ 100326534) (h6 : 6 ∣ n)
    (hb : bits = mask n b) (k : ℕ) (hk : k ≤ 256) :
    Bound n b (k*1024) (cost n b bits k) := by
  induction k with
  | zero => simp [Bound, cost]
  | succ k ih =>
    rw [Nat.succ_mul, cost]
    exact bound_join (ih (by omega)) (charge_upper hn h6 (by omega) hb)

def certify (b v : ℕ)
    (h : cost 100326534 b (mask 100326534 b) 256 = v := by decide +kernel) :
    PLift (Bound 100326534 b 262144 v) := by
  rw [← h]
  exact ⟨cost_upper (by decide) (by decide) rfl 256 (by decide)⟩

end GoldbachWitness

namespace GoldbachWitness

/- Each cost is recomputed for 256 consecutive windows of width 1024. -/

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c0 := certify 0 11566907162246047048729344

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c1 := certify 262144 11701100113970018593446640

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c2 := certify 524288 11533941707675816521815712

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c3 := certify 786432 11654591345117479537322416

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c4 := certify 1048576 11650890129211177106037856

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c5 := certify 1310720 11515833562756989527850016

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c6 := certify 1572864 11492932777520409473547984

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c7 := certify 1835008 11753603451909187520678368

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c8 := certify 2097152 11588886433656656235884144

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c9 := certify 2359296 11609001074018845343389648

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c10 := certify 2621440 11550379689513079572852960

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c11 := certify 2883584 11413731790669261131851248

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c12 := certify 3145728 11501988770943616470451232

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c13 := certify 3407872 11534577409699092779190688

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c14 := certify 3670016 11510062939843448201244976

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c15 := certify 3932160 11510093248770760779989424

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c16 := certify 4194304 11568866376475660970723376

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c17 := certify 4456448 11684843830582489172519584

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c18 := certify 4718592 11535120104647471700947632

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c19 := certify 4980736 11509147195394508403413040

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c20 := certify 5242880 11597295363548787094466080

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c21 := certify 5505024 11576165248861944723399824

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c22 := certify 5767168 11766922029645866843361584

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c23 := certify 6029312 11639802146287117317336640

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c24 := certify 6291456 11577675701958399542682080

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c25 := certify 6553600 11570398883172870307254720

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c26 := certify 6815744 11648470024107871220087024

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c27 := certify 7077888 11603983823392869147202320

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c28 := certify 7340032 11764823420062695436235536

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c29 := certify 7602176 11676586608572749537141584

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c30 := certify 7864320 11573717817016961070931200

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c31 := certify 8126464 11578877883251094818096224

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c32 := certify 8388608 11522033078828741047655776

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c33 := certify 8650752 11444071705008686913351984

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c34 := certify 8912896 11621806906675697567004240

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c35 := certify 9175040 11713724927585909203747728

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c36 := certify 9437184 11464350695988629128154464

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c37 := certify 9699328 11613940848663990873826288

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c38 := certify 9961472 11546097140815287255375584

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c39 := certify 10223616 11533329830382176638398880

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c40 := certify 10485760 11620010894638606324125120

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c41 := certify 10747904 11567194784352413535933104

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c42 := certify 11010048 11716846453446489301400880

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c43 := certify 11272192 11427457635884208829832832

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c44 := certify 11534336 11551925760155465557359536

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c45 := certify 11796480 11587591904763312507981792

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c46 := certify 12058624 11471325192751236819882352

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c47 := certify 12320768 11578333654408640546028112

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c48 := certify 12582912 11511000667329321974075424

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c49 := certify 12845056 11600775628108864931598976

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c50 := certify 13107200 11595840598003701930401296

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c51 := certify 13369344 11624928144808142274098624

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c52 := certify 13631488 11592263103882055793549440

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c53 := certify 13893632 11566381334582290640704240

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c54 := certify 14155776 11528163453598027361350848

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c55 := certify 14417920 11662177233505208319559024

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c56 := certify 14680064 11549529674492086197911600

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c57 := certify 14942208 11476479794475715777816240

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c58 := certify 15204352 11599078295507997874287984

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c59 := certify 15466496 11517608723521668667691680

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c60 := certify 15728640 11558982846278252329728928

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c61 := certify 15990784 11488748844525156994423424

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c62 := certify 16252928 11559467903848665495015104

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private def c63 := certify 16515072 9029015291942472497028240

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem chunk0 : Bound 100326534 0 2097152 92869800250407125329428336 := by
  exact (@bound_join 100326534 0 1048576 1048576 46456540329009361701314112 46413259921397763628114224
    (@bound_join 100326534 0 524288 524288 23268007276216065642175984 23188533052793296059138128
    (@bound_join 100326534 0 262144 262144 11566907162246047048729344 11701100113970018593446640
    c0.down
    c1.down)
    (@bound_join 100326534 524288 262144 262144 11533941707675816521815712 11654591345117479537322416
    c2.down
    c3.down))
    (@bound_join 100326534 1048576 524288 524288 23166723691968166633887872 23246536229429596994226352
    (@bound_join 100326534 1048576 262144 262144 11650890129211177106037856 11515833562756989527850016
    c4.down
    c5.down)
    (@bound_join 100326534 1572864 262144 262144 11492932777520409473547984 11753603451909187520678368
    c6.down
    c7.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem chunk8 : Bound 100326534 2097152 2097152 92218721357114760514854320 := by
  exact (@bound_join 100326534 2097152 1048576 1048576 46161998987857842283978000 46056722369256918230876320
    (@bound_join 100326534 2097152 524288 524288 23197887507675501579273792 22964111480182340704704208
    (@bound_join 100326534 2097152 262144 262144 11588886433656656235884144 11609001074018845343389648
    c8.down
    c9.down)
    (@bound_join 100326534 2621440 262144 262144 11550379689513079572852960 11413731790669261131851248
    c10.down
    c11.down))
    (@bound_join 100326534 3145728 524288 524288 23036566180642709249641920 23020156188614208981234400
    (@bound_join 100326534 3145728 262144 262144 11501988770943616470451232 11534577409699092779190688
    c12.down
    c13.down)
    (@bound_join 100326534 3670016 262144 262144 11510062939843448201244976 11510093248770760779989424
    c14.down
    c15.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem chunk16 : Bound 100326534 4194304 2097152 92878162295443846226167760 := by
  exact (@bound_join 100326534 4194304 1048576 1048576 46297977507100130247603632 46580184788343715978564128
    (@bound_join 100326534 4194304 524288 524288 23253710207058150143242960 23044267300041980104360672
    (@bound_join 100326534 4194304 262144 262144 11568866376475660970723376 11684843830582489172519584
    c16.down
    c17.down)
    (@bound_join 100326534 4718592 262144 262144 11535120104647471700947632 11509147195394508403413040
    c18.down
    c19.down))
    (@bound_join 100326534 5242880 524288 524288 23173460612410731817865904 23406724175932984160698224
    (@bound_join 100326534 5242880 262144 262144 11597295363548787094466080 11576165248861944723399824
    c20.down
    c21.down)
    (@bound_join 100326534 5767168 262144 262144 11766922029645866843361584 11639802146287117317336640
    c22.down
    c23.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem chunk24 : Bound 100326534 6291456 2097152 92994534161535511079630688 := by
  exact (@bound_join 100326534 6291456 1048576 1048576 46400528432632010217226144 46594005728903500862404544
    (@bound_join 100326534 6291456 524288 524288 23148074585131269849936800 23252453847500740367289344
    (@bound_join 100326534 6291456 262144 262144 11577675701958399542682080 11570398883172870307254720
    c24.down
    c25.down)
    (@bound_join 100326534 6815744 262144 262144 11648470024107871220087024 11603983823392869147202320
    c26.down
    c27.down))
    (@bound_join 100326534 7340032 524288 524288 23441410028635444973377120 23152595700268055889027424
    (@bound_join 100326534 7340032 262144 262144 11764823420062695436235536 11676586608572749537141584
    c28.down
    c29.down)
    (@bound_join 100326534 7864320 262144 262144 11573717817016961070931200 11578877883251094818096224
    c30.down
    c31.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem chunk32 : Bound 100326534 8388608 2097152 92459355133949118627514944 := by
  exact (@bound_join 100326534 8388608 1048576 1048576 46301636618099034731759728 46157718515850083895755216
    (@bound_join 100326534 8388608 524288 524288 22966104783837427961007760 23335531834261606770751968
    (@bound_join 100326534 8388608 262144 262144 11522033078828741047655776 11444071705008686913351984
    c32.down
    c33.down)
    (@bound_join 100326534 8912896 262144 262144 11621806906675697567004240 11713724927585909203747728
    c34.down
    c35.down))
    (@bound_join 100326534 9437184 524288 524288 23078291544652620001980752 23079426971197463893774464
    (@bound_join 100326534 9437184 262144 262144 11464350695988629128154464 11613940848663990873826288
    c36.down
    c37.down)
    (@bound_join 100326534 9961472 262144 262144 11546097140815287255375584 11533329830382176638398880
    c38.down
    c39.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem chunk40 : Bound 100326534 10485760 2097152 92520686280400373422543728 := by
  exact (@bound_join 100326534 10485760 1048576 1048576 46331509768321717991291936 46189176512078655431251792
    (@bound_join 100326534 10485760 524288 524288 23187205678991019860058224 23144304089330698131233712
    (@bound_join 100326534 10485760 262144 262144 11620010894638606324125120 11567194784352413535933104
    c40.down
    c41.down)
    (@bound_join 100326534 11010048 262144 262144 11716846453446489301400880 11427457635884208829832832
    c42.down
    c43.down))
    (@bound_join 100326534 11534336 524288 524288 23139517664918778065341328 23049658847159877365910464
    (@bound_join 100326534 11534336 262144 262144 11551925760155465557359536 11587591904763312507981792
    c44.down
    c45.down)
    (@bound_join 100326534 12058624 262144 262144 11471325192751236819882352 11578333654408640546028112
    c46.down
    c47.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem chunk48 : Bound 100326534 12582912 2097152 92681530163817613225337872 := by
  exact (@bound_join 100326534 12582912 1048576 1048576 46332545038250031110174320 46348985125567582115163552
    (@bound_join 100326534 12582912 524288 524288 23111776295438186905674400 23220768742811844204499920
    (@bound_join 100326534 12582912 262144 262144 11511000667329321974075424 11600775628108864931598976
    c48.down
    c49.down)
    (@bound_join 100326534 13107200 262144 262144 11595840598003701930401296 11624928144808142274098624
    c50.down
    c51.down))
    (@bound_join 100326534 13631488 524288 524288 23158644438464346434253680 23190340687103235680909872
    (@bound_join 100326534 13631488 262144 262144 11592263103882055793549440 11566381334582290640704240
    c52.down
    c53.down)
    (@bound_join 100326534 14155776 262144 262144 11528163453598027361350848 11662177233505208319559024
    c54.down
    c55.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem chunk56 : Bound 100326534 14680064 2097152 89778911374592015833903200 := by
  exact (@bound_join 100326534 14680064 1048576 1048576 46142696487997468517707504 43636214886594547316195696
    (@bound_join 100326534 14680064 524288 524288 23026009468967801975727840 23116687019029666541979664
    (@bound_join 100326534 14680064 262144 262144 11549529674492086197911600 11476479794475715777816240
    c56.down
    c57.down)
    (@bound_join 100326534 15204352 262144 262144 11599078295507997874287984 11517608723521668667691680
    c58.down
    c59.down))
    (@bound_join 100326534 15728640 524288 524288 23047731690803409324152352 20588483195791137992043344
    (@bound_join 100326534 15728640 262144 262144 11558982846278252329728928 11488748844525156994423424
    c60.down
    c61.down)
    (@bound_join 100326534 16252928 262144 262144 11559467903848665495015104 9029015291942472497028240
    c62.down
    c63.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
theorem total_main : Bound 100326534 0 16777216 738401701017260364259380848 := by
  exact (@bound_join 100326534 0 8388608 8388608 370961218064501243150081104 367440482952759121109299744
    (@bound_join 100326534 0 4194304 4194304 185088521607521885844282656 185872696456979357305798448
    (@bound_join 100326534 0 2097152 2097152 92869800250407125329428336 92218721357114760514854320
    chunk0
    chunk8)
    (@bound_join 100326534 4194304 2097152 2097152 92878162295443846226167760 92994534161535511079630688
    chunk16
    chunk24))
    (@bound_join 100326534 8388608 4194304 4194304 184980041414349492050058672 182460441538409629059241072
    (@bound_join 100326534 8388608 2097152 2097152 92459355133949118627514944 92520686280400373422543728
    chunk32
    chunk40)
    (@bound_join 100326534 12582912 2097152 2097152 92681530163817613225337872 89778911374592015833903200
    chunk48
    chunk56)))

end GoldbachWitness

namespace GoldbachWitness
open Finset ArithmeticFunction

noncomputable def convolution (n : ℕ) : ℝ := ∑ x ∈ Icc 1 (n-1), mass n x

noncomputable def model (n : ℕ) : ℝ :=
  (1.3203236316 : ℝ) *
    ∏ p ∈ (range (n+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ n),
      ((p:ℝ)-1) / ((p:ℝ)-2)

/-- These three prime factors already suffice. Every omitted factor is at least one. -/
lemma model_lower {n : ℕ} (hl : 11 ≤ n) (h₃ : 3 ∣ n) (h₇ : 7 ∣ n) (h₁₁ : 11 ∣ n) :
    (3.5208630176:ℝ) ≤ model n := by
  let s := (range (n+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ n)
  let f (p : ℕ) := ((p:ℝ)-1) / ((p:ℝ)-2)
  have sub : ({3,7,11} : Finset ℕ) ⊆ s := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),by decide,by decide,h₃⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),by decide,by decide,h₇⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),by decide,by decide,h₁₁⟩
  have hf (p : ℕ) (hp : p ∈ s) : 1 ≤ f p := by
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2.1
    exact (one_le_div (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)
  calc
    _ = (1.3203236316:ℝ) * ∏ p ∈ ({3,7,11} : Finset ℕ), f p := by norm_num [f]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (prod_le_prod_of_subset_of_one_le sub (fun p hp => zero_le_one.trans (hf p (sub hp)))
        (fun p hp _ => hf p hp)) (by norm_num)

lemma main_le {n m w v : ℕ} (hn : n = 6*m) (hw : m ≤ w) (h : Bound n 0 w v) :
    (scale:ℝ)^2 * ∑ x ∈ Icc 1 (n-1), principal n x ≤ 2 * (v:ℝ) := by
  unfold Bound at h
  simp only [Nat.zero_add] at h
  rw [project hn, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono hw)
    (fun j _ _ => principal_nn _ _)) (sq_nonneg _)

lemma combine {n m w v s : ℕ} {rs : List Row}
    (hn : n = 6*m) (hu : n ≤ 100326534) (hw : m ≤ w) (h : Bound n 0 w v)
    (hr : Covers rs) (hd : rs.Nodup) (hc : budget n rs = s) :
    convolution n ≤ (2 * (v:ℝ) + 2 * (s:ℝ))/(scale:ℝ)^2 := by
  apply (le_div_iff₀ (by norm_num [scale] : (0:ℝ)<(scale:ℝ)^2)).mpr
  rw [mul_comm]
  have h₁ := split_upper hu rs hr hd
  rw [hc] at h₁
  exact h₁.trans (add_le_add_left (main_le hn hw h) _)

theorem refuted (h : Bound 100326534 0 16777216 738401701017260364259380848)
    {rs : List Row} (hr : Covers rs) (hd : rs.Nodup)
    (hc : budget 100326534 rs = 256518404816216647807264) :
    ¬ |convolution 100326534 - (100326534:ℝ) * model 100326534| ≤ (100326534:ℝ)/100 := by
  have ht : convolution 100326534 ≤ 352219687 := by
    refine (combine (m := 16721089) (by decide) (by decide) (by decide) h hr hd hc).trans ?_
    norm_num [scale]
  have hs := model_lower (n := 100326534) (by decide) (by decide) (by decide) (by decide)
  intro hc'
  linarith only [ht,hs,(abs_le.mp hc').1]

end GoldbachWitness


open GoldbachWitness

theorem OMA.disproof : ¬ (OMA.R_GoldbachConjecture_goldbach_R3_H1_R2.H1) := by
  intro h
  have ht : |GoldbachWitness.convolution 100326534 -
      ((100326534:ℕ):ℝ) * GoldbachWitness.model 100326534| ≤ ((100326534:ℕ):ℝ)/100 :=
    h 100326534 (by decide) (by decide)
  rw [Nat.cast_ofNat] at ht
  exact refuted total_main roster_ok roster_distinct budget_eq ht
