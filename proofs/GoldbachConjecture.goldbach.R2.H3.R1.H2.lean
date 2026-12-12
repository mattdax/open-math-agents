import OMAReductions.R_GoldbachConjecture_goldbach_R2_H3_R1
import Mathlib

-- Step GoldbachConjecture.goldbach.R2.H3.R1.H2
-- Credit: @mattdax
/-!
# Counterexamples to all four inequalities in the signed third and fourth blocks

In @AB6162's four-block reduction both third-block estimates fail at 57544
and both fourth-block estimates fail at 58354. This concerns the sufficient
conditions in that reduction. It leaves the combined tail estimate and
the Goldbach conjecture open.

For each x, replace the long divisor sum by the short sum minus the
von Mangoldt function using @nisbenz's divisor bijection in the merged R2.
Primality uses a bit sieve adapted from @DavidHallgren (#32500), @caa1982
(#12751) and Neal Patel (license below). Enclose each logarithm via the
leading bit of a 2048th power. Accumulate signed interval endpoints in
chunks of at most 1024 x-values. All numerical checks use kernel reduction.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H2.lean (via LTS Wiki)
/-
The window sieve correctness proof is adapted from upstream PR #12751
for A262999, which credits Neal Patel’s A262995Refutation.lean (commit
e0c9810910fd2faa896326257d0a7b95216756cc). The divisor basis, window width, and
certificates have been adapted to the present bounds.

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

namespace GoldbachTail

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

/- ## The sieving primes: the primes below `1024` -/

/-- The prime bitmask of `[0, 1024)`, sieved by `2, ..., 31`. -/
def smallSieve : ℕ := sieveW 0 1024 (List.range' 2 30)

theorem testBit_smallSieve {i : ℕ} (hi : i < 1024) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 30, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 1024 → p ∈ List.range' 2 30 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 30, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 1024) _ hall h2, zero_add]

/-- The primes below `1024`. -/
def ds : List ℕ := (List.range 1024).filter (fun p => smallSieve.testBit p)

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 1024 ∧ p.Prime := by
  rw [ds, List.mem_filter, List.mem_range]
  exact ⟨fun ⟨hp, hbit⟩ => ⟨hp, (testBit_smallSieve hp).mp hbit⟩,
    fun ⟨hp, hprime⟩ => ⟨hp, (testBit_smallSieve hp).mpr hprime⟩⟩

/-- Sieving by `ds` is exact below `1024 ^ 2`. -/
def NMax : ℕ := 1024 * 1024

def dsUp (bound : ℕ) : List ℕ := ds.filter (fun d => decide (d * d < bound))

theorem testBit_sieveW_dsUp {lo S bound : ℕ} (hB : bound ≤ NMax) (hN : lo + S ≤ bound) :
    ∀ i < S, (sieveW lo S (dsUp bound)).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ dsUp bound, 0 < d := fun d hd => (mem_ds.mp (List.mem_filter.mp hd).1).2.pos
  have h2 : ∀ d ∈ dsUp bound, 2 ≤ d := fun d hd => (mem_ds.mp (List.mem_filter.mp hd).1).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < bound → p ∈ dsUp bound := by
    intro p hp hpp
    refine List.mem_filter.mpr ⟨mem_ds.mpr ⟨?_, hp⟩, decide_eq_true hpp⟩
    by_contra hbig
    unfold NMax at hB
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < bound) _ hall h2]

end GoldbachTail

namespace GoldbachBlocks
open Real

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

def scale : ℕ := 2048 * 1000000
def lower (n : ℕ) : ℕ := 693147 * findBits 16 (n^2048)
def upper (n : ℕ) : ℕ := 693148 * (findBits 16 (n^2048) + 1)

lemma pow_bound {n : ℕ} (h : n < 2^32) (e : ℕ) (he : e ≠ 0) :
    n^e < 2^(32 * e) :=
  lt_of_lt_of_eq (Nat.pow_lt_pow_left h he) (pow_mul 2 32 e).symm

lemma log_bracket (n : ℕ) (hn : 0 < n) (hn' : n ≤ 200000) :
    (lower n : ℝ) ≤ scale * log n ∧ scale * log n ≤ upper n := by
  have bound : n^2048 < 2^(2^16) := by
    have h : n < 2^32 := by omega
    rw [show (2:ℕ)^16 = 32 * 2048 by decide]
    exact pow_bound h 2048 (by decide)
  obtain ⟨hlo,hhi⟩ := bracket 16 (n^2048) (by positivity) bound
  set u := findBits 16 (n^2048)
  have h1 := log_le_log (by positivity : 0 < (2:ℝ)^u)
    (show (2:ℝ)^u ≤ (n:ℝ)^2048 by exact_mod_cast hlo)
  have h2 := log_le_log (by positivity : 0 < (n:ℝ)^2048)
    (show (n:ℝ)^2048 ≤ 2^(u+1) by exact_mod_cast hhi.le)
  rw [log_pow, log_pow] at h1 h2
  have l2 : (693147:ℝ)/1000000 ≤ log 2 := by linarith [log_two_gt_d9]
  have u2 : log 2 ≤ (693148:ℝ)/1000000 := by linarith [log_two_lt_d9]
  have h3 := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α := ℝ) u)
  have h4 := mul_le_mul_of_nonneg_left u2 (Nat.cast_nonneg (α := ℝ) (u+1))
  unfold lower upper scale
  rw [← show findBits 16 (n^2048) = u from rfl] at h1 h2 h3 h4
  push_cast at h1 h2 h3 h4 ⊢
  constructor <;> linarith only [h1,h2,h3,h4]

end GoldbachBlocks

namespace GoldbachBlocks

def box (x : ℕ) : ℤ × ℤ := (lower x, upper x)
def minus (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.2, a.2 - b.1)
def add (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
def productMax (a b : ℤ × ℤ) : ℤ :=
  max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2))

def charge (y d : ℕ) : ℤ × ℤ :=
  if d ∣ y then
    let v := ArithmeticFunction.moebius d
    if v == -1 then box d else if v == 1 then minus (0,0) (box d) else (0,0)
  else (0,0)

def prefixSum (y : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | d+1 => add (prefixSum y d) (charge y (d+1))

def mangoldt (y : ℕ) : ℤ × ℤ :=
  if IsPrimePow y then box y.minFac else (0,0)

def tailBox (D y : ℕ) := minus (prefixSum y D) (mangoldt y)

def sieve : ℕ := GoldbachTail.sieveW 0 60000 (GoldbachTail.dsUp 60000)

def row (n D : ℕ) (r : ℤ × ℤ) (x : ℕ) : ℤ × ℤ :=
  if sieve.testBit x && decide (x.Coprime n) then
    let t := tailBox D (n-x)
    (t.1, productMax (minus r (box x)) t)
  else (0,0)

def tally (n D : ℕ) (r : ℤ × ℤ) (a : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | j+1 => add (tally n D r a j) (row n D r (a+j))

end GoldbachBlocks

namespace GoldbachBlocks

open Finset Real

def Encloses (a : ℤ × ℤ) (x : ℝ) : Prop :=
  (a.1:ℝ) ≤ scale*x ∧ scale*x ≤ (a.2:ℝ)

lemma encloses_box {n : ℕ} (hn : 0 < n) (hu : n ≤ 200000) :
    Encloses (box n) (Real.log n) := by
  simpa [Encloses, box] using log_bracket _ hn hu

lemma encloses_zero : Encloses (0,0) 0 := by simp [Encloses]

lemma encloses_minus {a b : ℤ × ℤ} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (minus a b) (x-y) := by
  simp only [Encloses, minus, Int.cast_sub, mul_sub]
  exact ⟨sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1⟩

lemma encloses_add {a b : ℤ × ℤ} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (add a b) (x+y) := by
  simp only [Encloses, add, Int.cast_add, mul_add]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

lemma interval_max {a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b) (y : ℝ) :
    x*y ≤ max (a*y) (b*y) := by
  rcases le_total 0 y with h|h
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hb h)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_right ha h)

lemma product_bound {a b : ℤ × ℤ} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    (scale:ℝ)^2 * (x*y) ≤ productMax a b := by
  rw [show (scale:ℝ)^2 * (x*y) = scale*x*(scale*y) by ring]
  unfold productMax
  push_cast
  have h (u : ℝ) : u*(scale*y) ≤ max (u*b.1) (u*b.2) := by
    rw [mul_comm u, mul_comm u, mul_comm u]
    exact interval_max hb.1 hb.2 _
  exact (interval_max ha.1 ha.2 _).trans (max_le_max (h _) (h _))

noncomputable def shortCharge (y d : ℕ) : ℝ :=
  if d ∣ y then -((ArithmeticFunction.moebius d : ℝ) * Real.log d) else 0

lemma charge_ok {y d : ℕ} (hd : 0 < d) (hu : d ≤ 200000) :
    Encloses (charge y d) (shortCharge y d) := by
  have hb := encloses_box hd hu
  have hz := encloses_zero
  unfold charge shortCharge
  by_cases hv : d ∣ y
  · rcases ArithmeticFunction.moebius_eq_or d with h|h|h
    · simpa [hv,h] using hz
    · simpa [hv,h] using encloses_minus hz hb
    · simpa [hv,h] using hb
  · simpa [hv] using hz

noncomputable def leading (y D : ℕ) := ∑ i ∈ range D, shortCharge y (i+1)

lemma prefix_ok {D : ℕ} (y : ℕ) (hu : D ≤ 200000) :
    Encloses (prefixSum y D) (leading y D) := by
  induction D with
  | zero => simpa [leading,prefixSum] using encloses_zero
  | succ d ih =>
    rw [prefixSum, leading, sum_range_succ]
    exact encloses_add (ih (by omega)) (charge_ok (by omega) hu)

lemma mangoldt_ok {y : ℕ} (hy : 2 ≤ y) (hu : y ≤ 200000) :
    Encloses (mangoldt y) (ArithmeticFunction.vonMangoldt y) := by
  rw [ArithmeticFunction.vonMangoldt_apply, mangoldt]
  split
  · exact encloses_box (Nat.minFac_pos _) ((Nat.minFac_le (by omega)).trans hu)
  · exact encloses_zero

noncomputable def signal (D y : ℕ) := leading y D - ArithmeticFunction.vonMangoldt y

lemma tail_ok {D y : ℕ} (hd : D ≤ 200000) (hl : 2 ≤ y) (hu : y ≤ 200000) :
    Encloses (tailBox D y) (signal D y) :=
  encloses_minus (prefix_ok _ hd) (mangoldt_ok hl hu)

end GoldbachBlocks

namespace GoldbachBlocks

open Finset Real

noncomputable def term (n D x : ℕ) : ℝ :=
  if x.Prime ∧ x.Coprime n then signal D (n-x) else 0

noncomputable def ref (X Y : ℕ) := Real.log ((X:ℝ)/Y)

lemma ref_ok {X Y : ℕ} (hx : 0 < X) (hx' : X ≤ 200000) (hy : 0 < Y) (hy' : Y ≤ 200000) :
    Encloses (minus (box X) (box Y)) (ref X Y) := by
  rw [ref, Real.log_div (by positivity) (by positivity)]
  exact encloses_minus (encloses_box hx hx') (encloses_box hy hy')

lemma bit_ok {x : ℕ} (h : x < 60000) : sieve.testBit x = true ↔ x.Prime := by
  simpa only [sieve, Nat.zero_add] using
    GoldbachTail.testBit_sieveW_dsUp (lo := 0) (S := 60000) (bound := 60000)
      (by decide) (by decide) x h

lemma row_ok {n D x : ℕ} (hn : n ≤ 60000) (hd : D ≤ 200000)
    (hx : 1 ≤ x) (hu : x+2 ≤ n) {r : ℤ × ℤ} {v : ℝ} (hr : Encloses r v) :
    ((row n D r x).1:ℝ) ≤ scale * term n D x ∧
    (scale:ℝ)^2 * ((v - Real.log x) * term n D x) ≤ (row n D r x).2 := by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq, bit_ok (by omega : x<60000), term]
  split
  · have h := tail_ok hd (by omega : 2 ≤ n-x) (by omega)
    exact ⟨h.1, product_bound (encloses_minus hr (encloses_box hx (by omega))) h⟩
  · simp

noncomputable def total (n D a t : ℕ) : ℝ := ∑ i ∈ range t, term n D (a+i)

noncomputable def correction (n D a t : ℕ) (v : ℝ) : ℝ :=
  ∑ i ∈ range t, (v - Real.log (a+i : ℕ)) * term n D (a+i)

def Check (n D a t : ℕ) (v : ℝ) (s c : ℤ) : Prop :=
  (s:ℝ) ≤ scale * total n D a t ∧ (scale:ℝ)^2 * correction n D a t v ≤ c

lemma tally_ok {n D a t : ℕ} (hn : n ≤ 60000) (hd : D ≤ 200000) (ha : 1 ≤ a) (hu : a+t+1 ≤ n)
    {r : ℤ × ℤ} {v : ℝ} (hr : Encloses r v) :
    Check n D a t v (tally n D r a t).1 (tally n D r a t).2 := by
  unfold Check total correction
  induction t with
  | zero => simp [tally]
  | succ t ih =>
    have h := row_ok hn hd (by omega : 1 ≤ a+t) (by omega) hr
    have h' := ih (by omega)
    rw [tally, sum_range_succ, sum_range_succ, mul_add, mul_add]
    simp only [add, Int.cast_add]
    exact ⟨add_le_add h'.1 h.1, add_le_add h'.2 h.2⟩

def certify (n D X Y a t : ℕ) (s c : ℤ)
    (hn : n ≤ 60000 := by decide) (hd : D ≤ 200000 := by decide)
    (ha : 1 ≤ a := by decide) (hu : a+t+1 ≤ n := by decide)
    (hx : 0 < X := by decide) (hx' : X ≤ 200000 := by decide)
    (hy : 0 < Y := by decide) (hy' : Y ≤ 200000 := by decide)
    (hc : tally n D (minus (box X) (box Y)) a t = (s,c) := by decide +kernel) :
    PLift (Check n D a t (ref X Y) s c) := by
  have h := tally_ok hn hd ha hu (ref_ok hx hx' hy hy')
  rw [hc] at h
  exact ⟨h⟩

lemma join {n D a t u : ℕ} {v : ℝ} {s c p q : ℤ}
    (h : Check n D a t v s c) (h' : Check n D (a+t) u v p q) :
    Check n D a (t+u) v (s+p) (c+q) := by
  unfold Check total correction at *
  simp only [sum_range_add, ← Nat.add_assoc, Int.cast_add, mul_add]
  exact ⟨add_le_add h.1 h'.1, add_le_add h.2 h'.2⟩

end GoldbachBlocks

namespace GoldbachBlocks

open Finset OMA.R_GoldbachConjecture_goldbach_R2

lemma leading_eq {y : ℕ} (hy : 0 < y) (D : ℕ) :
    leading y D = -(∑ d ∈ y.divisors.filter (fun d => d ≤ D),
      (ArithmeticFunction.moebius d:ℝ)*Real.log d) := by
  unfold leading shortCharge
  rw [← sum_filter, ← sum_neg_distrib]
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ (by intros; rfl)
  · intro i hi
    obtain ⟨h,hd⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hy.ne'⟩, mem_range.mp h⟩
  · intro i _ j _ h
    omega
  · intro d hd
    obtain ⟨h,hD⟩ := mem_filter.mp hd
    have hv := (Nat.mem_divisors.mp h).1
    have hp := Nat.pos_of_dvd_of_pos hv hy
    refine ⟨d-1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    rwa [Nat.sub_add_cancel hp]

def ks (n D : ℕ) := (Icc 1 ((n-1)/(D+1))).filter (fun k => k.Coprime n)

noncomputable def coeff (n k x : ℕ) :=
  (ArithmeticFunction.moebius ((n-x)/k):ℝ) * Real.log (((n-x)/k:ℕ):ℝ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/GoldbachConjecture.goldbach.R2.lean#L87-L210 (via LTS Wiki)
/-- Adapt the divisor bijection of @nisbenz before multiplying by any x-weight. -/
lemma signal_eq {n x : ℕ} (hx : 1 ≤ x) (hu : x ≤ n-2) (hc : x.Coprime n) (D : ℕ) :
    signal D (n-x) = ∑ k ∈ ks n D,
      if k ∣ (n-x) ∧ x+k*D < n then coeff n k x else 0 := by
  have hpos : 0 < n-x := by omega
  have hcop := coprime_sub_of_coprime (by omega : x ≤ n) hc
  rw [signal, leading_eq hpos, vonMangoldt_divisor_split, sub_sub_cancel]
  unfold ks coeff
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun d _ => (n - x) / d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
    obtain ⟨⟨hdvd, _⟩, hdgt⟩ := hd
    have hdpos : 0 < d := by omega
    have hk_mul : (n - x) / d * d = n - x := Nat.div_mul_cancel hdvd
    have hk_dvd : (n - x) / d ∣ n - x := ⟨d, hk_mul.symm⟩
    have hk_pos : 1 ≤ (n - x) / d := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hdpos
    have hk_le : (n - x) / d ≤ (n - 1) / (D + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < D + 1)]
      have h1 : (n - x) / d * (D + 1) ≤ (n - x) / d * d :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hdgt)
      omega
    have hk_lt : x + (n - x) / d * D < n := by
      have h1 : (n - x) / d * D < (n - x) / d * d :=
        Nat.mul_lt_mul_of_pos_left hdgt (by omega)
      omega
    exact ⟨⟨⟨hk_pos, hk_le⟩, hcop.coprime_dvd_left hk_dvd⟩, hk_dvd, hk_lt⟩
  · intro d1 hd1 d2 hd2 heq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
    have h1 : (n - x) / d1 * d1 = n - x := Nat.div_mul_cancel hd1.1.1
    have h2 : (n - x) / d2 * d2 = n - x := Nat.div_mul_cancel hd2.1.1
    rw [heq] at h1
    have hkpos : 0 < (n - x) / d2 :=
      Nat.div_pos (Nat.le_of_dvd hpos hd2.1.1) (Nat.pos_of_dvd_of_pos hd2.1.1 hpos)
    exact Nat.eq_of_mul_eq_mul_left hkpos (h1.trans h2.symm)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hk ⊢
    obtain ⟨⟨⟨hkpos, _⟩, _⟩, hkdvd, hklt⟩ := hk
    refine ⟨(n - x) / k, ?_, ?_⟩
    · have hd_mul : k * ((n - x) / k) = n - x := Nat.mul_div_cancel' hkdvd
      have hd_dvd : (n - x) / k ∣ n - x := ⟨k, by rw [mul_comm, hd_mul]⟩
      have hd_gt : D < (n - x) / k := by
        by_contra hle
        push Not at hle
        have h1 : k * ((n - x) / k) ≤ k * D := Nat.mul_le_mul_left k hle
        omega
      exact ⟨⟨hd_dvd, Nat.ne_of_gt hpos⟩, hd_gt⟩
    · exact Nat.div_div_self hkdvd (Nat.ne_of_gt hpos)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    have hdd : (n - x) / ((n - x) / d) = d := Nat.div_div_self hd.1.1 (Nat.ne_of_gt hpos)
    rw [hdd]

def support (n : ℕ) := (Icc 1 (n-2)).filter (fun x => x.Prime ∧ x.Coprime n)

def eligible (n D k : ℕ) := (Icc 1 (n-2)).filter (fun x =>
  x.Prime ∧ x.Coprime n ∧ k ∣ (n-x) ∧ x + k*D < n)

noncomputable def block (n D : ℕ) (A : ℕ → Prop) [DecidablePred A] (w : ℕ → ℝ) :=
  ∑ k ∈ ks n D, ∑ x ∈ eligible n D k, w x * (if A x then coeff n k x else 0)

lemma block_formula (n D : ℕ) (A : ℕ → Prop) [DecidablePred A] (w : ℕ → ℝ) :
    block n D A w =
      ∑ x ∈ (Icc 1 (n-2)).filter A, w x * term n D x := by
  have hx (k : ℕ) : eligible n D k =
      (support n).filter (fun x => k ∣ (n-x) ∧ x + k*D < n) := by
    simp only [eligible, support, filter_filter, and_assoc]
  have hr (k : ℕ) :
      ∑ x ∈ eligible n D k, w x * (if A x then coeff n k x else 0) =
      ∑ x ∈ support n, if k ∣ (n-x) ∧ x+k*D<n then
        w x * (if A x then coeff n k x else 0) else 0 := by
    rw [hx, sum_filter]
  unfold block
  simp_rw [hr]
  rw [sum_comm, support, sum_filter, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  by_cases h : x.Prime ∧ x.Coprime n
  · obtain ⟨hl,hu⟩ := mem_Icc.mp hx
    rw [if_pos h, term, if_pos h, signal_eq hl hu h.2, Finset.mul_sum]
    by_cases hp : A x
    · rw [if_pos hp]
      exact sum_congr rfl fun k _ => by simp only [if_pos hp]; split <;> simp
    · simp [hp]
  · simp [term,h]

lemma block_eq {n D a t : ℕ} (A : ℕ → Prop) [DecidablePred A] (w : ℕ → ℝ)
    (ha : 1 ≤ a) (ht : a+t+1 ≤ n)
    (hA : ∀ x, 1 ≤ x → x ≤ n-2 → (A x ↔ a ≤ x ∧ x < a+t)) :
    block n D A w = ∑ i ∈ range t, w (a+i) * term n D (a+i) := by
  rw [block_formula]
  symm
  refine sum_bij (fun i _ => a+i) ?_ ?_ ?_ (by intros; rfl)
  · intro i hi
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      (hA _ (by omega) (by omega)).mpr ⟨by omega,by omega⟩⟩
  · intro i _ j _ h
    omega
  · intro x hx
    obtain ⟨hi,h⟩ := mem_filter.mp hx
    have hh := (hA _ (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).mp h
    exact ⟨x-a, mem_range.mpr (by omega), by omega⟩

end GoldbachBlocks

namespace GoldbachBlocks

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_0 := certify 57544 61 172632 10 14387 1024 (51811763921) (15606607932287356586)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_1 := certify 57544 61 172632 10 15411 1024 (-42906786859) (-12389041726497615393)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_2 := certify 57544 61 172632 10 16435 1024 (120220061851) (6860655647897004272)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_3 := certify 57544 61 172632 10 17459 1024 (111712233839) (-12656653860062240654)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_4 := certify 57544 61 172632 10 18483 1024 (204386270253) (-43048513200931376475)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_5 := certify 57544 61 172632 10 19507 1024 (64454885125) (-18463922823310890807)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_6 := certify 57544 61 172632 10 20531 1024 (134161357860) (-53797201732543404775)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_7 := certify 57544 61 172632 10 21555 1024 (197700759860) (-98307475164470629526)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_8 := certify 57544 61 172632 10 22579 1024 (106766125358) (-64292801463748155597)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_9 := certify 57544 61 172632 10 23603 1024 (-19960752146) (12207477908947258420)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_10 := certify 57544 61 172632 10 24627 1024 (146415479514) (-112671159025503060166)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_11 := certify 57544 61 172632 10 25651 1024 (16028960456) (-10759946803370365833)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_12 := certify 57544 61 172632 10 26675 1024 (226977360905) (-208952042186757281262)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_13 := certify 57544 61 172632 10 27699 1024 (307854438908) (-309447707813950238053)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b3_14 := certify 57544 61 172632 10 28723 50 (-16865742537) (17646575585161894299)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem g3_0 : Check 57544 61 14387 6144 (ref 172632 10) (509678428130) (-64090868030617762471) := by
  exact (join (join b3_0.down
    (join b3_1.down
    b3_2.down))
    (join b3_3.down
    (join b3_4.down
    b3_5.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem g3_6 : Check 57544 61 20531 6144 (ref 172632 10) (581111930902) (-327621106280688357477) := by
  exact (join (join b3_6.down
    (join b3_7.down
    b3_8.down))
    (join b3_9.down
    (join b3_10.down
    b3_11.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem g3_12 : Check 57544 61 26675 2098 (ref 172632 10) (517966057276) (-500753174415545625016) := by
  exact (join b3_12.down
    (join b3_13.down
    b3_14.down))

theorem checked3 : Check 57544 61 14387 14386 (ref 172632 10) (1608756416308) (-892465148726851744964) := by
  exact (join g3_0
    (join g3_6
    g3_12))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_0 := certify 58354 62 58354 20 29178 1024 (89696656157) (-428416099149845978135)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_1 := certify 58354 62 58354 20 30202 1024 (154517037910) (-744257962405924283968)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_2 := certify 58354 62 58354 20 31226 1024 (105452551927) (-514190686877701627641)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_3 := certify 58354 62 58354 20 32250 1024 (95787967296) (-474143924149684308280)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_4 := certify 58354 62 58354 20 33274 1024 (101537593880) (-508876357167111024819)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_5 := certify 58354 62 58354 20 34298 1024 (102212778089) (-516152911389752956361)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_6 := certify 58354 62 58354 20 35322 1024 (30117824500) (-155610179180611761862)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_7 := certify 58354 62 58354 20 36346 1024 (86011797173) (-446874488949380793942)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_8 := certify 58354 62 58354 20 37370 1024 (-9184215985) (51797312739383967865)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_9 := certify 58354 62 58354 20 38394 1024 (61608254422) (-326197276064801707515)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_10 := certify 58354 62 58354 20 39418 1024 (47211602883) (-253048703000531277365)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_11 := certify 58354 62 58354 20 40442 1024 (260394678328) (-1406335068601531626560)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_12 := certify 58354 62 58354 20 41466 1024 (124235355937) (-676168923721155764814)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_13 := certify 58354 62 58354 20 42490 1024 (81921716618) (-448979204777560833389)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_14 := certify 58354 62 58354 20 43514 1024 (73103304505) (-406717246916267237501)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_15 := certify 58354 62 58354 20 44538 1024 (104288850630) (-583910109294240789423)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_16 := certify 58354 62 58354 20 45562 1024 (67275413138) (-378410065750071348788)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_17 := certify 58354 62 58354 20 46586 1024 (122106921257) (-692964931059046545783)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_18 := certify 58354 62 58354 20 47610 1024 (204736971998) (-1173636347959642836218)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_19 := certify 58354 62 58354 20 48634 1024 (31778603275) (-183177345510876698603)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_20 := certify 58354 62 58354 20 49658 1024 (49182206481) (-284980079889512926080)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_21 := certify 58354 62 58354 20 50682 1024 (103515239124) (-606896470696495504034)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_22 := certify 58354 62 58354 20 51706 1024 (73943488679) (-434961463413091665203)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_23 := certify 58354 62 58354 20 52730 1024 (2922865619) (-17204996285829754035)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_24 := certify 58354 62 58354 20 53754 1024 (101658323023) (-608470943292743040989)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_25 := certify 58354 62 58354 20 54778 1024 (-18434296982) (113619128886505355579)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_26 := certify 58354 62 58354 20 55802 1024 (99794240658) (-603461241165358616389)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_27 := certify 58354 62 58354 20 56826 1024 (74784163956) (-454853382009344374267)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def b4_28 := certify 58354 62 58354 20 57850 503 (116961333670) (-716070754950809835188)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem g4_0 : Check 58354 62 29178 6144 (ref 58354 20) (649204585259) (-3186037941140020179204) := by
  exact (join (join b4_0.down
    (join b4_1.down
    b4_2.down))
    (join b4_3.down
    (join b4_4.down
    b4_5.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem g4_6 : Check 58354 62 35322 6144 (ref 58354 20) (476159941321) (-2536268403057473199379) := by
  exact (join (join b4_6.down
    (join b4_7.down
    b4_8.down))
    (join b4_9.down
    (join b4_10.down
    b4_11.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem g4_12 : Check 58354 62 41466 6144 (ref 58354 20) (572931562085) (-3187150481518342519698) := by
  exact (join (join b4_12.down
    (join b4_13.down
    b4_14.down))
    (join b4_15.down
    (join b4_16.down
    b4_17.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem g4_18 : Check 58354 62 47610 6144 (ref 58354 20) (466079375176) (-2700856703755449384173) := by
  exact (join (join b4_18.down
    (join b4_19.down
    b4_20.down))
    (join b4_21.down
    (join b4_22.down
    b4_23.down)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem g4_24 : Check 58354 62 53754 4599 (ref 58354 20) (374763764325) (-2269237192531750511254) := by
  exact (join (join b4_24.down
    b4_25.down)
    (join b4_26.down
    (join b4_27.down
    b4_28.down)))

theorem checked4 : Check 58354 62 29178 29175 (ref 58354 20) (2539139228166) (-13879550722003035793708) := by
  exact (join (join g4_0
    g4_6)
    (join g4_12
    (join g4_18
    g4_24)))

end GoldbachBlocks

namespace GoldbachBlocks
open Finset

/-- Both signed inequalities for this block are reversed strictly. -/
def Violates (n D : ℕ) (A : ℕ → Prop) [DecidablePred A] (v U L : ℝ) : Prop :=
  U < v * (∑ k ∈ ks n D, ∑ x ∈ eligible n D k, if A x then coeff n k x else 0) ∧
    block n D A (fun x => v - Real.log x) < L

lemma violates_of_checked {n D a t : ℕ} {s c r : ℤ} {v U L : ℝ}
    (A : ℕ → Prop) [DecidablePred A]
    (h : Check n D a t v s c)
    (rl : (r:ℝ) ≤ scale*v) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hU : (scale:ℝ)^2 * U < (r:ℝ)*s) (hL : (c:ℝ) < (scale:ℝ)^2 * L)
    (ha : 1 ≤ a) (ht : a+t+1 ≤ n)
    (hA : ∀ x, 1 ≤ x → x ≤ n-2 → (A x ↔ a ≤ x ∧ x < a+t)) :
    Violates n D A v U L := by
  have hp : 0 < (scale:ℝ)^2 := by norm_num [scale]
  constructor
  · have hid : (∑ k ∈ ks n D, ∑ x ∈ eligible n D k, if A x then coeff n k x else 0)
        = total n D a t := by
      simpa only [block, total, one_mul] using
        (block_eq (D:=D) A (fun _ => 1) ha ht hA)
    rw [hid]
    apply lt_of_mul_lt_mul_left _ hp.le
    calc
      _ < (r:ℝ)*s := hU
      _ ≤ (scale*v) * (scale * total n D a t) :=
        mul_le_mul rl h.1 (by exact_mod_cast hs) ((show (0:ℝ) ≤ (r:ℝ) by exact_mod_cast hr).trans rl)
      _ = _ := by ring
  · rw [block_eq A _ ha ht hA]
    exact lt_of_mul_lt_mul_left (h.2.trans_lt hL) hp.le

theorem bad3 :
    Violates 57544 61 (fun x => 57544 / 4 < x ∧ x ≤ 57544 / 2)
      (Real.log (3 * ((57544:ℕ):ℝ) / 10))
      (11 / 100 * ((57544:ℕ):ℝ)) (-(1 / 300 * ((57544:ℕ):ℝ))) := by
  have he : Real.log (3 * ((57544:ℕ):ℝ) / 10) = ref 172632 10 := by norm_num [ref]
  rw [he]
  have h := (ref_ok (X:=172632) (Y:=10) (by decide) (by decide) (by decide) (by decide)).1
  have e : (minus (box 172632) (box 10)).1 = 19979955471 := by decide +kernel
  rw [e] at h
  refine violates_of_checked _ checked3 h (by decide) (by decide) ?_ ?_ (by decide) (by decide) ?_
  · norm_num [scale]
  · norm_num [scale]
  · intro x _ _
    omega

theorem bad4 :
    Violates 58354 62 (fun x => 58354 / 2 < x)
      (Real.log (((58354:ℕ):ℝ) / 20))
      (33 / 200 * ((58354:ℕ):ℝ)) (-(1 / 20 * ((58354:ℕ):ℝ))) := by
  have h := (ref_ok (X:=58354) (Y:=20) (by decide) (by decide) (by decide) (by decide)).1
  have e : (minus (box 58354) (box 20)).1 = 16339545379 := by decide +kernel
  rw [e] at h
  refine violates_of_checked _ checked4 h (by decide) (by decide) ?_ ?_ (by decide) (by decide) ?_
  · norm_num [scale]
  · norm_num [scale]
  · intro x _ hx
    omega

end GoldbachBlocks

open GoldbachBlocks in
theorem OMA.disproof : ¬ (OMA.R_GoldbachConjecture_goldbach_R2_H3_R1.H2) := by
  intro h
  have h3 := (h 57544 (by decide) (by decide)).1
  have h4 := (h 58354 (by decide) (by decide)).2
  have d3 : Nat.sqrt (57544 / Nat.sqrt (Nat.sqrt 57544)) = 61 := by norm_num
  have d4 : Nat.sqrt (58354 / Nat.sqrt (Nat.sqrt 58354)) = 62 := by norm_num
  dsimp only at h3 h4
  rw [d3] at h3
  rw [d4] at h4
  -- Check each strict bound against its own conjunct of the imported H2.
  suffices (False ∧ False) ∧ (False ∧ False) from this.1.1
  exact ⟨⟨not_le_of_gt bad3.1 h3.1, not_le_of_gt bad3.2 h3.2⟩,
    ⟨not_le_of_gt bad4.1 h4.1, not_le_of_gt bad4.2 h4.2⟩⟩
